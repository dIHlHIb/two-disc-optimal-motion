import Inverse
namespace Motion

variable {n : Nat} {r : Seq → Int}

theorem Positive.nonneg (h : Positive n r) (d : Seq) (hd : ∀ i, i ≤ n → 0 ≤ d i) :
    0 ≤ r d := by
  induction h with
  | get i hi => exact hd i hi
  | add _ _ a b => exact Int.add_nonneg a b
  | scale _ hk _ a => exact Int.mul_nonneg hk a

theorem Positive.diff (h : Positive n r) (a b : Seq) :
    r (fun i => a i - b i) = r a - r b := by
  induction h with
  | get => rfl
  | add _ _ ha hb => simp only [ha,hb]; omega
  | scale _ _ _ ha => simp only [ha,Int.mul_sub]

/-- Costs on integer coordinates. With rationally scaled displacements
    use the same positive denominator for the entire motion. -/
structure Sublinear {ι : Type} (F : (ι → Int) → Int) : Prop where
  sub : ∀ a b, F (fun t => a t + b t) ≤ F a + F b
  hom : ∀ k, 0 ≤ k → ∀ a, F (fun t => k * a t) = k * F a

theorem Positive.jensen (h : Positive n r) {ι : Type} {F : (ι → Int) → Int}
    (hf : Sublinear F) (d : Nat → ι → Int) :
    F (fun t => r (fun i => d i t)) ≤ r (fun i => F (d i)) := by
  induction h with
  | get => exact Int.le_refl _
  | add _ _ ha hb => exact Int.le_trans (hf.sub _ _) (Int.add_le_add ha hb)
  | scale k hk _ ha =>
    rw [hf.hom k hk]
    exact Int.mul_le_mul_of_nonneg_left ha hk

theorem total_mono (m : Nat) (a b : Seq) (h : ∀ i, i < m → a i ≤ b i) :
    total m a ≤ total m b := by
  induction m generalizing a b with
  | zero => exact Int.le_refl _
  | succ m ih =>
    rw [total,total]
    exact Int.add_le_add (h 0 (by omega)) (ih _ _ (fun i hi => h (i+1) (by omega)))

def basis (j : Nat) : Seq := fun i => if i = j then 1 else 0

theorem unit_sum (m j : Nat) (hj : j ≤ m) : total (m+1) (basis j) = 1 := by
  have z (k : Nat) : total k (fun _ => 0) = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [total]; exact (Int.zero_add _).trans ih
  induction m generalizing j with
  | zero =>
    have : j = 0 := by omega
    subst j
    rfl
  | succ m ih =>
    rw [total]
    cases j with
    | zero =>
      have eq : shift (basis 0) = fun _ => 0 := by funext i; simp [shift,basis]
      rw [eq,z]
      rfl
    | succ j =>
      have eq : shift (basis (j+1)) = basis j := by funext i; simp [shift,basis]
      rw [eq,ih j (by omega)]
      simp [basis]

/-- Numerators of column-stochastic maps. The matrix is applied by P.
    Column j is P (basis j). -/
structure Stochastic (m : Nat) (K : Int) (P : Seq → Seq) : Prop where
  pos : 0 < K
  rows : ∀ i, i ≤ m → Positive m (fun d => P d i)
  sum : ∀ d, total (m+1) (P d) = K * total (m+1) d

theorem columns {m : Nat} {K : Int} {P : Seq → Seq} (ok : Stochastic m K P)
    (j : Nat) (hj : j ≤ m) :
    (∀ i, i ≤ m → 0 ≤ P (basis j) i) ∧ total (m+1) (P (basis j)) = K := by
  constructor
  · intro i hi
    exact (ok.rows i hi).nonneg _ (fun t _ => by unfold basis; split <;> decide)
  · rw [ok.sum,unit_sum m j hj,Int.mul_one]

/-- The matrix in the lemma is s times the inverse of the integer
    system. Input d is in the original units, so the system is M e=s d. -/
theorem straighten (s : Int) (hs : 0 < s) (l : List Link) :
    ∃ K P, Stochastic l.length K P ∧
      ∀ e d, System s 1 s l e (times s d) →
        ∀ i, i ≤ l.length → P d i = K * e i := by
  obtain ⟨K,Q,hq⟩ := inverse s hs l 1 s (by decide) hs
  let P (d : Seq) := Q (times s d)
  refine ⟨K,P,⟨hq.denom,?_,?_⟩,fun e d he => hq.recover e _ he⟩
  · intro i hi
    exact (hq.positive i hi).comp (P := times s)
      (fun j hj => .scale s (Int.le_of_lt hs) (.get j hj))
  · intro d
    have h := hq.columns (times s d)
    rw [total_scale, mass, Int.one_mul, ← Int.mul_add] at h
    have e : K*(s*total (l.length+1) d) = s*(K*total (l.length+1) d) := by ac_rfl
    rw [e] at h
    exact Int.eq_of_mul_eq_mul_left (by omega : s ≠ 0) h

/-- A common linear operation on both robots and both coordinates. -/
abbrev Move := (Bool × Bool) → Int
def lift (P : Seq → Seq) (u : Nat → Move) (i : Nat) : Move :=
  fun t => P (fun j => u j t) i
def relative (u : Nat → Move) (c : Bool) : Seq :=
  fun i => u i (true,c) - u i (false,c)
def cost (m : Nat) (F : Move → Int) (u : Nat → Move) :=
  total (m+1) (fun i => F (u i))

/-- Finite transfer in Theorem 1. The existential output is chosen
    once for all costs. Divide each output coordinate by K. -/
theorem transfer (s : Int) (hs : 0 < s) (l : List Link) (u : Nat → Move)
    (e : Bool → Seq) (h : ∀ c, System s 1 s l (e c) (times s (relative u c))) :
    ∃ K : Int, ∃ v : Nat → Move, 0 < K ∧
      (∀ c i, i ≤ l.length → relative v c i = K * e c i) ∧
      (∀ t, total (l.length+1) (fun i => v i t) =
            K * total (l.length+1) (fun i => u i t)) ∧
      (∀ F : Move → Int, Sublinear F → cost l.length F v ≤ K * cost l.length F u) := by
  obtain ⟨K,P,ok,restore⟩ := straighten s hs l
  refine ⟨K,lift P u,ok.pos,?_,fun t => ok.sum (fun i => u i t),?_⟩
  · intro c i hi
    rw [← restore _ _ (h c) i hi]
    exact ((ok.rows i hi).diff (fun j => u j (true,c)) (fun j => u j (false,c))).symm
  · intro F hf
    unfold cost
    rw [← ok.sum]
    exact total_mono _ _ _ (fun i hi => (ok.rows i (by omega)).jensen hf u)
end Motion
