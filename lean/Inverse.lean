import Chain
namespace Motion
def total : Nat → Seq → Int
  | 0, _ => 0
  | n+1, d => d 0 + total n (shift d)

theorem total_scale (n : Nat) (k : Int) (d : Seq) :
    total n (times k d) = k * total n d := by
  induction n generalizing d with
  | zero => simp [total]
  | succ n ih =>
    rw [total, shift_times, ih, total, Int.mul_add]
    rfl

theorem total_credit (n : Nat) (d : Seq) (c : Int) :
    total (n+1) (credit d c) = total (n+1) d + c := by
  rw [total,total,shift_credit]
  simp only [credit]
  omega

/-- Rows of nonnegative integer matrices as linear forms on the first
    n+1 coordinates. Addition and scaling preserve nonnegativity. -/
inductive Positive (n : Nat) : (Seq → Int) → Prop where
  | get (i : Nat) : i ≤ n → Positive n (fun d => d i)
  | add {r t} : Positive n r → Positive n t → Positive n (fun d => r d + t d)
  | scale (k : Int) {r} : 0 ≤ k → Positive n r → Positive n (fun d => k * r d)

theorem Positive.comp {n m : Nat} {r : Seq → Int} (hr : Positive n r)
    {P : Seq → Seq} (hp : ∀ i, i ≤ n → Positive m (fun d => P d i)) :
    Positive m (fun d => r (P d)) := by
  induction hr with
  | get i hi => exact hp i hi
  | add _ _ ih ij => exact .add ih ij
  | scale k hk _ ih => exact .scale k hk ih

/-- Weighted output total for an intermediate system. -/
def mass (n : Nat) (s f u : Int) (x : Seq) :=
  u*x 0 + f*s*total n (shift x)

structure Inverse (s f u : Int) (l : List Link) (K : Int) (P : Seq → Seq) : Prop where
  denom : 0 < K
  positive : ∀ i, i ≤ l.length → Positive l.length (fun d => P d i)
  recover : ∀ x d, System s f u l x d → ∀ i, i ≤ l.length → P d i = K*x i
  columns : ∀ d, mass l.length s f u (P d) = K*total (l.length+1) d

def reduce (D A : Int) (d : Seq) :=
  credit (times D (shift d)) (A*d 0)

theorem reduce_positive (n : Nat) {D A : Int} (hd : 0 ≤ D) (ha : 0 ≤ A)
    (i : Nat) (hi : i ≤ n) : Positive (n+1) (fun d => reduce D A d i) := by
  cases i with
  | zero => exact .add (.scale D hd (.get 1 (by omega))) (.scale A ha (.get 0 (by omega)))
  | succ i => exact .scale D hd (.get (i+2) (by omega))

def restore (u A B R : Int) (Q : Seq → Seq) (d : Seq) : Seq :=
  let y := Q (reduce (u+A) A d)
  front (R*d 0+B*y 0) (times (u+A) y)

theorem restore_mass {n : Nat} {s f u A B R : Int} {Q : Seq → Seq}
    (cols : ∀ w, mass n s ((u+A)*f) ((u+A)*(f*s)+u*B) (Q w) = R*total (n+1) w)
    (d : Seq) :
    mass (n+1) s f u (restore u A B R Q d) = (u+A)*R*total (n+2) d := by
  let w := reduce (u+A) A d
  let y := Q w
  have e : total (n+1) w = (u+A)*total (n+1) (shift d) + A*d 0 := by
    unfold w reduce
    rw [total_credit,total_scale]
  change u*(R*d 0 + B*y 0) + f*s*total (n+1) (times (u+A) y) = _
  rw [total_scale]
  have eq : u*(R*d 0 + B*y 0) + f*s*((u+A)*total (n+1) y) =
      u*(R*d 0) + mass n s ((u+A)*f) ((u+A)*(f*s)+u*B) (Q w) := by
    change _ = u*(R*d 0) + mass n s ((u+A)*f) ((u+A)*(f*s)+u*B) y
    rw [total,mass]
    simp only [Int.mul_add,Int.add_mul]
    ac_rfl
  rw [eq,cols,e]
  change _ = (u+A)*R * (d 0 + total (n+1) (shift d))
  simp only [Int.mul_add,Int.add_mul]
  ac_rfl

/-- Fraction-free elimination, for every number of links. The output
    matrix is chosen before any right-hand side is supplied. -/
theorem inverse (s : Int) (hs : 0 < s) (l : List Link)
    (f u : Int) (hf : 0 < f) (hu : 0 < u) :
    ∃ K P, Inverse s f u l K P := by
  induction l generalizing f u with
  | nil =>
    refine ⟨u,id,hu,?_,?_,?_⟩
    · exact fun i hi => .get i hi
    · intro x d h i hi
      have : i = 0 := by simpa using hi
      subst i
      exact Eq.symm h
    · intro d
      simp [mass,total]
  | cons p l ih =>
    obtain ⟨a,b⟩ := p
    let A : Int := f*a
    let B : Int := f*b
    have ha : 0 ≤ A := Int.mul_nonneg (by omega) (by omega)
    have hb : 0 ≤ B := Int.mul_nonneg (by omega) (by omega)
    have hd : 0 < u+A := by omega
    have he := Int.mul_pos hd (Int.mul_pos hf hs)
    have hB := Int.mul_nonneg (Int.le_of_lt hu) hb
    obtain ⟨R,Q,hq⟩ := ih ((u+A)*f) ((u+A)*(f*s)+u*B) (Int.mul_pos hd hf) (by omega)
    refine ⟨(u+A)*R,restore u A B R Q,Int.mul_pos hd hq.denom,?_,?_,restore_mass hq.columns⟩
    · have pos (j : Nat) (hj : j ≤ l.length) :
          Positive (l.length+1) (fun d => Q (reduce (u+A) A d) j) :=
        (hq.positive j hj).comp (P := reduce (u+A) A)
          (reduce_positive l.length (by omega) ha)
      intro i hi
      simp only [List.length_cons] at hi
      cases i with
      | zero =>
        exact .add (.scale R (Int.le_of_lt hq.denom) (.get 0 (by simp))) (.scale B hb (pos 0 (by omega)))
      | succ i => exact .scale _ (Int.le_of_lt hd) (pos i (by omega))
    · intro x d h i hi
      rw [System] at h
      have h0 : (u+A)*x 0 = d 0+B*x 1 := h.1
      have sub := eliminate h0 h.2
      have recov := hq.recover (shift x) (reduce (u+A) A d) sub
      simp only [List.length_cons] at hi
      cases i with
      | zero =>
        change R*d 0+B*Q (reduce (u+A) A d) 0 = (u+A)*R*x 0
        rw [recov 0 (by omega),Int.mul_comm (u+A) R,Int.mul_assoc R,h0,Int.mul_add]
        change R*d 0+B*(R*x 1) = R*d 0+R*(B*x 1)
        ac_rfl
      | succ i =>
        change (u+A)*Q (reduce (u+A) A d) i = (u+A)*R*x (i+1)
        rw [recov i (by omega),Int.mul_assoc (u+A)]
        rfl

end Motion
