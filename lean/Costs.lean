import Transfer
namespace Motion

/-- Target laws for costs. The ordered additive group need not be
    discrete. An integer acts by repeated addition. -/
structure Measure (T : Type) [LE T] [Add T] [Zero T] where
  mul : Int → T → T
  refl : ∀ x : T, x ≤ x
  trans : ∀ {x y z : T}, x ≤ y → y ≤ z → x ≤ z
  mono : ∀ {a b c d : T}, a ≤ b → c ≤ d → a+c ≤ b+d
  zeroL : ∀ a : T, 0+a = a
  zeroR : ∀ a : T, a+0 = a
  shuffle : ∀ a b c d : T, (a+b)+(c+d) = (a+c)+(b+d)
  mulZero : ∀ k, mul k 0 = 0
  zeroMul : ∀ x, mul 0 x = 0
  oneMul : ∀ x, mul 1 x = x
  timesAdd : ∀ k x y, mul k (x+y) = mul k x + mul k y
  addTimes : ∀ a b x, mul (a+b) x = mul a x + mul b x
  timesTimes : ∀ a b x, mul (a*b) x = mul a (mul b x)
  scale : ∀ k, 0 ≤ k → ∀ {x y}, x ≤ y → mul k x ≤ mul k y

def intMeasure : Measure Int where
  mul := (· * ·)
  refl := Int.le_refl
  trans := Int.le_trans
  mono := Int.add_le_add
  zeroL := Int.zero_add
  zeroR := Int.add_zero
  shuffle := by intros; omega
  mulZero := Int.mul_zero
  zeroMul := Int.zero_mul
  oneMul := Int.one_mul
  timesAdd := Int.mul_add
  addTimes := Int.add_mul
  timesTimes := Int.mul_assoc
  scale := fun _ hk _ _ h => Int.mul_le_mul_of_nonneg_left h hk

variable {T : Type} [LE T] [Add T] [Zero T] (M : Measure T)

def sumOf : Nat → (Nat → T) → T
  | 0, _ => 0
  | n+1, d => d 0 + sumOf n (fun i => d (i+1))

structure Gauge (F : Move → T) : Prop where
  sub : ∀ a b, F (fun t => a t + b t) ≤ F a + F b
  hom : ∀ k, 0 ≤ k → ∀ a, F (fun t => k * a t) = M.mul k (F a)

include M

theorem sumZero (n : Nat) : sumOf n (fun _ => (0:T)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumOf,M.zeroL,ih]

theorem sumAdd (n : Nat) (a b : Nat → T) :
    sumOf n (fun i => a i+b i) = sumOf n a + sumOf n b := by
  induction n generalizing a b with
  | zero => exact (M.zeroL _).symm
  | succ n ih =>
    rw [sumOf,sumOf,sumOf,
      ih (fun i => a (i+1)) (fun i => b (i+1)),M.shuffle]

theorem sumScale (n : Nat) (k : Int) (v : Nat → T) :
    sumOf n (fun j => M.mul k (v j)) = M.mul k (sumOf n v) := by
  induction n generalizing v with
  | zero => exact (M.mulZero k).symm
  | succ n ih =>
    simp only [sumOf,M.timesAdd]
    rw [ih (fun j => v (j+1))]

theorem sumCoeff (n : Nat) (a : Seq) (v : T) :
    sumOf n (fun i => M.mul (a i) v) = M.mul (total n a) v := by
  induction n generalizing a with
  | zero => exact (M.zeroMul v).symm
  | succ n ih =>
    rw [sumOf,total,M.addTimes,← ih (shift a)]
    rfl

theorem sumSwap (n m : Nat) (a : Nat → Nat → T) :
    sumOf n (fun i => sumOf m (a i)) =
      sumOf m (fun j => sumOf n (fun i => a i j)) := by
  induction n generalizing a with
  | zero => exact (sumZero M m).symm
  | succ n ih =>
    simp only [sumOf]
    rw [ih (fun i j => a (i+1) j),sumAdd M m (a 0) (fun j => sumOf n (fun i => a (i+1) j))]

theorem sumMono (n : Nat) (a b : Nat → T) (h : ∀ i, i < n → a i ≤ b i) :
    sumOf n a ≤ sumOf n b := by
  induction n generalizing a b with
  | zero => exact M.refl _
  | succ n ih =>
    rw [sumOf,sumOf]
    exact M.mono (h 0 (by omega)) (ih _ _ (fun i hi => h (i+1) (by omega)))

theorem sumBasis (n i : Nat) (hi : i ≤ n) (v : Nat → T) :
    sumOf (n+1) (fun j => M.mul (basis j i) (v j)) = v i := by
  induction n generalizing i v with
  | zero =>
    have : i = 0 := by omega
    subst i
    simp [sumOf,basis,M.oneMul,M.zeroR]
  | succ n ih =>
    rw [sumOf]
    cases i with
    | zero => simp [basis,M.oneMul,M.zeroMul,sumZero M,M.zeroR]
    | succ i =>
      simpa only [basis, Nat.succ_ne_zero,
        if_false,M.zeroMul,M.zeroL,Nat.succ.injEq] using ih i (by omega) (fun i => v (i+1))

theorem rowBound {n : Nat} {r : Seq → Int} (pos : Positive n r) {F : Move → T}
    (hf : Gauge M F) (u : Nat → Move) :
    F (fun t => r (fun i => u i t)) ≤
      sumOf (n+1) (fun j => M.mul (r (basis j)) (F (u j))) := by
  induction pos with
  | get i hi =>
    rw [sumBasis M n i hi (fun j => F (u j))]
    exact M.refl _
  | add a b ha hb =>
    simp only [M.addTimes]
    rw [sumAdd M]
    exact M.trans (hf.sub _ _) (M.mono ha hb)
  | scale k hk _ ih =>
    rw [hf.hom k hk]
    simp only [M.timesTimes]
    rw [sumScale M]
    exact M.scale k hk ih

theorem costBound {m K P} (ok : Stochastic m K P) (F : Move → T)
    (hf : Gauge M F) (u : Nat → Move) :
    sumOf (m+1) (fun i => F (lift P u i)) ≤
      M.mul K (sumOf (m+1) (fun i => F (u i))) := by
  let a (i j : Nat) := M.mul (P (basis j) i) (F (u j))
  apply M.trans (y := sumOf (m+1) (fun i => sumOf (m+1) (a i)))
  · exact sumMono M _ _ _ (fun i hi => rowBound M (ok.rows i (by omega)) hf u)
  rw [sumSwap M,← sumScale M]
  apply sumMono M
  intro j hj
  unfold a
  rw [sumCoeff M _ (P (basis j)),(columns ok j (by omega)).2]
  exact M.refl _

omit M in
theorem simultaneous (s : Int) (hs : 0 < s) (l : List Link) (u : Nat → Move)
    (e : Bool → Seq) (h : ∀ c, System s 1 s l (e c) (times s (relative u c))) :
    ∃ K : Int, ∃ v : Nat → Move, 0 < K ∧
      (∀ c i, i ≤ l.length → relative v c i = K * e c i) ∧
      (∀ t, total (l.length+1) (fun i => v i t) =
            K * total (l.length+1) (fun i => u i t)) ∧
      (∀ {W : Type} [LE W] [Add W] [Zero W] (C : Measure W) (F : Move → W), Gauge C F →
        sumOf (l.length+1) (fun i => F (v i)) ≤
          C.mul K (sumOf (l.length+1) (fun i => F (u i)))) := by
  obtain ⟨K,P,ok,restore⟩ := straighten s hs l
  refine ⟨K,lift P u,ok.pos,?_,fun t => ok.sum (fun i => u i t),?_⟩
  · intro c i hi
    rw [← restore _ _ (h c) i hi]
    exact ((ok.rows i hi).diff (fun j => u j (true,c)) (fun j => u j (false,c))).symm
  · intro W _ _ _ C F hf
    exact costBound C ok F hf u

end Motion
