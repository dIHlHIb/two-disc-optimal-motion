import Optimum
namespace Motion

-- Both length upper bounds are leg by leg. The endpoint (X,Y)/g
-- belongs to B, and r now denotes the full relative length.
structure Lengths (n : Nat) (l : Axes) (r : Seq) (X Y : Int) (x y A B : Seq) : Prop where
  endX : total n (l.X x y) = X
  endY : total n (l.Y x y) = Y
  nonneg : ∀ i, i < n → 0 ≤ r i ∧ 0 ≤ A i ∧ 0 ≤ B i
  first : ∀ i, i < n → (x i+r i)*(x i+r i)+y i*y i ≤ A i*A i
  second : ∀ i, i < n → x i*x i+y i*y i ≤ B i*B i

structure Lenses (n : Nat) (l : Axes) (p q k θ : Int) (w z : Seq) : Prop where
  axes : l.valid n
  scale : 0 < k
  weight : 0 ≤ θ ∧ θ ≤ k*l.g
  unit : p*p+q*q ≤ k*k
  left : ∀ i, i < n → w i*w i+z i*z i ≤ θ*θ
  right : ∀ i, i < n →
    (l.C p q i-w i)*(l.C p q i-w i)+(l.D p q i-z i)*(l.D p q i-z i) ≤ (k*l.g-θ)*(k*l.g-θ)

variable {n : Nat} {l : Axes} {p q k θ X Y : Int} {w z x y A B r : Seq}

theorem lengthsBound (d : Lenses n l p q k θ w z) (t : Lengths n l r X Y x y A B) :
    dualValue n p q X Y w r ≤ k*l.g*max (total n A) (total n B) ∧
    (0 < θ → θ < k*l.g →
      dualValue n p q X Y w r = k*l.g*max (total n A) (total n B) →
      total n A = total n B ∧ ∀ i, i < n →
        w i*(x i+r i)+z i*y i = θ*A i ∧
        (l.C p q i-w i)*x i + (l.D p q i-z i)*y i = (k*l.g-θ)*B i) := by
  let a : Seq := fun i => l.C p q i*x i+l.D p q i*y i+w i*r i
  let b : Seq := fun i => θ*A i+(k*l.g-θ)*B i
  have va : total n a = dualValue n p q X Y w r := by
    rw [← t.endX,← t.endY]; exact projection l n p q x y (fun i => w i*r i)
  have vb : total n b = θ*total n A+(k*l.g-θ)*total n B := by
    have zero (m) : total m (fun _ => 0) = 0 := by
      induction m with
      | zero => rfl
      | succ m ih => rw [total]; exact (Int.zero_add _).trans ih
    simpa only [b,Int.add_zero,zero] using sumLinear n θ (k*l.g-θ) A B (fun _ => 0)
  have hθ := d.weight
  have first (i) (hi : i < n) := (support _ _ _ _ _ _ hθ.1
    (t.nonneg i hi).2.1 (d.left i hi) (t.first i hi)).1
  have second (i) (hi : i < n) := (support _ _ _ _ (k*l.g-θ) _ (by omega)
    (t.nonneg i hi).2.2 (d.right i hi) (t.second i hi)).1
  have bound (i) (hi : i < n) : a i ≤ b i := by
    have t' := first i hi; have t'' := second i hi
    simp only [Int.mul_add,Int.sub_mul] at t' t''
    unfold a b; rw [Int.sub_mul]; omega
  have c := total_mono n a b bound
  have ma : total n A ≤ max (total n A) (total n B) := by omega
  have mb : total n B ≤ max (total n A) (total n B) := by omega
  have f := Int.mul_le_mul_of_nonneg_left ma hθ.1
  have g := Int.mul_le_mul_of_nonneg_left mb (show 0 ≤ k*l.g-θ by omega)
  simp only [Int.sub_mul] at g
  have upper : total n b ≤ k*l.g*max (total n A) (total n B) := by
    rw [vb,Int.sub_mul]; omega
  refine ⟨by omega,fun lt gt eq => ⟨balance _ _ _ _ lt gt (by omega),?_⟩⟩
  intro i hi
  have w' := allTight n a b bound (by omega) i hi
  have t' := first i hi; have t'' := second i hi
  unfold a b at w'
  simp only [Int.mul_add,Int.sub_mul] at t' t'' w' ⊢
  omega

theorem tightDirection {w z X Y k a : Int} (hk : 0 ≤ k) (ha : 0 ≤ a)
    (dual : w*w+z*z ≤ k*k) (speed : X*X+Y*Y ≤ a*a) (eq : w*X+z*Y = k*a) :
    w*Y = z*X ∧ (w*w+z*z < k*k → X = 0 ∧ Y = 0) := by
  refine ⟨(support _ _ _ _ _ _ hk ha dual speed).2 eq,fun h => ?_⟩
  have u := lagrange w z X Y
  rw [eq,show k*a*(k*a) = k*k*(a*a) by ac_rfl] at u
  have := squares (w*Y-z*X)
  have v := squares X; have t := squares Y
  have zero : X*X+Y*Y = 0 := by
    by_cases b : 0 < X*X+Y*Y
    · have := Int.mul_lt_mul_of_pos_right h b
      have := Int.mul_le_mul_of_nonneg_left speed (squares k); omega
    omega
  have := Int.mul_eq_zero.mp (show X*X=0 by omega)
  have := Int.mul_eq_zero.mp (show Y*Y=0 by omega)
  omega
end Motion
