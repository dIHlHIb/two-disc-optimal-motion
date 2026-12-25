import Std
namespace Motion

theorem squares (a : Int) : 0 ≤ a*a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem lagrange (a b x y : Int) :
    (a*x+b*y)*(a*x+b*y) + (a*y-b*x)*(a*y-b*x) = (a*a+b*b)*(x*x+y*y) := by
  have t : a*x*(b*y) = a*y*(b*x) := by ac_rfl
  have u : b*y*(a*x) = b*x*(a*y) := by ac_rfl
  have e : a*x*(a*x) + b*y*(b*y) + a*y*(a*y) + b*x*(b*x) =
      (a*a+b*b)*(x*x+y*y) := by
    simp only [Int.add_mul,Int.mul_add]
    ac_rfl
  rw [Int.add_mul,Int.mul_add,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_sub,t,u]
  omega

theorem support (a b x y k j : Int) (hk : 0 ≤ k) (hj : 0 ≤ j)
    (dual : a*a+b*b ≤ k*k) (primal : x*x+y*y ≤ j*j) :
    a*x+b*y ≤ k*j ∧ (a*x+b*y = k*j → a*y=b*x) := by
  have h := lagrange a b x y
  have h1 := Int.mul_le_mul dual primal (Int.add_nonneg (squares x) (squares y)) (squares k)
  have e : k*k*(j*j) = k*j*(k*j) := by ac_rfl
  rw [e] at h1
  have nn := squares (a*y-b*x)
  constructor
  · by_cases t : k*j < a*x+b*y
    · have := Int.mul_self_lt_mul_self (Int.mul_nonneg hk hj) t
      omega
    omega
  · intro eq
    rw [eq] at h
    have z : (a*y-b*x)*(a*y-b*x) = 0 := by omega
    rcases Int.mul_eq_zero.mp z with r | r <;> omega

/-- Local tangent-normal frame. The two velocities are (α±r,β),
    r is half the relative speed, J bounds both speeds. The dual vector
    has coordinates (c/k,d/k) with h/k the nonnegative square root
    sqrt(1-(d/k)^2). Zero relative speed is allowed. -/
structure Frame (α β r J c d h k : Int) : Prop where
  half : 0 ≤ r
  time : 0 ≤ J
  scale : 0 < k
  root : h*h+d*d = k*k
  proj : -h ≤ c ∧ c ≤ h
  fastA : (α+r)*(α+r)+β*β ≤ J*J
  fastB : (α-r)*(α-r)+β*β ≤ J*J

theorem pointwise {α β r J c d h k : Int} (f : Frame α β r J c d h k) :
    c*α+d*β+h*r ≤ k*J ∧
    (-h < c → c < h → c*α+d*β+h*r = k*J → α = 0 ∧ h*β = d*r) := by
  obtain ⟨_,hj,hk,root,⟨lo,hi⟩,ha,hb⟩ := f
  by_cases sign : 0 ≤ α
  · have t := support h d (α+r) β k J (by omega) hj (by omega) ha
    rw [Int.mul_add h] at t
    have weak := Int.mul_le_mul_of_nonneg_right hi sign
    constructor
    · omega
    · intro _ lt eq
      have z : α = 0 := by
        by_cases a : 0 < α
        · have := Int.mul_lt_mul_of_pos_right lt a
          omega
        omega
      subst α
      simp only [Int.mul_zero,Int.zero_add] at t eq
      exact ⟨rfl,t.2 (by omega)⟩
  · have e : (r-α)*(r-α)+β*β ≤ J*J := by
      rw [show r-α = -(α-r) by omega,Int.neg_mul,Int.mul_neg,Int.neg_neg]
      exact hb
    have t := support h d (r-α) β k J (by omega) hj (by omega) e
    rw [Int.mul_sub h] at t
    have weak := Int.mul_le_mul_of_nonpos_right lo (by omega : α ≤ 0)
    rw [Int.neg_mul] at weak
    constructor
    · omega
    · intro lt _ _
      have strict := Int.mul_lt_mul_of_neg_right lt (by omega : α < 0)
      rw [Int.neg_mul] at strict
      omega

/-- MinMax support bound. (w,z) and (q,t) are the two lens vectors,
    with radii θ and k-θ. A=(x+r,y), B=(x,y). Here r is the full
    relative speed. -/
theorem lens (w z q t x y r A B θ k : Int)
    (hθ : 0 ≤ θ) (hk : θ ≤ k) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hw : w*w+z*z ≤ θ*θ) (hq : q*q+t*t ≤ (k-θ)*(k-θ))
    (pa : (x+r)*(x+r)+y*y ≤ A*A) (pb : x*x+y*y ≤ B*B) :
    (w+q)*x+(z+t)*y+w*r ≤ θ*A+(k-θ)*B := by
  have l := (support w z (x+r) y θ A hθ ha hw pa).1
  have u := (support q t x y (k-θ) B (by omega) hb hq pb).1
  rw [Int.mul_add] at l
  rw [Int.add_mul,Int.add_mul]
  omega

theorem balance (k θ A B : Int) (hθ : 0 < θ) (hk : θ < k)
    (tight : θ*A+(k-θ)*B = k*max A B) : A = B := by
  rw [Int.sub_mul] at tight
  by_cases h : A < B
  · rw [Int.max_eq_right (Int.le_of_lt h)] at tight
    have := Int.mul_lt_mul_of_pos_left h hθ
    omega
  by_cases h' : B < A
  · rw [Int.max_eq_left (Int.le_of_lt h')] at tight
    have t := Int.mul_lt_mul_of_pos_left h' (by omega : 0 < k-θ)
    simp only [Int.sub_mul] at t
    omega
  omega

end Motion
