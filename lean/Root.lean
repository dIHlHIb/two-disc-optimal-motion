import Dual
namespace Motion

-- Comparison with a square root expressed by sign and square.
def RootBound (z H r : Int) := 0 ≤ z ∧ H*(r*r) ≤ z*z

theorem compareSquares {u v : Int} (hu : 0 ≤ u) (h : v*v ≤ u*u) : v ≤ u := by
  by_cases e : u < v
  · have := Int.mul_self_lt_mul_self hu e; omega
  omega

-- Subtract the tangential contribution while keeping the lower
-- bound on the amount of relative motion.
theorem subtractTangent {a r y c H : Int} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hc : c*c ≤ H) (b : RootBound y H (a+r)) :
    RootBound (y-c*a) H r ∧
    (c*c < H → (y-c*a)*(y-c*a) = H*(r*r) → a=0) := by
  obtain ⟨hy,by'⟩ := b
  have nn := squares (a+r)
  have cc := Int.mul_le_mul_of_nonneg_right hc nn
  rw [show c*c*((a+r)*(a+r)) = c*(a+r)*(c*(a+r)) by ac_rfl] at cc
  have le := compareSquares hy (Int.le_trans cc by')
  have yp : c*a ≤ y := by
    by_cases p : 0 ≤ c
    · have := Int.mul_nonneg p hr; rw [Int.mul_add] at le; omega
    have := Int.mul_nonpos_of_nonpos_of_nonneg (by omega : c ≤ 0) ha; omega
  have aux (eq : (y-c*a)*(y-c*a) ≤ H*(r*r)) (pa : 0 < a) : H ≤ c*c := by
    have pp : 0 < a+r := by omega
    have e1 := Int.mul_le_mul_of_nonneg_right eq nn
    have e2 := Int.mul_le_mul_of_nonneg_right by' (squares r)
    rw [show H*(r*r)*((a+r)*(a+r)) = H*((a+r)*(a+r))*(r*r) by ac_rfl] at e1
    have u := Int.le_trans e1 e2
    rw [show (y-c*a)*(y-c*a)*((a+r)*(a+r)) = ((y-c*a)*(a+r))*((y-c*a)*(a+r)) by ac_rfl,
      show y*y*(r*r) = y*r*(y*r) by ac_rfl] at u
    have h := compareSquares (Int.mul_nonneg hy hr) u
    have z : y ≤ c*(a+r) := by
      apply Int.le_of_mul_le_mul_left _ pa
      simp only [Int.mul_add,Int.add_mul,Int.sub_mul,Int.mul_sub,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] at h ⊢
      omega
    rw [show y = c*(a+r) by omega,show c*(a+r)*(c*(a+r)) = c*c*((a+r)*(a+r)) by ac_rfl] at by'
    exact Int.le_of_mul_le_mul_right by' (Int.mul_pos pp pp)
  by_cases az : a=0
  · subst a; simp only [Int.mul_zero,Int.sub_zero,Int.zero_add] at *
    exact ⟨⟨hy,by'⟩,by intros; trivial⟩
  refine ⟨⟨by omega,?_⟩,fun h e => by have := aux (by omega) (by omega); omega⟩
  have he := Int.mul_le_mul_of_nonneg_left le ha
  have he' : y*r ≤ (y-c*a)*(a+r) := by
    simp only [Int.mul_add,Int.add_mul,Int.sub_mul,Int.mul_sub,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] at he ⊢
    omega
  have g := Int.mul_self_le_mul_self (Int.mul_nonneg hy hr) he'
  rw [show y*r*(y*r) = y*y*(r*r) by ac_rfl,
    show (y-c*a)*(a+r)*((y-c*a)*(a+r)) = (y-c*a)*(y-c*a)*((a+r)*(a+r)) by ac_rfl] at g
  have b1 := Int.mul_le_mul_of_nonneg_right by' (squares r)
  rw [show H*((a+r)*(a+r))*(r*r) = H*(r*r)*((a+r)*(a+r)) by ac_rfl] at b1
  exact Int.le_of_mul_le_mul_right (Int.le_trans b1 g) (Int.mul_pos (by omega) (by omega))
end Motion
