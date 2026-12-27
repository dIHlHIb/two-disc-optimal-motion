import Vertices

namespace Motion
abbrev Point := Bool → Int
def subPt (u v : Point) : Point := fun c => u c - v c
def det (u v : Point) := u false*v true - u true*v false
def dot (u v : Point) := u false*v false + u true*v true

-- The two samples seen from o are on the same open ray.
def SameRay (o v x : Point) := ∃ a b : Int, 0 < a ∧ 0 < b ∧
  ∀ c, a*(x c-o c) = b*(v c-o c)

-- A supporting inequality strict at the viewpoint and violated
-- (possibly with equality) at the sampled point of the motion.
def Separated (o v x : Point) := ∃ n : Point, ∃ d : Int,
  dot n o < d ∧ dot n v ≤ d ∧ d ≤ dot n x

theorem outward {o v x : Point} (r : SameRay o v x) (s : Separated o v x) :
    ∃ a t : Int, 0 < a ∧ 0 ≤ t ∧ ∀ c, a*(x c-v c) = t*(v c-o c) := by
  obtain ⟨a,b,ha,hb,e⟩ := r
  obtain ⟨n,d,ho,hv,hx⟩ := s
  have E : a*(dot n x-dot n o) = b*(dot n v-dot n o) := by
    have eq (w : Point) :
        dot n w-dot n o = n false*(w false-o false) + n true*(w true-o true) := by
      unfold dot; simp only [Int.mul_sub]; omega
    rw [eq,eq,Int.mul_add,Int.mul_left_comm a,Int.mul_left_comm a,e,e,
      Int.mul_add b,Int.mul_left_comm b,Int.mul_left_comm b]
  have le : a ≤ b := by
    apply Int.le_of_mul_le_mul_right _ (show 0 < dot n x-dot n o by omega)
    rw [E]; exact Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt hb)
  refine ⟨a,b-a,ha,by omega,fun c => ?_⟩
  have := e c
  simp only [Int.mul_sub,Int.sub_mul] at this ⊢; omega

-- Determinant formula at a turn. The sign may describe either
-- traversal direction. The two half planes contain the viewpoint.
structure Turn (sign : Int) (u w o v : Point) : Prop where
  strict : 0 < sign*det u w
  incoming : 0 ≤ sign*det (subPt v o) u
  outgoing : 0 ≤ sign*det (subPt v o) w

theorem resolve (u w z : Point) (c : Bool) :
    det u w*z c = det z w*u c - det z u*w c := by
  cases c <;> simp only [det,Int.mul_sub,Int.sub_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] <;> omega

theorem coefficients {sign : Int} {u w o v x : Point} (h : Turn sign u w o v)
    (r : SameRay o v x) (s : Separated o v x) :
    ∃ D : Int, ∃ A B : Nat, 0 < D ∧
      ∀ c, D*(x c-v c) = A*u c - B*w c := by
  obtain ⟨a,t,ha,ht,e⟩ := outward r s
  let z := subPt v o
  let A := t*(sign*det z w)
  let B := t*(sign*det z u)
  have ap : 0 ≤ A := Int.mul_nonneg ht h.outgoing
  have bp : 0 ≤ B := Int.mul_nonneg ht h.incoming
  refine ⟨sign*det u w*a,A.toNat,B.toNat,Int.mul_pos h.strict ha,fun c => ?_⟩
  rw [Int.toNat_of_nonneg ap,Int.toNat_of_nonneg bp,Int.mul_assoc,e]
  change sign*det u w*(t*z c) = _
  rw [Int.mul_left_comm _ t,Int.mul_assoc sign,resolve]
  simp only [A,B,Int.mul_sub,Int.mul_assoc]
end Motion
