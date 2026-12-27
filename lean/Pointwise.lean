import Root
namespace Motion

structure Projected (α β r J c d k : Int) : Prop where
  half : 0 ≤ r
  time : 0 ≤ J
  scale : 0 < k
  disk : c*c+d*d ≤ k*k
  fastA : (α+r)*(α+r)+β*β ≤ J*J
  fastB : (α-r)*(α-r)+β*β ≤ J*J

theorem normalEstimate {β ρ J d k : Int} (time : 0 ≤ J) (unit : 0 < k) (dual : d*d ≤ k*k)
    (speed : ρ*ρ+β*β ≤ J*J) :
    RootBound (k*J-d*β) (k*k-d*d) ρ ∧
    (d*d < k*k → (k*J-d*β)*(k*J-d*β) = (k*k-d*d)*(ρ*ρ) →
      k*β=d*J ∧ J*J = ρ*ρ+β*β) := by
  have lower : 0 ≤ k*J-d*β := by
    have := (support 0 d ρ β k J (by omega) time (by omega) speed).1; omega
  have id : (k*J-d*β)*(k*J-d*β) - (k*k-d*d)*(ρ*ρ) =
      (d*J-k*β)*(d*J-k*β)+(k*k-d*d)*(J*J-(ρ*ρ+β*β)) := by
    simp only [Int.mul_add,Int.add_mul,Int.sub_mul,Int.mul_sub,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
    omega
  have sq := squares (d*J-k*β)
  have rem := Int.mul_nonneg (by omega : 0 ≤ k*k-d*d) (by omega : 0 ≤ J*J-(ρ*ρ+β*β))
  refine ⟨⟨lower,by omega⟩,fun h e => ?_⟩
  have z : (d*J-k*β)*(d*J-k*β) = 0 := by omega
  have u : (k*k-d*d)*(J*J-(ρ*ρ+β*β)) = 0 := by omega
  have := Int.mul_eq_zero.mp z; have := Int.mul_eq_zero.mp u; omega

theorem exactPointwise {α β r J c d k : Int} (h : Projected α β r J c d k) :
    let z := k*J-c*α-d*β
    RootBound z (k*k-d*d) r ∧
    (c*c+d*d < k*k → (z*z = (k*k-d*d)*(r*r) ↔
      α=0 ∧ k*β=d*J ∧ J*J=r*r+β*β)) := by
  obtain ⟨hr,hj,hk,hp,ha,hb⟩ := h
  have := squares c
  have hn {ρ : Int} := normalEstimate (β:=β) (ρ:=ρ) hj hk (show d*d ≤ k*k by omega)
  dsimp only
  have a0 : 0 ≤ (α.natAbs:Int) := by omega
  have sp : ((α.natAbs:Int)+r)*(α.natAbs+r)+β*β ≤ J*J := by
    rcases (show (α.natAbs:Int) = α ∨ (α.natAbs:Int) = -α by omega) with w|w
    · rwa [w]
    rw [w,show -α+r = -(α-r) by omega,Int.neg_mul,Int.mul_neg,Int.neg_neg]; exact hb
  have bound := (hn sp).1
  have z1 : RootBound (k*J-c*α-d*β) (k*k-d*d) r ∧
      (c*c+d*d < k*k → (k*J-c*α-d*β)*(k*J-c*α-d*β) = (k*k-d*d)*(r*r) → α=0) := by
    by_cases sign : 0 ≤ α
    · have u := subtractTangent a0 hr (show c*c ≤ k*k-d*d by omega) bound
      rw [Int.natAbs_of_nonneg sign,show k*J-d*β-c*α = k*J-c*α-d*β by omega] at u
      exact ⟨u.1,fun b => u.2 (by omega)⟩
    have u := subtractTangent a0 hr (show (-c)*(-c) ≤ k*k-d*d by
      rw [Int.neg_mul,Int.mul_neg,Int.neg_neg]; omega) bound
    rw [show (α.natAbs:Int) = -α by omega,Int.neg_mul,Int.mul_neg,Int.neg_neg,
      show k*J-d*β-c*α = k*J-c*α-d*β by omega] at u
    exact ⟨u.1,fun b e => by have := u.2 (by rw [Int.neg_mul,Int.mul_neg,Int.neg_neg]; omega) e; omega⟩
  refine ⟨z1.1,fun b => ⟨fun e => ?_,?_⟩⟩
  · have z := z1.2 b e
    subst α
    simp only [Int.zero_add,Int.mul_zero,Int.sub_zero] at ha e
    exact ⟨rfl,(hn ha).2 (by omega) e⟩
  rintro ⟨rfl,eq,sp'⟩
  simp only [Int.mul_zero,Int.sub_zero]
  have id : (k*J-d*β)*(k*J-d*β) - (k*k-d*d)*(r*r) =
      (d*J-k*β)*(d*J-k*β)+(k*k-d*d)*(J*J-(r*r+β*β)) := by
    simp only [Int.mul_add,Int.add_mul,Int.sub_mul,Int.mul_sub,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
    omega
  rw [eq,sp',Int.sub_self,Int.sub_self,Int.mul_zero,Int.mul_zero] at id; omega

theorem irrationalExample :
    Projected 1 2 3 5 1 1 2 ∧ RootBound (2*5-1*1-1*2) (2*2-1*1) 3 := by
  have p : Projected 1 2 3 5 1 1 2 := by constructor <;> decide
  exact ⟨p,(exactPointwise p).1⟩
end Motion
