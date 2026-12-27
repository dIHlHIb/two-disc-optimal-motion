import Crossing
namespace Motion
def center : Point := fun _ => 0
def lineTest (s : Int) (v : Point) (x : Path) (j : Nat) := s * det v (vertex x j)

structure Fan (n : Nat) (s : Int) (v : Path) : Prop where
  side : ∀ i, i < n → 0 < s*v true (i+1)
  order : ∀ i, i+1 < n → 0 < s*det (vertex v (i+2)) (vertex v (i+1))

def SplitAt (m : Nat) (x : Path) (n : Nat) (s : Int) (v : Path) :=
  ∀ i, i < n → Refined m (lineTest s (vertex v (i+1)) x)

variable {s : Int} {a b n m : Nat} {v x : Path}

theorem crossRay {u : Point} (h : Passage m x s a b) (ref : Refined m (lineTest s u x))
    (up : 0 < s*u true) {t} (tb : t < b) (at0 : a ≤ t)
    (prev : t = a ∨ 0 < lineTest s u x t) :
    ∃ j, t < j ∧ j < b ∧ SameRay center u (vertex x j) := by
  have endEq (i) (e : x true i = 0) : lineTest s u x i = -(s*u true*x false i) := by
    simp only [lineTest,det,vertex,e,Int.mul_zero,Int.zero_sub,Int.mul_neg,Int.mul_assoc]
  have first : 0 < lineTest s u x t := by
    rcases prev with rfl|p
    · rw [endEq _ h.start.1]
      have := Int.mul_neg_of_pos_of_neg up h.start.2; omega
    exact p
  have last : lineTest s u x b < 0 := by
    rw [endEq _ h.finish.1]; have := Int.mul_pos up h.finish.2; omega
  obtain ⟨j,lo,hi,z⟩ := hit ref tb h.span.2 first last
  refine ⟨j,lo,hi,s*u true,s*x true j,up,h.middle j (by omega) hi,fun c => ?_⟩
  simp only [lineTest,det,vertex,Int.mul_sub] at z
  cases c <;> simp only [center,vertex,Int.sub_zero,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at z ⊢ <;> omega

theorem nextPositive {u w : Point} (o : 0 < s*det u w) {t} (p : SameRay center w (vertex x t)) :
    0 < lineTest s u x t := by
  obtain ⟨a,b,ha,hb,h⟩ := p
  simp only [vertex,center,Int.sub_zero] at h
  have eq : a*lineTest s u x t = b*(s*det u w) := by
    simp only [lineTest,vertex,det,Int.mul_left_comm a s,Int.mul_left_comm b s]
    rw [Int.mul_sub a,Int.mul_left_comm a,Int.mul_left_comm a,h,h,
      Int.mul_sub b,Int.mul_left_comm b,Int.mul_left_comm b]
  exact Int.lt_of_mul_lt_mul_left (by rw [Int.mul_zero,eq]; exact Int.mul_pos hb o) (Int.le_of_lt ha)

theorem ordered (h : Passage m x s a b) (g : Fan n s v) (r : SplitAt m x n s v) :
    ∃ t : Nat → Nat, t 0 = 0 ∧ t (n+1) = m ∧
      (∀ i, i ≤ n → t i < t (i+1)) ∧
      ∀ i, i < n → SameRay center (vertex v (i+1)) (vertex x (t (i+1))) := by
  have aux (k : Nat) (le : k ≤ n) :
      ∃ t : Nat → Nat, t 0 = a ∧ a ≤ t k ∧ t k < b ∧
        (∀ i, i < k → t i < t (i+1)) ∧
        ∀ i, i < k → SameRay center (vertex v (i+1)) (vertex x (t (i+1))) := by
    induction k with
    | zero => exact ⟨fun _ => a,rfl,Nat.le_refl _,h.span.1,by intros; omega,by intros; omega⟩
    | succ k ih =>
      obtain ⟨t,st,lo,hi,inc,ray⟩ := ih (by omega)
      have prev : t k = a ∨ 0 < lineTest s (vertex v (k+1)) x (t k) := by
        cases k with
        | zero => exact .inl st
        | succ k => exact .inr (nextPositive (g.order k (by omega)) (ray k (by omega)))
      obtain ⟨j,lt,up,e⟩ := crossRay h (r k le) (g.side k le) hi lo prev
      refine ⟨fun i => if i ≤ k then t i else j,by simpa using st,by simp only [if_neg (show ¬k+1 ≤ k by omega)]; omega,by simp only [if_neg (show ¬k+1 ≤ k by omega)]; exact up,?_,?_⟩
      · intro i hi
        simp only [if_pos (show i ≤ k by omega)]
        split
        · exact inc i (by omega)
        rwa [show i=k by omega]
      intro i hi
      dsimp only
      split
      · exact ray i (by omega)
      rwa [show i=k by omega]
  obtain ⟨t,st,_,hi,inc,ray⟩ := aux n (by omega)
  refine ⟨fun i => if i = 0 then 0 else if i ≤ n then t i else m,by simp,by simp [show ¬ n+1 ≤ n by omega],?_,?_⟩
  · intro i le
    have := h.span
    by_cases z : i=n
    · subst i; simp only [if_pos (Nat.le_refl _),Nat.succ_ne_zero,if_false,Nat.not_succ_le_self]
      split <;> omega
    have := inc i (by omega)
    simp only [Nat.succ_ne_zero,if_false,if_pos le,if_pos (show i+1 ≤ n by omega)]
    split <;> omega
  intro i hi
  simpa only [Nat.succ_ne_zero,if_false,if_pos (show i+1 ≤ n by omega)] using ray i hi
end Motion
