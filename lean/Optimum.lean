import Stationary
namespace Motion

theorem stationaryLeg {r h d k β J : Int} (hr : 0 ≤ r) (hh : 0 < h) (hk : 0 < k)
    (root : h*h+d*d = k*k) (normal : h*β = d*r) (time : h*J = k*r) :
    0 ≤ J ∧ r*r+β*β = J*J ∧ d*β+h*r = k*J := by
  have hh' := Int.mul_pos hh hh
  refine ⟨Int.le_of_mul_le_mul_left (by rw [Int.mul_zero,time]; exact Int.mul_nonneg (by omega) hr) hh,?_,?_⟩
  · apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hh')
    rw [Int.mul_add,show h*h*(β*β) = h*β*(h*β) by ac_rfl,normal,
      show h*h*(J*J) = h*J*(h*J) by ac_rfl,time,
      show d*r*(d*r) = d*d*(r*r) by ac_rfl,← Int.add_mul,root]
    ac_rfl
  apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hh)
  rw [Int.mul_add,Int.mul_left_comm h d,normal,Int.mul_left_comm h k,time,
    ← Int.mul_assoc,← Int.mul_assoc h,← Int.add_mul,Int.add_comm,root,Int.mul_assoc]

variable {n : Nat} {l : Axes} {p q k X Y : Int} {h r β J : Seq}

structure Stationarity (n : Nat) (l : Axes) (p q k X Y : Int) (h r β J : Seq) : Prop where
  disk : Disk n l p q k h
  interior : p*p+q*q < k*k
  half : ∀ i, i < n → 0 ≤ r i
  horizontal : total n (l.X (fun _ => 0) β) = X
  vertical : total n (l.Y (fun _ => 0) β) = Y
  normal : ∀ i, i < n → h i*β i = l.D p q i*r i
  time : ∀ i, i < n → h i*J i = k*l.g*r i

theorem Stationarity.hp (s : Stationarity n l p q k X Y h r β J) (i) (hi : i < n) :
    0 < h i := by have := (s.disk.project i hi).2 s.interior; omega

theorem Stationarity.run (s : Stationarity n l p q k X Y h r β J) :
    Schedule n l r X Y (fun _ => 0) β J ∧ dualValue n p q X Y h r = k*l.g*total n J := by
  have leg (i) (hi : i < n) := stationaryLeg (s.half i hi) (s.hp i hi)
    (Int.mul_pos s.disk.scale s.disk.axes.1) (s.disk.root i hi) (s.normal i hi) (s.time i hi)
  refine ⟨⟨s.horizontal,s.vertical,fun i hi => (leg i hi).1,?_,?_⟩,?_⟩
  · intro i hi; simp only [Int.zero_add,(leg i hi).2.1]; omega
  · intro i hi; simp only [Int.zero_sub,Int.neg_mul,Int.mul_neg,Int.neg_neg,(leg i hi).2.1]; omega
  have a := projection l n p q (fun _ => 0) β (fun i => h i*r i)
  rw [s.horizontal,s.vertical] at a
  unfold dualValue; rw [← a,← total_scale]
  have eq (m : Nat) (f g : Seq) (e : ∀ i, i < m → f i = g i) : total m f = total m g := by
    apply Int.le_antisymm
    · exact total_mono m f g (fun i hi => by rw [e i hi]; omega)
    exact total_mono m g f (fun i hi => by rw [e i hi]; omega)
  exact eq n _ _ (fun i hi => by simpa only [times,Int.mul_zero,Int.zero_add] using (leg i hi).2.2)

theorem optimum (s : Stationarity n l p q k X Y h r β J) :
    Schedule n l r X Y (fun _ => 0) β J ∧ dualValue n p q X Y h r = k*l.g*total n J ∧
    (∀ p' q' k' h', Disk n l p' q' k' h' →
      dualValue n p' q' X Y h' r ≤ k'*l.g*total n J) ∧
    (∀ α' β' J', Schedule n l r X Y α' β' J' →
      total n J ≤ total n J' ∧ (total n J = total n J' →
        ∀ i, i < n → α' i = 0 ∧ β' i = β i ∧ J' i = J i)) := by
  obtain ⟨run,eq⟩ := s.run
  refine ⟨run,eq,fun _ _ _ _ d => (makespanBound d s.half run).1,?_⟩
  intro α' β' J' t
  obtain ⟨bound,tight⟩ := makespanBound s.disk s.half t
  rw [eq] at bound
  refine ⟨Int.le_of_mul_le_mul_left bound (Int.mul_pos s.disk.scale s.disk.axes.1),?_⟩
  intro e
  have same (i) (hi : i < n) : α' i = 0 ∧ β' i = β i := by
    obtain ⟨a,b⟩ := tight s.interior (by rw [eq,e]) i hi
    exact ⟨a,Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (s.hp i hi)) (b.trans (s.normal i hi).symm)⟩
  have mono (i) (hi : i < n) : J i ≤ J' i := by
    have b := t.speedA i hi
    rw [(same i hi).1,(same i hi).2,Int.zero_add] at b
    have := (stationaryLeg (s.half i hi) (s.hp i hi) (Int.mul_pos s.disk.scale s.disk.axes.1)
      (s.disk.root i hi) (s.normal i hi) (s.time i hi)).2.1
    exact compareSquares (t.times i hi) (by omega)
  exact fun i hi => ⟨(same i hi).1,(same i hi).2,(allTight n J J' mono e i hi).symm⟩

def turnAxes : Axes := ⟨fun i => if i=0 then 1 else 0,fun i => if i=0 then 0 else 1,1⟩
def turnRoot : Seq := fun i => if i=0 then 4 else 5
def turnNormal : Seq := fun i => if i=0 then 3 else 0
def turnTime : Seq := fun i => if i=0 then 5 else 4

theorem stationaryExample :
    Stationarity 2 turnAxes 0 3 5 0 3 turnRoot (fun _ => 4) turnNormal turnTime ∧
    total 2 turnTime = 9 := by
  refine ⟨⟨⟨⟨by decide,?_⟩,by decide,by decide,?_,?_⟩,by decide,?_,by decide,by decide,?_,?_⟩,by decide⟩
  all_goals intro i hi; rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> decide
end Motion
