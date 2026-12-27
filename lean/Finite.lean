import Exterior
namespace Motion
variable {D m n : Nat} {x v : Path} {W : Walls} {u : Nat → Move}

theorem constantCost {T : Type} [LE T] [Add T] [Zero T] (C : Measure T) (y : T) (k : Nat) :
    sumOf k (fun _ => y) = C.mul k y := by
  induction k with
  | zero => simp [sumOf,C.zeroMul]
  | succ k ih =>
    rw [sumOf,ih,Int.natCast_succ,Int.add_comm _ 1,C.addTimes,C.oneMul]

theorem repeatCost {T : Type} [LE T] [Add T] [Zero T] (C : Measure T)
    (p : 0 < D) (f : Nat → T) (m : Nat) :
    sumOf (D*m) (fun i => f (i/D)) = C.mul D (sumOf m f) := by
  have cong (k) (g h : Nat → T) (eq : ∀ j, j < k → g j = h j) : sumOf k g = sumOf k h := by
    induction k generalizing g h with
    | zero => rfl
    | succ k ih =>
      rw [sumOf,sumOf,eq 0 (by omega),ih _ _ (fun i hi => eq (i+1) (by omega))]
  have e := (partitionCost C m (fun i => D*i) (fun j => f (j/D))
    (fun i _ => by simp only [Nat.mul_succ]; omega)).1
  simp only [Nat.mul_succ,Nat.add_sub_cancel_left,Nat.mul_zero,Nat.sub_zero,Nat.zero_add] at e
  rw [← e,← sumScale C]
  apply cong; intro i _
  rw [← constantCost C]
  apply cong; intro j hj
  rw [Nat.add_comm,Nat.add_mul_div_left _ _ p,Nat.div_eq_of_lt hj,Nat.zero_add]

theorem unmesh (p : 0 < D) (sf : SafeEdges W (n+1) v)
    (h : Lifted (bigWalls D W) (D*m) (repeatMoves D u) n (enlarge D v)) :
    Lifted W m u n v := by
  obtain ⟨_,K,w,hk,rel,tot,cost⟩ := h
  refine ⟨sf,K*D,w,Int.mul_pos hk (by omega),?_,?_,?_⟩
  · intro c i hi
    rw [rel c i hi]; simp only [edge,enlarge,Int.mul_assoc,Int.mul_sub]
  · intro t
    rw [tot,sumInt,sumInt,Int.mul_assoc]
    exact congrArg (fun z => K*z) (repeatCost intMeasure p (fun i => u i t) m)
  intro T _ _ _ C F hf
  rw [C.timesTimes,← repeatCost C p]
  exact cost C F hf

-- A blocked horizontal chord, two supported chains and any safe
-- finite paired motion. No split points or ray hits are inputs.
theorem finiteReduction {k : Nat} {z : Path}
    (positive : ∀ p d, W p d → 0 < d)
    (a : x true 0 = 0 ∧ x false 0 < 0) (b : x true m = 0 ∧ 0 < x false m)
    (safe : SafeEdges W m x) (trace : Traces m u x)
    (upper : Route W m x n 1 v) (lower : Route W m x k (-1) z) :
    Lifted W m u n v ∨ Lifted W m u k z := by
  obtain ⟨d,p,g⟩ := commonMultiple m (x true)
  obtain ⟨i,pi,gi⟩ := chooseMesh m x n 1 v
  obtain ⟨j,pj,gj⟩ := chooseMesh m x k (-1) z
  let D := d*(i*j)
  have pos : 0 < D := Nat.mul_pos p (Nat.mul_pos pi pj)
  have len : 0 < m := by
    by_cases e : m=0
    · subst m; omega
    omega
  have sf := meshExterior pos len safe
  have ac := meshAcross pos positive sf a b (g.more (Nat.dvd_mul_right _ _))
  have ti : i ∣ D := Nat.dvd_trans (Nat.dvd_mul_right i j) (Nat.dvd_mul_left _ _)
  have tj : j ∣ D := Nat.dvd_trans (Nat.dvd_mul_left j i) (Nat.dvd_mul_left _ _)
  have w := polyline (wallsPositive pos positive) sf ac (meshTrace pos trace)
    (scaleRoute pos upper) (scaleRoute pos lower) (splitMesh pos (gi.more ti)) (splitMesh pos (gj.more tj))
  exact w.imp (unmesh pos upper.safe) (unmesh pos lower.safe)
end Motion
