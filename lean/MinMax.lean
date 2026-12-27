import Lengths
namespace Motion

def Limit (a b x y k : Int) :=
  a*y = b*x ∧ (a*a+b*b < k*k → x = 0 ∧ y = 0)

theorem minMax {n l p q k θ w z r X Y x y A B}
    (d : Lenses n l p q k θ w z) (t : Lengths n l r X Y x y A B)
    (lo : 0 < θ) (hi : θ < k*l.g)
    (tight : dualValue n p q X Y w r = k*l.g*max (total n A) (total n B)) :
    (∀ p' q' k' θ' w' z', Lenses n l p' q' k' θ' w' z' →
      dualValue n p' q' X Y w' r ≤ k'*l.g*max (total n A) (total n B)) ∧
    (∀ x' y' A' B', Lengths n l r X Y x' y' A' B' →
      max (total n A) (total n B) ≤ max (total n A') (total n B') ∧
      (max (total n A) (total n B) = max (total n A') (total n B') →
        total n A' = total n B' ∧ ∀ i, i < n →
          Limit (w i) (z i) (x' i+r i) (y' i) θ ∧
          Limit (l.C p q i-w i) (l.D p q i-z i) (x' i) (y' i) (k*l.g-θ))) := by
  refine ⟨fun _ _ _ _ _ _ h => (lengthsBound h t).1,?_⟩
  intro x' y' A' B' t'
  obtain ⟨e,a⟩ := lengthsBound d t'
  rw [tight] at e
  refine ⟨Int.le_of_mul_le_mul_left e (Int.mul_pos d.scale d.axes.1),fun eq => ?_⟩
  obtain ⟨b,h⟩ := a lo hi (by rw [tight,eq])
  refine ⟨b,fun i hi' => ?_⟩
  obtain ⟨f,g⟩ := h i hi'
  obtain ⟨_,ha,hb⟩ := t'.nonneg i hi'
  exact ⟨tightDirection (Int.le_of_lt lo) ha (d.left i hi') (t'.first i hi') f,
    tightDirection (by omega) hb (d.right i hi') (t'.second i hi') g⟩

theorem equalExample :
    Lenses 2 turnAxes 0 0 2 1 (fun _ => 1) (fun _ => 0) ∧
    Lengths 2 turnAxes (fun _ => 2) (-1) (-1) (fun _ => -1) (fun _ => 0)
      (fun _ => 1) (fun _ => 1) ∧
    (0:Int) < 1 ∧ 1 < 2*turnAxes.g ∧
    dualValue 2 0 0 (-1) (-1) (fun _ => 1) (fun _ => 2) =
      2*turnAxes.g*max (total 2 (fun _ => 1)) (total 2 (fun _ => 1)) := by
  refine ⟨⟨⟨by decide,?_⟩,by decide,by decide,by decide,?_,?_⟩,
    ⟨by decide,by decide,?_,?_,?_⟩,by decide,by decide,by decide⟩
  all_goals intro i hi; rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> decide
end Motion
