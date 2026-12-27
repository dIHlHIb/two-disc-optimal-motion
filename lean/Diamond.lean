import Main
import Routes
namespace Motion

def diamond (p : Point) (d : Int) :=
  d = 1 ∧ (p false = 1 ∨ p false = -1) ∧ (p true = 1 ∨ p true = -1)

theorem routeDiamond (s : Int) (sg : s = 1 ∨ s = -1) :
    Route diamond 2 (triangle 2) 1 s (triangle s) ∧ SplitAt 2 (triangle 2) 1 s (triangle s) := by
  refine ⟨⟨⟨⟨1,1,by decide,by decide,fun c => ?_⟩,?_,?_⟩,⟨?_,?_⟩,?_,?_,?_,?_⟩,?_⟩
  · rcases sg with rfl|rfl <;> cases c <;> decide
  · intro i hi
    have : i=0 := by omega
    subst i; rcases sg with rfl|rfl <;> decide
  · intro i hi j hj
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;>
      rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;>
      rcases sg with rfl|rfl <;> decide
  · intro i hi; have : i=0 := by omega
    subst i; rcases sg with rfl|rfl <;> decide
  · intros; omega
  · intro c; rfl
  · intro c; rfl
  · rintro i hi p d ⟨rfl,_,w⟩
    have : i=0 := by omega
    subst i; simp only [dot,vertex,triangle,if_true,Bool.false_eq_true,if_false,Int.mul_zero,Int.zero_add]
    rcases sg with rfl|rfl <;> omega
  · intro i hi
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · refine ⟨fun c => if c then s else -1,1,⟨rfl,.inr rfl,sg⟩,?_⟩
      rcases sg with rfl|rfl <;> decide
    refine ⟨fun c => if c then s else 1,1,⟨rfl,.inl rfl,sg⟩,?_⟩
    rcases sg with rfl|rfl <;> decide
  intro i hi j hj
  have : i=0 := by omega
  subst i
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> rcases sg with rfl|rfl <;> decide

theorem detourExample : Lifted diamond 2 tent 1 (triangle 1) ∨
    Lifted diamond 2 tent 1 (triangle (-1)) := by
  have a := routeDiamond 1 (.inl rfl)
  have b := routeDiamond (-1) (.inr rfl)
  apply polyline (x:=triangle 2) _ _ _ _ a.1 b.1 a.2 b.2
  · rintro p d ⟨rfl,_⟩; decide
  · intro i hi
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · exact ⟨fun _ => -1,1,⟨rfl,.inr rfl,.inr rfl⟩,by decide⟩
    · exact ⟨fun _ => 1,1,⟨rfl,.inl rfl,.inl rfl⟩,by decide⟩
    exact ⟨fun _ => 1,1,⟨rfl,.inl rfl,.inl rfl⟩,by decide⟩
  · refine ⟨by decide,by decide,?_,?_⟩
    · intro i hi
      rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> decide
    intro i hi
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> decide
  intro c i hi
  exact ray_example.2 c i (by simp; omega)
end Motion
