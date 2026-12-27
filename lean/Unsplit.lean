import Finite
import Diamond
namespace Motion

def bridge : Path := fun c i =>
  if c then (if i=0 ∨ i=3 then 0 else 2) else if i<2 then -1 else 1

def movesOver (i : Nat) (t : Bool × Bool) := if t.1 then edge (bridge t.2) i else 0

theorem bridgeRoute (s : Int) (sg : s=1 ∨ s= -1) :
    Route diamond 3 bridge 1 s (triangle s) := by
  have r := (routeDiamond s sg).1
  exact ⟨r.polygon,r.order,fun c => by cases c <;> rfl,fun c => by cases c <;> rfl,r.contact,r.safe⟩

theorem unsplit : ¬ SplitAt 3 bridge 1 1 (triangle 1) := by
  intro h
  have step := (h 0 (by decide) 1 (by decide)).1
  exact (by decide : ¬ 0 ≤ lineTest 1 (vertex (triangle 1) (0+1)) bridge (1+1))
    (step (by decide))

theorem finiteExample : Lifted diamond 3 movesOver 1 (triangle 1) ∨
    Lifted diamond 3 movesOver 1 (triangle (-1)) := by
  apply finiteReduction (x:=bridge) _ (by decide) (by decide) _ _
    (bridgeRoute 1 (.inl rfl)) (bridgeRoute (-1) (.inr rfl))
  · rintro p d ⟨rfl,_⟩; decide
  · intro i hi
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · exact ⟨fun c => if c then 1 else -1,1,⟨rfl,.inr rfl,.inl rfl⟩,by decide⟩
    · exact ⟨fun _ => 1,1,⟨rfl,.inl rfl,.inl rfl⟩,by decide⟩
    exact ⟨fun _ => 1,1,⟨rfl,.inl rfl,.inl rfl⟩,by decide⟩
  intro c i _
  simp [relative,movesOver]
end Motion
