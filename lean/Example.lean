import Reduction
namespace Motion

def origin : Point := fun _ => 0
def arch (a b : Int) : Path := fun c i =>
  match i with
  | 0 => if c then 0 else -2
  | 1 => if c then 2*a else -a
  | 2 => if c then 2*b else b
  | _ => if c then 0 else 2

-- The first pair of moves in each block translates both robots.
-- The second moves only the first robot.
def journey (i : Nat) : Block :=
  ⟨2,fun j t => if j = 0 then 1 else if t.1 then edge (arch 2 3 t.2) i else 0⟩

theorem geometryExample : Polygon 2 (-1) origin (arch 1 1) ∧
    Samples 2 origin (arch 1 1) (arch 2 3) ∧ Follows 2 (arch 2 3) journey := by
  refine ⟨⟨⟨1,1,by decide,by decide,fun c => ?_⟩,?_,?_⟩,⟨?_,?_,?_,?_⟩,?_⟩
  · cases c <;> decide
  · intro i hi
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> decide
  · intro i hi j hj
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
      rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl <;> decide
  · intro c; rfl
  · intro c; rfl
  · intro i hi
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact ⟨1,2,by decide,by decide,fun c => by cases c <;> decide⟩
    exact ⟨1,3,by decide,by decide,fun c => by cases c <;> decide⟩
  · intro i hi
    refine ⟨fun c => if c then 1 else 0,2,?_⟩
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> decide
  intro c i hi
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> cases c <;> decide

theorem reductionExample : Transfers 2 (arch 1 1) journey :=
  reduction geometryExample.1 geometryExample.2.1 geometryExample.2.2

theorem clearExample : Transfers 0 (arch 2 3) journey :=
  clearChord _ _ (fun c i hi => geometryExample.2.2 c i (by omega))

end Motion
