import Trajectories
namespace Motion

variable {T P : Type} [LE T] [Add T] [Sub T] [Zero T]

-- A certificate of two arrival deadlines. Which robot has the earlier
-- deadline is part of the data. A motion with earlier arrivals may
-- have several certificates.
structure Deadlines (S : Space T P) (x z : Scene P) where
  robot : Bool
  first : T
  rest : T
  path : T → Scene P
  run : Travel S x z (first+rest) path
  stays : ∀ t, t ≤ rest → path (first+t) robot = z robot

def Joint (S : Space T P) (x y : Scene P) (a : T) := ∃ f, Travel S x y a f
def Solo (S : Space T P) (y z : Scene P) (i : Bool) (b : T) :=
  ∃ f, Travel S y z b f ∧ ∀ t, t ≤ b → f t i = z i

structure Meeting (S : Space T P) (x z : Scene P) where
  robot : Bool
  state : Scene P
  prefixRun : ∃ a, Joint S x state a
  suffixRun : ∃ b, Solo S state z robot b

def LeastDuration (p : T → Prop) (t : T) := p t ∧ ∀ u, p u → t ≤ u

structure Distances (S : Space T P) (x z : Scene P) where
  M : Meeting S x z → T
  d : Meeting S x z → T
  joint : ∀ y, LeastDuration (Joint S x y.state) (M y)
  solo : ∀ y, LeastDuration (Solo S y.state z y.robot) (d y)

variable (L : Timeline T) {S : Space T P} {x z : Scene P} (D : Distances S x z)

def meeting (w : Deadlines S x z) : Meeting S x z :=
  ⟨w.robot,w.path w.first,⟨w.first,w.path,restrict L w.run⟩,
    ⟨w.rest,_,remaining L w.run,w.stays⟩⟩

def pathCuts : Cuts T (Meeting S x z) (Deadlines S x z) where
  M := D.M
  d := D.d
  cut := meeting L
  first w := w.first
  rest w := w.rest
  prefixBound w := (D.joint (meeting L w)).2 _ ⟨w.path,restrict L w.run⟩
  suffixBound w := (D.solo (meeting L w)).2 _ ⟨_,remaining L w.run,w.stays⟩
  splice y := by
    obtain ⟨f,h⟩ := (D.joint y).1
    obtain ⟨g,k,hold⟩ := (D.solo y).1
    obtain ⟨w,run,e⟩ := concatenate L h k
    exact ⟨⟨y.robot,D.M y,D.d y,w,run,fun t ht => by rw [e t ht]; exact hold t ht⟩,
      L.refl _,L.refl _⟩

def arrivalSum (w : Deadlines S x z) := w.first + (w.first+w.rest)
def offer (y : Meeting S x z) := D.M y + (D.M y + D.d y)

include L
theorem flowThreshold (t : T) :
    (∃ w : Deadlines S x z, arrivalSum w ≤ t) ↔ (∃ y, offer D y ≤ t) :=
  budget L.toClockLaws (pathCuts L D) t

theorem flowPaths :
    ((∃ w : Deadlines S x z, Minimizes arrivalSum w) ↔ (∃ y, Minimizes (offer D) y)) ∧
    (∀ w : Deadlines S x z, Minimizes arrivalSum w →
      Minimizes (offer D) (meeting L w) ∧ w.first = D.M (meeting L w) ∧
      w.rest = D.d (meeting L w) ∧ arrivalSum w = offer D (meeting L w)) ∧
    (∀ y, Minimizes (offer D) y → ∃ w : Deadlines S x z,
      Minimizes arrivalSum w ∧ arrivalSum w = offer D y) := by
  refine ⟨attainment L.toClockLaws (pathCuts L D),?_,fun _ h =>
    optimal_splice L.toClockLaws (pathCuts L D) h⟩
  intro w h
  have a : Minimizes (offer D) (meeting L w) ∧ w.first = D.M (meeting L w) ∧
      w.rest = D.d (meeting L w) :=
    optimal_cut L.toClockLaws (pathCuts L D) (w:=w) h
  exact ⟨a.1,a.2.1,a.2.2,by unfold arrivalSum offer; rw [a.2.1,a.2.2]⟩
end Motion
