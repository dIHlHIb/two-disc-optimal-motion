import Vertices
import Dual
import Flow
import Square

namespace Motion

/-- Two edges going via (0,2) instead of (0,1) from (-1,0) to (1,0).
    A moves, B stays put. Each link coefficient is 1/2. -/
def tent (i : Nat) (t : Bool × Bool) : Int :=
  if t.1 then (if t.2 then (if i = 0 then 2 else -2) else 1) else 0

def short (c : Bool) (i : Nat) : Int :=
  if c then (if i = 0 then 1 else -1) else 1

def triangle (height : Int) (c : Bool) : Seq
  | 0 => if c then 0 else -1
  | 1 => if c then height else 0
  | _ => if c then 0 else 1

theorem ray_example :
    (∀ c, Rays 2 [⟨2,1,1⟩] 0 (triangle 1 c) (triangle 2 c)) ∧
    (∀ c i, i ≤ [Corner.mk 2 1 1].length → relative tent c i = edge (triangle 2 c) i) := by
  constructor
  · intro c
    constructor
    · rfl
    · rfl
    · intro i p h
      cases i with
      | zero => simp at h; subst p; cases c <;> decide
      | succ i => simp at h
    · intro i p h
      cases i with
      | zero => simp at h; subst p; cases c <;> decide
      | succ i => simp at h
  · intro c i hi
    simp only [List.length_cons,List.length_nil] at hi
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl | rfl <;> cases c <;> decide

theorem tent_system (c : Bool) :
    System 2 1 2 [(1,1)] (short c) (times 2 (relative tent c)) := by
  cases c <;> simp [System,credit,shift,times,relative,tent,short]

/-- Absolute vertical displacement of A. -/
def taxi (v : Move) : Int := max (v (true,true)) (-(v (true,true)))

theorem taxi_law : Sublinear taxi := by
  constructor
  · intro a b
    simp only [taxi]
    omega
  · intro k hk a
    simp only [taxi]
    by_cases h : 0 ≤ a (true,true)
    · have t := Int.mul_nonneg hk h
      rw [show max (a (true,true)) (-(a (true,true))) = a (true,true) by omega]
      omega
    · have t := Int.mul_nonpos_of_nonneg_of_nonpos hk (by omega : a (true,true) ≤ 0)
      rw [show max (a (true,true)) (-(a (true,true))) = -a (true,true) by omega,Int.mul_neg]
      omega

theorem gauge_example : Gauge intMeasure taxi :=
  ⟨taxi_law.sub,taxi_law.hom⟩

theorem tent_lift : ∃ K : Int, ∃ v : Nat → Move, 0 < K ∧
    (∀ c i, i ≤ 1 → relative v c i = K * short c i) ∧
    (∀ t, total 2 (fun i => v i t) = K * total 2 (fun i => tent i t)) ∧
    cost 1 taxi v ≤ K * 4 := by
  obtain ⟨K,v,hk,he,ht,hc⟩ := transfer 2 (by decide) [(1,1)] tent short tent_system
  exact ⟨K,v,hk,he,ht,hc taxi taxi_law⟩

/-- (±4,3) and p=(0,3/5) saturate the dual inequality. -/
theorem velocity_example :
    Frame 0 3 4 5 0 3 4 5 ∧ (0*0+3*3+4*4 : Int) = 25 ∧
      (5 : Int)*5 = 25 := by
  refine ⟨?_,by decide,by decide⟩
  constructor <;> decide

theorem lens_example : (1+(-1))*( -4 : Int)+(0+0)*0+1*8 ≤ 1*4+(2-1)*4 := by
  exact lens 1 0 (-1) 0 (-4) 0 8 4 4 1 2 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

def intClock : ClockLaws Int where
  refl := Int.le_refl
  trans := Int.le_trans
  antisymm := Int.le_antisymm
  mono := Int.add_le_add
  cancel := by intros; omega
  comm := Int.add_comm

def twoCuts : Cuts Int Bool Bool where
  M y := if y then 1 else 2
  d y := if y then 3 else 0
  cut := id
  first w := if w then 1 else 2
  rest w := if w then 3 else 0
  prefixBound _ := Int.le_refl _
  suffixBound _ := Int.le_refl _
  splice y := ⟨y,Int.le_refl _,Int.le_refl _⟩

theorem flow_example :
    Minimizes (flow twoCuts) false ∧ flow twoCuts false = 4 ∧
    Minimizes (price twoCuts) false := by
  have h : Minimizes (flow twoCuts) false := by intro w; cases w <;> decide
  exact ⟨h,by decide,(optimal_cut intClock twoCuts h).1⟩

end Motion
