import FlowPaths
namespace Motion

def steps : Timeline Nat where
  refl := Nat.le_refl
  trans := Nat.le_trans
  antisymm := Nat.le_antisymm
  mono := Nat.add_le_add
  cancel := by intros; omega
  comm := Nat.add_comm
  origin := Nat.zero_le
  total := Nat.le_total
  add0 := Nat.add_zero
  assoc := Nat.add_assoc
  elapsed := by intros; omega

def unitSpace : Space Nat Nat where
  safe x := x true < x false
  reach t x y := 0 < t ∨ x = y
  join := by
    intro a b x y z h g
    rcases h with h|h
    · left; omega
    rcases g with g|g
    · left; omega
    right; exact h.trans g

theorem shortestStep {p : Nat → Prop} (e : ∃ n, p n) : ∃ n, LeastDuration p n := by
  obtain ⟨n,h⟩ := e
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases u : ∃ m, m < n ∧ p m
    · obtain ⟨m,b,v⟩ := u; exact ih m b v
    exact ⟨n,h,fun m hm => by
      by_cases lt : m < n
      · exact False.elim (u ⟨m,lt,hm⟩)
      omega⟩

noncomputable def stepDistances (x z : Scene Nat) : Distances unitSpace x z where
  M y := Classical.choose (shortestStep y.prefixRun)
  d y := Classical.choose (shortestStep y.suffixRun)
  joint y := Classical.choose_spec (shortestStep y.prefixRun)
  solo y := Classical.choose_spec (shortestStep y.suffixRun)

def seats (j : Nat) : Scene Nat := fun i => if i then 0 else if j=0 then 1 else 2

def oneStep : Deadlines unitSpace (seats 0) (seats 1) where
  robot := true
  first := 0
  rest := 1
  path := seats
  run := by
    refine ⟨rfl,rfl,?_,?_⟩
    · intro t _
      change seats t true < seats t false
      simp [seats]; split <;> decide
    intro t u tu _
    by_cases e : t = u
    · right; rw [e]
    left; omega
  stays := by intro t _; simp [seats]

theorem flowPathExample :
    let D := stepDistances (seats 0) (seats 1)
    Minimizes arrivalSum oneStep ∧ Minimizes (offer D) (meeting steps oneStep) ∧
      offer D (meeting steps oneStep) = 1 := by
  have best : Minimizes arrivalSum oneStep := by
    intro w
    change 1 ≤ w.first+(w.first+w.rest)
    have diff : w.first+w.rest ≠ 0 := by
      intro e
      have same := w.run.finish
      rw [e,w.run.start] at same
      have u := congrFun same false
      contradiction
    omega
  have h := (flowPaths steps (stepDistances (seats 0) (seats 1))).2.1 _ best
  exact ⟨best,h.1,h.2.2.2.symm⟩
end Motion
