import Reduction
namespace Motion

-- Put the origin on the blocked chord, with the positive horizontal
-- direction pointing at the destination. The mesh includes points
-- where a segment crosses the horizontal axis.
def Refined (m : Nat) (f : Seq) :=
  ∀ i, i < m → (0 < f i → 0 ≤ f (i+1)) ∧ (f i < 0 → f (i+1) ≤ 0)

structure Across (m : Nat) (x : Path) : Prop where
  start : x true 0 = 0 ∧ x false 0 < 0
  finish : x true m = 0 ∧ 0 < x false m
  off : ∀ i, i ≤ m → x true i = 0 → x false i ≠ 0
  axis : Refined m (x true)

structure Passage (m : Nat) (x : Path) (s : Int) (a b : Nat) : Prop where
  span : a < b ∧ b ≤ m
  start : x true a = 0 ∧ x false a < 0
  finish : x true b = 0 ∧ 0 < x false b
  middle : ∀ j, a < j → j < b → 0 < s*x true j

variable {x : Path} {m : Nat}

theorem passage (h : Across m x) :
    ∃ a b, Passage m x 1 a b ∨ Passage m x (-1) a b := by
  have find (i) (hi : i ≤ m) (atRight : x true i = 0 ∧ 0 < x false i) :
      ∃ b, b ≤ i ∧ (x true b = 0 ∧ 0 < x false b) ∧
        ∀ j, j < b → x true j = 0 → x false j < 0 := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases e : ∃ j, j < i ∧ x true j = 0 ∧ 0 < x false j
      · obtain ⟨j,lt,w⟩ := e
        obtain ⟨b,le,z,t⟩ := ih j lt (by omega) w
        exact ⟨b,by omega,z,t⟩
      refine ⟨i,by omega,atRight,fun j hj hz => ?_⟩
      have := h.off j (by omega) hz
      exact Int.not_le.mp fun ge => e ⟨j,hj,hz,by omega⟩
  obtain ⟨b,le,finish,neg⟩ := find m (by omega) h.finish
  have before (i : Nat) : ∃ a, a ≤ i ∧ x true a = 0 ∧ ∀ j, a < j → j ≤ i → x true j ≠ 0 := by
    induction i with
    | zero => exact ⟨0,by omega,h.start.1,by intros; omega⟩
    | succ i ih =>
      by_cases e : x true (i+1) = 0
      · exact ⟨i+1,by omega,e,by intros; omega⟩
      obtain ⟨a,l,z,t⟩ := ih
      refine ⟨a,by omega,z,fun j hj hj' => ?_⟩
      by_cases w : j = i+1
      · rw [w]; exact e
      exact t j hj (by omega)
  obtain ⟨a,ha,z,t⟩ := before (b-1)
  have pos : 0 < b := by
    by_cases e : b=0
    · rw [e] at finish; have := h.start; omega
    omega
  have start := neg a (by omega) z
  refine ⟨a,b,?_⟩
  have run (s : Int) (sg : s = 1 ∨ s = -1) (first : 0 < s*x true (a+1)) :
      Passage m x s a b := by
    refine ⟨⟨by omega,le⟩,⟨z,start⟩,finish,fun j lo hi => ?_⟩
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases e : j=a
      · rwa [e]
      have := ih (by omega) (by omega)
      have := t (j+1) (by omega) (by omega)
      have := h.axis j (by omega)
      rcases sg with rfl|rfl <;> omega
  by_cases e : a+1 = b
  · exact .inl ⟨⟨by omega,le⟩,⟨z,start⟩,finish,by intros; omega⟩
  have := t (a+1) (by omega) (by omega)
  by_cases p : 0 < x true (a+1)
  · exact .inl (run 1 (.inl rfl) (by omega))
  exact .inr (run (-1) (.inr rfl) (by omega))

theorem hit {f : Seq} {a b : Nat} (h : Refined m f) (lo : a < b) (hi : b ≤ m)
    (p : 0 < f a) (q : f b < 0) : ∃ j, a < j ∧ j < b ∧ f j = 0 := by
  have aux (i) (l : a < i) (e : i ≤ b) (w : f i < 0) :
      ∃ j, a < j ∧ j < i ∧ f j = 0 := by
    induction i with
    | zero => omega
    | succ i ih =>
      have u := h i (by omega)
      have ai : a < i := by
        by_cases z : a=i
        · rw [z] at p; omega
        omega
      by_cases z : f i = 0
      · exact ⟨i,ai,by omega,z⟩
      obtain ⟨j,lt,le,v⟩ := ih ai (by omega) (by omega)
      exact ⟨j,lt,by omega,v⟩
  exact aux b lo (by omega) q
end Motion
