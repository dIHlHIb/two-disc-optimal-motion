import Std
namespace Motion

/-- Abstract time addition. Costs may range over a continuum. -/
structure ClockLaws (T : Type) [LE T] [Add T] : Prop where
  refl : ∀ a : T, a ≤ a
  trans : ∀ {a b c : T}, a ≤ b → b ≤ c → a ≤ c
  antisymm : ∀ {a b : T}, a ≤ b → b ≤ a → a = b
  mono : ∀ {a b c d : T}, a ≤ b → c ≤ d → a+c ≤ b+d
  cancel : ∀ {a b c : T}, a+b ≤ a+c → b ≤ c
  comm : ∀ a b : T, a+b = b+a

/-- y includes the choice of which robot finishes first and the other
    robot's position then. The two fields M and d are optimal joint and
    single-robot durations. For each motion record its actual first
    arrival and the remaining elapsed time. -/
structure Cuts (T Y W : Type) [LE T] [Add T] where
  M : Y → T
  d : Y → T
  cut : W → Y
  first : W → T
  rest : W → T
  prefixBound : ∀ w, M (cut w) ≤ first w
  suffixBound : ∀ w, d (cut w) ≤ rest w
  splice : ∀ y, ∃ w, first w ≤ M y ∧ first w + rest w ≤ M y + d y

variable {T Y W : Type} [LE T] [Add T] (L : ClockLaws T) (C : Cuts T Y W)

def flow (w : W) := C.first w + (C.first w + C.rest w)
def price (y : Y) := C.M y + (C.M y + C.d y)
def Minimizes {I : Type} (f : I → T) (i : I) := ∀ j, f i ≤ f j

include L

theorem cut_bound (w : W) : price C (C.cut w) ≤ flow C w :=
  L.mono (C.prefixBound w) (L.mono (C.prefixBound w) (C.suffixBound w))

theorem splice_bound (y : Y) : ∃ w, flow C w ≤ price C y := by
  obtain ⟨w,a,b⟩ := C.splice y
  exact ⟨w,L.mono a b⟩

/-- Bidirectional threshold reduction, with neither minimum assumed. -/
theorem budget (t : T) : (∃ w, flow C w ≤ t) ↔ ∃ y, price C y ≤ t := by
  constructor
  · rintro ⟨w,h⟩
    exact ⟨C.cut w,L.trans (cut_bound L C w) h⟩
  · rintro ⟨y,h⟩
    obtain ⟨w,b⟩ := splice_bound L C y
    exact ⟨w,L.trans b h⟩

theorem optimal_cut {w : W} (best : Minimizes (flow C) w) :
    Minimizes (price C) (C.cut w) ∧ C.first w = C.M (C.cut w) ∧
      C.rest w = C.d (C.cut w) := by
  have low (y : Y) : flow C w ≤ price C y := by
    obtain ⟨v,h⟩ := splice_bound L C y
    exact L.trans (best v) h
  have sum := L.mono (C.prefixBound w) (C.suffixBound w)
  have h := low (C.cut w)
  unfold flow price at h
  have he : C.first w = C.M (C.cut w) := by
    apply L.antisymm _ (C.prefixBound w)
    have a := L.trans (L.mono (L.refl (C.first w)) sum) h
    rw [L.comm (C.first w),L.comm (C.M (C.cut w)) (C.M (C.cut w)+_)] at a
    exact L.cancel a
  refine ⟨fun y => L.trans (cut_bound L C w) (low y),he,?_⟩
  rw [he] at h
  exact L.antisymm (L.cancel (L.cancel h)) (C.suffixBound w)

theorem optimal_splice {y : Y} (best : Minimizes (price C) y) :
    ∃ w, Minimizes (flow C) w ∧ flow C w = price C y := by
  obtain ⟨w,h⟩ := splice_bound L C y
  have low (v : W) := L.trans (best (C.cut v)) (cut_bound L C v)
  exact ⟨w,fun v => L.trans h (low v),L.antisymm h (low w)⟩

theorem attainment : (∃ w, Minimizes (flow C) w) ↔ ∃ y, Minimizes (price C) y := by
  constructor
  · rintro ⟨w,h⟩
    exact ⟨_,(optimal_cut L C h).1⟩
  · rintro ⟨y,h⟩
    obtain ⟨w,a,_⟩ := optimal_splice L C h
    exact ⟨w,a⟩

end Motion
