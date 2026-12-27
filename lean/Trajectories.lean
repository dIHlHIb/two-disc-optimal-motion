import Flow
namespace Motion

-- A nonnegative time line, with subtraction used only in time order.
structure Timeline (T : Type) [LE T] [Add T] [Sub T] [Zero T] extends ClockLaws T where
  origin : ∀ a : T, 0 ≤ a
  total : ∀ a b : T, a ≤ b ∨ b ≤ a
  add0 : ∀ a : T, a+0 = a
  assoc : ∀ a b c : T, (a+b)+c = a+(b+c)
  elapsed : ∀ {a b : T}, a ≤ b → a+(b-a) = b

variable {T P : Type} [LE T] [Add T] [Sub T] [Zero T]
variable (L : Timeline T)
include L

theorem Timeline.part (a b : T) : a ≤ a+b := by
  have h := L.mono (L.refl a) (L.origin b)
  rwa [L.add0] at h

theorem Timeline.left {a b c : T} (e : a+b = a+c) : b = c :=
  L.antisymm (L.cancel (by rw [e]; exact L.refl _)) (L.cancel (by rw [e]; exact L.refl _))

theorem Timeline.diff {a b : T} (u : T) (h : a ≤ b) : (u+b)-(u+a) = b-a := by
  apply L.left (a:=u+a)
  rw [L.elapsed (L.mono (L.refl u) h),L.assoc,L.elapsed h]

theorem Timeline.pieces {a b c : T} (h : a ≤ b) (g : b ≤ c) :
    (b-a)+(c-b) = c-a := by
  apply L.left (a:=a)
  rw [← L.assoc,L.elapsed h,L.elapsed g,L.elapsed (L.trans h g)]

theorem Timeline.after {a b c : T} (h : a ≤ b) (g : b ≤ c) :
    (c-a)-(b-a) = c-b := by
  have e : b-a ≤ c-a := L.cancel (a:=a) (by rw [L.elapsed h,L.elapsed (L.trans h g)]; exact g)
  apply L.left (a:=b-a)
  rw [L.elapsed e,L.pieces h g]

abbrev Scene (P : Type) := Bool → P

-- For Euclidean positions, reach d x y means that both individual
-- distances are at most d. The join law is the triangle inequality.
structure Space (T P : Type) [Add T] where
  safe : Scene P → Prop
  reach : T → Scene P → Scene P → Prop
  join : ∀ {a b x y z}, reach a x y → reach b y z → reach (a+b) x z

structure Travel (S : Space T P) (x y : Scene P) (d : T) (f : T → Scene P) : Prop where
  start : f 0 = x
  finish : f d = y
  safe : ∀ t, t ≤ d → S.safe (f t)
  speed : ∀ t u, t ≤ u → u ≤ d → S.reach (u-t) (f t) (f u)

variable {S : Space T P} {x y z : Scene P} {a b : T} {f g : T → Scene P}

theorem restrict (h : Travel S x z (a+b) f) : Travel S x (f a) a f := by
  exact ⟨h.start,rfl,fun t ht => h.safe t (L.trans ht (L.part a b)),
    fun t u le hu => h.speed t u le (L.trans hu (L.part a b))⟩

theorem remaining (h : Travel S x z (a+b) f) :
    Travel S (f a) z b (fun t => f (a+t)) := by
  refine ⟨by rw [L.add0],h.finish,fun t ht => h.safe _ (L.mono (L.refl a) ht),?_⟩
  intro t u le hu
  have e := h.speed _ _ (L.mono (L.refl a) le) (L.mono (L.refl a) hu)
  rwa [L.diff a le] at e

theorem concatenate (h : Travel S x y a f) (k : Travel S y z b g) :
    ∃ w, Travel S x z (a+b) w ∧ ∀ t, t ≤ b → w (a+t) = g t := by
  classical
  let w (t) := if t ≤ a then f t else g (t-a)
  have pre (t) (u : t ≤ a) : w t = f t := if_pos u
  have post (t) (u : a ≤ t) : w t = g (t-a) := by
    unfold w; split
    next le =>
      have e : t-a = 0 := L.left (a:=a) (by rw [L.elapsed u,L.add0,L.antisymm le u])
      rw [e,k.start,L.antisymm le u,h.finish]
    rfl
  have tail (t) : w (a+t) = g t := by
    rw [post _ (L.part a t),L.left (L.elapsed (L.part a t))]
  have upper (t) (u : a ≤ t) (v : t ≤ a+b) : t-a ≤ b :=
    L.cancel (a:=a) (by rw [L.elapsed u]; exact v)
  refine ⟨w,⟨by rw [pre _ (L.origin _),h.start],by rw [tail,k.finish],?_,?_⟩,fun t _ => tail t⟩
  · intro t ht
    rcases L.total t a with e|e
    · rw [pre t e]; exact h.safe t e
    rw [post t e]; exact k.safe _ (upper t e ht)
  intro t u tu ub
  rcases L.total u a with e|e
  · rw [pre t (L.trans tu e),pre u e]; exact h.speed _ _ tu e
  have sub := upper u e ub
  rcases L.total t a with c|c
  · have one := h.speed _ _ c (L.refl a)
    have two := k.speed _ _ (L.origin (u-a)) sub
    have diff0 : (u-a)-0 = u-a :=
      L.left (a:=0) (by rw [L.elapsed (L.origin _),L.comm 0,L.add0])
    rw [h.finish] at one
    rw [diff0,k.start] at two
    rw [pre t c,post u e,← L.pieces c e]
    exact S.join one two
  have le : t-a ≤ u-a := L.cancel (a:=a) (by rw [L.elapsed c,L.elapsed e]; exact tu)
  rw [post t c,post u e,← L.after c tu]
  exact k.speed _ _ le sub
end Motion
