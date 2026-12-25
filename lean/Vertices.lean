import Costs

namespace Motion

def edge (v : Seq) : Seq := fun i => v (i+1) - v i

/-- Each internal vertex i+1 is displaced by (a e_i - b e_{i+1})/s.
    Indices are zero-based. The endpoints are treated separately. -/
def Pushed (s : Int) (l : List Link) (v x : Seq) :=
  ∀ (i a b : Nat), l[i]? = some (a,b) →
    s*(x (i+1)-v (i+1)) = (a:Int)*edge v i - (b:Int)*edge v (i+1)

/-- When the first edge is removed, the next equation receives the
    incoming α e term. B is the previous β, initially zero. -/
theorem differences (s : Int) (l : List Link) (v x d : Seq)
    (last : x (l.length+1) = v (l.length+1))
    (push : Pushed s l v x)
    (input : ∀ i, i ≤ l.length → d i = edge x i) (B : Int) :
    System s 1 (s+B) l (edge v)
      (credit (times s d) (s*(x 0-v 0) + B*edge v 0)) := by
  induction l generalizing v x d B with
  | nil =>
    have h := input 0 (by simp)
    change x 1 = v 1 at last
    simp only [System,credit,times,h,edge,Nat.zero_add,last,Int.add_mul,Int.mul_sub]
    omega
  | cons p l ih =>
    obtain ⟨a,b⟩ := p
    have first := push 0 a b rfl
    simp only [Nat.zero_add] at first
    have h := input 0 (by simp)
    rw [System]
    constructor
    · simp only [credit,times,h,Int.one_mul,Int.add_mul,edge,Nat.zero_add,Int.mul_sub] at first ⊢
      omega
    · have tail : Pushed s l (shift v) (shift x) := by
        intro i a' b' hi
        exact push (i+1) a' b' hi
      have t := ih (shift v) (shift x) (shift d) last tail
        (fun i hi => input (i+1) (by simp; omega)) b
      have e : s*(shift x 0-shift v 0) + (b:Int)*edge (shift v) 0 =
          (a:Int)*edge v 0 := by
        change s*(x 1-v 1) + (b:Int)*edge v 1 = _
        rw [first]
        omega
      rw [e] at t
      simp only [Int.one_mul,shift_credit,shift_times]
      exact t

/-- Nonnegative numerators, with a common positive denominator D.
    The same coefficients are used on both coordinates. -/
structure Corner where
  radial : Nat
  left : Nat
  right : Nat

def Corner.link (c : Corner) : Link := (c.radial*c.left,c.radial*c.right)

/-- v is the inscribed chain, x the outward chain, o the viewpoint.
    The second identity is the local cone condition on o, with both
    sides negated. This records the actual geometric input to the
    algebraic lemma, without assuming its matrix equation. -/
structure Rays (D : Int) (l : List Corner) (o : Int) (v x : Seq) : Prop where
  first : x 0 = v 0
  last : x (l.length+1) = v (l.length+1)
  ray : ∀ i c, l[i]? = some c →
    D*(x (i+1)-v (i+1)) = (c.radial:Int)*(v (i+1)-o)
  cone : ∀ i c, l[i]? = some c →
    D*(v (i+1)-o) = (c.left:Int)*edge v i - (c.right:Int)*edge v (i+1)

theorem ray_system {D : Int} {l : List Corner} {o : Int} {v x : Seq}
    (r : Rays D l o v x) (d : Seq) (hd : ∀ i, i ≤ l.length → d i = edge x i) :
    System (D*D) 1 (D*D) (l.map Corner.link) (edge v) (times (D*D) d) := by
  have req : Pushed (D*D) (l.map Corner.link) v x := by
    intro i a b h
    rw [List.getElem?_map] at h
    cases e : l[i]? with
    | none => simp [e] at h
    | some c =>
      simp only [e,Option.map_some,Corner.link,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      rw [Int.mul_assoc D D,r.ray _ _ e,Int.mul_left_comm D,r.cone _ _ e]
      simp only [Int.natCast_mul,Int.mul_sub,Int.mul_assoc]
  have t := differences (D*D) (l.map Corner.link) v x d
    (by simpa using r.last) req (by simpa using hd) 0
  have noCredit (a : Seq) : credit a 0 = a := by
    funext i
    cases i <;> simp [credit]
  simpa only [r.first,Int.sub_self,Int.mul_zero,Int.zero_mul,Int.add_zero,noCredit] using t

/-- Polygonal transfer directly from viewpoints and edge displacements.
    No assumption about an inverse, a matrix equation or a cost bound. -/
theorem polygonal (D : Int) (hd : 0 < D) (l : List Corner)
    (o : Bool → Int) (v x : Bool → Seq) (u : Nat → Move)
    (rays : ∀ c, Rays D l (o c) (v c) (x c))
    (input : ∀ c i, i ≤ l.length → relative u c i = edge (x c) i) :
    ∃ K : Int, ∃ w : Nat → Move, 0 < K ∧
      (∀ c i, i ≤ l.length → relative w c i = K * edge (v c) i) ∧
      (∀ t, total (l.length+1) (fun i => w i t) =
            K * total (l.length+1) (fun i => u i t)) ∧
      (∀ {W : Type} [LE W] [Add W] [Zero W] (C : Measure W) (F : Move → W), Gauge C F →
        sumOf (l.length+1) (fun i => F (w i)) ≤
          C.mul K (sumOf (l.length+1) (fun i => F (u i)))) := by
  have t := simultaneous (D*D) (Int.mul_pos hd hd) (l.map Corner.link) u
    (fun c => edge (v c)) (fun c => ray_system (rays c) _ (input c))
  simpa only [List.length_map] using t

end Motion
