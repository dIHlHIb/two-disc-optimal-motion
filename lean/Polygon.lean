import Geometry
namespace Motion

abbrev Path := Bool → Seq
def vertex (v : Path) (i : Nat) : Point := fun c => v c i
def side (v : Path) (i : Nat) : Point := fun c => edge (v c) i

-- n counts internal vertices. The chord closes the polygon.
structure Polygon (n : Nat) (sign : Int) (o : Point) (v : Path) : Prop where
  chord : ∃ a b : Int, 0 < a ∧ 0 < b ∧ ∀ c, (a+b)*o c = a*v c 0 + b*v c (n+1)
  turn : ∀ i, i < n → 0 < sign*det (side v i) (side v (i+1))
  support : ∀ i, i ≤ n → ∀ j, j ≤ n+1 →
    0 ≤ sign*det (subPt (vertex v i) (vertex v j)) (side v i)

variable {n : Nat} {sign : Int} {o : Point} {v x : Path}

theorem inside (h : Polygon n sign o v) {i} (hi : i ≤ n) :
    0 ≤ sign*det (subPt (vertex v i) o) (side v i) := by
  obtain ⟨a,b,ha,hb,e⟩ := h.chord
  have lin (c) : (a+b)*subPt (vertex v i) o c =
      a*subPt (vertex v i) (vertex v 0) c + b*subPt (vertex v i) (vertex v (n+1)) c := by
    simp only [subPt,vertex,Int.mul_sub,e,Int.add_mul]; omega
  have dt : (a+b)*det (subPt (vertex v i) o) (side v i) =
      a*det (subPt (vertex v i) (vertex v 0)) (side v i) +
      b*det (subPt (vertex v i) (vertex v (n+1))) (side v i) := by
    unfold det
    rw [Int.mul_sub,← Int.mul_assoc,← Int.mul_assoc,lin,lin]
    simp only [Int.add_mul,Int.mul_sub,Int.mul_assoc]; omega
  have pos := Int.add_nonneg
    (Int.mul_nonneg (Int.le_of_lt ha) (h.support i hi 0 (by omega)))
    (Int.mul_nonneg (Int.le_of_lt hb) (h.support i hi (n+1) (by omega)))
  apply Int.le_of_mul_le_mul_left _ (show 0 < a+b by omega)
  rw [Int.mul_zero,Int.mul_left_comm,dt,Int.mul_add,Int.mul_left_comm sign a,Int.mul_left_comm sign b]
  exact pos

theorem polygonTurn (h : Polygon n sign o v) {i} (hi : i < n) :
    Turn sign (side v i) (side v (i+1)) o (vertex v (i+1)) := by
  refine ⟨h.turn i hi,?_,inside h (by omega)⟩
  have eq : det (subPt (vertex v (i+1)) o) (side v i) =
      det (subPt (vertex v i) o) (side v i) := by
    simp only [det,subPt,vertex,side,edge,Int.mul_sub,Int.sub_mul,Int.mul_comm]
    omega
  rw [eq]; exact inside h (by omega)

-- The path samples must occur on the indicated rays in order.
structure Samples (n : Nat) (o : Point) (v x : Path) : Prop where
  first : ∀ c, x c 0 = v c 0
  last : ∀ c, x c (n+1) = v c (n+1)
  rays : ∀ i, i < n → SameRay o (vertex v (i+1)) (vertex x (i+1))
  outside : ∀ i, i < n → Separated o (vertex v (i+1)) (vertex x (i+1))

def RowEq (v x : Path) (D : Int) (i : Nat) (A B : Nat) :=
  ∀ c, D*(x c (i+1)-v c (i+1)) = A*edge (v c) i - B*edge (v c) (i+1)

theorem clearFactors {i A B D} (e : RowEq v x D i A B) (t : Int) (ht : 0 < t) :
    ∃ A' B', RowEq v x (t*D) i A' B' := by
  refine ⟨t.toNat*A,t.toNat*B,fun c => ?_⟩
  rw [Int.mul_assoc,e c]
  simp only [Int.natCast_mul,Int.toNat_of_nonneg (Int.le_of_lt ht),Int.mul_sub,Int.mul_assoc]

theorem common (rows : ∀ i, i < n → ∃ D A B, 0 < D ∧ RowEq v x D i A B) :
    ∃ D, 0 < D ∧ ∀ i, i < n → ∃ A B, RowEq v x D i A B := by
  induction n with
  | zero => exact ⟨1,by decide,fun i h => by omega⟩
  | succ n ih =>
    obtain ⟨D,hD,e⟩ := ih (fun i hi => rows i (by omega))
    obtain ⟨d,a,b,hd,h⟩ := rows n (by omega)
    refine ⟨d*D,Int.mul_pos hd hD,fun i hi => ?_⟩
    by_cases z : i = n
    · rw [z,Int.mul_comm]; exact clearFactors h D hD
    obtain ⟨_,_,w⟩ := e i (by omega)
    exact clearFactors w d hd

theorem links (h : Polygon n sign o v) (g : Samples n o v x) :
    ∃ D : Int, ∃ l : List Link, 0 < D ∧ l.length = n ∧
      ∀ c, Pushed D l (v c) (x c) := by
  classical
  obtain ⟨D,hD,t⟩ := common (v:=v) (x:=x) (n:=n) (fun i hi =>
    coefficients (polygonTurn h hi) (g.rays i hi) (g.outside i hi))
  have p (i : Fin n) : ∃ z : Link, RowEq v x D i.val z.1 z.2 := by
    obtain ⟨a,b,w⟩ := t i.val i.isLt; exact ⟨(a,b),w⟩
  let f (i : Fin n) := Classical.choose (p i)
  refine ⟨D,List.ofFn f,hD,List.length_ofFn,fun c i a b eq => ?_⟩
  by_cases hi : i < n
  · have e : f ⟨i,hi⟩ = (a,b) := by simpa [List.getElem?_ofFn,hi] using eq
    have z : RowEq v x D i (f ⟨i,hi⟩).1 (f ⟨i,hi⟩).2 := Classical.choose_spec (p ⟨i,hi⟩)
    rw [e] at z; exact z c
  simp [List.getElem?_ofFn,hi] at eq
end Motion
