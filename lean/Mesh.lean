import Subdivide
namespace Motion
def enlarge (D : Nat) (v : Path) : Path := fun c i => D*v c i
def Mesh (D m : Nat) (x : Path) (n : Nat) (s : Int) (v : Path) :=
  ∀ i, i < n → Divides D m (lineTest s (vertex v (i+1)) x)

variable {D m n : Nat} {x v : Path} {s : Int}

theorem Divides.more {d} {f} (h : Divides d m f) (e : d ∣ D) : Divides D m f :=
  fun i hi ne => Int.dvd_trans (h i hi ne) (Int.ofNat_dvd.mpr e)

theorem Mesh.more {d} (h : Mesh d m x n s v) (e : d ∣ D) : Mesh D m x n s v :=
  fun i hi => (h i hi).more e

theorem chooseMesh (m : Nat) (x : Path) (n : Nat) (s : Int) (v : Path) :
    ∃ D, 0 < D ∧ Mesh D m x n s v := by
  induction n with
  | zero => exact ⟨1,by decide,fun i h => by omega⟩
  | succ n ih =>
    obtain ⟨d,p,t⟩ := ih
    obtain ⟨k,b,w⟩ := commonMultiple m (lineTest s (vertex v (n+1)) x)
    refine ⟨d*k,Nat.mul_pos p b,fun i hi => ?_⟩
    by_cases z : i=n
    · subst i; exact w.more (Nat.dvd_mul_left _ _)
    exact (t i (by omega)).more (Nat.dvd_mul_right _ _)

theorem splitMesh (p : 0 < D) (h : Mesh D m x n s v) :
    SplitAt (D*m) (meshPath D x) n s (enlarge D v) := by
  intro i hi
  let f := lineTest s (vertex v (i+1)) x
  have e : lineTest s (vertex (enlarge D v) (i+1)) (meshPath D x) =
      fun j => (D:Int)*subdivide D f j := by
    funext j
    simp only [f,lineTest,vertex,meshPath,enlarge,subdivide,edge,det,
      Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
    simp only [← Int.mul_assoc]; omega
  rw [e]
  intro j hj
  have t := refined p (h i hi) j hj
  change (0 < subdivide D f j → _) ∧ (subdivide D f j < 0 → _) at t
  have dp : 0 ≤ (D:Int) := by omega
  constructor
  · intro z
    exact Int.mul_nonneg dp (t.1 (Int.lt_of_mul_lt_mul_left (by rw [Int.mul_zero]; exact z) dp))
  intro z
  exact Int.mul_nonpos_of_nonneg_of_nonpos dp (t.2 (Int.lt_of_mul_lt_mul_left (by rw [Int.mul_zero]; exact z) dp))

def bigWalls (D : Nat) (W : Walls) : Walls := fun p b => ∃ d, W p d ∧ b = D*d

theorem scaleSafe {W} (p : 0 < D) (h : SafeEdges W m v) :
    SafeEdges (bigWalls D W) m (enlarge D v) := by
  intro i hi
  obtain ⟨u,b,w,t,z⟩ := h i hi
  have e (j) : dot u (vertex (enlarge D v) j) = D*dot u (vertex v j) := by
    simp only [dot,enlarge,vertex,Int.mul_add,Int.mul_left_comm]
  have d : 0 ≤ (D:Int) := by omega
  exact ⟨u,D*b,⟨b,w,rfl⟩,by rw [e]; exact Int.mul_le_mul_of_nonneg_left t d,
    by rw [e]; exact Int.mul_le_mul_of_nonneg_left z d⟩

theorem scaleRoute {W} (p : 0 < D) (h : Route W m x n s v) :
    Route (bigWalls D W) (D*m) (meshPath D x) n s (enlarge D v) := by
  obtain ⟨a,b,ha,hb,eq⟩ := h.polygon.chord
  have dp : 0 < (D:Int) := by omega
  have pp := Int.mul_pos dp dp
  refine ⟨⟨⟨a,b,ha,hb,?_⟩,?_,?_⟩,⟨?_,?_⟩,?_,?_,?_,scaleSafe p h.safe⟩
  · intro c
    have := congrArg (fun w => (D:Int)*w) (eq c)
    simpa only [center,enlarge,Int.mul_zero,Int.mul_add,Int.mul_left_comm,Int.mul_comm,Int.mul_assoc] using this
  · intro i hi
    have := Int.mul_pos pp (h.polygon.turn i hi)
    simpa only [det,side,edge,enlarge,Int.mul_sub,Int.sub_mul,Int.mul_neg,Int.neg_mul,
      Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using this
  · intro i hi j hj
    have := Int.mul_nonneg (Int.le_of_lt pp) (h.polygon.support i hi j hj)
    simpa only [det,side,edge,enlarge,subPt,vertex,Int.mul_sub,Int.sub_mul,Int.mul_neg,Int.neg_mul,
      Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using this
  · intro i hi
    simpa only [enlarge,Int.mul_left_comm] using Int.mul_pos dp (h.order.side i hi)
  · intro i hi
    simpa only [det,enlarge,vertex,Int.mul_sub,Int.sub_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
      using Int.mul_pos pp (h.order.order i hi)
  · intro c
    have := node p (x c) 0
    simpa only [meshPath,enlarge,Nat.mul_zero,h.start] using this
  · intro c; unfold meshPath enlarge; rw [node p,h.finish]
  rintro i hi u _ ⟨d,w,rfl⟩
  simpa only [dot,vertex,enlarge,Int.mul_add,Int.mul_left_comm] using
    Int.mul_le_mul_of_nonneg_left (h.contact i hi u d w) (Int.le_of_lt dp)
end Motion
