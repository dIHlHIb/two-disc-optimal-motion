import Mesh
namespace Motion
variable {D m : Nat} {x : Path} {W : Walls}

theorem wallsPositive (p : 0 < D) (positive : ∀ u d, W u d → 0 < d) :
    ∀ u d, bigWalls D W u d → 0 < d := by
  rintro u _ ⟨d,w,rfl⟩
  exact Int.mul_pos (by omega) (positive u d w)

theorem meshExterior (p : 0 < D) (len : 0 < m) (safe : SafeEdges W m x) :
    ∀ j, j ≤ D*m → OpenSide (bigWalls D W) (vertex (meshPath D x) j) := by
  intro j hj
  by_cases z : j=D*m
  · subst j
    have t := scaleSafe p safe (m-1) (by omega)
    rw [show m-1+1=m by omega] at t
    obtain ⟨u,b,w,_,e⟩ := t
    refine ⟨u,b,w,?_⟩
    simpa only [vertex,meshPath,node p,enlarge,dot] using e
  let i := j/D
  let k : Int := (j%D : Nat)
  have hi : i < m := (Nat.div_lt_iff_lt_mul p).mpr (by rw [Nat.mul_comm]; omega)
  obtain ⟨u,d,w,left,right⟩ := safe i hi
  have eq : dot u (vertex (meshPath D x) j) =
      (D-k)*dot u (vertex x i) + k*dot u (vertex x (i+1)) := by
    simp only [dot,vertex,meshPath,subdivide,edge,i,k,Int.mul_add,Int.add_mul,Int.mul_sub,
      Int.sub_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega
  have : 0 ≤ k ∧ k ≤ D := by unfold k; have := Nat.mod_lt j p; omega
  have l := Int.mul_le_mul_of_nonneg_left left (show 0 ≤ D-k by omega)
  have r := Int.mul_le_mul_of_nonneg_left right this.1
  refine ⟨u,D*d,⟨d,w,rfl⟩,?_⟩
  rw [eq]; rw [Int.sub_mul] at l; omega

theorem meshAcross (p : 0 < D) (positive : ∀ u d, W u d → 0 < d)
    (sf : ∀ j, j ≤ D*m → OpenSide (bigWalls D W) (vertex (meshPath D x) j))
    (a : x true 0 = 0 ∧ x false 0 < 0) (b : x true m = 0 ∧ 0 < x false m)
    (grid : Divides D m (x true)) : Across (D*m) (meshPath D x) := by
  have dp : 0 < (D:Int) := by omega
  have st (c) : meshPath D x c 0 = D*x c 0 := by simpa [meshPath] using node p (x c) 0
  refine ⟨⟨by rw [st,a.1,Int.mul_zero],by rw [st]; exact Int.mul_neg_of_pos_of_neg dp a.2⟩,
    ⟨by unfold meshPath; rw [node p,b.1,Int.mul_zero],by unfold meshPath; rw [node p]; exact Int.mul_pos dp b.2⟩,
    ?_,refined p grid⟩
  intro j hj u v
  obtain ⟨n,d,w,e⟩ := sf j hj
  have := wallsPositive p positive _ _ w
  simp only [dot,vertex,u,v,Int.mul_zero,Int.zero_add] at e; omega
end Motion
