import Routes
namespace Motion
def subdivide (D : Nat) (f : Seq) : Seq :=
  fun j => D * f (j/D) + (j%D : Nat) * edge f (j/D)
def meshPath (D : Nat) (x : Path) : Path := fun c => subdivide D (x c)
def repeatMoves (D : Nat) (u : Nat → Move) := fun j => u (j/D)
def Divides (D m : Nat) (f : Seq) :=
  ∀ i, i < m → edge f i ≠ 0 → edge f i ∣ (D:Int)

variable {D m : Nat}

theorem node (p : 0 < D) (f : Seq) (i : Nat) : subdivide D f (D*i) = D*f i := by
  simp [subdivide,Nat.mul_div_cancel_left _ p,Nat.mul_mod_right]

theorem piece (p : 0 < D) (f : Seq) (i j : Nat) (e : j < D) :
    subdivide D f (D*i+j) = D*f i + j*edge f i := by
  unfold subdivide
  rw [Nat.add_comm,Nat.add_mul_div_left _ _ p,Nat.add_mul_mod_self_left,
    Nat.div_eq_of_lt e,Nat.mod_eq_of_lt e,Nat.zero_add]

theorem slope (p : 0 < D) (f : Seq) (i : Nat) :
    edge (subdivide D f) i = edge f (i/D) := by
  have e := Nat.div_add_mod i D
  have b := Nat.mod_lt i p
  have h : subdivide D f i = D*f (i/D) + (i%D : Nat)*edge f (i/D) := rfl
  unfold edge at h ⊢
  rw [h]
  by_cases t : i%D+1 < D
  · have u := piece p f (i/D) _ t
    rw [← Nat.add_assoc,e] at u
    rw [u]; simp only [edge,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]; omega
  have eq : i+1 = D*(i/D+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
  rw [eq,node p,show (D:Int) = (i%D : Nat)+1 by omega]
  simp only [Int.mul_sub,Int.add_mul,Int.one_mul]; omega

theorem meshTrace {u x} (p : 0 < D) (h : Traces m u x) :
    Traces (D*m) (repeatMoves D u) (meshPath D x) := by
  intro c i hi
  unfold meshPath
  rw [slope p]
  exact h c (i/D) ((Nat.div_lt_iff_lt_mul p).mpr (by rwa [Nat.mul_comm]))

theorem noJump {a b : Int} (h : b-a ≠ 0 → b-a ∣ a) :
    (0 < a → 0 ≤ b) ∧ (a < 0 → b ≤ 0) := by
  by_cases e : b-a = 0
  · omega
  have d := h e
  constructor
  · intro ha
    have := Int.le_of_dvd ha (Int.neg_dvd.mpr d); omega
  intro ha
  have := Int.le_of_dvd (show 0 < -a by omega) (Int.dvd_neg.mpr d)
  omega

theorem refined (p : 0 < D) {f} (h : Divides D m f) : Refined (D*m) (subdivide D f) := by
  intro i hi
  apply noJump
  change edge (subdivide D f) i ≠ 0 → edge (subdivide D f) i ∣ _
  rw [slope p]
  intro ne
  have d := h (i/D) ((Nat.div_lt_iff_lt_mul p).mpr (by rwa [Nat.mul_comm])) ne
  exact Int.dvd_add (Int.dvd_trans d (Int.dvd_mul_right _ _)) (Int.dvd_mul_left _ _)

theorem commonMultiple (m : Nat) (f : Seq) : ∃ D, 0 < D ∧ Divides D m f := by
  induction m with
  | zero => exact ⟨1,by decide,by intro i hi; omega⟩
  | succ m ih =>
    obtain ⟨d,p,t⟩ := ih
    by_cases e : edge f m = 0
    · refine ⟨d,p,fun i hi ne => t i ?_ ne⟩
      by_cases z : i=m
      · subst i; contradiction
      omega
    refine ⟨d*(edge f m).natAbs,Nat.mul_pos p (by omega),fun i hi ne => ?_⟩
    rw [Int.natCast_mul]
    by_cases z : i=m
    · subst i; exact Int.dvd_trans Int.dvd_natAbs_self (Int.dvd_mul_left _ _)
    exact Int.dvd_trans (t i (by omega) ne) (Int.dvd_mul_right _ _)
end Motion
