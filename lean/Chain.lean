import Std

namespace Motion
/-- One internal vertex contributes α to the edge on its left and β to
    the one on its right, in units of 1/s. -/
abbrev Link := Nat × Nat
abbrev Seq := Nat → Int
def shift (d : Seq) : Seq := fun i => d (i+1)
def times (k : Int) (d : Seq) : Seq := fun i => k * d i
def credit (d : Seq) (c : Int) : Seq
  | 0 => d 0 + c
  | i+1 => d (i+1)
def front (v : Int) (d : Seq) : Seq
  | 0 => v
  | i+1 => d i

/-- Tridiagonal equations of the straightening lemma, one scalar
    coordinate at a time. Only positions 0 through l.length are used.
    Initially f=1 and u=s. In a tail system, f scales every link and
    every column sum except the first column sum u. -/
def System (s f u : Int) (l : List Link) (x d : Seq) : Prop :=
  match l with
  | [] => u*x 0 = d 0
  | (a,b)::ls =>
    (u + f*a)*x 0 = d 0 + (f*b)*x 1 ∧
    System s f (f*s + f*b) ls (shift x) (credit (shift d) (f*a*x 0))

theorem shift_credit (d : Seq) (c : Int) : shift (credit d c) = shift d := rfl
theorem shift_times (k : Int) (d : Seq) : shift (times k d) = times k (shift d) := rfl
theorem times_credit (k : Int) (d : Seq) (c : Int) :
    times k (credit d c) = credit (times k d) (k*c) := by
  funext i
  cases i <;> simp [times, credit, Int.mul_add]

/-- Shifting the first diagonal entry is absorbed by a first-row credit. -/
theorem bump {s f u : Int} {l : List Link} {x d : Seq} (c : Int)
    (h : System s f u l x d) :
    System s f (u+c) l x (credit d (c*x 0)) := by
  cases l with
  | nil => simp only [System,credit,Int.add_mul] at *; rw [h]
  | cons p l =>
    obtain ⟨a,b⟩ := p
    simp only [System,credit,shift_credit,Int.add_mul] at *
    exact ⟨by have := h.1; omega,h.2⟩

/-- Multiply all coefficients and right-hand sides together. -/
theorem scale_system {s f u : Int} {l : List Link} {x d : Seq} (k : Int)
    (h : System s f u l x d) :
    System s (k*f) (k*u) l x (times k d) := by
  induction l generalizing u x d with
  | nil =>
    change u * x 0 = d 0 at h
    change k*u*x 0 = k*d 0
    rw [Int.mul_assoc,h]
  | cons p l ih =>
    obtain ⟨a,b⟩ := p
    rw [System] at h ⊢
    constructor
    · change (k*u + k*f*a)*x 0 = k*d 0 + k*f*b*x 1
      rw [Int.mul_assoc k f, ← Int.mul_add, Int.mul_assoc k, h.1,
        Int.mul_add, Int.mul_assoc k f, Int.mul_assoc k]
    · have ht := ih h.2
      rw [times_credit, Int.mul_add] at ht
      simp only [shift_times,Int.mul_assoc] at ht ⊢
      exact ht

/-- Forward elimination of the leftmost row. D = u+A is positive.
    The determinant update to the first column sum is D f s + u B. -/
theorem eliminate {s f u A B : Int} {l : List Link} {x d : Seq}
    (h0 : (u+A)*x 0 = d 0 + B*x 1)
    (ht : System s f (f*s+B) l (shift x) (credit (shift d) (A*x 0))) :
    System s ((u+A)*f) ((u+A)*(f*s)+u*B) l (shift x)
      (credit (times (u+A) (shift d)) (A*d 0)) := by
  have h := bump (-(A*B)) (scale_system (u+A) ht)
  have e : (u+A)*(f*s+B) + -(A*B) = (u+A)*(f*s)+u*B := by
    rw [Int.mul_add, Int.add_mul u A B]
    omega
  have ee : (u+A)*(A*x 0) + -(A*B)*shift x 0 = A*d 0 := by
    have t : (u+A)*(A*x 0) = A*((u+A)*x 0) := by ac_rfl
    change (u+A)*(A*x 0) + -(A*B)*x 1 = A*d 0
    rw [t,h0,Int.mul_add,Int.neg_mul,Int.mul_assoc A B]
    omega
  have twice (r : Seq) (i j : Int) :
      credit (credit r i) j = credit r (i+j) := by
    funext k
    cases k <;> simp [credit,Int.add_assoc]
  rw [e,times_credit,twice,ee] at h
  exact h

end Motion
