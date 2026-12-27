import Pointwise
import Transfer
namespace Motion

theorem sumLinear (n : Nat) (a b : Int) (f g h : Seq) :
    total n (fun i => a*f i+b*g i+h i) = a*total n f + b*total n g + total n h := by
  induction n generalizing f g h with
  | zero => simp [total]
  | succ n ih =>
    have eq := ih (shift f) (shift g) (shift h)
    simp only [total,Int.mul_add]
    unfold shift at eq ⊢; dsimp only; rw [eq]; omega

theorem allTight (n : Nat) (f g : Seq) (h : ∀ i, i < n → f i ≤ g i)
    (e : total n f = total n g) : ∀ i, i < n → f i = g i := by
  induction n generalizing f g with
  | zero => intros; omega
  | succ n ih =>
    have lo := h 0 (by omega)
    have up (j) (hj : j < n) : shift f j ≤ shift g j := h (j+1) (by omega)
    have := total_mono n _ _ up
    rw [total,total] at e
    intro i hi
    cases i with
    | zero => omega
    | succ i => exact ih _ _ up (by omega) i (by omega)

-- In a local tangent-normal frame the midpoint is (α,β).
-- The frame vectors are (a,b)/g and (-b,a)/g.
structure Axes where
  a : Seq
  b : Seq
  g : Int

def Axes.X (l : Axes) (α β : Seq) : Seq := fun i => l.a i*α i-l.b i*β i
def Axes.Y (l : Axes) (α β : Seq) : Seq := fun i => l.b i*α i+l.a i*β i
def Axes.C (l : Axes) (p q : Int) : Seq := fun i => p*l.a i+q*l.b i
def Axes.D (l : Axes) (p q : Int) : Seq := fun i => q*l.a i-p*l.b i

def Axes.valid (l : Axes) (n : Nat) :=
  0 < l.g ∧ ∀ i, i < n → l.a i*l.a i+l.b i*l.b i = l.g*l.g

theorem projection (l : Axes) (n : Nat) (p q : Int) (α β t : Seq) :
    total n (fun i => l.C p q i*α i+l.D p q i*β i+t i) =
      p*total n (l.X α β) + q*total n (l.Y α β) + total n t := by
  rw [← sumLinear]
  apply congrArg (total n)
  funext i
  simp only [Axes.C,Axes.D,Axes.X,Axes.Y,Int.add_mul,Int.sub_mul,Int.mul_add,Int.mul_sub,Int.mul_assoc]
  omega

structure Schedule (n : Nat) (l : Axes) (r : Seq) (X Y : Int) (α β J : Seq) : Prop where
  endpointX : total n (l.X α β) = X
  endpointY : total n (l.Y α β) = Y
  times : ∀ i, i < n → 0 ≤ J i
  speedA : ∀ i, i < n → (α i+r i)*(α i+r i)+β i*β i ≤ J i*J i
  speedB : ∀ i, i < n → (α i-r i)*(α i-r i)+β i*β i ≤ J i*J i

-- p,q are components of one global dual vector with denominator k.
structure Disk (n : Nat) (l : Axes) (p q k : Int) (h : Seq) : Prop where
  axes : l.valid n
  scale : 0 < k
  unit : p*p+q*q ≤ k*k
  positive : ∀ i, i < n → 0 ≤ h i
  root : ∀ i, i < n → h i*h i+l.D p q i*l.D p q i = (k*l.g)*(k*l.g)

variable {n : Nat} {l : Axes} {p q k X Y : Int} {h r α β J : Seq}

theorem Disk.project (u : Disk n l p q k h) (i) (hi : i < n) :
    (-h i ≤ l.C p q i ∧ l.C p q i ≤ h i) ∧
    (p*p+q*q < k*k → -h i < l.C p q i ∧ l.C p q i < h i) := by
  have eq := lagrange p q (l.a i) (l.b i)
  rw [u.axes.2 i hi,show p*l.b i-q*l.a i = -(l.D p q i) by unfold Axes.D; omega,
    Int.neg_mul,Int.mul_neg,Int.neg_neg] at eq
  have e : l.C p q i*l.C p q i+l.D p q i*l.D p q i = (p*p+q*q)*(l.g*l.g) := eq
  have hp := u.positive i hi
  have z := u.root i hi
  rw [show k*l.g*(k*l.g) = k*k*(l.g*l.g) by ac_rfl] at z
  have g := Int.mul_pos u.axes.1 u.axes.1
  have w := Int.mul_le_mul_of_nonneg_right u.unit (Int.le_of_lt g)
  have le : l.C p q i*l.C p q i ≤ h i*h i := by omega
  have hi' := compareSquares hp le
  have lo := compareSquares (v:=-l.C p q i) hp (by rw [Int.neg_mul,Int.mul_neg,Int.neg_neg]; exact le)
  refine ⟨by omega,fun t => ?_⟩
  have := Int.mul_lt_mul_of_pos_right t g
  have ne : l.C p q i ≠ h i := by intro a; rw [a] at e; omega
  have ne' : l.C p q i ≠ -h i := by
    intro a; rw [a,Int.neg_mul,Int.mul_neg,Int.neg_neg] at e; omega
  omega

theorem Disk.frame (u : Disk n l p q k h) (half : ∀ i, i < n → 0 ≤ r i)
    (t : Schedule n l r X Y α β J) (i) (hi : i < n) :
    Frame (α i) (β i) (r i) (J i) (l.C p q i) (l.D p q i) (h i) (k*l.g) :=
  ⟨half i hi,t.times i hi,Int.mul_pos u.scale u.axes.1,u.root i hi,(u.project i hi).1,
    t.speedA i hi,t.speedB i hi⟩

def dualValue (n : Nat) (p q X Y : Int) (h r : Seq) := p*X+q*Y+total n (fun i => h i*r i)

theorem makespanBound (u : Disk n l p q k h) (half : ∀ i, i < n → 0 ≤ r i)
    (t : Schedule n l r X Y α β J) :
    dualValue n p q X Y h r ≤ k*l.g*total n J ∧
    (p*p+q*q < k*k → dualValue n p q X Y h r = k*l.g*total n J →
      ∀ i, i < n → α i = 0 ∧ h i*β i = l.D p q i*r i) := by
  have bound (i) (hi : i < n) := (pointwise (u.frame half t i hi)).1
  let a : Seq := fun i => l.C p q i*α i + l.D p q i*β i + h i*r i
  have va : total n a = dualValue n p q X Y h r := by
    rw [← t.endpointX,← t.endpointY]; exact projection l n p q α β (fun i => h i*r i)
  rw [← va,← total_scale]
  refine ⟨total_mono n a _ bound,fun z e i hi => ?_⟩
  have hp := (u.project i hi).2 z
  exact (pointwise (u.frame half t i hi)).2 hp.1 hp.2 (allTight n a _ bound e i hi)
end Motion
