import Rays
namespace Motion
variable {T : Type} [LE T] [Add T] [Zero T]

theorem assocCost (C : Measure T) (a b c : T) : (a+b)+c = a+(b+c) := by
  have h := C.shuffle a b 0 c
  rwa [C.zeroL,C.zeroR] at h

theorem appendCost (C : Measure T) (i k l : Nat) (f : Nat → T) :
    sumOf k (fun j => f (i+j)) + sumOf l (fun j => f (i+k+j)) =
      sumOf (k+l) (fun j => f (i+j)) := by
  induction k generalizing i with
  | zero => simp [sumOf,C.zeroL]
  | succ k ih =>
    rw [Nat.succ_add,sumOf,assocCost C,sumOf]
    have e := ih (i+1)
    simpa only [Nat.add_succ,Nat.succ_add] using congrArg (fun z => f (i+0) + z) e

def intervals (t : Nat → Nat) (u : Nat → Move) (i : Nat) : Block :=
  ⟨t (i+1)-t i,fun j => u (t i+j)⟩

theorem partitionCost (C : Measure T) (k : Nat) (t : Nat → Nat) (f : Nat → T)
    (inc : ∀ i, i < k → t i < t (i+1)) :
    sumOf k (fun i => sumOf (t (i+1)-t i) (fun j => f (t i+j))) =
      sumOf (t k-t 0) (fun j => f (t 0+j)) ∧ t 0 ≤ t k := by
  induction k generalizing t with
  | zero => simp [sumOf]
  | succ k ih =>
    obtain ⟨eq,le⟩ := ih (fun i => t (i+1)) (fun i h => inc (i+1) (by omega))
    have st := inc 0 (by omega)
    simp only [Nat.zero_add] at eq le st
    refine ⟨?_,by omega⟩
    rw [sumOf,eq]
    have a := appendCost C (t 0) (t 1-t 0) (t (k+1)-t 1) f
    rwa [show t 0+(t 1-t 0)=t 1 by omega,
      show t 1-t 0+(t (k+1)-t 1)=t (k+1)-t 0 by omega] at a

theorem sumInt (n : Nat) (f : Seq) : total n f = sumOf n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [total,sumOf,ih]; rfl

def sample (x : Path) (t : Nat → Nat) : Path := fun c i => x c (t i)
def Traces (m : Nat) (u : Nat → Move) (x : Path) :=
  ∀ c i, i < m → relative u c i = edge (x c) i

theorem telescope {m : Nat} {u x} (h : Traces m u x) (a d : Nat) (hi : a+d ≤ m) (c : Bool) :
    total d (fun j => u (a+j) (true,c)) - total d (fun j => u (a+j) (false,c)) =
      x c (a+d) - x c a := by
  induction d generalizing a with
  | zero => simp [total]
  | succ d ih =>
    have eq := ih (a+1) (by omega)
    have e := h c a (by omega)
    rw [total,total]
    unfold shift
    simp only [Nat.add_zero,Nat.add_succ,Nat.succ_add,relative,edge] at e eq ⊢
    omega

theorem grouped {n m : Nat} {u x} {t : Nat → Nat} (h : Traces m u x)
    (inc : ∀ i, i ≤ n → t i < t (i+1)) (last : t (n+1) = m) :
    Follows n (sample x t) (intervals t u) := by
  intro c i hi
  have le : t (i+1) ≤ m := by
    rw [← last]
    have aux (j) (lo : i+1 ≤ j) (up : j ≤ n+1) : t (i+1) ≤ t j := by
      induction j with
      | zero => omega
      | succ j ih =>
        by_cases e : j=i
        · rw [e]; omega
        have := ih (by omega) (by omega)
        have := inc j (by omega); omega
    exact aux _ (by omega) (by omega)
  have eq : t i+(t (i+1)-t i) = t (i+1) := by have := inc i hi; omega
  have w := telescope h (t i) (t (i+1)-t i) (by omega) c
  rw [eq] at w; exact w
end Motion
