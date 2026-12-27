import Intervals
namespace Motion

-- The forbidden interior is described by strict inequalities n·x < d.
-- The viewpoint is the origin and every defining bound is positive.
abbrev Walls := Point → Int → Prop
def OpenSide (W : Walls) (y : Point) := ∃ p d, W p d ∧ d ≤ dot p y
def SafeEdges (W : Walls) (m : Nat) (x : Path) :=
  ∀ i, i < m → ∃ p d, W p d ∧ d ≤ dot p (vertex x i) ∧ d ≤ dot p (vertex x (i+1))

structure Route (W : Walls) (m : Nat) (x : Path) (n : Nat) (s : Int) (v : Path) : Prop where
  polygon : Polygon n (-s) center v
  order : Fan n s v
  start : ∀ c, x c 0 = v c 0
  finish : ∀ c, x c m = v c (n+1)
  contact : ∀ i, i < n → ∀ p d, W p d → dot p (vertex v (i+1)) ≤ d
  safe : SafeEdges W (n+1) v

def Lifted (W : Walls) (m : Nat) (u : Nat → Move) (n : Nat) (v : Path) :=
  SafeEdges W (n+1) v ∧
  ∃ K : Int, ∃ w : Nat → Move, 0 < K ∧
    (∀ c i, i ≤ n → relative w c i = K * edge (v c) i) ∧
    (∀ t, total (n+1) (fun i => w i t) = K * total m (fun i => u i t)) ∧
    (∀ {T : Type} [LE T] [Add T] [Zero T] (C : Measure T) (F : Move → T), Gauge C F →
      sumOf (n+1) (fun i => F (w i)) ≤ C.mul K (sumOf m (fun i => F (u i))))

variable {m n : Nat} {v x : Path} {u : Nat → Move} {W : Walls}

theorem regroup {t : Nat → Nat} (st : t 0 = 0) (fin : t (n+1) = m)
    (inc : ∀ i, i ≤ n → t i < t (i+1)) (sf : SafeEdges W (n+1) v)
    (tr : Transfers n v (intervals t u)) : Lifted W m u n v := by
  obtain ⟨K,w,hk,edges,net,cost⟩ := tr
  have parts {T : Type} [LE T] [Add T] [Zero T] (C : Measure T) (f : Nat → T) :
      sumOf (n+1) (fun i => sumOf (t (i+1)-t i) (fun j => f (t i+j))) = sumOf m f := by
    have h := (partitionCost C (n+1) t f (fun i hi => inc i (by omega))).1
    simpa only [st,fin,Nat.sub_zero,Nat.zero_add] using h
  refine ⟨sf,K,w,hk,edges,?_,?_⟩
  · intro a
    rw [net]
    simp only [Block.net,intervals,sumInt]
    rw [parts intMeasure (fun j => u j a)]
  intro T _ _ _ C F hf
  have h := cost C F hf
  simp only [Block.cost,intervals] at h
  rwa [parts C (fun i => F (u i))] at h

theorem followsSide {s : Int} {a b : Nat}
    (positive : ∀ p d, W p d → 0 < d) (safe : ∀ j, j ≤ m → OpenSide W (vertex x j))
    (h : Passage m x s a b) (trace : Traces m u x)
    (r : Route W m x n s v) (mesh : SplitAt m x n s v) : Lifted W m u n v := by
  obtain ⟨t,st,fin,inc,hits⟩ := ordered h r.order mesh
  have g : Samples n center v (sample x t) := by
    refine ⟨fun c => by unfold sample; rw [st,r.start],fun c => by unfold sample; rw [fin,r.finish],
      hits,fun i hi => ?_⟩
    have le := (partitionCost intMeasure (n-i) (fun j => t (i+1+j)) (fun _ => 0)
      (fun j hj => inc (i+1+j) (by omega))).2
    rw [show i+1+(n-i)=n+1 by omega,fin,Nat.add_zero] at le
    obtain ⟨p,d,w,e⟩ := safe _ le
    exact ⟨p,d,by simpa [dot,center] using positive p d w,r.contact i hi p d w,e⟩
  exact regroup st fin inc r.safe (reduction r.polygon g (grouped trace inc fin))

theorem polyline {k : Nat} {z : Path}
    (positive : ∀ p d, W p d → 0 < d)
    (safe : ∀ j, j ≤ m → OpenSide W (vertex x j))
    (h : Across m x) (trace : Traces m u x)
    (upper : Route W m x n 1 v) (lower : Route W m x k (-1) z)
    (top : SplitAt m x n 1 v) (bottom : SplitAt m x k (-1) z) :
    Lifted W m u n v ∨ Lifted W m u k z := by
  obtain ⟨a,b,p|p⟩ := passage h
  · exact .inl (followsSide positive safe p trace upper top)
  exact .inr (followsSide positive safe p trace lower bottom)

end Motion
