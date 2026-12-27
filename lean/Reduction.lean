import Polygon
namespace Motion
variable {n : Nat} {sign : Int} {o : Point} {v x : Path}

-- Straightening lemma, with one matrix for the two coordinates.
theorem polygonMatrix (h : Polygon n sign o v) (g : Samples n o v x) :
    ∃ K P, Stochastic n K P ∧
      (∀ j, j ≤ n → (∀ i, i ≤ n → 0 ≤ P (basis j) i) ∧ total (n+1) (P (basis j)) = K) ∧
      ∀ c i, i ≤ n → P (edge (x c)) i = K * edge (v c) i := by
  obtain ⟨D,l,hd,len,r⟩ := links h g
  have eq (c) : System D 1 D l (edge (v c)) (times D (edge (x c))) := by
    have z := differences D l (v c) (x c) (edge (x c)) (by rw [len]; exact g.last c)
      (r c) (fun _ _ => rfl) 0
    have no (d : Seq) : credit d 0 = d := by funext i; cases i <;> simp [credit]
    simpa only [g.first,Int.sub_self,Int.mul_zero,Int.zero_mul,Int.add_zero,no] using z
  obtain ⟨K,P,ok,restore⟩ := straighten D hd l
  rw [len] at ok restore
  exact ⟨K,P,ok,columns ok,fun c => restore _ _ (eq c)⟩

-- Each interval between successive crossings may contain any finite
-- number of paired displacements. Include zero length pauses.
structure Block where
  count : Nat
  moves : Nat → Move

def Block.net (b : Block) : Move := fun t => total b.count (fun i => b.moves i t)

def Block.cost {T} [Add T] [Zero T] (b : Block) (F : Move → T) :=
  sumOf b.count (fun i => F (b.moves i))

theorem groupBound {T} [LE T] [Add T] [Zero T] (C : Measure T) (F : Move → T)
    (h : Gauge C F) (b : Block) : F b.net ≤ b.cost F := by
  obtain ⟨m,u⟩ := b
  induction m generalizing u with
  | zero =>
    have z := h.hom 0 (Int.le_refl _) (fun _ => 0)
    simp only [Int.zero_mul,C.zeroMul] at z
    change F (fun _ => 0) ≤ 0
    rw [z]; exact C.refl _
  | succ m ih =>
    exact C.trans (h.sub (u 0) (Block.net ⟨m,fun i => u (i+1)⟩))
      (C.mono (C.refl _) (ih (fun i => u (i+1))))

def Follows (n : Nat) (x : Path) (b : Nat → Block) :=
  ∀ c i, i ≤ n → relative (fun j => (b j).net) c i = edge (x c) i

def Transfers (n : Nat) (v : Path) (b : Nat → Block) :=
  ∃ K : Int, ∃ w : Nat → Move, 0 < K ∧
    (∀ c i, i ≤ n → relative w c i = K * edge (v c) i) ∧
    (∀ t, total (n+1) (fun i => w i t) =
          K * total (n+1) (fun i => (b i).net t)) ∧
    (∀ {T : Type} [LE T] [Add T] [Zero T] (C : Measure T) (F : Move → T), Gauge C F →
      sumOf (n+1) (fun i => F (w i)) ≤
        C.mul K (sumOf (n+1) (fun i => (b i).cost F)))

theorem rowCongr {p : Seq → Int} (ok : Positive n p) {a b : Seq}
    (h : ∀ j, j ≤ n → a j = b j) : p a = p b := by
  induction ok with
  | get i hi => exact h i hi
  | add _ _ l r => simp only [l,r]
  | scale _ _ _ ih => simp only [ih]

theorem reduction (h : Polygon n sign o v) (g : Samples n o v x)
    {b : Nat → Block} (input : Follows n x b) : Transfers n v b := by
  obtain ⟨K,P,ok,_,recover⟩ := polygonMatrix h g
  let u := fun i => (b i).net
  refine ⟨K,lift P u,ok.pos,?_,fun t => ok.sum (fun i => u i t),?_⟩
  · intro c i hi
    rw [← recover c i hi,← rowCongr (ok.rows i hi) (input c)]
    exact ((ok.rows i hi).diff (fun j => u j (true,c)) (fun j => u j (false,c))).symm
  intro T _ _ _ C F hf
  exact C.trans (costBound C ok F hf u)
    (C.scale _ (Int.le_of_lt ok.pos) (sumMono C _ _ _ (fun i _ => groupBound C F hf (b i))))

-- Clear chord, including coincident endpoints. There is only one
-- output pair and no restriction on the motion inside its block.
theorem clearChord (v : Path) (b : Nat → Block) (input : Follows 0 v b) : Transfers 0 v b := by
  refine ⟨1,fun i => (b i).net,by decide,?_,by simp,?_⟩
  · simpa only [Int.one_mul] using input
  intro T _ _ _ C F hf
  simp only [sumOf,C.zeroR,C.oneMul]
  exact groupBound C F hf (b 0)

end Motion
