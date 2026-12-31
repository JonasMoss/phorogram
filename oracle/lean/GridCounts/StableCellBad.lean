module
public import GridCounts.StableCellLimit
public import GridCounts.StableCellDense
public import GridCounts.StableCellChain
public import GridCounts.StableCellNoise
import Mathlib.Tactic

/-! # Five exceptional tests on a cell and its successor

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Check oscillations and repeated visits in both cells and a chain of
similar heights in the successor. Each test gets one fifth of the
exceptional probability budget.
-/

open Real MeasureTheory Filter Finset
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def cellBad (u D r b : ℝ) (n P m : ℕ) (W : ℝ → ℝ) (i : ℕ) : Prop :=
  let L := n*D
  let a := i*L
  let H := (2*r+1)*√D
  cellNoise u a D r n W ∨ cellDense a D H n P W ∨
    cellNoise u (a+L) D r n W ∨ cellDense (a+L) D H n P W ∨ cellChain u (a+L) b m W

private def cellBound (u : ℝ) (k : ℕ) (L q V : ℝ) (f : (ℝ → ℝ) → ℕ → Prop) : Prop :=
  ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
    ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath p) x j →
      (((occupiedCells L x j).filter (f (linePath p))).card:ℝ) ≤ V

private theorem cellBound.or {u L q q' V V' : ℝ} {k : ℕ} {f g : (ℝ → ℝ) → ℕ → Prop}
    (hf : cellBound u k L q V f) (hg : cellBound u k L q' V' g) :
    cellBound u k L (q+q') (V+V') (fun W i => f W i ∨ g W i) := by
  obtain ⟨E,hE,he⟩ := hf
  obtain ⟨F,hF,hf⟩ := hg
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans (add_le_add hE hF),?_⟩
  intro p hp x j hx
  have h₁ := he p (fun h => hp (Or.inl h)) hx
  have h₂ := hf p (fun h => hp (Or.inr h)) hx
  refine le_trans ?_ (add_le_add h₁ h₂)
  rw [← Nat.cast_add,Nat.cast_le]
  refine le_trans ?_ (card_union_le _ _)
  rw [← filter_or]
  exact (congrArg card (filter_congr_decidable _ _ _)).le

theorem stable_cell_bad {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q) :
    ∃ K > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u →
      (k:ℝ)*u ≤ R → ∀ {D r b z : ℝ} {n P m J : ℕ}, 0 < D → 0 < r → 0 < b → 0 < z →
      0 < n → n*D = m*(65537*b) → n*D*2^(2*J) ≤ 1 → 3*(2*J+2) ≤ m →
      n*(2*exp (1-r)) ≤ (1/8:ℝ)^(2*J+2) → z*(8*(2*r+1)*√n) ≤ 1 →
      2*n ≤ (1/8:ℝ)^(2*J+2)*(1+z)^P →
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
        ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath p) x j →
          (((occupiedCells (n*D) x j).filter (cellBad u D r b n P m (linePath p))).card:ℝ) ≤
            5*K/(2^J*√(n*D)) := by
  obtain ⟨K,hK,hsel⟩ := stable_cell_select hR (show 0 < q/5 by positivity)
  refine ⟨K,hK,?_⟩
  filter_upwards [hsel,self_mem_nhdsWithin] with u hsel hu
  change 0 < u at hu
  intro k hk hl hr D r b z n P m J hD hr' hb hz hn hL hJ hm hn' hz' hp
  let L := n*D
  let V := K/(2^J*√L)
  let H := (2*r+1)*√D
  have sel (a : ℝ) (Q : ℝ → (ℝ → ℝ) → Prop)
      (hQ : cellSmall a L J (fun i => {W | Q (a+i*L) W}))
      (he : ∀ t p, Q t (slopeTrace t (t+L) p) ↔ Q t (linePath p)) :
      cellBound u k L (q/5) V (fun W i => Q (a+i*L) W) := by
    obtain ⟨E,hE,h⟩ := hsel k hk hl hr L (by unfold L; positivity) J hJ a _ hQ
    refine ⟨E,hE,?_⟩
    intro p h' x j hx
    refine h p h' hx _ (filter_subset _ _) ?_
    intro i hi
    change Q (a+i*L) (slopeTrace (a+i*L) (a+((i:ℝ)+1)*L) p)
    rw [show a+((i:ℝ)+1)*L = a+i*L+L by ring,he]
    exact (mem_filter.mp hi).2
  have hnoise (a) := sel a (fun t W => cellNoise u t D r n W)
    (cellNoise_small hu hD hn' a) (fun _ p => cellNoise_trace hD p)
  have hs : z*(8*H*√n) ≤ √D := by
    unfold H
    convert mul_le_mul_of_nonneg_right hz' (sqrt_nonneg D) using 1 <;> ring
  have hdense (a) := sel a (fun t W => cellDense t D H n P W)
    (cellDense_small hD (by unfold H; positivity) hz.le hs hp a)
    (fun _ p => cellDense_trace hD p)
  have hchain : cellBound u k L (q/5) V (fun W i => cellChain u (L+i*L) b m W) := by
    refine sel L (fun t W => cellChain u t b m W) ?_ ?_
    · unfold L
      rw [hL]
      exact cellChain_small hu hb hm _
    · intro t p
      unfold L
      rw [hL]
      exact cellChain_trace hb p
  obtain ⟨E,hE,he⟩ := (hnoise 0).or ((hdense 0).or ((hnoise L).or ((hdense L).or hchain)))
  refine ⟨E,hE.trans_eq (by ring),?_⟩
  intro p h x j hx
  have hw := he p h hx
  simp only [zero_add,add_comm L (_*L)] at hw
  convert hw using 1
  · exact congrArg (fun s : Finset ℕ => (s.card:ℝ)) (filter_congr fun _ _ => Iff.rfl)
  unfold V L
  ring

end OracleCount.GridCone
