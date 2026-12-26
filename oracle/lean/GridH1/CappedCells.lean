module
public import GridH1.BadHeightCells
public import GridH1.SmallDenom

/-! The exceptional small denominators of the capped first row.
The sites may be selected after observing the sample and the fit. -/
open Set Real MeasureTheory
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk

variable {f g : ℝ → ℝ} {n G N : ℕ} {X : Fin n → ℝ} {P : Bins}
  {lam M T B₀ A B a c ν H K D η : ℝ} {O : Set ℝ} {S : Finset ℕ}

/-- A site with a nearby witness and an unreduced small-denominator
certificate for the fitted bin rate u. -/
def CappedSite (X : Fin n → ℝ) (P : Bins) (G : ℕ) (A B : ℝ) (O : Set ℝ)
    (c T ν K H : ℝ) (i : ℕ) : Prop :=
  let x := (i:ℝ)/G
  x ∈ Icc A B ∧ (∃ y ∈ Icc A B, y ∉ O ∧ |y-x| ≤ c/T) ∧
    ∃ (u : ℝ) (r p : ℕ), u/ν = histogram X P x ∧
      1 ≤ r ∧ 1 ≤ p ∧ ν*(r:ℝ)^2 ≤ K*T/H ∧ |u*r-p| ≤ 32/(r*H)

/-- The numerator of the good-cell bound after factoring out T/H. -/
def cappedArithmetic (M a c B₀ K T ν H : ℝ) :=
  2*(M+1)*((M*(c+4*B₀/|a|)+2)*K +
    128*M/|a| * (1+log (⌊√(K*T/H/ν)⌋₊:ℝ)))

/-- Total deterministic cost in probability cells. -/
def cappedCellCost (g : ℝ → ℝ) (M a c B₀ K T ν H loss : ℝ) :=
  6*(∫ t in (0:ℝ)..1, |g t|)*T/B₀ + 4*M*T^3*loss/B₀^2 +
    cappedArithmetic M a c B₀ K T ν H * (T/H)

/-- No height approximation or upper bound is required of the selected
sites. On good sites the bound M+1 follows from B₀ ≤ T. -/
theorem capped_cells (fit : GridFit f X G P) (hf : PosDens f g lam)
    (hg : 0 < G) (cap : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M)
    (hc : OracleCount.Calm g a A B O) (ha : a ≠ 0) (hA : 0 ≤ A) (hB : B < 1)
    (hv : 0 < ν) (hh : 64 ≤ H) (hk : 0 ≤ K) (hb : 0 < B₀) (hbT : B₀ ≤ T)
    (hc₀ : 0 ≤ c) (depth : (2:ℝ)^N ≤ T)
    (sites : ∀ i ∈ S, CappedSite X P G A B O c T ν K H i) :
    ((S.image fun i : ℕ => cellOf N (prim f ((i:ℝ)/G))).card:ℝ) ≤
      cappedCellCost g M a c B₀ K T ν H (lossOf f X P) := by
  let err (i : ℕ) := |histogram X P ((i:ℝ)/G) - f ((i:ℝ)/G)|
  let U := S.filter fun i => B₀/T ≤ err i
  let W := S.filter fun i => err i ≤ B₀/T
  let idx (i : ℕ) := cellOf N (prim f ((i:ℝ)/G))
  have sub : S.image idx ⊆ U.image idx ∪ W.image idx := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
    rcases le_total (B₀/T) (err i) with h|h
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,h⟩,rfl⟩)
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,h⟩,rfl⟩)
  have cnt := Nat.cast_le (α := ℝ) |>.mpr
    ((Finset.card_le_card sub).trans (Finset.card_union_le _ _))
  rw [Nat.cast_add] at cnt
  have hm := (hf.nonneg 0).trans (cap 0 ⟨le_rfl,zero_le_one⟩)
  have localBound := fun x (hx : x ∈ Icc A B) => cap x ⟨hA.trans hx.1,hx.2.trans hB.le⟩
  refine cnt.trans (add_le_add (bad_height_site_cells fit hf hg cap hb depth U ?_)
    (small_denom_cells (S := W) (G := G) hf.toDens hc ha hm localBound hv hh hk hb.le hc₀ depth ?_))
  · intro i hi
    obtain ⟨hs,bad⟩ := Finset.mem_filter.mp hi
    have loc := (sites i hs).1
    exact ⟨⟨hA.trans loc.1,loc.2.trans_lt hB⟩,bad⟩
  · intro i hi
    obtain ⟨hs,good⟩ := Finset.mem_filter.mp hi
    obtain ⟨loc,near,u,r,p,eq,hr,hp,cut,close⟩ := sites i hs
    have small : |u/ν - f ((i:ℝ)/G)| ≤ B₀/T := by rw [eq]; exact good
    have ht := hb.trans_le hbT
    have hu : u/ν ≤ M+1 := by
      linarith only [localBound _ loc,(abs_le.mp small).2,(div_le_one ht).mpr hbT]
    exact ⟨loc,near,u,r,p,hu,small,hr,hp,cut,close⟩
