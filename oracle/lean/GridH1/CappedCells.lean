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

/-- A finite-scale test giving at most ηT cells. The parameters K
and D can be chosen separately for the arithmetic cutoff and loss. -/
theorem capped_cells_le (fit : GridFit f X G P) (hf : PosDens f g lam)
    (hg : 0 < G) (cap : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M)
    (hc : OracleCount.Calm g a A B O) (ha : a ≠ 0) (hA : 0 ≤ A) (hB : B < 1)
    (hv : 0 < ν) (hh : 64 ≤ H) (hk : 0 ≤ K) (hb : 0 < B₀) (hbT : B₀ ≤ T)
    (hc₀ : 0 ≤ c) (depth : (2:ℝ)^N ≤ T)
    (hn : (n:ℝ) = T^3) (cheap : n * lossOf f X P ≤ D*T)
    (var : 24*(∫ t in (0:ℝ)..1, |g t|) ≤ η*B₀)
    (err : 16*M*D ≤ η*B₀^2) (arith : 2*cappedArithmetic M a c B₀ K T ν H ≤ η*H)
    (sites : ∀ i ∈ S, CappedSite X P G A B O c T ν K H i) :
    ((S.image fun i : ℕ => cellOf N (prim f ((i:ℝ)/G))).card:ℝ) ≤ η*T := by
  refine (capped_cells fit hf hg cap hc ha hA hB hv hh hk hb hbT hc₀ depth sites).trans ?_
  have hm := (hf.nonneg 0).trans (cap 0 ⟨le_rfl,zero_le_one⟩)
  have ht := hb.trans_le hbT
  have hH : 0 < H := by linarith
  have h₁ : 6*(∫ t in (0:ℝ)..1, |g t|)*T/B₀ ≤ η*T/4 := by
    rw [div_le_iff₀ hb]
    linarith only [mul_le_mul_of_nonneg_right var ht.le]
  have h₂ : 4*M*T^3*lossOf f X P/B₀^2 ≤ η*T/4 := by
    rw [hn] at cheap
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right err ht.le,mul_le_mul_of_nonneg_left cheap hm]
  have h₃ : cappedArithmetic M a c B₀ K T ν H * (T/H) ≤ η*T/2 := by
    rw [← mul_div_assoc,div_le_iff₀ hH]
    linarith only [mul_le_mul_of_nonneg_right arith ht.le]
  unfold cappedCellCost
  linarith only [h₁,h₂,h₃]

/-- Once the density, slope, witness radius coefficient, arithmetic
cutoff and loss budget are fixed, T large and H large compared with
one plus the logarithm of the denominator cutoff suffice uniformly.
The thresholds precede the sample, fit, grid and selected sites. -/
theorem capped_cells_sparse (hf : PosDens f g lam)
    (cap : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M)
    (hc : OracleCount.Calm g a A B O) (ha : a ≠ 0) (hA : 0 ≤ A) (hB : B < 1)
    (hk : 0 ≤ K) (hc₀ : 0 ≤ c) (D : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 64 ≤ C ∧ ∀ {n G N : ℕ} {X : Fin n → ℝ} {P : Bins}
      {T ν H : ℝ} {S : Finset ℕ}, GridFit f X G P → 0 < G →
      C ≤ T → (n:ℝ) = T^3 → (2:ℝ)^N ≤ T → 0 < ν →
      C*(1+log (⌊√(K*T/H/ν)⌋₊:ℝ)) ≤ H → n*lossOf f X P ≤ D*T →
      (∀ i ∈ S, CappedSite X P G A B O c T ν K H i) →
      ((S.image fun i : ℕ => cellOf N (prim f ((i:ℝ)/G))).card:ℝ) ≤ η*T := by
  let V := ∫ t in (0:ℝ)..1, |g t|
  let B₀ := max 64 (max (24*V/η) (16*M*D/η))
  let U := (M*(c+4*B₀/|a|)+2)*K
  let W := 128*M/|a|
  let C := max B₀ (4*(M+1)*(U+W)/η)
  have hm := (hf.nonneg 0).trans (cap 0 ⟨le_rfl,zero_le_one⟩)
  have blo : 64 ≤ B₀ := le_max_left _ _
  have bpos : 0 < B₀ := by linarith
  have bc : B₀ ≤ C := le_max_left _ _
  have var : 24*V ≤ η*B₀ := by
    rw [mul_comm η,← div_le_iff₀ hη]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have err : 16*M*D ≤ η*B₀^2 := by
    rw [mul_comm η,← div_le_iff₀ hη]
    have h : 16*M*D/η ≤ B₀ := (le_max_right _ _).trans (le_max_right _ _)
    exact h.trans (by nlinarith)
  refine ⟨C,blo.trans bc,?_⟩
  intro n G N X P T ν H S fit hg ht hn depth hv large cheap sites
  let R := ⌊√(K*T/H/ν)⌋₊
  have hR : 0 ≤ log R := log_natCast_nonneg R
  have cp : 0 < C := bpos.trans_le bc
  have hh : 64 ≤ H := (blo.trans bc).trans
    ((le_mul_of_one_le_right cp.le (by linarith only [hR])).trans large)
  refine capped_cells_le fit hf hg cap hc ha hA hB hv hh hk bpos
    (bc.trans ht) hc₀ depth hn cheap var err ?_ sites
  have hC : 4*(M+1)*(U+W) ≤ η*C := by
    rw [mul_comm η,← div_le_iff₀ hη]
    exact le_max_right _ _
  have hU : 0 ≤ U := by unfold U; positivity
  have h := mul_le_mul_of_nonneg_right hC (show 0 ≤ 1+log R by positivity)
  change 2*(2*(M+1)*(U+W*(1+log R))) ≤ η*H
  change C*(1+log R) ≤ H at large
  linarith only [h,mul_le_mul_of_nonneg_left large hη.le,
    mul_nonneg (mul_nonneg (show 0 ≤ M+1 by positivity) hU) hR]

/-- For the actual rate n/G with G ≤ n² the threshold can use log n.
No H-dependent expression remains on the lower-bound side. -/
theorem capped_cells_log (hf : PosDens f g lam)
    (cap : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M)
    (hc : OracleCount.Calm g a A B O) (ha : a ≠ 0) (hA : 0 ≤ A) (hB : B < 1)
    (hk : 0 ≤ K) (hc₀ : 0 ≤ c) (D : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 64 ≤ C ∧ ∀ {n G N : ℕ} {X : Fin n → ℝ} {P : Bins}
      {T H : ℝ} {S : Finset ℕ}, GridFit f X G P → 0 < G → G ≤ n^2 →
      C ≤ T → (n:ℝ) = T^3 → (2:ℝ)^N ≤ T →
      C*(1+log n) ≤ H → n*lossOf f X P ≤ D*T →
      (∀ i ∈ S, CappedSite X P G A B O c T ((n:ℝ)/G) K H i) →
      ((S.image fun i : ℕ => cellOf N (prim f ((i:ℝ)/G))).card:ℝ) ≤ η*T := by
  obtain ⟨C,hC,key⟩ := capped_cells_sparse hf cap hc ha hA hB hk hc₀ D hη
  let L := max C K
  have cl : C ≤ L := le_max_left _ _
  refine ⟨L,hC.trans cl,?_⟩
  intro n G N X P T H S fit hg upper ht hn depth large cheap sites
  have hp : 0 < C := by linarith
  have lp := hp.trans_le cl
  have t1 : 1 ≤ T := by linarith
  have tp := lp.trans_le ht
  have np : 0 < (n:ℝ) := by rw [hn]; positivity
  have nl := log_natCast_nonneg n
  have lh : L ≤ H := (le_mul_of_one_le_right lp.le (by linarith only [nl])).trans large
  have hH := lp.trans_le lh
  let ν := (n:ℝ)/G
  have hv : 0 < ν := by unfold ν; positivity
  refine key fit hg (cl.trans ht) hn depth hv ?_ cheap sites
  have tn : T ≤ (n:ℝ) := by
    rw [hn]
    simpa using pow_le_pow_right₀ t1 (by decide : 1 ≤ 3)
  have bound : K*T/H/ν ≤ (n:ℝ)^2 := by
    calc
      _ ≤ H*(n:ℝ)/H/ν := by
        have kh : K ≤ H := (le_max_right _ _).trans lh
        gcongr
      _ = (G:ℝ) := by unfold ν; field_simp
      _ ≤ _ := by exact_mod_cast upper
  let R := ⌊√(K*T/H/ν)⌋₊
  have rn : (R:ℝ) ≤ n := (Nat.floor_le (by positivity)).trans ((sqrt_le_iff).mpr ⟨np.le,bound⟩)
  have hlog : log R ≤ log n := by
    rcases Nat.eq_zero_or_pos R with e|e
    · simpa [e] using nl
    exact log_le_log (by positivity) rn
  change C*(1+log R) ≤ H
  exact (mul_le_mul cl (add_le_add le_rfl hlog)
    (by have := log_natCast_nonneg R; positivity) lp.le).trans large

end OracleCount.GridH1
