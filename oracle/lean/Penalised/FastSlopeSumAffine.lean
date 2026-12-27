module
public import Penalised.FastSlopeSumResponse
import Mathlib.Tactic

/-! A common empirical tangent for all long-bin fits on a tile.
See oracle/notes/response-profile.md, From regular tiles to the proposed price. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumAffine
open Real Set ShapeReplace ShapeSplit MarkedPieces SlopeSumEnvelope SlopeSumBounds PressureValue
open scoped Classical

variable {n k : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B D S : Bins} {e : ℝ × ℝ}
  {α γ w h L p v x y z l U m b K M T J : ℝ}

private theorem fit (he : e.1 < e.2) (ha : 0 ≤ α) (hp : 0 ≤ p) (hm : 0 < m)
    (hk : ∀ z ∈ Icc m b, z^(α-1) ≤ K) (hz : z ∈ Icc m b)
    (hy : sampleHeight Y e.1 e.2 ∈ Icc m b) :
    -(p*b^α) ≤ criterion α p Y {e} - tangent α z Y e.1 e.2 ∧
    criterion α p Y {e} - tangent α z Y e.1 e.2 ≤
      K*((n:ℝ)*(e.2-e.1)*(sampleHeight Y e.1 e.2-z)^2) := by
  have hw := sub_pos.mpr he
  constructor
  · have hc := curvature_pos α hm (hz.1.trans hz.2)
    have h₀ : 0 ≤ (n:ℝ)*curvature α m b*((e.2-e.1)*(sampleHeight Y e.1 e.2-z)^2) :=
      by positivity
    linarith only [h₀,single_lower ha hp hm he hz hy]
  have ht := single_upper hp he α Y
  have hu := mul_le_mul_of_nonneg_left (power_quadratic ha hm hk hy hz)
    (show 0 ≤ (n:ℝ)*(e.2-e.1) by positivity)
  have heq : sampleMass Y e.1 e.2 = (e.2-e.1)*sampleHeight Y e.1 e.2 :=
    (mul_div_cancel₀ _ hw.ne').symm
  unfold tangent at ht ⊢
  rw [heq] at ht ⊢
  unfold powerDev Bias.residual at hu
  linarith only [ht,hu]

private theorem drift (P : MarkedCell.Model f g l U T) (hn : 2 ≤ n)
    (hx : 0 ≤ x) (he : Bias.Inside e) (hl : x ≤ e.1) (hr : e.2 ≤ x+tileWidth h L)
    (hc : (n:ℝ)*h^3 = L) (hJ : ShapePacking.square (densLaw f) Y e ≤ J) :
    (n:ℝ)*(e.2-e.1)*(sampleHeight Y e.1 e.2-f x)^2 ≤ 2*U*J + 2*T^2*L^13 := by
  let A := Bias.avg f e
  have hw := sub_pos.mpr he.2.1
  have hw' : e.2-e.1 ≤ tileWidth h L := by linarith only [hl,hr]
  obtain ⟨t,ht,ht'⟩ := Bias.avg_attained P.dens.cont he
  have hi := Icc_subset_Icc he.1 he.2.2 (Ioo_subset_Icc_self ht)
  have hu : A ≤ U := ht'.ge.trans (P.upper t hi)
  have hd : |A-f x| ≤ T*tileWidth h L := by
    unfold A
    rw [← ht']
    refine (P.lip t hi x ⟨hx,hl.trans (he.2.1.le.trans he.2.2)⟩).trans
      (mul_le_mul_of_nonneg_left ?_ P.nn)
    rw [abs_of_nonneg (sub_nonneg.mpr (hl.trans ht.1.le))]
    linarith only [ht.2,hr]
  have h₁ : (n:ℝ)*(e.2-e.1)*(sampleHeight Y e.1 e.2-A)^2 ≤ U*J := by
    have heq : (n:ℝ)*(e.2-e.1)*(sampleHeight Y e.1 e.2-A)^2 =
        ShapePacking.square (densLaw f) Y e*A :=
      ShapeResidual.score_eq P.dens P.slopes P.pos hn he.1 he.2.1 he.2.2 Y
    rw [heq,mul_comm U]
    exact (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hJ (P.pos.le.trans P.ordered))
  have h₂ : (n:ℝ)*(e.2-e.1)*(A-f x)^2 ≤ T^2*L^13 := by
    calc
      _ ≤ (n:ℝ)*tileWidth h L*(T*tileWidth h L)^2 := by
        rw [← sq_abs (A-f x)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg _))
          (pow_le_pow_left₀ (abs_nonneg _) hd _) (sq_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (hw.le.trans hw'))
      _ = T^2*((n:ℝ)*h^3)*L^12 := by unfold tileWidth;ring
      _ = _ := by rw [hc];ring
  have hy := ShapeResidual.young zero_lt_one (sampleHeight Y e.1 e.2) A (f x)
  rw [div_one] at hy
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ (n:ℝ)*(e.2-e.1))]

private theorem budget (hL : 1 ≤ L) (hJ : 0 ≤ J) :
    L ≤ L^13*(1+J) ∧ J ≤ L^13*(1+J) ∧ L^13 ≤ L^13*(1+J) := by
  have h₁ := one_le_pow₀ hL (n := 13)
  have h₂ := le_mul_of_one_le_right (zero_le_one.trans h₁) (le_add_of_nonneg_right hJ)
  exact ⟨(le_self_pow₀ hL (by decide : 13 ≠ 0)).trans h₂,
    (le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_left (by positivity) h₁),h₂⟩

private theorem price (P : MarkedCell.Model f g l U T) (hn : 2 ≤ n)
    (ha : 0 ≤ α) (hm : 0 < m) (hK : 0 < K) (hk : ∀ z ∈ Icc m b, z^(α-1) ≤ K)
    (hx : 0 ≤ x) (hz : f x ∈ Icc m b) (hy : sampleHeight Y e.1 e.2 ∈ Icc m b)
    (he : Bias.Inside e) (hl : x ≤ e.1) (hr : e.2 ≤ x+tileWidth h L)
    (hL : 1 ≤ L) (hc : (n:ℝ)*h^3 = L) (hp : p ∈ Icc 0 (2*L))
    (hJ : 0 ≤ J) (hs : ShapePacking.square (densLaw f) Y e ≤ J) :
    |criterion α p Y {e} - tangent α (f x) Y e.1 e.2| ≤
      (2*b^α + K*(2*U + 2*T^2))*(L^13*(1+J)) := by
  have hb := hm.trans_le (hz.1.trans hz.2)
  have hU := P.pos.trans_le P.ordered
  have hL' := zero_lt_one.trans_le hL
  obtain ⟨h₁,h₂⟩ := fit he.2.1 ha hp.1 hm hk hz hy
  obtain ⟨hv,hj,ht⟩ := budget hL hJ
  rw [add_mul]
  refine abs_le.mpr ⟨le_trans (neg_le_neg ?_) h₁,h₂.trans ?_⟩
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    linarith only [mul_le_mul_of_nonneg_right (hp.2.trans
      (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2))) (rpow_nonneg hb.le α)]
  refine le_add_of_nonneg_of_le (by positivity) ?_
  rw [mul_assoc K]
  refine mul_le_mul_of_nonneg_left ((drift P hn hx he hl hr hc hs).trans ?_) hK.le
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hj (by positivity))
    (mul_le_mul_of_nonneg_left ht (by positivity))

private theorem loss (H : Safe n k f α γ w h L) (hM : 0 < M)
    (he : Bias.Inside e) (hl : x ≤ e.1) (hr : e.2 ≤ x+tileWidth h L)
    (hc : (n:ℝ)*h^3 = L) (hJ : 0 ≤ J)
    (hs : ShapePacking.square (densLaw (ext f)) Y e ≤ J)
    (hm : (n:ℝ)*MarkedBase.cell γ (ext f) Y e ≤
      M*((n:ℝ)*SlopeSumFlatCost.cubes S e + ShapePacking.square (densLaw (ext f)) Y e + 1)) :
    PressureValue.charge γ f h L Y {e} ≤ h*(M*((S.card:ℝ)+2)*(L^13*(1+J))) := by
  have hL : 1 ≤ L := by linarith only [H.level]
  have ha := SlopeSumClip.cell_nonneg H he Y
  have ht : e.2-e.1 ≤ 4*(L^4/4*h) := by
    unfold tileWidth at hr
    linarith only [hl,hr]
  have hu : (n:ℝ)*SlopeSumFlatCost.cubes S e ≤ S.card*L^13 := by
    refine (mul_le_mul_of_nonneg_left (SlopeSumTileBound.cubes he.2.1 ht S)
      (Nat.cast_nonneg n)).trans_eq ?_
    calc
      _ = S.card*((n:ℝ)*h^3)*L^12 := by ring
      _ = _ := by rw [hc];ring
  obtain ⟨hv,hj,ht'⟩ := budget hL hJ
  refine (le_mul_of_one_le_left ha hL).trans ((SlopeSumOmit.scale H he hc Y).trans
    (mul_le_mul_of_nonneg_left (hm.trans ?_) H.small.1.le))
  rw [mul_assoc M]
  refine mul_le_mul_of_nonneg_left ?_ hM.le
  linarith only [hu.trans (mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg S.card)),
    hs.trans hj,hL.trans hv]

private theorem scaled {A G c d t : ℝ} (hh : 0 < h) (hL : 1 ≤ L) (hJ : 0 ≤ J)
    (hv : |v| ≤ 1) (hw : h/L^6 ≤ d) (hC : 0 ≤ A+G)
    (hp : |p-t| ≤ A*(L^13*(1+J))) (hc : 0 ≤ c) (hg : c ≤ h*(G*(L^13*(1+J)))) :
    |h*p-v*c-h*t| ≤ d*(A+G)*L^20*(1+J) := by
  have hL' := zero_lt_one.trans_le hL
  have hd := (by positivity : 0 < h/L^6).trans_le hw
  have hr := (div_le_iff₀ (by positivity : 0 < L^6)).mp hw
  rw [sub_right_comm]
  refine (abs_sub ..).trans ?_
  rw [← mul_sub,abs_mul,abs_of_pos hh,abs_mul,abs_of_nonneg hc]
  refine (add_le_add (mul_le_mul_of_nonneg_left hp hh.le)
    ((mul_le_of_le_one_left hc hv).trans hg)).trans ?_
  calc
    _ = h*((A+G)*(L^13*(1+J))) := by ring
    _ ≤ d*L^6*((A+G)*(L^13*(1+J))) := mul_le_mul_of_nonneg_right hr (by positivity)
    _ = d*(A+G)*L^19*(1+J) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hL (by decide)) (by positivity)) (by positivity)

/-- Uniform over every feasible reference on the tile, with no optimality
assumption. Only its own bin counts have to satisfy the square bound. -/
theorem uniform (hf : H1Density f) (P : Conditions f D S l U) (ha : 0 ≤ α) (hg : 0 ≤ γ) :
    ∃ C > (0:ℝ), ∀ {n k : ℕ} {Y : Fin n → ℝ} {w h L K J p v x : ℝ} {B : Bins},
      Safe n k f α γ w h L → ShapeHeight.Heights (ext f) Y w l U K →
      (n:ℝ)*h^3 = L → 0 ≤ J → p ∈ Icc (L/2) (2*L) → |v| ≤ 1 →
      0 ≤ x → x+tileWidth h L ≤ 1 → Feasible w x (x+tileWidth h L) B →
      (∀ e ∈ B, h/L^6 ≤ e.2-e.1) →
      (∀ e ∈ B, ShapePacking.square (densLaw (ext f)) Y e ≤ J) →
      |scoreAt α γ f h L p v Y B - h*tangent α (ext f x) Y x (x+tileWidth h L)| ≤
        tileWidth h L*C*L^20*(1+J) := by
  obtain ⟨T,H⟩ := MarkedPieces.model hf P
  obtain ⟨m,b,hm,h₁,hl,hu,hF⟩ := power_range H.dens.cont H.positive H.pos U
  obtain ⟨R,hR,hk⟩ := curvature_cap hm (h₁.1.trans h₁.2) α
  obtain ⟨M,hM,hcost⟩ := SlopeSumFlatCost.constants H P hg
  let A := 2*b^α + R*(2*U + 2*T^2)
  let G := M*((S.card:ℝ)+2)
  have hC : 0 < A+G := by
    have hb := zero_lt_one.trans_le h₁.2
    have hU := H.pos.trans_le H.ordered
    unfold A G
    positivity
  refine ⟨A+G,hC,?_⟩
  intro n k Y w h L K J p v x B H₀ hY hc hJ hp hv hx hy hB hlen hs
  have hL : 1 ≤ L := by linarith only [H₀.level]
  have hxy : x < x+tileWidth h L := by
    have hh := H₀.small.1
    have hl' := zero_lt_one.trans_le hL
    exact lt_add_of_pos_right _ (by unfold tileWidth; positivity)
  have hsum := ShapePatch.sum_additive hB.1 hxy (tangent α (ext f x) Y)
    (fun _ _ _ h₁ h₂ => tangent_split _ _ _ h₁.le h₂.le)
  rw [SlopeSumGlue.score_sum,← hsum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  have hwidth : tileWidth h L = ∑ e ∈ B, (e.2-e.1) := by
    rw [ShapePatch.sum_length hB.1 hxy,add_sub_cancel_left]
  rw [hwidth,Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun e he => ?_
  obtain ⟨h₁',ht,h₂'⟩ := hB.1.proper _ he
  have hi : Bias.Inside e := ⟨hx.trans h₁',ht,h₂'.trans hy⟩
  have hh := (hY _ _ hi.1 hi.2.2 (hB.2 _ he)).2.2
  have hy' : sampleHeight Y e.1 e.2 ∈ Icc m b := ⟨hl.trans hh.1,hh.2.trans hu⟩
  have hp' : p ∈ Icc 0 (2*L) := ⟨by linarith only [hp.1,hL],hp.2⟩
  exact scaled H₀.small.1 hL hJ hv (hlen e he) hC.le
    (price H H₀.sample ha hm hR hk (x := x) hx (hF x ⟨hx,hxy.le.trans hy⟩)
      hy' hi h₁' h₂' hL hc hp' hJ (hs e he))
    (SlopeSumClip.cell_nonneg H₀ hi Y)
    (loss H₀ hM hi h₁' h₂' hc hJ (hs e he) (hcost H₀.sample hY e hi (hB.2 _ he)))

end OracleCount.Penalised.Extreme.Fast.SlopeSumAffine
