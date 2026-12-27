module
public import Penalised.FastSlopeSumResponse
import Mathlib.Tactic

/-! Widths close to the radius anywhere on a tile are regular in the
tilted units at its left endpoint. See oracle/notes/response-profile.md,
Count tests and the all-long comparison. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumLongRadius
open Real Set Filter Topology ShapeReplace ScanSampleRate MarkedPieces PressureIntegral
  SlopeSumBounds SlopeSumPatch

variable {f : ℝ → ℝ} {D S : Bins} {d : ℝ × ℝ} {l U L p α γ v k : ℝ}
  {N : ℕ → ℕ} {V W A Z : ℕ → ℝ}

/-- Use the continuous extension of the derivative on this piece, so no
agreement between the derivatives of adjacent pieces is required. -/
theorem oscillation (P : Conditions f D S l U) (hd : d ∈ S) :
    ∃ η > (0:ℝ), ∃ δ > (0:ℝ), ∀ x ∈ Ioo d.1 d.2, ∀ z ∈ Ioo d.1 d.2,
      dist z x < δ → 8*η ≤ PressureIntegral.radius f x ∧ |PressureIntegral.radius f z - PressureIntegral.radius f x| < η := by
  obtain ⟨F,s,_,_,_,hs,_,_,_,Q⟩ := P.slope _ hd
  have ht := (P.partition.proper _ (P.subset hd)).2.1
  let I := Icc d.1 d.2
  let r := fun x => (6*ext f x/(F x)^2)^((1:ℝ)/3)
  have hf (x) (hx : x ∈ I) : 0 < ext f x := P.pos.trans_le (Q.lower _ hx)
  have hF (x) (hx : x ∈ I) : 0 < (F x)^2 :=
    sq_pos_of_ne_zero (abs_pos.mp (hs.trans_le (Q.steep _ hx)))
  have hpos (x) (hx : x ∈ I) : 0 < r x :=
    rpow_pos_of_pos (div_pos (mul_pos (by norm_num) (hf _ hx)) (hF _ hx)) _
  have hc : ContinuousOn r I :=
    ((continuousOn_const.mul Q.cont.continuousOn).div (Q.smooth.pow 2)
      (fun x hx => (hF x hx).ne')).rpow_const fun x hx =>
        Or.inl (div_pos (mul_pos (by norm_num) (hf x hx)) (hF x hx)).ne'
  obtain ⟨y,hy,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht.le) hc
  have hη : 0 < r y/8 := div_pos (hpos y hy) (by norm_num)
  obtain ⟨δ,hδ,hc'⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) _ hη
  refine ⟨_,hη,δ,hδ,fun x hx z hz hzx => ?_⟩
  have heq (u) (hu : u ∈ Ioo d.1 d.2) : PressureIntegral.radius f u = r u := by
    rw [PressureIntegral.radius,(Q.deriv _ hu).deriv]
  rw [heq x hx,heq z hz]
  have hw := hc' z (Ioo_subset_Icc_self hz) x (Ioo_subset_Icc_self hx) hzx
  rw [Real.dist_eq] at hw
  have hmx : r y ≤ r x := hmin (Ioo_subset_Icc_self hx)
  exact ⟨by linarith only [hmx],hw⟩

/-- The tilt affects the cube of the relative spacing through the ratio
of the price to the perturbed level. -/
theorem spacing_mem (hL : 0 < L) (hp : p/L ∈ Ioo (3/4:ℝ) (5/4))
    (hk : |v*k| ≤ L/4) : LossTilt.spacing L p v k ∈ Icc (3/4:ℝ) (5/4) := by
  have hlo := (lt_div_iff₀ hL).mp hp.1
  have hhi := (div_lt_iff₀ hL).mp hp.2
  obtain ⟨h₁,h₂⟩ := abs_le.mp hk
  have hq : 0 < p := by linarith
  have hc : 0 < L+v*k := by linarith
  have he := LossTilt.spacing_cube hq hc
  have hs : 0 < LossTilt.spacing L p v k := Price.root_pos (by positivity) hc
  have h₃ : (3/4:ℝ)^3 ≤ LossTilt.spacing L p v k ^ 3 := by
    rw [he,le_div_iff₀ hc]
    linarith
  have h₄ : LossTilt.spacing L p v k ^ 3 ≤ (5/4:ℝ)^3 := by
    rw [he,div_le_iff₀ hc]
    linarith
  exact ⟨le_of_not_gt fun h => h₃.not_gt (pow_lt_pow_left₀ h hs.le (by decide)),
    le_of_not_gt fun h => h₄.not_gt (pow_lt_pow_left₀ h (by norm_num) (by decide))⟩

private theorem width {w h η r t s : ℝ} (hh : 0 < h) (hη : 0 < η) (hr : 8*η ≤ r)
    (ht : |t-r| < η) (hw : |w/h-t| < η) (hs : s ∈ Icc (3/4:ℝ) (5/4)) :
    w ∈ Icc (h*r*s/2) (2*(h*r*s)) := by
  have hr' : 0 ≤ r := by linarith only [hη,hr]
  obtain ⟨ht₁,ht₂⟩ := abs_lt.mp ht
  obtain ⟨hw₁,hw₂⟩ := abs_lt.mp hw
  have hlo : r*s/2 ≤ w/h := by
    linarith only [mul_le_mul_of_nonneg_left hs.2 hr',hr,hr',ht₁,hw₁]
  have hhi : w/h ≤ 2*(r*s) := by
    linarith only [mul_le_mul_of_nonneg_left hs.1 hr',hr,hr',ht₂,hw₂]
  exact ⟨by linarith only [(le_div_iff₀ hh).mp hlo],by linarith only [(div_le_iff₀ hh).mp hhi]⟩

/-- Each bin may use its own reference point in the tile. The same
tolerance works for all interior tiles in the piece and both tilt signs. -/
theorem regular (reg : Regime atTop N V W A) (P : Conditions f D S l U)
    (ha : 0 ≤ α) (hg : 0 ≤ γ) (hp : Tendsto (fun i => Z i/V i) atTop (𝓝 1)) (hd : d ∈ S) :
    ∃ η > (0:ℝ), ∀ᶠ i in atTop, ∀ x, d.1 < x → x+tileWidth (W i) (V i) < d.2 →
      ∀ v, |v| ≤ 1 → ∀ B : Bins, Piece x (x+tileWidth (W i) (V i)) B →
      (∀ e ∈ B, ∃ z ∈ Ico x (x+tileWidth (W i) (V i)),
        |(e.2-e.1)/(W i) - PressureIntegral.radius f z| < η) →
      Regular f α γ (W i) (V i) (Z i) v x B := by
  obtain ⟨η,hη,δ,hδ,hosc⟩ := oscillation P hd
  obtain ⟨hl,_,hu⟩ := P.partition.proper _ (P.subset hd)
  refine ⟨η,hη,?_⟩
  filter_upwards [reg.pos,reg.level.eventually (eventually_gt_atTop 0),
    reg.level.eventually (eventually_ge_atTop (4*(U^γ/l^α))),
    (SlopeSumBounds.small reg 4).eventually (gt_mem_nhds hδ),
    hp.eventually (Ioo_mem_nhds (by norm_num : (3/4:ℝ) < 1) (by norm_num : (1:ℝ) < 5/4))]
    with i hh hL hbound htile hprice x hx hy v hv B hB hclose
  refine ⟨hB,fun e he => ?_⟩
  obtain ⟨z,⟨hz,hz'⟩,he'⟩ := hclose e he
  have hx' : x ∈ Ioo d.1 d.2 := ⟨hx,hz.trans_lt (hz'.trans hy)⟩
  have hdist : dist z x < δ := by
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hz)]
    exact (sub_lt_iff_lt_add'.mpr hz').trans htile
  obtain ⟨hr,ht⟩ := hosc x hx' z ⟨hx.trans_le hz,hz'.trans hy⟩ hdist
  obtain ⟨h₁,h₂⟩ := ratio_bound P ha hg (Icc_subset_Icc hl hu (Ioo_subset_Icc_self hx'))
  have hk : |v*ratio f α γ x| ≤ V i/4 := by
    rw [abs_mul,abs_of_nonneg h₁]
    exact (mul_le_of_le_one_left h₁ hv).trans (h₂.trans (by linarith only [hbound]))
  exact width hh hη hr ht he' (spacing_mem hL hprice hk)

end OracleCount.Penalised.Extreme.Fast.SlopeSumLongRadius
