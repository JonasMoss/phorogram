module

public import RegularSecond.Continuous.ShareStrips
public import RegularSecond.LineRate.Main

/-! # Near-hindsight grids agree in both distance and empirical bin assignments

Section 6.3 of `regular-exact-line.md`. The argument is uniform over the
whole search, including continuous grids. Only H¹ is needed here. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Continuous

variable {f f' : ℝ → ℝ} {Ω : Set ℝ} {n : ℕ}


open LineGap

/-- A pair within η gap scales of hindsight disagrees in distance or on at
least an ε fraction of the sample, after aligning the phase representatives. -/
def disagreement (𝒢 : Set (ℝ × ℝ)) (f f' : ℝ → ℝ) (n : ℕ) (η ε : ℝ) :
    Set (Fin n → ℝ) :=
  {X | ∃ G ∈ 𝒢, ∃ H ∈ 𝒢,
    loss f G.1 G.2 X ≤ bestLoss 𝒢 f X + η * gapScale f' n ∧
    loss f H.1 H.2 X ≤ bestLoss 𝒢 f X + η * gapScale f' n ∧
    (ε ≤ gridDist G H ∨ ε ≤ share G H X)}

private theorem scale_le {c : ℝ} (hc : 0 < c) {η : ℝ} (hη : η ≤ 1)
    (hn : (0:ℝ) < n) (hl : 1 ≤ log n) (hm : (1/c)^2 ≤ lineCount f' n) :
    η * gapScale f' n ≤ c * (lineCount f' n / n) := by
  set m := lineCount f' n
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have h : 1/c ≤ √m := by
    rw [← sqrt_sq (show 0 ≤ 1/c by positivity)]
    exact sqrt_le_sqrt hm
  rw [div_le_iff₀ hc] at h
  have h1 : gapScale f' n ≤ √m/n :=
    div_le_div_of_nonneg_left (sqrt_nonneg _) hn
      (le_mul_of_one_le_right hn.le (one_le_sqrt.2 hl))
  calc _ ≤ 1*(√m/n) := mul_le_mul hη h1 (by unfold gapScale; positivity) zero_le_one
    _ ≤ √m*c*(√m/n) := by gcongr
    _ = c*(√m*√m/n) := by ring
    _ = _ := by rw [mul_self_sqrt hm0.le]

private theorem combine {N m x d η C K L : ℝ} (hb : Big 1 x N (log N) m)
    (hd : d ∈ Ioc (0:ℝ) (1/2)) (hη : 0 < η) (hC : 0 < C) (hK : 0 < K) (hL : 0 < L) :
    C*(η/d + N^(-(1/400):ℝ)) + L/m + K*m^2/N ≤
      (C/d+L+K)*(η + N^(-(1/400):ℝ)) := by
  have hn := hb.n0
  have hm := hb.m0
  have hx := hb.x0
  have hd0 := hd.1
  have ht : d ≤ 1 := by linarith [hd.2]
  set u := N^(1/400:ℝ)
  have hu : 0 < u := by unfold u; positivity
  have hux : u ≤ x := by
    unfold u
    rw [hb.pow,← rpow_natCast_mul hx.le]
    conv_rhs => rw [← rpow_one x]
    exact rpow_le_rpow_of_exponent_le hb.x1 (by norm_num)
  have h1 : 1/m ≤ u⁻¹ := by
    rw [one_div]
    exact inv_anti₀ hu (hux.trans hb.m1)
  have h2 : m^2/N ≤ u⁻¹ := by
    rw [← one_div,div_le_div_iff₀ hn hu,one_mul]
    calc _ ≤ (x^34)^2*x := by gcongr; exact hb.high
      _ = x^69 := by ring
      _ ≤ N := (pow_le_pow_right₀ hb.x1 (by norm_num : 69 ≤ 100)).trans_eq hb.pow.symm
  rw [rpow_neg hn.le]
  calc _ ≤ C*(η/d + u⁻¹/d) + L*u⁻¹ + K*u⁻¹ := by
        rw [show L/m = L*(1/m) by ring, mul_div_assoc K]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (le_div_self (by positivity) hd0 ht)) hC.le)
          (mul_le_mul_of_nonneg_left h1 hL.le)) (mul_le_mul_of_nonneg_left h2 hK.le)
    _ ≤ C*(η/d + u⁻¹/d) + L*(η+u⁻¹) + K*(η+u⁻¹) := by gcongr <;> linarith
    _ = _ := by ring

/-- A quantitative statement uniform in the loss tolerance, the menu and
the two grids, for each fixed target fraction ε. -/
theorem share_rate (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f') {ε : ℝ} (hε : 0 < ε) :
    ∃ A > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    ∀ 𝒢 : Set (ℝ × ℝ), (∀ G ∈ 𝒢, OracleCount.RegularSecond.Fits Ω G.1 G.2) →
    (∃ G ∈ 𝒢, |1 / G.1 / lineCount f' n - 1| ≤ δ) →
    ∀ η ∈ Ioc (0:ℝ) 1, sampleLaw f n (disagreement 𝒢 f f' n η ε) ≤
      ENNReal.ofReal (A * (η + (n:ℝ)^(-(1/400):ℝ))) := by
  obtain ⟨d,hd,hde,K,hK,hs⟩ := share_near (line_weak hΩ hf)
    (hf.le_bound hΩ) (by positivity) hε
  obtain ⟨C,hC,δ,hδ,hw⟩ := uniform_gap_window hΩ hf
  obtain ⟨c,hc,δ',hδ',L,hL,hfar⟩ := uniform_far_grids hΩ hf (by norm_num : (0:ℝ) < 1/2)
  have hd0 := hd.1
  refine ⟨C/d+L+K,by positivity,min δ δ',by positivity,?_⟩
  filter_upwards [hw,hfar,big_ev hΩ hf (le_refl 1), eventually_ge_atTop 1,
    (hf.count_tendsto hΩ).eventually_ge_atTop ((1/c)^2),
    ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/8)).comp
      tendsto_natCast_atTop_atTop).eventually_lt_const hd0] with
    n hgap hfar' ⟨x,hb⟩ hn hm hdn 𝒢 hfit ⟨P,hP,hp⟩ η hη
  have hg := hgap 𝒢 hfit ⟨P,hP,(le_min_iff.mp hp).1⟩ η hη d ⟨hdn.le,hd.2⟩
  have hh := hfar' 𝒢 hfit ⟨P,hP,(le_min_iff.mp hp).2⟩
  have hsh := hs n hn _ (hb.x1.trans hb.m1)
  have hsc := scale_le hc hη.2 hb.n0 hb.log1 hm
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    ((add_le_add ((measure_union_le _ _).trans (add_le_add hg hh)) hsh).trans ?_))
  · rintro X ⟨G,hG,H,hH,h1,h2,h3⟩
    by_cases h : d ≤ gridDist G H
    · exact .inl (.inl ⟨G,hG,H,hH,h,h1,h2⟩)
    by_cases hμ : 1/2 * lineCount f' n < |1/G.1 - lineCount f' n|
    · exact .inl (.inr ⟨G,hG,hμ,h1.trans (by gcongr)⟩)
    have h0 := abs_le.mp (not_lt.mp hμ)
    exact .inr ⟨G,H,⟨by linarith,by linarith⟩,le_of_not_ge h,
      h3.resolve_left (fun h4 => h (hde.trans h4))⟩
  · have := hb.m0
    have := hb.n0
    have := hη.1
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (combine hb hd hη.1 hC hK hL)

/-- Vanishing loss tolerance in units of the gap implies simultaneous
agreement for all near winners, even on a changing deterministic menu. -/
theorem share_close (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f')
    {𝒢 : ℕ → Set (ℝ × ℝ)}
    (hfit : ∀ᶠ n in atTop, ∀ G ∈ 𝒢 n, OracleCount.RegularSecond.Fits Ω G.1 G.2)
    (href : ∀ δ > (0:ℝ), ∀ᶠ n in atTop, ∃ G ∈ 𝒢 n, |1/G.1 / lineCount f' n - 1| ≤ δ)
    {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => sampleLaw f n (disagreement (𝒢 n) f f' n (η n) ε)) atTop (𝓝 0) := by
  obtain ⟨A,hA,δ,hδ,hr⟩ := share_rate hΩ hf hε
  let t (n : ℕ) := (n:ℝ)^(-(1/400):ℝ)
  have ht : Tendsto t atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/400)).comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n => |η n| + t n) atTop (𝓝 0) := by simpa using hη.abs.add ht
  have hv : Tendsto (fun n => ENNReal.ofReal (A * (|η n| + t n + t n))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((hu.add ht).const_mul A)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [hr,hfit,href δ hδ,hu.eventually_lt_const one_pos,
    eventually_ge_atTop 1] with n hn hfit' href' hu' hn'
  have hp : 0 < t n := by unfold t; have : 0 < n := hn'; positivity
  refine (measure_mono ?_).trans (hn (𝒢 n) hfit' href' _ ⟨by positivity,hu'.le⟩)
  rintro X ⟨G,hG,H,hH,hg,hh,h⟩
  have hle : η n * gapScale f' n ≤ (|η n| + t n) * gapScale f' n :=
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_right hp.le))
      (by unfold gapScale; positivity)
  exact ⟨G,hG,H,hH,hg.trans (by gcongr),hh.trans (by gcongr),h⟩

theorem line_reference (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f')
    {𝒢 : Set (ℝ × ℝ)} (h𝒢 : 𝒢 ∈ lineFamilies Ω) :
    ∀ δ > (0:ℝ), ∀ᶠ n in atTop, ∃ G ∈ 𝒢, |1/G.1 / lineCount f' n - 1| ≤ δ := by
  intro δ hδ
  filter_upwards [(hf.count_tendsto hΩ).eventually_ge_atTop (1/δ)] with n hm
  set m := lineCount f' n
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hc : 0 < ⌈m⌉₊ := Nat.ceil_pos.mpr hm0
  refine ⟨_,nat_mem h𝒢 hc,?_⟩
  change |1 / (1 / (⌈m⌉₊:ℝ)) / m - 1| ≤ δ
  rw [one_div_one_div,abs_le,le_sub_iff_add_le,sub_le_iff_le_add,
    le_div_iff₀ hm0,div_le_iff₀ hm0]
  rw [div_le_iff₀ hδ] at hm
  constructor <;> nlinarith [Nat.le_ceil m,Nat.ceil_lt_add_one hm0.le]

/-- Every standard continuous or integer search on either domain. -/
theorem share_line (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f')
    {𝒢 : Set (ℝ × ℝ)} (h𝒢 : 𝒢 ∈ lineFamilies Ω)
    {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => sampleLaw f n (disagreement 𝒢 f f' n (η n) ε)) atTop (𝓝 0) := by
  exact share_close hΩ hf (𝒢 := fun _ => 𝒢)
    (.of_forall fun _ _ hG => fits_of_mem h𝒢 hG) (line_reference hΩ hf h𝒢) hη hε

/-- Regret in probability measured at the gap scale. -/
def SmallRegret (𝒢 : Set (ℝ × ℝ)) (f f' : ℝ → ℝ)
    (G : (n : ℕ) → (Fin n → ℝ) → ℝ × ℝ) : Prop :=
  (∀ᶠ n in atTop, ∀ X, G n X ∈ 𝒢) ∧
  ∀ η > (0:ℝ), Tendsto (fun n => sampleLaw f n {X |
    bestLoss 𝒢 f X + η * gapScale f' n < loss f (G n X).1 (G n X).2 X}) atTop (𝓝 0)

/-- Two data-dependent grids with oₚ(gapScale) regret agree in distance
and in assignments. They may be chosen from the very same sample. -/
theorem share_of_regret (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f')
    {𝒢 : Set (ℝ × ℝ)} (h𝒢 : 𝒢 ∈ lineFamilies Ω)
    {G H : (n : ℕ) → (Fin n → ℝ) → ℝ × ℝ}
    (hg : SmallRegret 𝒢 f f' G) (hh : SmallRegret 𝒢 f f' H)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => sampleLaw f n {X | ε ≤ gridDist (G n X) (H n X) ∨
      ε ≤ share (G n X) (H n X) X}) atTop (𝓝 0) := by
  obtain ⟨A,hA,δ,hδ,hr⟩ := share_rate hΩ hf hε
  rw [ENNReal.tendsto_nhds_zero]
  intro τ hτ
  obtain ⟨t,ht0,htt⟩ : ∃ t : ℝ, 0 < t ∧ ENNReal.ofReal t ≤ τ := by
    rcases eq_or_ne τ ∞ with rfl | h
    · exact ⟨1,one_pos,le_top⟩
    · exact ⟨τ.toReal, ENNReal.toReal_pos hτ.ne' h, ENNReal.ofReal_toReal_le⟩
  let η := min 1 (t/(2*A))
  have hη : η ∈ Ioc (0:ℝ) 1 := ⟨by unfold η; positivity,min_le_left _ _⟩
  have hτ' : ENNReal.ofReal (A*η) < τ := by
    have h : η*(2*A) ≤ t := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff ht0).mpr (by linarith)) htt
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(-(1/400):ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/400)).comp tendsto_natCast_atTop_atTop
  have hu := ((hg.2 η hη.1).add (hh.2 η hη.1)).add
    (ENNReal.tendsto_ofReal ((ht.const_add η).const_mul A))
  simp only [add_zero,zero_add] at hu
  filter_upwards [hr,line_reference hΩ hf h𝒢 δ hδ,hg.1,hh.1,
    hu.eventually_lt_const hτ'] with n hn href hG hH hn'
  refine le_trans ?_ hn'.le
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    (add_le_add (measure_union_le _ _) (hn 𝒢 (fun _ h => fits_of_mem h𝒢 h) href η hη)))
  intro X hX
  by_cases h1 : bestLoss 𝒢 f X + η * gapScale f' n < loss f (G n X).1 (G n X).2 X
  · exact .inl (.inl h1)
  by_cases h2 : bestLoss 𝒢 f X + η * gapScale f' n < loss f (H n X).1 (H n X).2 X
  · exact .inl (.inr h2)
  exact .inr ⟨_,hG X,_,hH X,not_lt.mp h1,not_lt.mp h2,hX⟩

end OracleCount.RegularSecond.Continuous
