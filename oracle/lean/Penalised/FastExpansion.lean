module
public import Penalised.FastCentered
public import Penalised.FastGeometry
import Mathlib.Tactic

/-! Equation (2), uniformly over data-dependent partitions and bounded price ratios. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter Topology
open scoped Classical

variable {n : ℕ} {X : Fin n → ℝ} {D : Bins} {f g : ℝ → ℝ} {Z : Finset ℝ}
  {γ a A d L K H v V J R r w ε : ℝ} {F C : ℝ → ℝ}

def sizeTerm (γ : ℝ) (f : ℝ → ℝ) (d : ℝ) (D : Bins) :=
  1 + Bias.scaledBias f γ d D + tally γ f d D

private theorem simplify_cost (ha : 0 < a) (hA : 0 < A) (hk : 0 ≤ K) (hh : 0 < H)
    (hv : 0 < v) {B Q m : ℝ} (hb : 0 ≤ B) (hq : 0 ≤ Q) (hm : m*v ≤ Q) :
    centeredCost a A K H Z B m ≤ centeredCost a A K H Z 1 (1/v)*(1+B+Q) := by
  have hp : 0 < priceL a A := by unfold priceL longPrice; positivity
  have hG : 0 ≤ globalFactor a A := by unfold globalFactor; positivity
  have hm' : m ≤ 1/v*(1+B+Q) := by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hv]; linarith
  unfold centeredCost
  simp only [add_mul, mul_add]
  have h1 := mul_le_mul_of_nonneg_left hm' (show 0 ≤ A*priceL a A by positivity)
  linarith only [h1,
    mul_nonneg (show 0 ≤ 2*√(A*priceL a A)*K+4*globalFactor a A*(K+1)*Z.card+2*A by positivity)
      (add_nonneg hb hq),
    mul_nonneg (show 0 ≤ (1+2*globalFactor a A)*H by positivity) (add_nonneg zero_le_one hq)]

def Expansion (f : ℝ → ℝ) (X : Fin n → ℝ) (γ w d L R ε : ℝ) :=
  ∀ D, Valid w D → ∀ ρ ∈ Icc (0:ℝ) R,
    |(baseline γ f X - criterion γ (ρ*L) X D)/(d*L) - proxy γ ρ f X d L D| ≤
      ε*sizeTerm γ f d D

theorem expansion (hf : Dens f g) (hn : 2 ≤ n) (hs : Slopes f a A) (ha : 0 < a)
    (hA : 0 < A) (hg : 0 ≤ γ) (h : Geometry f γ K H Z)
    (hv : 0 < v) (hwt : ∀ t ∈ Icc (0:ℝ) 1, v ≤ f t ^ γ ∧ f t ^ γ ≤ V)
    (hJ : 0 ≤ J) (hj : ∀ l u : ℝ, 0 ≤ l → l ≤ u → u ≤ 1 → |f l ^ γ - f u ^ γ| ≤ J*(u-l))
    (hl : 1 ≤ L) (hlog : 1 ≤ log L) (hd : L ≤ d) (hn' : (n:ℝ) = d^3*L)
    (hr : 0 ≤ r) (hF : 0 ≤ F γ) (hC : 0 ≤ C γ) (he : ε ≤ 1)
    (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (hp : PrefixOK f X a A w L d)
    (hq : GlobalPrefix f X a A L d) (hsc : ScoreOK f X w A r F C)
    (hco : Controls (densLaw f) X w L d V J ε) :
    Expansion f X γ w d L R
      ((2*F γ + R*C γ + R*A^γ + centeredCost a A K H Z 1 (1/v))*(crossRate L+r)) := by
  intro D hD ρ hρ
  have hR := hρ.1.trans hρ.2
  have hl' : 0 < L := by linarith
  have hd' := hl'.trans_le hd
  have hlog' : 0 < log L := by linarith
  have ht : 0 ≤ crossRate L := by unfold crossRate; positivity
  have hx : 1/d ≤ crossRate L := by
    refine (one_div_le_one_div_of_le hl' hd).trans ?_
    apply le_sqrt_of_sq_le
    field_simp
    exact one_le_mul_of_one_le_of_one_le hl hlog
  have hB : 0 ≤ Bias.scaledBias f γ d D :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun e he =>
      nonneg_gap h hf.cont hg e (hD.1.proper _ he))
  have hm : D.card/d*v ≤ tally γ f d D := by
    rw [div_mul_eq_mul_div,mul_comm (D.card:ℝ)]
    apply div_le_div_of_nonneg_right _ hd'.le
    rw [mul_comm,← nsmul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro e he
    have he' := hD.1.proper _ he
    obtain ⟨x,hx,hx'⟩ := Bias.avg_attained hf.cont (e := e) he'
    change v ≤ Bias.avg f e^γ
    rw [← hx']
    exact (hwt _ ⟨he'.1.trans hx.1.le,hx.2.le.trans he'.2.2⟩).1
  have hQ := (show 0 ≤ D.card/d*v by positivity).trans hm
  have hterm : 0 ≤ sizeTerm γ f d D := by unfold sizeTerm; positivity
  have hallow := (allowance_bound (F := D) (K := F) (C := C) hf.cont hA hd' hl' hJ
    (fun t ht => ⟨hv.le.trans (hwt t ht).1,(hwt t ht).2⟩) hj hr hF hC hco he hρ hD).2
  have hbound := centered_estimate hp hq hf hn hs ha hA (hl.trans hd) hl hlog hn' hX hD hg h
  have hbound' := hbound.trans (mul_le_mul_of_nonneg_left
    (simplify_cost ha hA h.k h.h hv hB hQ hm) ht)
  have he' := score_error hf.cont hg hD hd' hl' hn' hsc.1 hsc.2 ρ
  rw [← sub_add_cancel ((baseline γ f X - criterion γ (ρ*L) X D)/(d*L) - proxy γ ρ f X d L D)
      (cross γ f X d L D),sub_sub]
  refine (abs_add_le _ _).trans ((add_le_add (he'.trans hallow) hbound').trans ?_)
  have hK := h.k
  have hH := h.h
  have hcost : 0 ≤ centeredCost a A K H Z 1 (1/v) := by
    unfold centeredCost globalFactor priceL longPrice
    positivity
  have h₁ : (2*F γ+R*C γ)*r+R*A^γ/d ≤
      (2*F γ+R*C γ+R*A^γ)*(crossRate L+r) := by
    have haux := mul_le_mul_of_nonneg_left hx (show 0 ≤ R*A^γ by positivity)
    simp only [div_eq_mul_inv] at haux ⊢
    linarith only [haux,show 0 ≤ (2*F γ+R*C γ)*crossRate L by positivity,
      show 0 ≤ R*A^γ*r by positivity]
  have h₂ := mul_le_mul h₁ (show 1+tally γ f d D ≤ sizeTerm γ f d D by unfold sizeTerm; linarith)
    (by positivity) (by positivity)
  have h₃ := mul_nonneg (mul_nonneg hcost hr) hterm
  unfold sizeTerm at *
  linarith only [h₂,h₃]

variable {w : ℕ → ℝ}
local notation "Λ" => Fast.gap w
local notation "scale" => countScale (Fast.gap w)

/-- A single event controls the full centred score expansion for all
valid partitions and all price ratios in a fixed compact interval. -/
theorem Dense.score_expansion (hw : Dense w) (hf : Dens f g)
    (hs : Slopes f a A) (ha : 0 < a) (hA : 0 < A)
    (hg : 0 ≤ γ) (h : Geometry f γ K H Z)
    (hv : 0 < v) (hV : 0 ≤ V) (hwt : ∀ t ∈ Icc (0:ℝ) 1, v ≤ f t ^ γ ∧ f t ^ γ ≤ V)
    (hJ : 0 ≤ J) (hj : ∀ l u : ℝ, 0 ≤ l → l ≤ u → u ≤ 1 → |f l ^ γ - f u ^ γ| ≤ J*(u-l))
    (hR : 0 ≤ R) :
    ∃ C B G : ℝ, 0 ≤ C ∧ 0 < B ∧ 0 < G ∧ ∀ᶠ n in atTop,
      (law (densLaw f) n).real {X | ¬ Expansion f X γ (w n) (scale n) (Λ n) R
        (C*Bias.draftRate w n)} ≤ B/n^2 + G/Λ n := by
  have := hf.prob
  have hid : ∀ᶠ n : ℕ in atTop, (n:ℝ) = (scale n)^3*Λ n := by
    filter_upwards [hw.gap_top.eventually (eventually_gt_atTop 0)] with n hn
    exact scale_identity n hn
  obtain ⟨B₁,h₁,hp⟩ := hw.scales.prefix_bound hf hs ha hA
  obtain ⟨B₂,h₂,hq⟩ := hw.scales.global_bound hf hs ha hA hid
  obtain ⟨T,B₃,hT,h₃,hco⟩ := hw.uniform_rate ha hA hf hs hV hJ
  obtain ⟨F,C,B,hfc,hB,hsc⟩ := hw.score_bound hf hs ha hA
  have hlim : Tendsto (fun n => T*rate w n) atTop (𝓝 0) := by
    simpa using hw.rate_zero.const_mul T
  obtain ⟨hF,hC⟩ := hfc γ
  have hK := h.k
  have hH := h.h
  refine ⟨2*F γ+R*C γ+R*A^γ+centeredCost a A K H Z 1 (1/v),B,B₃+(B₁+B₂),
    by unfold centeredCost globalFactor priceL longPrice; positivity,hB,by positivity,?_⟩
  filter_upwards [hp,hq,hco,hsc,hid,eventually_ge_atTop 2,hw.count_large,
    hw.gap_top.eventually (eventually_ge_atTop 1),
    (tendsto_log_atTop.comp hw.gap_top).eventually (eventually_ge_atTop 1),
    hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with n hp hq hco hsc hn hn' hd hl hlog he
  rw [add_div B₃,add_div B₁]
  have u := (measureReal_union_le _ _).trans (add_le_add hp hq)
  have v' := (measureReal_union_le _ _).trans (add_le_add hco u)
  refine le_trans ?_ ((measureReal_union_le _ _).trans (add_le_add hsc v'))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hf.reg n] with X hx hbad
  by_contra hnot
  simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_not] at hnot
  obtain ⟨hsc,hco,hp,hq⟩ := hnot
  exact hbad (expansion hf hn' hs ha hA hg h hv hwt hJ hj hl hlog hd hn
    (sqrt_nonneg _) hF hC he.le (fun i => Ioo_subset_Ico_self (hx.mem i)) hp hq hsc hco)

/-- On the same event the score comparison no longer contains a centred remainder. -/
theorem Expansion.compare {w : ℝ} (h : Expansion f X γ w d L R ε) (hd : 0 < d) (hl : 0 < L)
    {ρ δ : ℝ} (hρ : ρ ∈ Icc (0:ℝ) R) (hD : NearMax w δ (criterion γ (ρ*L) X) D)
    {E : Bins} (hE : Valid w E) :
    proxy γ ρ f X d L D ≤ proxy γ ρ f X d L E +
      ε*(sizeTerm γ f d D + sizeTerm γ f d E) + δ/(d*L) := by
  have h₁ := (abs_le.mp (h D hD.valid ρ hρ)).1
  have h₂ := (abs_le.mp (h E hE ρ hρ)).2
  have h₃ := div_le_div_of_nonneg_right (hD.bound E hE) (mul_pos hd hl).le
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃]

end OracleCount.Penalised.Extreme.Fast
