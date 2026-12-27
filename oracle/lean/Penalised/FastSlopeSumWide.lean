module
public import Penalised.FastSlopeSumRefine
import Mathlib.Tactic

/-! An excess estimate for arbitrary disjoint intervals without the upper width cutoff. See oracle/notes/response-profile.md, Local comparison with all bin widths. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumWide
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces ScanPower ShapePairRate SlopeSumEnvelope SlopeSumRefine
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C D S : Bins}
  {a b u w h L p m U l r x y z α K M T R γ : ℝ}
  {N : ℕ → ℕ} {V W A : ℕ → ℝ}
  {Q : Measure ℝ} {e d : ℝ × ℝ}

def Isolated (D : Bins) :=
  (D : Set (ℝ × ℝ)).PairwiseDisjoint fun e => Ico e.1 e.2

def Global (Q : Measure ℝ) (w T : ℝ) (Y : Fin n → ℝ) (R : ℝ) :=
  ∀ D : Bins, (∀ e ∈ D, Bias.Inside e ∧ w ≤ e.2-e.1) → Isolated D →
    (∑ e ∈ D, max (ShapePacking.square Q Y e-T) 0) ≤ R

theorem lengths (hb : ∀ e ∈ B, Bias.Inside e) (hd : Isolated B) :
    (∑ e ∈ B, (e.2-e.1)) ≤ 1 := by
  have hs : (⋃ e ∈ B, Ico e.1 e.2) ⊆ Ico (0:ℝ) 1 := by
    refine iUnion₂_subset fun e he => Ico_subset_Ico (hb e he).1 (hb e he).2.2
  have hm := measureReal_mono (μ := volume) hs
  unfold Isolated at hd
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_Ico),Real.volume_real_Ico] at hm
  norm_num at hm
  refine le_trans (Finset.sum_le_sum fun e _ => ?_) hm
  exact le_max_left ..

theorem disjoint {P : (ℝ × ℝ) → Bins}
    (hd : Isolated B) (hP : ∀ e ∈ B, Piece e.1 e.2 (P e)) :
    (B : Set (ℝ × ℝ)).PairwiseDisjoint P ∧ Isolated (B.biUnion P) := by
  have hx (e) (he : e ∈ B) (d) (hd' : d ∈ P e) : Ico d.1 d.2 ⊆ Ico e.1 e.2 :=
    Ico_subset_Ico ((hP _ he).proper _ hd').1 ((hP _ he).proper _ hd').2.2
  constructor
  · intro e he d hd' hne
    refine Finset.disjoint_left.mpr fun c hc hc' => ?_
    have h := Disjoint.mono (hx _ he c hc) (hx _ hd' c hc') (hd he hd' hne)
    have hpos := ((hP _ he).proper _ hc).2.1
    exact Set.disjoint_left.mp h ⟨le_rfl,hpos⟩ ⟨le_rfl,hpos⟩
  intro e he d hd' hne
  obtain ⟨a,ha,he⟩ := Finset.mem_biUnion.mp (show e ∈ B.biUnion P from he)
  obtain ⟨b,hb,hd'⟩ := Finset.mem_biUnion.mp (show d ∈ B.biUnion P from hd')
  by_cases h : a = b
  · subst b
    refine Set.disjoint_left.mpr fun x h₁ h₂ => ?_
    rcases ((hP _ ha).sep _ he _ hd').resolve_left hne with h|h
    · exact h₁.2.not_ge (h.trans h₂.1)
    exact h₂.2.not_ge (h.trans h₁.1)
  exact Disjoint.mono (hx _ ha e he) (hx _ hb d hd') (hd ha hb h)

theorem remove_cutoff (hf : Dens f g) (hs : Slopes f l U) (hl : 0 < l) (hn : 2 ≤ n)
    (hw : 0 < w) (hu : 4*w ≤ u) (hT : 0 ≤ T)
    (hp : Packing (densLaw f) w u T Y R) :
    Global (densLaw f) w T Y (R+4*T/u) := by
  intro B hb hd
  choose! P hP hx he using fun e ha =>
    per_interval hf hs hl hn hw hu hT (hb e ha).1 (hb e ha).2 Y
  obtain ⟨hdis,hall⟩ := disjoint hd (fun e ha => (hP e ha).1)
  have hi := hp ∅ (B.biUnion P) (by simp) (by simp [separated]) (by
    intro d hd'
    obtain ⟨e,ha,he⟩ := Finset.mem_biUnion.mp hd'
    obtain ⟨hl',_,hr'⟩ := (hP e ha).1.proper _ he
    exact ⟨(hb e ha).1.1.trans hl',hr'.trans (hb e ha).1.2.2,(hP e ha).2 _ he,hx e ha d he⟩)
    hall
  rw [Finset.sum_empty,zero_add,Finset.sum_biUnion hdis] at hi
  have hu' : 0 < u := by linarith
  refine (Finset.sum_le_sum he).trans ?_
  rw [Finset.sum_add_distrib,← Finset.sum_mul]
  exact add_le_add hi (mul_le_of_le_one_left (by positivity)
    (lengths (fun e ha => (hb e ha).1) hd))


theorem widen (h : Global Q w T Y R) (ht : T ≤ K) : Global Q w K Y R := by
  intro B hb hd
  exact (Finset.sum_le_sum fun e _ => max_le_max
    (sub_le_sub_left ht (ShapePacking.square Q Y e)) le_rfl).trans (h B hb hd)

theorem expected_of_model (reg : Regime atTop N V W A) (hf : H1Density f)
    (hmod : MarkedCell.Model (ext f) g l U T) :
    ∃ C > (0:ℝ), ∀ᶠ i in atTop, ∃ J : (Fin (N i) → ℝ) → ℝ,
      Integrable J (ScanPooled.data f (N i)) ∧ (∀ Y, 0 ≤ J Y) ∧
      W i * (∫ Y, J Y ∂ScanPooled.data f (N i)) ≤ C/(V i)^2 ∧
      ∀ᵐ Y ∂ScanPooled.data f (N i), Global (densLaw (ext f)) (A i) (2*V i) Y (J Y) := by
  have hl := hmod.pos
  have hU := hl.trans_le hmod.ordered
  obtain ⟨C,hC,hR⟩ := ShapePairRate.global_bound reg hl hU 1 hmod.dens hmod.slopes
  obtain ⟨_,h₀⟩ := SlopeSumSample.safe_of_bounds reg hf hmod.positive hmod.upper (le_refl 0) (le_refl 0)
  let c := ShapePairRate.factor 1 l U
  have hc : 0 ≤ c := by unfold c ShapePairRate.factor ShapePairRate.bound; positivity
  have hlog : Tendsto (fun i => log (V i)/V i) atTop (𝓝 0) := by
    simpa only [Function.comp_def,rpow_one] using
      ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero.comp reg.level)
  have ht := hlog.const_mul c
  rw [mul_zero] at ht
  refine ⟨C+8,by positivity,?_⟩
  filter_upwards [hR,h₀,ht.eventually (gt_mem_nhds zero_lt_one)] with i hi hs hsmall
  obtain ⟨Z,hZ,hI,hM,ha⟩ := hi
  obtain ⟨hs,hw,_⟩ := hs
  have hL : 1 ≤ V i := by linarith [hs.level]
  have hp := zero_lt_one.trans_le hL
  have hh := hs.small.1
  change c*(log (V i)/V i) < 1 at hsmall
  rw [← mul_div_assoc,div_lt_iff₀ hp] at hsmall
  have hu : 4*A i ≤ W i*(V i)^3 := by
    refine le_trans ?_ (le_mul_of_one_le_right hh.le (one_le_pow₀ hL))
    linarith only [hw,mul_le_mul_of_nonneg_right hL hs.width.le]
  let T := V i+c*log (V i)
  have ht : T ∈ Icc 0 (2*V i) :=
    ⟨add_nonneg hp.le (mul_nonneg hc (log_nonneg hL)),by unfold T;linarith⟩
  let m := 4*T/(W i*(V i)^3)
  have hm : 0 ≤ m := div_nonneg (by linarith [ht.1]) (by positivity)
  unfold ScanPooled.data
  rw [← hf.law_ext]
  have := hmod.dens.prob
  refine ⟨fun Y => Z Y + m,hI.add (integrable_const _),fun Y => add_nonneg (hZ Y) hm,?_,?_⟩
  · change W i * (∫ Y, Z Y + m ∂law (densLaw (ext f)) (N i)) ≤ _
    rw [integral_add hI (integrable_const m),integral_const,probReal_univ,one_smul]
    norm_num at hM
    refine (mul_le_mul_of_nonneg_left (add_le_add_left hM m) hh.le).trans ?_
    unfold m
    field_simp
    linarith only [ht.2]
  filter_upwards [ha] with Y hy
  exact widen (remove_cutoff hmod.dens hmod.slopes hl hs.sample hs.width hu ht.1 hy) ht.2

theorem expected (reg : Regime atTop N V W A) (hf : H1Density f)
    (P : Conditions f D S l U) :
    ∃ C > (0:ℝ), ∀ᶠ i in atTop, ∃ J : (Fin (N i) → ℝ) → ℝ,
      Integrable J (ScanPooled.data f (N i)) ∧ (∀ Y, 0 ≤ J Y) ∧
      W i * (∫ Y, J Y ∂ScanPooled.data f (N i)) ≤ C/(V i)^2 ∧
      ∀ᵐ Y ∂ScanPooled.data f (N i), Global (densLaw (ext f)) (A i) (2*V i) Y (J Y) := by
  obtain ⟨_,hm⟩ := MarkedPieces.model hf P
  exact expected_of_model reg hf hm

end OracleCount.Penalised.Extreme.Fast.SlopeSumWide
