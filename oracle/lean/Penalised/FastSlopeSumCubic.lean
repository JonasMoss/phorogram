module
public import Penalised.FastSlopeSumContrast
import Mathlib.Tactic

/-! One global excess budget for the cubic overlap of every selected subfamily with any slope piece, including crossing bins. See oracle/notes/response-profile.md, Local comparison with all bin widths. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumCubic
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces ScanPower ShapePairRate SlopeSumEnvelope SlopeSumRefine SlopeSumWide ShapeSeparation ShapeSplit SlopeSumContrast
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C D S : Bins}
  {a b u w h L p m U l r x y z α K M T R γ : ℝ}
  {N : ℕ → ℕ} {V W A : ℕ → ℝ}
  {Q : Measure ℝ} {e d : ℝ × ℝ}

variable {s t c q v : ℝ}

theorem separated_image {F : (ℝ × ℝ) → ℝ × ℝ} (hb : Valid w B) (hd : C ⊆ B)
    (hi : ∀ e ∈ C, e.1 ≤ (F e).1 ∧ (F e).2 ≤ e.2 ∧ w ≤ (F e).2-(F e).1)
    (hw : 0 < w) :
    Set.InjOn F C ∧ Isolated (C.image F) := by
  have sep (e) (he : e ∈ C) (d) (hd' : d ∈ C) (hne : e ≠ d) :
      Disjoint (Ico (F e).1 (F e).2) (Ico (F d).1 (F d).2) := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨h₁,h₂,_⟩ := hi e he
    obtain ⟨h₃,h₄,_⟩ := hi d hd'
    rcases (hb.1.sep e (hd he) d (hd hd')).resolve_left hne with h|h <;>
      linarith only [h₁,h₂,h₃,h₄,h,hx.1,hx.2,hy.1,hy.2]
  constructor
  · intro e he d hd' heq
    by_contra hne
    have ht := sub_pos.mp (hw.trans_le (hi d hd').2.2)
    have hs := sep e he d hd' hne
    rw [heq] at hs
    exact Set.disjoint_left.mp hs ⟨le_rfl,ht⟩ ⟨le_rfl,ht⟩
  intro e he d hd' hne
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (show e ∈ C.image F from he)
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp (show d ∈ C.image F from hd')
  exact sep a ha b hb (fun h => hne (congrArg F h))

theorem aggregate (H : Sample f g l U w h L K α v Y B)
    (hc : Budget α l U s c) (hs : 0 < s) (hp : Steep f p q s)
    (hR : Global (densLaw f) w (2*L) Y R) (hd : C ⊆ B) :
    (∑ e ∈ C, (n:ℝ)*(portion e p q)^3) ≤ c*(C.card*L + R) := by
  choose! F h₁ h₂ h₃ hx using fun e he => witness H hc hs hp (hd (show e ∈ C from he))
  obtain ⟨hi,hdis⟩ := separated_image (F := F) H.fit.valid hd
    (fun e he => ⟨h₁ e he,h₂ e he,h₃ e he⟩) H.width
  have hu := hR (C.image F) (by
    intro e he
    obtain ⟨d,hd',rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hl,_,hr⟩ := H.fit.valid.1.proper _ (hd hd')
    exact ⟨⟨hl.trans (h₁ _ hd'),sub_pos.mp (H.width.trans_le (h₃ _ hd')),(h₂ _ hd').trans hr⟩,
      h₃ _ hd'⟩) hdis
  rw [Finset.sum_image hi] at hu
  refine (Finset.sum_le_sum hx).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hu) (by linarith [hc.small])

theorem crude (hb : Valid w B) (hw : 0 < w) (hd : C ⊆ B) (p q : ℝ) (n : ℕ) :
    (∑ e ∈ C, (n:ℝ)*(portion e p q)^3) ≤ n := by
  have dis := (separated_image (F := id) hb hd
    (fun e he => ⟨le_rfl,le_rfl,hb.2 _ (hd he)⟩) hw).2
  rw [Finset.image_id] at dis
  rw [← Finset.mul_sum]
  refine mul_le_of_le_one_right (Nat.cast_nonneg _) (le_trans (Finset.sum_le_sum ?_)
    (lengths (fun e he => hb.1.proper e (hd he)) dis))
  intro e he
  obtain ⟨hl,ht,hr⟩ := hb.1.proper e (hd he)
  have hi : portion e p q ≤ e.2-e.1 :=
    max_le (sub_le_sub (min_le_left ..) (le_max_left ..)) (sub_nonneg.mpr ht.le)
  exact (pow_le_of_le_one (le_max_right ..) (hi.trans (by linarith))
    (by decide : (3:ℕ) ≠ 0)).trans hi


def Control (f : ℝ → ℝ) (S : Bins) (c : (ℝ × ℝ) → ℝ)
    (w L α : ℝ) (Y : Fin n → ℝ) (R : ℝ) :=
  Global (densLaw (ext f)) w (2*L) Y R ∧
  ∀ v ∈ Icc (0:ℝ) (2*L), ∀ B, NearMax w 1 (criterion α v Y) B →
    ∀ d ∈ S, ∀ C ⊆ B, (∑ e ∈ C, (n:ℝ)*(portion e d.1 d.2)^3) ≤ c d*(C.card*L+R)

theorem coefficients (P : Conditions f D S l U) (α : ℝ) :
    ∃ c : (ℝ × ℝ) → ℝ, ∀ e ∈ S, ∃ s, 0 < s ∧ Steep (ext f) e.1 e.2 s ∧ Budget α l U s (c e) := by
  have hu := (P.lower 0 ⟨le_rfl,zero_le_one⟩).trans (P.upper 0 ⟨le_rfl,zero_le_one⟩)
  have hx (e) (he : e ∈ S) : ∃ c s, 0 < s ∧ Steep (ext f) e.1 e.2 s ∧ Budget α l U s c := by
    obtain ⟨F,s,_,_,_,hs,_,_,_,h⟩ := P.slope _ he
    obtain ⟨c,hc⟩ := SlopeSumContrast.budget P.pos hu hs α
    refine ⟨c,s,hs,?_,hc⟩
    intro x hx
    refine ⟨F x,h.ext_deriv _ hx,?_⟩
    simpa only [sq_abs] using pow_le_pow_left₀ hs.le (h.steep x (Ioo_subset_Icc_self hx)) 2
  choose! c hc using hx
  exact ⟨c,hc⟩

theorem expected (reg : Regime atTop N V W A) (hf : H1Density f)
    (P : Conditions f D S l U) (ha : 0 ≤ α) :
    ∃ c : (ℝ × ℝ) → ℝ, (∀ d ∈ S, 64 ≤ c d) ∧
      ∃ C > (0:ℝ), ∀ᶠ i in atTop, ∃ J : (Fin (N i) → ℝ) → ℝ,
        Integrable J (ScanPooled.data f (N i)) ∧ (∀ Y, 0 ≤ J Y) ∧
        W i * (∫ Y, J Y ∂ScanPooled.data f (N i)) ≤ C/(V i)^2 ∧
        ∀ᵐ Y ∂ScanPooled.data f (N i), Control f S c (A i) (V i) α Y (J Y) := by
  have := hf.prob
  obtain ⟨c,hc⟩ := coefficients P α
  have hc' (d) (hd : d ∈ S) : 64 ≤ c d := by
    obtain ⟨_,_,_,hu⟩ := hc _ hd
    exact hu.small
  obtain ⟨_,hm⟩ := MarkedPieces.model hf P
  obtain ⟨C,hC,hR⟩ := SlopeSumWide.expected reg hf P
  obtain ⟨_,h₀⟩ := SlopeSumSample.safe reg hf P ha (le_refl 0)
  obtain ⟨M,hM,hE⟩ := ShapeHeight.eventual_dens reg P.pos (P.pos.trans_le hm.ordered) 5
  refine ⟨c,hc',C+M,by positivity,?_⟩
  filter_upwards [hR,h₀,hE,reg.cube] with i hi hs he hcube
  obtain ⟨Z,hZ,hp,hz,hall⟩ := hi
  obtain ⟨hs,hw,_⟩ := hs
  let E := ShapeHeight.exceptional (ext f) (N i) (A i) l U 5
  obtain ⟨ht,hgood⟩ := he hm.dens hm.slopes
  have ht' : (ScanPooled.data f (N i)).real E ≤ M/(N i:ℝ)^5 := by
    unfold ScanPooled.data;rw [← hf.law_ext]; exact ht
  have hi' := (integrable_const (μ := ScanPooled.data f (N i)) (N i:ℝ)).indicator
    (show MeasurableSet E from ShapeHeight.exceptional_meas ..)
  have hn : 0 < (N i:ℝ) := by exact_mod_cast (by have := hs.sample;omega : 0 < N i)
  have hL : 1 ≤ V i := by linarith [hs.level]
  have hh := hs.small.1
  have hV := zero_lt_one.trans_le hL
  let F := E.indicator (fun _ => (N i:ℝ))
  have hF (Y) : 0 ≤ F Y := indicator_nonneg (fun _ _ => hn.le) _
  refine ⟨fun Y => Z Y + F Y,hZ.add hi',fun Y => add_nonneg (hp Y) (hF Y),?_,?_⟩
  · unfold F
    rw [integral_add hZ hi',integral_indicator (show MeasurableSet E from
      ShapeHeight.exceptional_meas ..),setIntegral_const,smul_eq_mul,mul_add,add_div]
    refine add_le_add hz ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right ht' hn.le) hh.le).trans ?_)
    have hu := pow_le_pow_left₀ hV.le hs.cap 2
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hs.small.2 (sq_nonneg (V i)),hu]
  filter_upwards [hall] with Y hy
  refine ⟨fun B hB hd => (hy B hB hd).trans (le_add_of_nonneg_right (hF Y)),?_⟩
  intro v hv B hfit d hd I hI
  obtain ⟨s,hs',hsteep,hb⟩ := hc d hd
  by_cases h : Y ∈ E
  · unfold F
    rw [indicator_of_mem h]
    refine (crude hfit.valid hs.width hI _ _ _).trans ?_
    have hx := hp Y
    exact le_trans (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) I.card) hV.le])
      (le_mul_of_one_le_left (by positivity) (by linarith [hb.small] : 1 ≤ c d))
  unfold F
  rw [indicator_of_notMem h,add_zero]
  have hu : A i ≤ W i := by
    linarith only [hw,mul_le_mul_of_nonneg_right hL hs.width.le,hs.width]
  exact aggregate ⟨hm.dens,hm.slopes,P.pos,hm.ordered,hs.width,hu,hL,hs.sample,hcube,
    hfit,ha,hv,hgood Y h⟩ hb hs' hsteep hy hI

end OracleCount.Penalised.Extreme.Fast.SlopeSumCubic
