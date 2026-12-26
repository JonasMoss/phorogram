module

public import PseudoRegular.Endpoint
public import PseudoRegular.Transfer
public import PseudoRegular.Calibration
public import PseudoRegular.CodeGeometry
public import PseudoRegular.Placement
import Mathlib.Tactic

/-! A single fixed-family test and two endpoint tests cover all real placements. -/
open MeasureTheory ProbabilityTheory Real Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot

variable {ι : Type} [Fintype ι] {f : ℝ → ℝ} {n D : ℕ} {a M η v b : ℝ}

private theorem sum_draw (h : H1Density f) (hn : 0 < n) (X : Fin n → ℝ)
    (e : ι → ℝ × ℝ) (hp : ∀ i, 0 ≤ (e i).1 ∧ (e i).1 < (e i).2 ∧ (e i).2 ≤ 1) :
    |∑ i, centeredBin (densLaw f) n (draw n X) (e i).1 (e i).2| =
      |∑ i, sampleGap f X (e i)| * scale n := by
  have hh (i) := centeredBin_draw h hn X (e := e i) (hp i).1 (hp i).2.1 (hp i).2.2
  simp_rw [hh,← Finset.mul_sum,abs_mul,abs_of_pos (scale_pos hn),mul_comm (scale n)]

theorem control_placement (h : H1Density f) (ha : 0 < a) (hm : 0 < M)
    (hf : DensityBound (densLaw f) M) (he : 0 < η) (he' : η ≤ 1)
    (hc : Calibrated n D a M η v b) (X : Fin n → ℝ) (g e : ι → ℝ × ℝ)
    (hn : (Fintype.card ι:ℝ) ≤ (2/a)*scale n)
    (hg : ∀ i, 0 ≤ (g i).1 ∧ (g i).1 < (g i).2 ∧ (g i).2 ≤ 1)
    (hp : ∀ i, 0 ≤ (e i).1 ∧ (e i).2 ≤ 1 ∧ a ≤ scale n * width (e i) ∧
      (e i).1 - (g i).1 ∈ Ico (0:ℝ) (1/D) ∧ (e i).2 - (g i).2 ∈ Ico (0:ℝ) (1/D))
    (hfix : |∑ i, sampleGap f X (g i)| ≤ a/2)
    (hl : draw n X ∉ endpointBad (densLaw f) n (1/D) v (scale n) (2/a) (fun i => (g i).1))
    (hr : draw n X ∉ endpointBad (densLaw f) n (1/D) v (scale n) (2/a) (fun i => (g i).2)) :
    |∑ i, sampleGap f X (e i)| ≤ a := by
  have : IsProbabilityMeasure (densLaw f) := by rw [← h.law_ext]; exact h.dens.prob
  have ht := scale_pos hc.pos
  have hb : 0 < b := by rw [hc.base]; positivity
  have hstep (i) : 1/(D:ℝ) ≤ (e i).2 - (e i).1 := by
    apply le_of_mul_le_mul_left _ ht
    exact hc.small.trans ((half_le_self ha.le).trans (hp i).2.2.1)
  have hd := hc.grid
  have hproper (i) : 0 ≤ (e i).1 ∧ (e i).1 < (e i).2 ∧ (e i).2 ≤ 1 :=
    ⟨(hp i).1,sub_pos.mp (lt_of_lt_of_le (by positivity) (hstep i)),(hp i).2.1⟩
  apply le_of_mul_le_mul_right _ ht
  rw [← sum_draw h hc.pos X e hproper]
  refine le_trans (transfer_sum (draw n X) (l := fun i => (e i).1) (r := fun i => (e i).2)
    (L := fun i => (g i).1) (R := fun i => (g i).2) (ε := a/2)
    ht hb he he' (ht.trans_le hc.high) hm hn ?_ ?_ ?_ ?_ ?_ ?_)
    (mul_le_mul_of_nonneg_right hc.budget ht.le)
  · intro i
    obtain ⟨_,_,_,hl',hr'⟩ := hp i
    exact ⟨sub_nonneg.mp hl'.1,by linarith [hr'.2,hstep i],sub_nonneg.mp hr'.1⟩
  · intro i
    obtain ⟨_,_,hw,hl',hr'⟩ := hp i
    have hn' := hc.pos
    refine ⟨?_,mul_pos (by positivity) (sub_pos.mpr (hg i).2.1),?_⟩
    · rw [hc.base,← scale_cube]
      unfold width at hw
      linarith only [mul_le_mul_of_nonneg_right hw (sq_nonneg (scale n))]
    · rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hc.move
      rw [abs_le]
      constructor <;> linarith [hl'.1,hl'.2,hr'.1,hr'.2]
  · intro i
    obtain ⟨hL,hR,hU⟩ := hg i
    obtain ⟨_,hu,_,hl',hr'⟩ := hp i
    refine ⟨?_,hf.short hm hc.mass hL ((hproper i).2.1.le.trans hu) hl',
      hf.short hm hc.mass (hL.trans hR.le) hu hr'⟩
    rw [mul_left_comm M]
    exact mul_le_mul_of_nonneg_left (hf _ _ hL hR.le hU) (Nat.cast_nonneg _)
  · rw [sum_draw h hc.pos X g hg]
    exact mul_le_mul_of_nonneg_right hfix ht.le
  · apply le_of_not_ge
    intro hbad
    refine hl ⟨fun i => (e i).1,?_,hbad⟩
    intro i
    have hx := (hp i).2.2.2.1
    exact ⟨sub_nonneg.mp hx.1,le_min ((hproper i).2.1.le.trans (hp i).2.1) (by linarith [hx.2])⟩
  · apply le_of_not_ge
    intro hbad
    refine hr ⟨fun i => (e i).2,?_,hbad⟩
    intro i
    have hx := (hp i).2.2.2.2
    exact ⟨sub_nonneg.mp hx.1,le_min (hp i).2.1 (by linarith [hx.2])⟩


theorem codeTails (h : H1Density f) (K : ℕ → ℕ) : CodeTails f K := by
  have : IsProbabilityMeasure (densLaw f) := by rw [← h.law_ext]; exact h.dens.prob
  intro a ha
  obtain ⟨M,hm,hf⟩ := densityBound_exists h
  obtain ⟨η,C,D,he,he',hC,hcal⟩ := calibrate ha hm
  obtain ⟨c,hc,hfixed⟩ := fixed_family_exp h (half_pos ha) (half_pos ha)
  let A := 2+4*(1/(a/2))
  let B := 1+4*(2/a)
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  refine ⟨D,C,A+(B+B),min c (1/2),hC,by positivity,by positivity,?_⟩
  filter_upwards [hcal,hfixed] with n hcal' hfixed'
  obtain ⟨hd,v,b,hb⟩ := hcal'
  have ht := scale_pos hb.pos
  have hD := hb.grid
  have hδ : 0 < 1/(D n:ℝ) := by positivity
  have ha' : scale n / D n ≤ a := by
    simpa only [← mul_div_assoc,mul_one] using hb.small.trans (half_le_self ha.le)
  refine ⟨hD,ha',hd,?_⟩
  intro S hs _
  let P := poissonSample (densLaw f) n
  let E := codeFailure f n (D n) a a S
  let g : Slot S → ℝ × ℝ := rounded (D n)
  let F := draw n '' {X | a/2 ≤ |∑ i, sampleGap f X (g i)|}
  let W := endpointBad (densLaw f) n (1/(D n:ℝ)) v (scale n) (2/a) (ι := Slot S)
  let L := W (fun i => (g i).1)
  let R := W (fun i => (g i).2)
  by_cases hne : E.Nonempty
  swap
  · change P.real E ≤ _
    rw [not_nonempty_iff_eq_empty.mp hne,measureReal_empty]
    positivity
  obtain ⟨w,hw⟩ := hne
  obtain ⟨_,e,_,hp,_⟩ := failure_slots hb.pos hD ha' hw
  have hdis := rounded_disjoint hD hs
  obtain ⟨hn,hg,hgw,hl,hr⟩ := placement_geometry (g := g) ht ha hδ hb.small hdis
    (rounded_nonneg hD hs) hp
  have hsub : E ⊆ F ∪ (L ∪ R) := by
    intro y hy
    obtain ⟨X,e',rfl,hp',hbad⟩ := failure_slots hb.pos hD ha' hy
    by_contra hno
    simp only [mem_union,not_or] at hno
    have hfix : |∑ i, sampleGap f X (g i)| ≤ a/2 := le_of_not_ge
      (fun hh => hno.1 ⟨X,hh,rfl⟩)
    exact hbad.not_ge (control_placement h ha hm hf he he' hb X g e' hn hg hp' hfix
      hno.2.1 hno.2.2)
  let Z := exp (-(min c (1/2) * scale n))
  have hF : P.real F ≤ A*Z := by
    refine (hfixed' g hg hdis hgw).trans (mul_le_mul_of_nonneg_left (exp_monotone ?_) hA.le)
    exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) ht.le)
  have hw' (z : Slot S → ℝ) (hz : ∀ i, z i ∈ Icc (0:ℝ) 1)
      (hsep : Pairwise (fun i j => Disjoint (Ico (z i) (min 1 (z i+1/D n)))
        (Ico (z j) (min 1 (z j+1/D n))))) : P.real (W z) ≤ B*Z := by
    refine (endpoint_prob hf hm hb.mass ht (by positivity) hb.high hδ hn z hz hsep).trans
      (mul_le_mul_of_nonneg_left (exp_monotone ?_) hB.le)
    linarith only [mul_le_mul_of_nonneg_right (min_le_right c (1/2)) ht.le]
  have hL : P.real L ≤ B*Z := hw' _ (fun i => ⟨(hg i).1,(hg i).2.1.le.trans (hg i).2.2⟩) hl
  have hR : P.real R ≤ B*Z := hw' _ (fun i => ⟨(hg i).1.trans (hg i).2.1.le,(hg i).2.2⟩) hr
  change P.real E ≤ (A+(B+B))*Z
  rw [add_mul A,add_mul B B]
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add hF ((measureReal_union_le _ _).trans (add_le_add hL hR))))

end OracleCount.PseudoRegular
