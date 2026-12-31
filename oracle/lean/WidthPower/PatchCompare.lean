module
public import WidthPower.Compare
import Mathlib.Tactic

/-! The comparison of the power a with least squares, summed over all bins between two cuts. -/
noncomputable section
@[expose] public section
namespace OracleCount.WidthPower
open Real Set Filter MeasureTheory Penalised
open Penalised.Extreme.Fast.Bias (phi)

variable {a p v s t L U U₀ κ w y : ℝ} {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {C E : Bins}

private theorem near_sup {S : Set ℝ} (hS : S.Nonempty) {φ : ℝ → ℝ} (h0 : ∀ x ∈ S, 0 ≤ φ x)
    {M : ℝ} (hM : ∀ x ∈ S, φ x ≤ M) : ∃ x ∈ S, ∀ y ∈ S, φ y ≤ 2*φ x := by
  by_contra! h
  obtain ⟨x₀,hx₀⟩ := hS
  obtain ⟨x₁,hx₁,h1⟩ := h x₀ hx₀
  have hpos : 0 < φ x₁ := (mul_nonneg zero_le_two (h0 _ hx₀)).trans_lt h1
  have grow : ∀ k : ℕ, ∃ x ∈ S, 2^k*φ x₁ ≤ φ x := by
    intro k
    induction k with
    | zero => exact ⟨x₁,hx₁,by simp⟩
    | succ k ih =>
      obtain ⟨x,hx,h2⟩ := ih
      obtain ⟨z,hz,h3⟩ := h x hx
      exact ⟨z,hz,by rw [pow_succ]; linarith⟩
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (M/φ x₁) (by norm_num : (1:ℝ) < 2)
  obtain ⟨x,hx,h2⟩ := grow k
  exact ((div_lt_iff₀ hpos).mp hk).not_ge (h2.trans (hM x hx))

theorem refines_cuts {e : ℝ × ℝ} (hr : Refines C E) (hE : FreePartition E) (he : e ∈ E) :
    HasCuts {e.1,e.2} C := by
  intro z hz c hc
  obtain ⟨d,hd,h1,h2⟩ := hr c hc
  have hle := (hE.proper e he).2.1.le
  rcases hE.sep d hd e he with h|h|h
  · subst h
    rcases Finset.mem_insert.mp hz with h|h
    · right; rw [h]; exact h1
    · left; rw [Finset.mem_singleton.mp h]; exact h2
  · left
    rcases Finset.mem_insert.mp hz with h'|h'
    · rw [h']; exact h2.trans h
    · rw [Finset.mem_singleton.mp h']; exact (h2.trans h).trans hle
  · right
    rcases Finset.mem_insert.mp hz with h'|h'
    · rw [h']; exact (hle.trans h).trans h1
    · rw [Finset.mem_singleton.mp h']; exact h.trans h1

/-- Contribution of one bin to the criterion. -/
def score (a p : ℝ) (X : Fin n → ℝ) (e : ℝ × ℝ) :=
  n*((e.2-e.1)*phi a (sampleHeight X e.1 e.2)) - p*(sampleHeight X e.1 e.2^a*(1-sampleMass X e.1 e.2))

/-- Loss, energy, noise and price of a partition between two cuts. -/
def burden (f : ℝ → ℝ) (X : Fin n → ℝ) (E : Bins) (p w y U s t : ℝ) :=
  n*(2*(∫ x in s..t, (ext f x-histogram X E x)^2) + 4*w^2*h1Energy f + 12*y) + p*U/w

/-- On each bin the score for the power a is a multiple of the least squares score, plus a term
common to all partitions, plus κ times an amount whose sum over the bins is bounded. -/
theorem bin_compare (hf : H1Density f) (hn : 0 < n) (hw : 0 < w) (hp : 0 ≤ p)
    (hE : Valid w E) (hU₀ : 0 ≤ U₀) (hy : NoiseBound f w univ X y) :
    ∃ β : ℝ × ℝ → ℝ, (∀ e ∈ E, 0 ≤ β e) ∧ (∀ s t, 0 ≤ s → s < t → t ≤ 1 → HasCuts {s,t} E →
        ∑ e ∈ children E (s,t), β e ≤ burden f X E p w y U₀ s t) ∧
      ∀ e ∈ E, ∀ a v κ L U : ℝ, Band a v κ L U → U ≤ U₀ → (∀ x ∈ Icc e.1 e.2, ext f x ∈ Icc L U) →
        sampleHeight X e.1 e.2 ∈ Icc L U →
        |common a v L U (ext f) X e.2-common a v L U (ext f) X e.1 -
          (score a p X e-v^(a-1)*score 1 p X e)| ≤ κ*β e := by
  classical
  have hd := hf.dens
  obtain ⟨C,hC,hs,hr⟩ := exists_fine hE hw
  let g₀ := (Ioc (0:ℝ) 1).indicator (deriv f)
  have hm1 (l u : ℝ) (h2 : 0 ≤ l) (h3 : l ≤ u) (h4 : u ≤ 1) : |massErr (ext f) X l u| ≤ 1 := by
    have h5 := mass_bounds X l u
    have h6 : 0 ≤ prim (ext f) u-prim (ext f) l := sub_nonneg.mpr (hd.mono h3)
    have h7 : prim (ext f) u-prim (ext f) l ≤ 1 := by
      have := hd.mono h2; have := hd.mono h4
      rw [prim_zero] at *; rw [hd.prim_one] at *; linarith
    unfold massErr
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hsel (c) (hc : c ∈ C) : ∃ x ∈ Icc c.1 c.2, ∀ z ∈ Icc c.1 c.2,
      |massErr (ext f) X c.1 z| ≤ 2*|massErr (ext f) X c.1 x| := by
    obtain ⟨h2,h3,h4⟩ := hC.1.proper c hc
    exact near_sup (nonempty_Icc.mpr h3.le) (fun _ _ => abs_nonneg _)
      (M := 1) fun x hx => hm1 _ _ h2 hx.1 (hx.2.trans h4)
  choose! T hT hTs using hsel
  have hnoise := hy C hC hs C Finset.Subset.rfl (fun _ _ => mem_univ _) (fun c => c.1) T
    fun c hc => ⟨le_rfl,(hT c hc).1,(hT c hc).2⟩
  let G := fun c : ℝ × ℝ => massErr (ext f) X c.1 (T c)^2/w
  have hG (c) : 0 ≤ G c := by unfold G; positivity
  let β := fun e : ℝ × ℝ => n*(2*(∫ x in e.1..e.2, (ext f x-histogram X E x)^2) +
    4*w^2*(∫ x in e.1..e.2, g₀ x^2) + 12*∑ c ∈ children C e, G c) + p*U₀/w*(e.2-e.1)
  refine ⟨β,fun e he => ?_,?_,?_⟩
  · have h3 := (hE.1.proper e he).2.1.le
    have q1 := intervalIntegral.integral_nonneg_of_forall (μ := volume) h3
      (fun x => sq_nonneg (ext f x-histogram X E x))
    have q2 := intervalIntegral.integral_nonneg_of_forall (μ := volume) h3
      (fun x => sq_nonneg (g₀ x))
    have q3 := Finset.sum_nonneg fun c (_ : c ∈ children C e) => hG c
    have q4 := sub_nonneg.mpr h3
    unfold β
    positivity
  · intro s t h0 hst h1 hz
    unfold β
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib,
      Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum]
    have r1 := sum_children_interval hE.1 hz h0 hst.le h1
      ((hE.1.integrate X (fun c x => (ext f x-c)^2)
        (fun _ => (hd.cont.sub continuous_const).pow 2)).1.mono_set (by
          rw [uIcc_of_le hst.le,uIcc_of_le zero_le_one]; exact Icc_subset_Icc h0 h1))
    have r2 := sum_children_interval hE.1 hz h0 hst.le h1 (hd.sq s t)
    have r3 := telescope hE.1 hz h0 hst h1 id
    simp only [id] at r3
    rw [r1,r2,r3]
    have r4 : (∫ x in s..t, g₀ x^2) ≤ h1Energy f := by
      unfold h1Energy derivativeEnergy
      exact intervalIntegral.integral_mono_interval h0 hst.le h1 (ae_of_all _ fun _ => sq_nonneg _)
        (hd.sq 0 1)
    have r5 : ∑ e ∈ children E (s,t), ∑ c ∈ children C e, G c ≤ y := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
        Finset.sum_nonneg fun c _ => hG c).trans ?_
      rw [hr.sum_children hE.1 hC.1]
      exact hnoise
    have r6 : p*U₀/w*(t-s) ≤ p*U₀/w := mul_le_of_le_one_right (by positivity) (by linarith)
    change n*(2*(∫ x in s..t, (ext f x-histogram X E x)^2) + 4*w^2*(∫ x in s..t, g₀ x^2) + _) + _ ≤ _
    unfold burden
    gcongr
  intro e heE a v κ L U h hUU hb hg
  obtain ⟨h2,h3,h4⟩ := hE.1.proper e heE
  have hκ := h.nonneg
  let H := common a v L U (ext f) X
  have hbin : |H e.2-H e.1 - n*((e.2-e.1)*gapP a v (sampleHeight X e.1 e.2))| ≤
      n*(κ*(2*(∫ x in e.1..e.2, (ext f x-histogram X E x)^2) + 4*w^2*(∫ x in e.1..e.2, g₀ x^2) +
        12*∑ c ∈ children C e, G c)) := by
    have hcut := refines_cuts hr hE.1 heE
    let g := sampleHeight X e.1 e.2
    have hcell (c) (hc : c ∈ children C e) := by
      obtain ⟨hcC,h5,h6⟩ := Finset.mem_filter.mp hc
      obtain ⟨h7,h8,h9⟩ := hC.1.proper c hcC
      exact cell_compare (N := 2*|massErr (ext f) X c.1 (T c)|) h hd hn h7 h8 h9 hw (hC.2 c hcC)
        (hs c hcC) (fun x hx => hb x ⟨h5.trans hx.1,hx.2.trans h6⟩) hg (hTs c hcC)
    have t1 := telescope hC.1 hcut h2 h3 h4 H
    have t2 : (∑ c ∈ children C e, n*((c.2-c.1)*gapP a v g + gapQ a v g*
        (sampleMass X c.1 c.2-(c.2-c.1)*g))) = n*((e.2-e.1)*gapP a v g) := by
      have w1 := hr.sum_width hE.1 hC.1 heE
      have w2 := hr.sum_sampleMass hE.1 hC.1 heE X
      have w3 : ∑ c ∈ children C e, (sampleMass X c.1 c.2-(c.2-c.1)*g) = 0 := by
        rw [Finset.sum_sub_distrib,← Finset.sum_mul,w1,w2,← height_mass X h3]
        exact sub_self _
      rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,w1,w3]
      ring
    have t3 : (∑ c ∈ children C e, ∫ x in c.1..c.2, (ext f x-g)^2) =
        ∫ x in e.1..e.2, (ext f x-histogram X E x)^2 := by
      have hi : IntervalIntegrable (fun x => (ext f x-g)^2) volume e.1 e.2 :=
        ((hd.cont.sub continuous_const).pow 2).intervalIntegrable _ _
      refine (sum_children_interval hC.1 hcut h2 h3.le h4 hi).trans ?_
      rw [intervalIntegral.integral_of_le h3.le,intervalIntegral.integral_of_le h3.le,
        ← integral_Ico_eq_integral_Ioc,← integral_Ico_eq_integral_Ioc]
      exact setIntegral_congr_fun measurableSet_Ico fun x hx => by
        simp only [g]; rw [hE.1.histogram_eq X heE hx]
    have t4 := sum_children_interval hC.1 hcut h2 h3.le h4 (hd.sq e.1 e.2)
    have hsum := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hcell)
    rw [Finset.sum_sub_distrib,t2] at hsum
    change |(∑ c ∈ children C e, (H c.2-H c.1)) - _| ≤ _ at hsum
    rw [t1] at hsum
    refine hsum.trans_eq ?_
    rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,
      ← Finset.mul_sum,← Finset.mul_sum,t3,t4,← Finset.mul_sum]
    have t5 : ∑ c ∈ children C e, (2*|massErr (ext f) X c.1 (T c)|)^2/w =
        4*∑ c ∈ children C e, G c := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      unfold G; rw [mul_pow,sq_abs]; ring
    rw [t5]; ring
  have hfee : |p*((sampleHeight X e.1 e.2^a-v^(a-1)*sampleHeight X e.1 e.2)*
      (1-sampleMass X e.1 e.2))| ≤ κ*(p*U₀/w*(e.2-e.1)) := by
    obtain ⟨g1,g2⟩ := hg
    have g0 := h.pos.trans_le g1
    obtain ⟨m1,m2⟩ := mass_bounds X e.1 e.2
    rw [abs_mul,abs_of_nonneg hp,abs_mul,abs_of_nonneg (sub_nonneg.mpr m2)]
    have e1 : sampleHeight X e.1 e.2^a-v^(a-1)*sampleHeight X e.1 e.2 =
        sampleHeight X e.1 e.2*(sampleHeight X e.1 e.2^(a-1)-v^(a-1)) := by
      have : sampleHeight X e.1 e.2^a = sampleHeight X e.1 e.2^(a-1)*sampleHeight X e.1 e.2 := by
        rw [← rpow_add_one g0.ne',sub_add_cancel]
      rw [this]; ring
    rw [e1,abs_mul,abs_of_pos g0]
    have e2 : sampleHeight X e.1 e.2*|sampleHeight X e.1 e.2^(a-1)-v^(a-1)| ≤ U₀*κ :=
      mul_le_mul (g2.trans hUU) (h.close _ ⟨g1,g2⟩) (abs_nonneg _) hU₀
    have e3 : 1 ≤ (e.2-e.1)/w := (one_le_div hw).mpr (hE.2 e heE)
    calc
      _ ≤ p*(U₀*κ*1) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul e2 (by linarith) (by linarith) ?_) hp
        positivity
      _ ≤ p*(U₀*κ*((e.2-e.1)/w)) := by gcongr
      _ = _ := by ring
  have hid : score a p X e-v^(a-1)*score 1 p X e =
      n*((e.2-e.1)*gapP a v (sampleHeight X e.1 e.2)) -
      p*((sampleHeight X e.1 e.2^a-v^(a-1)*sampleHeight X e.1 e.2)*(1-sampleMass X e.1 e.2)) := by
    unfold score gapP
    rw [rpow_one]; ring
  rw [hid]
  have h5 := (abs_add_le _ _).trans (add_le_add hbin hfee)
  refine le_trans (le_of_eq ?_) (h5.trans_eq ?_)
  · congr 1; ring
  · unfold β; ring

end OracleCount.WidthPower
