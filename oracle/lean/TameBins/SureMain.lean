module

public import TameBins.SureLow
import Mathlib.Tactic

/-!
# The formula for the number of bins, almost surely, for an index between 1 and 3/2

`low_sure`: the number of bins and the shares, off events whose probabilities have a finite sum.
`SureHolds` is `Total.Holds` with such events. `sure_holds` and `sure_contents` are the results for
the densities with index in `(1, 3/2)`.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Sure
open TameBins.Profile TameBins.Profile.Tails TameBins.Sparse.Ends TameBins.Total
open TameBins.Sparse TameBins.Sparse.Step TameBins.Profile.Assembly
open OracleCount OracleCount.SharpCount

variable {ρ : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {A : ℕ → ℝ} {w : ℕ → ℝ} {H : Finset End}

/-! ### The formula off rare events -/

/-- `Holds` with probabilities of failure that have a finite sum. -/
def SureHolds (ρ : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (D : Set ℝ) : Prop :=
  (∀ᶠ n in atTop, (∀ k, Integrable (dens ρ f n k)) ∧ 0 < mean ρ f n 0 ∧
    HasSum (fun k => mean ρ f n (k + 1)) (mean ρ f n 0)) ∧
  ∀ ε : ℝ, 0 < ε → Surely f D fun n c => |(c.length : ℝ) / mean ρ f n 0 - 1| ≤ ε ∧
    (∑' k, |(c.count (k + 1) : ℝ) - mean ρ f n (k + 1)|) / mean ρ f n 0 ≤ ε

theorem SureHolds.holds (h : SureHolds ρ f D) : Holds ρ f D :=
  ⟨h.1, fun ε hε => (h.2 ε hε).likely⟩

/-- **The formula is the centre.** If the number of bins divided by some `T n` and the shares have
limits off rare events, and the formula holds in probability, then it holds off rare events. The
scale `T` may depend on `ε`. -/
theorem sure_holds_of (hf : Density f) {q : ℕ → ℝ} {γ : ℝ} (hγ : 0 < γ) (hq : ∀ k, 0 ≤ q k) (hq1 : HasSum q 1)
    (hS : ∀ ε : ℝ, 0 < ε → ∃ T : ℕ → ℝ, (∀ᶠ n in atTop, 0 < T n) ∧ Surely f D fun n c =>
      |(c.length : ℝ) / T n - γ| ≤ ε ∧ ∑' k, |share c (k + 1) - q k| ≤ ε)
    (h : Holds ρ f D) : SureHolds ρ f D := by
  refine ⟨h.1, fun ε hε => ?_⟩
  obtain ⟨η, hη, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 8 ∧ 24 * η ≤ ε :=
    ⟨min (1 / 8) (ε / 24), by positivity, min_le_left _ _, by linarith [min_le_right (1 / 8) (ε / 24)]⟩
  have hg : 0 < η * γ := by positivity
  obtain ⟨T, hT, h1⟩ := hS (min (η * γ) η) (lt_min hg hη)
  -- one sample shows where the centre is
  have hdet : ∀ᶠ n in atTop, |T n * γ / mean ρ f n 0 - 1| ≤ 3 * η ∧
      ∑' k, |mean ρ f n (k + 1) / mean ρ f n 0 - q k| ≤ 4 * η := by
    have h4 := likely_of hf h1.likely (h.2 η hη) (R := fun n _ =>
      0 < T n → 0 < mean ρ f n 0 → HasSum (fun k => mean ρ f n (k + 1)) (mean ρ f n 0) →
        |T n * γ / mean ρ f n 0 - 1| ≤ 3 * η ∧
        ∑' k, |mean ρ f n (k + 1) / mean ρ f n 0 - q k| ≤ 4 * η)
      (.of_forall fun n c ⟨a1, a2⟩ ⟨a3, a4⟩ hT0 hN hs => by
        have a1 := a1.trans (min_le_left _ _)
        have a2 := a2.trans (min_le_right _ _)
        set N := mean ρ f n 0
        set r := (c.length : ℝ) / N
        have hr : r ≤ 5 / 4 := by linarith [(abs_le.1 a3).2]
        have hr0 : 0 ≤ r := by positivity
        constructor
        · have b1 : |(c.length : ℝ) - T n * γ| ≤ η * (T n * γ) := by
            have e : (c.length : ℝ) - T n * γ = ((c.length : ℝ) / T n - γ) * T n := by field_simp
            rw [e, abs_mul, abs_of_pos hT0]
            exact (mul_le_mul_of_nonneg_right a1 hT0.le).trans_eq (by ring)
          set t := T n * γ / N
          have ht0 : 0 ≤ t := by positivity
          have b2 : |r - t| ≤ η * t := by
            have e : r - t = ((c.length : ℝ) - T n * γ) / N := by simp only [r, t]; ring
            rw [e, abs_div, abs_of_pos hN, div_le_iff₀ hN]
            refine b1.trans_eq ?_
            simp only [t]; field_simp
          have b3 := abs_le.1 b2
          have b4 := abs_le.1 a3
          have b5 : t ≤ 5 / 3 := by nlinarith
          exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
        · have s1 := Total.summable_share c
          have s2 : Summable fun k => mean ρ f n (k + 1) / N := hs.summable.div_const N
          have s3 : Summable fun k => |(c.count (k + 1) : ℝ) - mean ρ f n (k + 1)| / N := by
            refine Summable.div_const ?_ N
            have : Summable fun k => (c.count (k + 1) : ℝ) :=
              (s1.mul_left (c.length : ℝ)).congr fun k => (count_eq_share c (k + 1)).symm
            exact (this.sub hs.summable).abs
          have s4 : Summable fun k => |share c (k + 1) - q k| := (s1.sub hq1.summable).abs
          have s5 : Summable fun k => |r - 1| * share c (k + 1) := s1.mul_left _
          have b1 : ∑' k, share c (k + 1) ≤ 1 + η := by
            have := (s1.tsum_le_tsum (fun k => show share c (k + 1) ≤
              |share c (k + 1) - q k| + q k by linarith [le_abs_self (share c (k + 1) - q k)])
              (s4.add hq1.summable))
            rw [s4.tsum_add hq1.summable, hq1.tsum_eq] at this
            linarith
          have b2 := (s2.sub hq1.summable).abs.tsum_le_tsum (g := fun k =>
            |(c.count (k + 1) : ℝ) - mean ρ f n (k + 1)| / N + |r - 1| * share c (k + 1) +
              |share c (k + 1) - q k|) (fun k => by
              have hk : 0 ≤ share c (k + 1) := by unfold share; positivity
              have e : mean ρ f n (k + 1) / N - q k = -(((c.count (k + 1) : ℝ) -
                mean ρ f n (k + 1)) / N) + (r - 1) * share c (k + 1) + (share c (k + 1) - q k) := by
                rw [count_eq_share c (k + 1)]; simp only [r]; ring
              rw [e]
              refine (abs_add_le _ _).trans (add_le_add_left ((abs_add_le _ _).trans_eq ?_) _)
              rw [abs_neg, abs_div, abs_of_pos hN, abs_mul, abs_of_nonneg hk])
              ((s3.add s5).add s4)
          rw [(s3.add s5).tsum_add s4, s3.tsum_add s5, tsum_div_const, tsum_mul_left] at b2
          have b3 : |r - 1| * ∑' k, share c (k + 1) ≤ η * (1 + η) :=
            mul_le_mul a3 b1 (tsum_nonneg fun k => by unfold share; positivity) hη.le
          have b4 : (∑' k, |(c.count (k + 1) : ℝ) - mean ρ f n (k + 1)|) / N ≤ η := a4
          nlinarith)
    filter_upwards [h4.eventually_lt_const one_pos, hT, h.1] with n h5 h6 h7
    have := hf.prob_samples n
    by_contra hc
    refine h5.not_ge ((probReal_univ (μ := samples f n)).symm.trans_le
      (measureReal_mono (fun X _ hX => ?_) (measure_ne_top _ _)))
    obtain ⟨⟨c, hc1⟩, h8⟩ := hX
    exact hc (h8 c hc1 h6 h7.2.1 h7.2.2)
  refine h1.mono hf ?_
  filter_upwards [hdet, hT, h.1] with n h34 hT0 hNs X hX
  refine ⟨hX.1, fun c hc => ?_⟩
  have a1 := (hX.2 c hc).1.trans (min_le_left _ _)
  have a2 := (hX.2 c hc).2.trans (min_le_right _ _)
  obtain ⟨h3, h4⟩ := h34
  obtain ⟨-, hN, hs⟩ := hNs
  set N := mean ρ f n 0
  have b1 : |(c.length : ℝ) / N - 1| ≤ 6 * η := by
    set t := T n * γ / N
    have ht0 : 0 ≤ t := by positivity
    have ht : t ≤ 2 := by linarith [(abs_le.1 h3).2]
    have e : (c.length : ℝ) / N - t = ((c.length : ℝ) / T n - γ) * (T n / N) := by
      simp only [t]; field_simp
    have b2 : |(c.length : ℝ) / N - t| ≤ η * t := by
      rw [e, abs_mul, abs_of_pos (div_pos hT0 hN)]
      refine (mul_le_mul_of_nonneg_right a1 (div_pos hT0 hN).le).trans_eq ?_
      simp only [t]; ring
    have b3 := abs_sub_le ((c.length : ℝ) / N) t 1
    nlinarith
  have hs1 : HasSum (fun k => mean ρ f n (k + 1) / N) 1 := by
    have := hs.div_const N
    rwa [div_self hN.ne'] at this
  exact ⟨b1.trans (by linarith), (total_close (N := fun k => mean ρ f n (k + 1)) (η := 6 * η) hN
    (by linarith) hq hq1 hs1 b1 (a2.trans (by linarith)) (h4.trans (by linarith))).trans
      (by linarith)⟩

/-! ### The density -/

/-- **The number and the contents of the bins, for index in `(1, 3/2)`**, off rare events. -/
theorem low_sure (hρ : IsProfile ρ) (hf : Shape f) (hl : LogShape f) (hD : IsDomain f D)
    (h1 : 1 < index f) (h2 : index f < 3 / 2) (hH : ∀ e, e ∈ H ↔ Leads f (index f).toReal e)
    (hne : H.Nonempty) {A : End → ℕ → ℝ} (hA : ∀ e ∈ H, Level f e (A e)) {W : ℕ → ℝ}
    (hW : ∀ k, W k = weight ρ (index f).toReal k / (index f).toReal) {ε : ℝ} (hε : 0 < ε) :
    Surely f D fun n c => |(c.length : ℝ) / ∑ e ∈ H, A e n - W 0| ≤ ε ∧
      ∑' k, |share c (k + 1) - W (k + 1) / W 0| ≤ ε := by
  classical
  have hd := hf.density
  obtain ⟨hp1, hp2⟩ := index_real h1 h2
  obtain ⟨e₀, he₀⟩ := id hne
  obtain ⟨hw, hq, -⟩ := laws_goal ρ hρ
  have hint := (hw _ ⟨hp1, hp2⟩).2
  have hW0 : 0 < W 0 := by rw [hW]; exact div_pos (hw _ ⟨hp1, hp2⟩).1 (by linarith)
  have hq0 := (hq _ ⟨hp1.le, hp2⟩).1
  have hq1 := (hq _ ⟨hp1.le, hp2⟩).2
  have hlaw (k : ℕ) : lawOf ρ (index f).toReal k = W k / W 0 := by
    rw [lawOf, ite_eq_right hp1.ne', hW, hW, div_div_div_cancel_right₀ (by linarith)]
  simp only [hlaw] at hq0 hq1
  -- the exponent for the prices
  obtain ⟨κ, hκ, hκp⟩ : ∃ κ : ℝ, 2 / 3 < κ ∧ κ < 1 / ((index f).toReal / 2 + 3 / 4) := by
    refine exists_between ?_
    rw [lt_div_iff₀ (by linarith)]; linarith
  rw [lt_div_iff₀ (by linarith)] at hκp
  have hκ1 : κ ≤ 1 := by nlinarith
  have hrest := rest_price hκ hκ1 hκp hf hl hD h1 h2 hH he₀ (hA e₀ he₀)
  set p := (index f).toReal
  set b := 1 - κ * (p / 2 + 3 / 4)
  have hb : 0 < b := by simp only [b]; linarith
  have hdis : ∀ᶠ a in atTop, ∀ e ∈ H, ∀ e' ∈ H, e ≠ e' → Disjoint (e.arm a) (e'.arm a) :=
    (Finset.eventually_all H).2 fun e _ => (Finset.eventually_all H).2 fun e' _ => by
      by_cases h : e = e'
      · exact .of_forall fun b h' => (h' h).elim
      · exact (arms_disjoint h).mono fun b hb _ => hb
  obtain ⟨a, ⟨M₀, hM₀, hrest⟩, hdis, hfacts⟩ := (hrest.and (hdis.and
    ((Finset.eventually_all H).2 fun e he => (((hH e).1 he).1.arm hf hl).and
      ((((hH e).1 he).1.falls).and (((hH e).1 he).1.power hf ((hH e).1 he).2 hp1 hp2))))).exists
  have hlev : ∀ e ∈ H, IsLevel (e.psi f) a (A e) := fun e he => (hA e he).isLevel a
  choose! K₁ hK0 hK₁ using fun e he =>
    lead_price (pieces hd hD hκ hκ1) hκp hd (hfacts e he).1 (hfacts e he).2.2 (hlev e he)
  let N := H.card
  let g : Fin N ≃ H := H.equivFin.symm
  let E (i : Fin N) : End := (g i).1
  have hEH : ∀ i, E i ∈ H := fun i => (g i).2
  have hsumE : ∀ F : End → ℝ, ∑ i, F (E i) = ∑ e ∈ H, F e := fun F => by
    rw [← Finset.sum_coe_sort H F]; exact g.sum_comp fun e : H => F e
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 1 - ε / 4 ≤ ∑ k ∈ Finset.range K, W (k + 1) / W 0 :=
    (Tendsto.eventually_const_le (by linarith : 1 - ε / 4 < 1) hq1.tendsto_sum_nat).exists
  obtain ⟨θ, hθ, hθ0, hθ1, hθ2⟩ : ∃ θ : ℝ, 0 < θ ∧ 3 * θ ≤ ε ∧ 2 * (3 * θ) ≤ W 0 ∧
      K * (4 * (3 * θ) / W 0) ≤ ε / 4 := by
    have e0 : Tendsto (fun θ : ℝ => 3 * θ) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((by fun_prop : Continuous fun θ : ℝ => 3 * θ).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    have e1 : Tendsto (fun θ : ℝ => 2 * (3 * θ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((by fun_prop : Continuous fun θ : ℝ => 2 * (3 * θ)).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    have e2 : Tendsto (fun θ : ℝ => K * (4 * (3 * θ) / W 0)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((by fun_prop : Continuous fun θ : ℝ =>
        K * (4 * (3 * θ) / W 0)).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    exact ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      ((e0.eventually_le_const hε).and ((e1.eventually_le_const hW0).and
        (e2.eventually_le_const (by positivity))))).exists
  -- first `v`, then `n`
  obtain ⟨v, hv, hdv, hIv⟩ : ∃ v ∈ Ioo (0 : ℝ) (1 / 4),
      (∑ e ∈ H, K₁ e) * ((2 * v) ^ b + v ^ ((p - 1) / 2)) + v ≤ θ / 8 ∧
      ∀ k ∈ Finset.range (K + 1),
        |(∫ w in 2 * v..1 / v, ρ k (w ^ (-p)) * w ^ (-p)) - W k| < θ / 2 := by
    have h0 : ∀ᶠ v in 𝓝[>] (0 : ℝ), v ∈ Ioo (0 : ℝ) (1 / 4) := Ioo_mem_nhdsGT (by norm_num)
    have hlim : Tendsto (fun v : ℝ => (∑ e ∈ H, K₁ e) * ((2 * v) ^ b + v ^ ((p - 1) / 2)) + v)
        (𝓝[>] 0) (𝓝 0) := by
      have h1 : ContinuousAt (fun v : ℝ =>
          (∑ e ∈ H, K₁ e) * ((2 * v) ^ b + v ^ ((p - 1) / 2)) + v) 0 :=
        ((continuousAt_const.mul (((continuousAt_const.mul continuousAt_id).rpow_const
          (.inr hb.le)).add (continuousAt_id.rpow_const (.inr (by linarith))))).add continuousAt_id)
      have h2 := h1.tendsto
      rw [mul_zero, Real.zero_rpow hb.ne', Real.zero_rpow (by linarith)] at h2
      simpa using h2.mono_left nhdsWithin_le_nhds
    refine (h0.and ((hlim.eventually_le_const (by positivity)).and
      ((Finset.eventually_all _).2 fun k _ => ?_))).exists
    rw [hW]
    refine ((window_weight (by linarith) (hint k)).eventually
      (Metric.ball_mem_nhds _ (half_pos hθ))).mono fun v hv => ?_
    rwa [Real.dist_eq] at hv
  set I : ℕ → ℝ := fun k => ∫ w in 2 * v..1 / v, ρ k (w ^ (-p)) * w ^ (-p)
  have hv0 := hv.1
  choose l r hside hwin using fun i => window_sure hρ hd hD (hfacts _ (hEH i)).1
    (hfacts _ (hEH i)).2.1 (hfacts _ (hEH i)).2.2 (hlev _ (hEH i)) hv (half_pos hθ) (K + 1)
  have hA1 : Tendsto (fun n => ∑ e ∈ H, A e n) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (hA e₀ he₀).1
    filter_upwards [(Finset.eventually_all H).2 fun e he => (hA e he).1.eventually_ge_atTop 0]
      with n hn using Finset.single_le_sum (f := fun e => A e n) hn he₀
  have hApos : ∀ᶠ n in atTop, ∀ e ∈ H, 0 < A e n ∧ a ≤ A e n * v :=
    (Finset.eventually_all H).2 fun e he => ((hA e he).1.eventually_gt_atTop 0).and
      (((hA e he).1.atTop_mul_const hv0).eventually_ge_atTop a)
  -- all other places
  have hsumP : ∀ᶠ n in atTop, Price D f n (⋃ e ∈ H, (e.pt '' Ioc a (A e n * (2 * v)) ∪
      e.pt '' Ici (A e n * (1 / v)))) univ
        (∑ e ∈ H, K₁ e * ((2 * v) ^ b + v ^ ((p - 1) / 2)) * A e n) (4 * H.card + 1) := by
    have key : ∀ s : Finset End, s ⊆ H → ∀ᶠ n in atTop, Price D f n
        (⋃ e ∈ s, (e.pt '' Ioc a (A e n * (2 * v)) ∪ e.pt '' Ici (A e n * (1 / v)))) univ
          (∑ e ∈ s, K₁ e * ((2 * v) ^ b + v ^ ((p - 1) / 2)) * A e n) (4 * s.card + 1) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        filter_upwards [eventually_gt_atTop 0] with n hn
        simpa using (price_empty hd D hn le_rfl).mono hd subset_rfl .univ
          (wt_mono (empty_subset _) zero_le_one le_rfl) le_rfl
      | insert e s he ih =>
        intro hs
        filter_upwards [hK₁ e (hs (Finset.mem_insert_self _ _)) v hv,
          ih fun x hx => hs (Finset.mem_insert_of_mem hx)] with n h h'
        rw [Finset.set_biUnion_insert, Finset.sum_insert he, Finset.card_insert_of_notMem he]
        refine (h.union hd h').weaken hd subset_rfl (by positivity) (le_of_eq ?_) le_rfl
        push_cast; ring
    exact key H subset_rfl
  have hprice := (hrest v hv0).and hsumP |>.mono fun n h => h.1.union hd h.2
  have hout := Price.allBut hd (by positivity) hprice
  refine ((AllBut.forall hd hwin).and hd hout).transfer hd ?_
  have hsmall : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (16 / 25 : ℝ) ≤ θ / 2 * ∑ e ∈ H, A e n := by
    have hT : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 100 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    filter_upwards [(hfacts e₀ he₀).2.2.level_pow (hlev e₀ he₀) (s := 13 / 20) (by linarith),
      hApos, hT.eventually_ge_atTop (2 / θ), eventually_gt_atTop 0] with n g1 g2 g3 g4
    have hn : (0 : ℝ) < n := by exact_mod_cast g4
    have g5 : A e₀ n ≤ ∑ e ∈ H, A e n :=
      Finset.single_le_sum (f := fun e => A e n) (fun e he => (g2 e he).1.le) he₀
    have g6 : (n : ℝ) ^ (13 / 20 : ℝ) = (n : ℝ) ^ (1 / 100 : ℝ) * (n : ℝ) ^ (16 / 25 : ℝ) := by
      rw [← Real.rpow_add hn]; norm_num
    rw [div_le_iff₀ hθ] at g3
    have g7 : 0 < (n : ℝ) ^ (16 / 25 : ℝ) := by positivity
    have g8 := mul_le_mul_of_nonneg_left (g1.trans g5) (half_pos hθ).le
    rw [g6] at g8
    nlinarith [mul_le_mul_of_nonneg_right g3 g7.le]
  filter_upwards [eventually_gt_atTop 0, eventually_all.2 hside, hApos,
    hA1.eventually_gt_atTop 0, hA1.eventually_ge_atTop ((N : ℝ) * N / θ), hsmall]
    with n hn hside hApos hA0 hAN hsmall
  have hdisj : Pairwise fun i j => Disjoint (side (E i).σ (l i n) (r i n))
      (side (E j).σ (l j n) (r j n)) := fun i j hij => by
    have hsub : ∀ i, side (E i).σ (l i n) (r i n) ⊆ (E i).arm a := fun i => by
      rw [show side (E i).σ (l i n) (r i n) = _ from hside i]
      obtain ⟨g1, g2⟩ := hApos _ (hEH i)
      refine image_mono fun u hu => lt_of_le_of_lt g2 (lt_trans ?_ hu.1)
      gcongr; linarith
    exact (hdis _ (hEH i) _ (hEH j) fun h => hij (g.injective (Subtype.ext h))).mono (hsub i) (hsub j)
  have hcov : (⋃ i, side (E i).σ (l i n) (r i n))ᶜ ⊆ (⋃ e ∈ H, e.arm a)ᶜ ∪ ⋃ e ∈ H,
      (e.pt '' Ioc a (A e n * (2 * v)) ∪ e.pt '' Ici (A e n * (1 / v))) := fun x hx => by
    by_cases h5 : x ∈ ⋃ e ∈ H, e.arm a
    · obtain ⟨e, he, u, hu, rfl⟩ := mem_iUnion₂.1 h5
      obtain ⟨i, rfl⟩ : ∃ i, E i = e := ⟨g.symm ⟨e, he⟩, by simp [E]⟩
      refine .inr (mem_iUnion₂.2 ⟨E i, he, ?_⟩)
      have h8 : ¬(E i).pt u ∈ (E i).pt '' Ioo (A (E i) n * (2 * v)) (A (E i) n * (1 / v)) :=
        fun h8 => hx (mem_iUnion.2 ⟨i, by
          rw [show side (E i).σ (l i n) (r i n) = _ from hside i]; exact h8⟩)
      by_cases h9 : u ≤ A (E i) n * (2 * v)
      · exact .inl (mem_image_of_mem _ ⟨hu, h9⟩)
      · exact .inr (mem_image_of_mem _ (not_lt.1 fun h10 => h8 (mem_image_of_mem _
          ⟨not_le.1 h9, h10⟩)))
    · exact .inl h5
  have hcost : 4 * (v * A e₀ n + ∑ e ∈ H, K₁ e * ((2 * v) ^ b + v ^ ((p - 1) / 2)) * A e n) +
      (n : ℝ) ^ (16 / 25 : ℝ) ≤ θ * ∑ e ∈ H, A e n := by
    have h5 : A e₀ n ≤ ∑ e ∈ H, A e n :=
      Finset.single_le_sum (f := fun e => A e n) (fun e he => (hApos e he).1.le) he₀
    have h6 : ∑ e ∈ H, K₁ e * ((2 * v) ^ b + v ^ ((p - 1) / 2)) * A e n ≤
        (∑ e ∈ H, K₁ e) * ((2 * v) ^ b + v ^ ((p - 1) / 2)) * ∑ e ∈ H, A e n := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e he => ?_
      have h7 : K₁ e ≤ ∑ e ∈ H, K₁ e := Finset.single_le_sum hK0 he
      have := (hApos e he).1
      gcongr
    have h7 := mul_le_mul_of_nonneg_left h5 hv0.le
    have h8 := mul_le_mul_of_nonneg_right hdv hA0.le
    rw [add_mul] at h8
    linarith
  filter_upwards [Finite.ae_links hd hD n] with X g1 ⟨hX1, hX2⟩
  have hU := AtMost.mono hX2 hcov hcost
  rw [← hsumE fun e => A e n] at hU hA0 hAN ⊢
  have hN : (N : ℝ) * N ≤ θ * ∑ i, A (E i) n := (div_le_iff₀' hθ).1 hAN
  have hR : ∀ i, ∃ τ : ℝ, 0 < τ ∧ ∀ P, NearD D f X τ P → ∀ k ∈ Finset.range (K + 1),
      |(tally n (endIn (E i).σ (l i n) (r i n) X P) k : ℝ) - W k * A (E i) n| ≤
        θ * A (E i) n := fun i => by
    obtain ⟨τ, hτ, g7⟩ := hX1 i
    refine ⟨τ, hτ, fun B hB k hk => ?_⟩
    have h0 := (hApos _ (hEH i)).1
    have g8 : |(tally n (endIn (E i).σ (l i n) (r i n) X B) k : ℝ) - I k * A (E i) n| ≤
        θ / 2 * A (E i) n := g7 B hB k hk
    have g9 : |I k * A (E i) n - W k * A (E i) n| ≤ θ / 2 * A (E i) n := by
      rw [← sub_mul, abs_mul, abs_of_pos h0]
      exact mul_le_mul_of_nonneg_right (hIv k hk).le h0.le
    linarith [abs_sub_le (tally n (endIn (E i).σ (l i n) (r i n) X B) k : ℝ) (I k * A (E i) n)
      (W k * A (E i) n)]
  refine ⟨g1.1, fun c hc => ⟨?_, good hn (fun i => (E i).dir) hdisj hA0 hW0 hq0 hq1 hK hθ1 hθ2 hN
    hR hU (g1.2 c hc)⟩⟩
  obtain ⟨τ₁, t1, w1⟩ := Finite.common_tol Finset.univ fun i _ => hR i
  obtain ⟨τ₂, t2, w2⟩ := hU
  obtain ⟨B, hB, hocc, -⟩ := g1.2 c hc (min τ₁ τ₂) (lt_min t1 t2)
  have w1 := fun i => w1 B (hB.mono (min_le_left _ _)) i (Finset.mem_univ i) 0 (by simp)
  have w2 := w2 B (hB.mono (min_le_right _ _))
  have hO : 0 < occupied X B := by
    obtain ⟨e, he, h⟩ := hB.1.1.covers ⟨0, hn⟩
    exact Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨he, OracleCount.sampleMass_pos.2 ⟨_, h⟩⟩⟩
  have h4 := sum_error (tally_regions hn hB.1.1 (fun i => (E i).dir) hdisj hO).1 w1 w2 hN
  rw [hocc] at h4
  rw [show (c.length : ℝ) / (∑ i, A (E i) n) - W 0 =
    (c.length - W 0 * ∑ i, A (E i) n) / ∑ i, A (E i) n by field_simp, abs_div, abs_of_pos hA0,
    div_le_iff₀ hA0]
  exact h4.trans (mul_le_mul_of_nonneg_right hθ0 hA0.le)

/-- **One formula, almost surely, for index in `(1, 3/2)`.** -/
theorem sure_holds (hρ : IsProfile ρ) (hf : Shape f) (hl : LogShape f) (hD : IsDomain f D)
    (h1 : 1 < index f) (h2 : index f < 3 / 2) : SureHolds ρ f D := by
  obtain ⟨H, hH, hne, A, hA⟩ := exists_level hf hl hD h1 h2
  have h := low_scaled hρ hf hl hD h1 h2 hH hne hA
  exact sure_holds_of hf.density h.first (fun k => div_nonneg (h.nonneg _) h.first.le) h.sum
    (fun ε hε => ⟨_, h.pos, low_sure hρ hf hl hD h1 h2 hH hne hA (fun _ => rfl) hε⟩)
    (h.holds hρ hf.density)

end TameBins.Sure
