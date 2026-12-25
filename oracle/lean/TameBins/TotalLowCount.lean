module

public import TameBins.TotalLow
import Mathlib.Tactic

/-!
# The number of bins for an index between 1 and 3/2

`low_count`: the number of bins divided by the sum of the levels `A e n` of the leading ends tends to
`weight ρ p 0 / p`. The proof is that of `tails_goal` and `law_of_window`, for the number of bins and
with the ends and the levels in the statement.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Total
open TameBins.Profile TameBins.Profile.Tails TameBins.Sparse.Ends
open TameBins.Sparse TameBins.Sparse.Step TameBins.Profile.Assembly
open OracleCount (Bins occupied sizeCount meets)

variable {ρ : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {e : End} {a p v : ℝ} {A : End → ℕ → ℝ}
  {H : Finset End}

/-- Off the leading ends there are few bins. -/
theorem rest_few (hf : Shape f) (hl : LogShape f) (hD : IsDomain f D) (h1 : 1 < index f)
    (h2 : index f < 3 / 2) (hH : ∀ e, e ∈ H ↔ Leads f (index f).toReal e) {e₀ : End}
    (he₀ : e₀ ∈ H) {A : ℕ → ℝ} (hA : Level f e₀ A) :
    ∀ᶠ a in atTop, Few D f A (⋃ e ∈ H, e.arm a)ᶜ := by
  classical
  have hd := hf.density
  obtain ⟨hp1, hp2⟩ := index_real h1 h2
  have hidx : ENNReal.ofReal (index f).toReal = index f := ENNReal.ofReal_toReal h2.ne_top
  set p := (index f).toReal
  obtain ⟨G, hG, hcov⟩ := Tails.exists_cover hf hl hD
  have hE : ∀ e ∈ G \ H, ∃ q C : ℝ, p < q ∧ q < 3 / 2 ∧ 0 ≤ C ∧
      ∀ᶠ a in atTop, ∀ u ∈ Ici a, e.psi f u ≤ C * u ^ (-q) := by
    intro e he
    obtain ⟨he1, he2⟩ := Finset.mem_sdiff.1 he
    obtain ⟨L, hL⟩ := exists_drop_lim hl e
    have h3 : (p : EReal) < L := by
      refine lt_of_le_of_ne ?_ fun h => he2 ((hH e).2 ⟨hG e he1, by rw [h]; exact hL⟩)
      by_contra! h3
      obtain ⟨r, h4, h5⟩ := EReal.lt_iff_exists_real_btwn.1 h3
      have h6 := index_le hf (hG e he1) hL h4
      rw [← hidx] at h6
      exact h6.not_gt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by exact_mod_cast h5))
    obtain ⟨q, h4, h5⟩ := EReal.lt_iff_exists_real_btwn.1
      (lt_min h3 (EReal.coe_lt_coe_iff.2 hp2 : (p : EReal) < ((3 / 2 : ℝ) : EReal)))
    obtain ⟨C, hC, h6⟩ := exists_bound (hG e he1) hL (h5.trans_le (min_le_left _ _))
    exact ⟨q, C, EReal.coe_lt_coe_iff.1 h4, EReal.coe_lt_coe_iff.1 (h5.trans_le (min_le_right _ _)),
      hC, h6⟩
  choose! q C hq hq' hC hbound using hE
  filter_upwards [hcov, ((hH e₀).1 he₀).1.power hf ((hH e₀).1 he₀).2 hp1 hp2,
    (Finset.eventually_all (G \ H)).2 hbound] with a hcov hP hbd
  obtain ⟨harm, -, ⟨B, -, -, hB⟩, -⟩ := hcov
  have hA' := hA.isLevel a
  have h3 : Few D f A (⋃ e ∈ G, e.arm a)ᶜ := hP.few hA' (by linarith) B (.of_forall hB)
  have h4 : Few D f A ∅ := fun η hη => (h3 η hη).mono fun n h => h.mono (by simp) le_rfl
  have h5 : Few D f A (⋃ e ∈ (G \ H : Finset End), e.arm a) := Few.biUnion _ h4 fun e he => by
    have h5 : 1 < q e := hp1.trans (hq e he)
    obtain ⟨B, h6⟩ := other_end hd hD (harm e (Finset.mem_sdiff.1 he).1) (hC e he) h5 (hq' e he)
      (hbd e he)
    refine hP.few hA' ?_ B h6
    rw [one_div_mul_eq_div, div_lt_one (by linarith)]; exact hq e he
  refine fun η hη => ((h3.union h5) η hη).mono fun n h => h.mono (fun x hx => ?_) le_rfl
  by_cases h6 : x ∈ ⋃ e ∈ G, e.arm a
  · obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 h6
    exact .inr (mem_iUnion₂.2 ⟨e, Finset.mem_sdiff.2 ⟨he, fun h => hx (mem_iUnion₂.2 ⟨e, h, hxe⟩)⟩,
      hxe⟩)
  · exact .inl h6

/-- The left and the right end of the window on an arm. -/
abbrev winLeft (f : ℝ → ℝ) (e : End) (A : ℕ → ℝ) (v : ℝ) (n : ℕ) : ℝ :=
  start e f n (A n * v) (A n * (2 * v)) (A n * (1 / v))

abbrev winRight (f : ℝ → ℝ) (e : End) (A : ℕ → ℝ) (v : ℝ) (n : ℕ) : ℝ :=
  stop e f n (A n * v) (A n * (2 * v)) (A n * (1 / v))

/-- **One leading end.** The places of a window are an interval, and the number of bins there is known
with a probability close to one. -/
theorem window_low (hρ : IsProfile ρ) (hf : Density f) (hD : IsDomain f D) (harm : Arm f e a)
    (hs : Falls f e a) (h : Power (e.psi f) p a) {A : ℕ → ℝ} (hA : IsLevel (e.psi f) a A)
    (hv : v ∈ Ioo (0 : ℝ) (1 / 4)) {θ : ℝ} (hθ : 0 < θ) : ∀ᶠ n : ℕ in atTop,
      0 < A n ∧ a ≤ A n * v ∧ ∃ l r : ℝ,
        side e.σ l r = e.pt '' Ioo (A n * (2 * v)) (A n * (1 / v)) ∧
        samples f n {X | ¬∃ τ : ℝ, 0 < τ ∧ ∀ P,
          NearD {x | e.σ * x ∈ D} (fun x => f (e.σ * x)) (fun j => e.σ * X j) τ P →
            |(tally n (lastIn l r (fun j => e.σ * X j) P) 0 : ℝ) -
              (∫ w in 2 * v..1 / v, ρ 0 (w ^ (-p)) * w ^ (-p)) * A n| ≤ θ * A n} ≤
          ENNReal.ofReal θ := by
  have hv0 := hv.1
  have hvv : v < 2 * v := by linarith
  have hv2 : v < 1 / v := by rw [lt_div_iff₀ hv0]; nlinarith [hv.2]
  have hε : 0 < v ^ p / 2 := half_pos (Real.rpow_pos_of_pos hv0 p)
  have hM : v ^ p / 2 ≤ v ^ (-p) + 1 := by
    have h3 : v ^ p ≤ 1 := Real.rpow_le_one hv0.le (by linarith [hv.2]) (by linarith [h.one_lt])
    linarith [Real.rpow_nonneg hv0.le (-p)]
  have hw := window hf hD harm hs h hA hv
  have hcount := window_count hρ hε hM hw (h.level_top hA)
    (total_lim h hA hv (g := fun _ => 1) continuousOn_const)
    (fun k => total_lim h hA hv (hρ.cont k)) 1 hθ
  filter_upwards [hcount, h.window_bounds hA hv, window_order hw] with n h1 ⟨k1, k2, k3, _⟩ hord
  obtain ⟨l, r, h2, h3⟩ := between_seg hord.1 (hε.trans_le hM) hord.2.1 hord.2.2.1 hord.2.2.2
  refine ⟨k2, k3, l, r, ?_, ?_⟩
  · ext x
    have h4 : x ∈ side e.σ l r ↔ e.σ * x ∈ TameBins.Exhaust.seg l r := Iff.rfl
    rw [h4, ← h2, mem_between h k1 k3 (by gcongr) (by gcongr), ← mul_assoc e.σ, e.sq_dir, one_mul]
  · have := hord.1.density.prob_samples n
    refine le_of_eq_of_le (samples_side hf e.dir n {X | ¬∃ τ : ℝ, 0 < τ ∧ ∀ P,
      NearD {x | e.σ * x ∈ D} (fun x => f (e.σ * x)) X τ P →
        |(tally n (lastIn l r X P) 0 : ℝ) -
          (∫ w in 2 * v..1 / v, ρ 0 (w ^ (-p)) * w ^ (-p)) * A n| ≤ θ * A n}) ?_
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal (le_trans (measureReal_mono ?_ (measure_ne_top _ _)) h1)
    rintro X hX ⟨τ, hτ, h5⟩
    refine hX ?_
    refine ⟨τ, hτ, fun P hP => ?_⟩
    rw [← h3]
    exact h5 P hP 0 (by simp)

/-- **The number of bins for index in `(1, 3/2)`.** -/
theorem low_count (hρ : IsProfile ρ) (hf : Shape f) (hl : LogShape f) (hD : IsDomain f D)
    (h1 : 1 < index f) (h2 : index f < 3 / 2) (hH : ∀ e, e ∈ H ↔ Leads f (index f).toReal e)
    (hne : H.Nonempty) (hA : ∀ e ∈ H, Level f e (A e)) {ε : ℝ} (hε : 0 < ε) :
    Likely f D fun n c => |(c.length : ℝ) / ∑ e ∈ H, A e n -
      weight ρ (index f).toReal 0 / (index f).toReal| ≤ ε := by
  classical
  have hd := hf.density
  obtain ⟨hp1, hp2⟩ := index_real h1 h2
  obtain ⟨e₀, he₀⟩ := id hne
  have hrest := rest_few hf hl hD h1 h2 hH he₀ (hA e₀ he₀)
  have hint := ((laws_goal ρ hρ).1 _ ⟨hp1, hp2⟩).2 0
  set p := (index f).toReal
  set W := weight ρ p 0 / p
  have hdis : ∀ᶠ a in atTop, ∀ e ∈ H, ∀ e' ∈ H, e ≠ e' → Disjoint (e.arm a) (e'.arm a) :=
    (Finset.eventually_all H).2 fun e _ => (Finset.eventually_all H).2 fun e' _ => by
      by_cases h : e = e'
      · exact .of_forall fun b h' => (h' h).elim
      · exact (arms_disjoint h).mono fun b hb _ => hb
  obtain ⟨a, hrest, hdis, hfacts⟩ := (hrest.and (hdis.and ((Finset.eventually_all H).2 fun e he =>
    (((hH e).1 he).1.arm hf hl).and ((((hH e).1 he).1.falls).and
      (((hH e).1 he).1.power hf ((hH e).1 he).2 hp1 hp2))))).exists
  have hlev : ∀ e ∈ H, IsLevel (e.psi f) a (A e) := fun e he => (hA e he).isLevel a
  choose! K hK0 hK using fun e he =>
    lead_rest hd hD (hfacts e he).1 (hfacts e he).2.2 (hlev e he)
  let N := H.card
  let g : Fin N ≃ H := H.equivFin.symm
  let E (i : Fin N) : End := (g i).1
  have hEH : ∀ i, E i ∈ H := fun i => (g i).2
  have hsumE : ∀ F : End → ℝ, ∑ i, F (E i) = ∑ e ∈ H, F e := fun F => by
    rw [← Finset.sum_coe_sort H F]; exact g.sum_comp fun e : H => F e
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le measureReal_nonneg,
    fun δ hδ => ?_⟩
  obtain ⟨θ, hθ, hθ1, hθ2⟩ : ∃ θ : ℝ, 0 < θ ∧ 3 * θ ≤ ε ∧ (N + 1) * θ < δ := by
    refine ⟨min (ε / 3) (δ / (2 * (N + 1))), by positivity, ?_, ?_⟩
    · linarith [min_le_left (ε / 3) (δ / (2 * (N + 1)))]
    · have h3 := min_le_right (ε / 3) (δ / (2 * ((N : ℝ) + 1)))
      rw [le_div_iff₀ (by positivity)] at h3
      linarith
  -- first `v`, then `n`
  obtain ⟨v, hv, hdv, hIv⟩ : ∃ v ∈ Ioo (0 : ℝ) (1 / 4),
      (∑ e ∈ H, K e) * ((2 * v) ^ (1 / 2 - p / 3) + v ^ ((p - 1) / 2)) + v ≤ θ * θ ∧
      |(∫ w in 2 * v..1 / v, ρ 0 (w ^ (-p)) * w ^ (-p)) - W| < θ / 2 := by
    have h0 : ∀ᶠ v in 𝓝[>] (0 : ℝ), v ∈ Ioo (0 : ℝ) (1 / 4) := Ioo_mem_nhdsGT (by norm_num)
    refine (h0.and (((bound_lim _ hp1 hp2).eventually_le_const (mul_pos hθ hθ)).and ?_)).exists
    simpa [Real.dist_eq] using (window_weight (by linarith) hint).eventually
      (Metric.ball_mem_nhds _ (half_pos hθ))
  set I := ∫ w in 2 * v..1 / v, ρ 0 (w ^ (-p)) * w ^ (-p)
  have hv0 := hv.1
  have hwin : ∀ᶠ n : ℕ in atTop, ∀ i, _ := eventually_all.2 fun i =>
    window_low hρ hd hD (hfacts _ (hEH i)).1 (hfacts _ (hEH i)).2.1 (hfacts _ (hEH i)).2.2
      (hlev _ (hEH i)) hv (half_pos hθ)
  have hA1 : Tendsto (fun n => ∑ e ∈ H, A e n) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (hA e₀ he₀).1
    filter_upwards [(Finset.eventually_all H).2 fun e he => (hA e he).1.eventually_ge_atTop 0]
      with n hn using Finset.single_le_sum (f := fun e => A e n) hn he₀
  filter_upwards [eventually_gt_atTop 0, hwin, hrest v hv0,
    (Finset.eventually_all H).2 fun e he => hK e he v hv, hA1.eventually_gt_atTop 0,
    hA1.eventually_ge_atTop ((N : ℝ) * N / θ)] with n hn hwin hrest hK hA0 hAN
  have := hd.prob_samples n
  choose hA0' hav l r hside hprob using hwin
  have hdisj : Pairwise fun i j => Disjoint (side (E i).σ (l i) (r i))
      (side (E j).σ (l j) (r j)) := fun i j hij => by
    simp only [hside]
    refine (hdis _ (hEH i) _ (hEH j) fun h => hij (g.injective (Subtype.ext h))).mono ?_ ?_
    · refine image_mono fun u hu => (hav i).trans_lt (lt_trans ?_ hu.1)
      have := hA0' i; gcongr; linarith
    · refine image_mono fun u hu => (hav j).trans_lt (lt_trans ?_ hu.1)
      have := hA0' j; gcongr; linarith
  have hmeet : MeetD D f n (⋃ i, side (E i).σ (l i) (r i))ᶜ (θ * θ * ∑ e ∈ H, A e n) := by
    refine (hrest.union (MeetD.sum hd H fun e he => hK e he)).mono (fun x hx => ?_) ?_
    · by_cases h5 : x ∈ ⋃ e ∈ H, e.arm a
      · obtain ⟨e, he, u, hu, rfl⟩ := mem_iUnion₂.1 h5
        obtain ⟨i, rfl⟩ : ∃ i, E i = e := ⟨g.symm ⟨e, he⟩, by simp [E]⟩
        refine .inr (mem_iUnion₂.2 ⟨E i, he, ?_⟩)
        have h8 : ¬(E i).pt u ∈ (E i).pt '' Ioo (A (E i) n * (2 * v)) (A (E i) n * (1 / v)) :=
          fun h8 => hx (mem_iUnion.2 ⟨i, by rw [hside i]; exact h8⟩)
        by_cases h9 : u ≤ A (E i) n * (2 * v)
        · exact .inl (mem_image_of_mem _ ⟨hu, h9⟩)
        · exact .inr (mem_image_of_mem _ (not_lt.1 fun h10 => h8 (mem_image_of_mem _
            ⟨not_le.1 h9, h10⟩)))
      · exact .inl h5
    · have h0 : ∀ e ∈ H, 0 < A e n := fun e he => by
        obtain ⟨i, rfl⟩ : ∃ i, E i = e := ⟨g.symm ⟨e, he⟩, by simp [E]⟩
        exact hA0' i
      have h5 : A e₀ n ≤ ∑ e ∈ H, A e n :=
        Finset.single_le_sum (f := fun e => A e n) (fun e he => (h0 e he).le) he₀
      have h6 : ∑ e ∈ H, K e * ((2 * v) ^ (1 / 2 - p / 3) + v ^ ((p - 1) / 2)) * A e n ≤
          (∑ e ∈ H, K e) * ((2 * v) ^ (1 / 2 - p / 3) + v ^ ((p - 1) / 2)) * ∑ e ∈ H, A e n := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun e he => ?_
        have h7 : K e ≤ ∑ e ∈ H, K e := Finset.single_le_sum hK0 he
        have := h0 e he
        gcongr
      have h7 := mul_le_mul_of_nonneg_left h5 hv0.le
      have h8 := mul_le_mul_of_nonneg_right hdv hA0.le
      rw [add_mul] at h8
      linarith
  -- the exceptional samples
  let P : Fin N → Set (Fin n → ℝ) := fun i => {X | ¬∃ τ : ℝ, 0 < τ ∧ ∀ P,
    NearD {x | (E i).σ * x ∈ D} (fun x => f ((E i).σ * x)) (fun j => (E i).σ * X j) τ P →
      |(tally n (lastIn (l i) (r i) (fun j => (E i).σ * X j) P) 0 : ℝ) - I * A (E i) n| ≤
        θ / 2 * A (E i) n}
  let Q : Set (Fin n → ℝ) := {X | ¬∃ τ : ℝ, 0 < τ ∧ ∀ B, NearD D f X τ B →
    (meets X B (⋃ i, side (E i).σ (l i) (r i))ᶜ : ℝ) ≤ θ * ∑ e ∈ H, A e n}
  have hP (i) : samples f n (P i) ≤ ENNReal.ofReal θ :=
    (hprob i).trans (ENNReal.ofReal_le_ofReal (half_le_self hθ.le))
  have hQ : samples f n Q ≤ ENNReal.ofReal θ := by
    refine (meet_markov hd hD hmeet (mul_pos hθ hA0)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_le_iff₀ (mul_pos hθ hA0), ← mul_assoc]
  have hsub : {X : Fin n → ℝ | ¬((best f D X).Nonempty ∧ ∀ c ∈ best f D X,
      |(c.length : ℝ) / ∑ e ∈ H, A e n - W| ≤ ε)} ≤ᵐ[samples f n]
      ((⋃ i, P i) ∪ Q : Set (Fin n → ℝ)) := by
    filter_upwards [Finite.ae_links hd hD n, ae_not_first hd hD n, Finite.ae_not_last hd D n,
      ae_mem hd hD n] with X g1 g2 g3 g4 g5
    by_contra g6
    have g6 : X ∉ ((⋃ i, P i) ∪ Q : Set (Fin n → ℝ)) := g6
    simp only [mem_union, mem_iUnion, not_or, not_exists] at g6
    obtain ⟨k1, k2⟩ := g6
    refine g5 ⟨g1.1, fun c hc => ?_⟩
    obtain ⟨τ₁, t1, w1⟩ := Finite.common_tol Finset.univ fun i _ =>
      region_tol hd.integrable hD.interval g2 (fun j => g3 j (g4 j)) (E i).dir
        (Q := fun u => |(tally n u 0 : ℝ) - I * A (E i) n| ≤ θ / 2 * A (E i) n) (not_not.1 (k1 i))
    obtain ⟨τ₂, t2, w2⟩ := not_not.1 k2
    obtain ⟨B, hB, hocc, -⟩ := g1.2 c hc (min τ₁ τ₂) (lt_min t1 t2)
    have w1 := fun i => w1 B (hB.mono (min_le_left _ _)) i (Finset.mem_univ i)
    have w2 := w2 B (hB.mono (min_le_right _ _))
    have hO : 0 < occupied X B := by
      obtain ⟨e, he, h⟩ := hB.1.1.covers ⟨0, hn⟩
      exact Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨he, OracleCount.sampleMass_pos.2 ⟨_, h⟩⟩⟩
    have h3 := (tally_regions hn hB.1.1 (fun i => (E i).dir) hdisj hO).1
    rw [← hsumE fun e => A e n] at w2 hA0 hAN ⊢
    have h4 := sum_error (a := fun i => A (E i) n) (θ := θ) (w := W) h3 (fun i => ?_) w2
      ((div_le_iff₀' hθ).1 hAN)
    · rw [hocc] at h4
      rw [show (c.length : ℝ) / (∑ i, A (E i) n) - W =
        (c.length - W * ∑ i, A (E i) n) / ∑ i, A (E i) n by field_simp, abs_div, abs_of_pos hA0,
        div_le_iff₀ hA0]
      exact h4.trans (mul_le_mul_of_nonneg_right hθ1 hA0.le)
    · have g9 : |I * A (E i) n - W * A (E i) n| ≤ θ / 2 * A (E i) n := by
        rw [← sub_mul, abs_mul, abs_of_pos (hA0' i)]
        exact mul_le_mul_of_nonneg_right hIv.le (hA0' i).le
      linarith [abs_sub_le (tally n (endIn (E i).σ (l i) (r i) X B) 0 : ℝ) (I * A (E i) n)
        (W * A (E i) n), w1 i]
  have hm := (measure_mono_ae hsub).trans ((measure_union_le _ _).trans (add_le_add
    ((measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ => hP i)) hQ))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul N.cast_nonneg, ← ENNReal.ofReal_add (by positivity) hθ.le] at hm
  exact (ENNReal.toReal_le_of_le_ofReal (by positivity) hm).trans_lt (by linarith)

end TameBins.Total
