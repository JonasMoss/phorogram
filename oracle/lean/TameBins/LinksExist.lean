module

public import TameBins.LinksBasic
public import FreeCuts.BalanceNull

/-!
# Best histograms exist

For every density, bounded or not, and every closed interval that contains its support, some list of
contents occurs arbitrarily close to the least loss. The only condition on the sample is that it
lies in the interval, and almost every sample does. Ties are allowed.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins
open FreeCuts (Knot below upto loss binLoss height)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {s : List Knot} {p q : Knot}

/-! ## The loss is bounded below -/

/-- Short intervals have little mass. -/
theorem short_mass (hf : Integrable f) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b, a ≤ b → b - a < δ → ∫ x in a..b, f x < ε := by
  have h := hf.tendsto_setIntegral_nhds_zero (s := fun p : ℝ × ℝ => Ioc p.1 p.2)
    (l := comap (fun p : ℝ × ℝ => volume (Ioc p.1 p.2)) (𝓝 0)) tendsto_comap
  have h := eventually_comap.1 (h.eventually_lt_const hε)
  obtain ⟨η, hη, h⟩ := ENNReal.nhds_zero_basis.eventually_iff.1 h
  obtain ⟨δ, h0, hδ⟩ := ENNReal.lt_iff_exists_real_btwn.1 hη
  refine ⟨δ, by simpa using hδ.1, fun a b hab hb => ?_⟩
  rw [intervalIntegral.integral_of_le hab]
  refine h (x := volume (Ioc a b)) ?_ (a, b) rfl
  rw [Real.volume_Ioc]
  exact (ENNReal.ofReal_le_ofReal hb.le).trans_lt hδ.2

theorem Density.mass_nonneg (hf : Density f) {a b : ℝ} (h : a ≤ b) : 0 ≤ ∫ x in a..b, f x :=
  intervalIntegral.integral_nonneg h fun x _ => hf.nonneg x

theorem Density.mass_le_one (hf : Density f) {a b : ℝ} (h : a ≤ b) : ∫ x in a..b, f x ≤ 1 := by
  rw [← hf.total, intervalIntegral.integral_of_le h]
  exact setIntegral_le_integral hf.integrable (Eventually.of_forall hf.nonneg)

/-- The loss of an occupied bin is bounded below. A short bin has a positive loss. -/
theorem bin_lower (hf : Density f) (hn : 0 < n) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ p q : Knot, p.1 < q.1 → p.2 < q.2 → q.2 ≤ n → -C ≤ binLoss f n p q := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨δ, hδ, hs⟩ := short_mass hf.integrable (ε := 1 / (2 * n)) (by positivity)
  refine ⟨2 / δ, by positivity, fun p q hpq hc hcn => ?_⟩
  have h : 0 < q.1 - p.1 := sub_pos.2 hpq
  have hP0 := hf.mass_nonneg hpq.le
  have hP1 := hf.mass_le_one hpq.le
  have hP2 := hs p.1 q.1 hpq.le
  have hd1 : (1 : ℝ) ≤ (q.2 : ℝ) - p.2 := by
    have : (p.2 : ℝ) + 1 ≤ q.2 := by exact_mod_cast hc
    linarith
  have hd2 : (q.2 : ℝ) - p.2 ≤ n := by
    have : (q.2 : ℝ) ≤ n := by exact_mod_cast hcn
    have := Nat.cast_nonneg (α := ℝ) p.2
    linarith
  have key : binLoss f n p q =
      ((q.2 : ℝ) - p.2) * (((q.2 : ℝ) - p.2) / n - 2 * ∫ x in p.1..q.1, f x) /
        (n * (q.1 - p.1)) := by
    unfold binLoss height; field_simp
  rw [key]
  generalize (∫ x in p.1..q.1, f x) = P at *
  generalize (q.2 : ℝ) - p.2 = d at *
  generalize q.1 - p.1 = w at *
  by_cases hw : w < δ
  · have h1 := hP2 hw
    have h2 : 1 / (n : ℝ) ≤ d / n := div_le_div_of_nonneg_right hd1 hn'.le
    have h3 : 2 * (1 / (2 * (n : ℝ))) = 1 / n := by field_simp
    have h4 : 0 ≤ d * (d / n - 2 * P) / (n * w) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    have : 0 < 2 / δ := by positivity
    linarith
  · push Not at hw
    rw [← neg_div, div_le_div_iff₀ hδ (by positivity)]
    have h2 : 0 ≤ d / n := by positivity
    have h3 : -(2 * n) ≤ d * (d / n - 2 * P) := by nlinarith
    have h4 : 0 < (n : ℝ) * δ := by positivity
    have h5 : (n : ℝ) * δ ≤ n * w := by gcongr
    nlinarith

/-- The loss of all histograms of samples of size `n` is bounded below. -/
theorem loss_lower (hf : Density f) (n : ℕ) : ∃ C : ℝ, ∀ (X : Fin n → ℝ) (D : Set ℝ) (s),
    IsHist D X s → -C ≤ loss f n s := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, fun X D s _ => by rw [loss_zero]; simp⟩
  obtain ⟨C, hC, h⟩ := bin_lower hf hn
  have key : ∀ (s : List Knot) (p : Knot), Steps (p :: s) →
      ((p :: s).getLast (by simp)).2 = n →
        p.2 ≤ n ∧ -(C * ((n : ℝ) - p.2)) ≤ loss f n (p :: s) := by
    intro s
    induction s with
    | nil =>
      intro p _ hs
      simp only [List.getLast_singleton] at hs
      simp [hs, loss]
    | cons q s ih =>
      intro p hs hl
      have hc := List.isChain_cons_cons.1 hs
      obtain ⟨h1, h2⟩ := ih q hc.2 (by rwa [List.getLast_cons (by simp)] at hl)
      refine ⟨hc.1.2.trans h1, ?_⟩
      rw [loss]
      rcases hc.1.2.eq_or_lt with he | hlt
      · rw [FreeCuts.binLoss_empty he, he]; simpa using h2
      · have h3 := h p q hc.1.1 hlt h1
        have h4 : (p.2 : ℝ) + 1 ≤ q.2 := by exact_mod_cast hlt
        nlinarith
  refine ⟨C * n, fun X D s hs => ?_⟩
  obtain ⟨p, t, rfl, h0, h1⟩ := hs.exists_cons
  simpa [h0] using (key t p hs.chain h1).2

/-! ## Existence -/

/-- The support of a density has more than one point. -/
theorem Density.exists_lt (hf : Density f) (hD : IsDomain f D) : ∃ a ∈ D, ∃ b ∈ D, a < b := by
  by_contra! hc
  have hs : D.Subsingleton := fun a ha b hb => le_antisymm (hc b hb a ha) (hc a ha b hb)
  have h0 : volume D = 0 := hs.countable.measure_zero _
  have h1 : f =ᵐ[volume] 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx using hD.support x hx
  have h2 := hf.total
  rw [integral_congr_ae h1] at h2
  simp at h2

/-- A sample in `D` has a histogram with one bin. -/
theorem exists_hist (hD : ∃ a ∈ D, ∃ b ∈ D, a < b) (hX : ∀ i, X i ∈ D) : ∃ s, IsHist D X s := by
  obtain ⟨a, ha, b, hb, hab⟩ := hD
  obtain ⟨c, hc, hc'⟩ : ∃ c ∈ insert a (range X), ∀ x ∈ insert a (range X), c ≤ x :=
    ((finite_range X).insert a).exists_minimal (insert_nonempty _ _) |>.imp fun c h =>
      ⟨h.1, fun x hx => (le_total c x).elim id fun h' => h.2 hx h'⟩
  obtain ⟨d, hd, hd'⟩ : ∃ c ∈ insert b (range X), ∀ x ∈ insert b (range X), x ≤ c :=
    ((finite_range X).insert b).exists_maximal (insert_nonempty _ _) |>.imp fun c h =>
      ⟨h.1, fun x hx => (le_total x c).elim id fun h' => h.2 hx h'⟩
  have hcD : c ∈ D := by
    rcases hc with rfl | ⟨i, rfl⟩
    exacts [ha, hX i]
  have hdD : d ∈ D := by
    rcases hd with rfl | ⟨i, rfl⟩
    exacts [hb, hX i]
  have hcd : c < d := (hc' a (mem_insert _ _)).trans_lt (hab.trans_le (hd' b (mem_insert _ _)))
  have h1 : below X c = 0 := by
    simp only [below, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun i _ => not_lt.2 (hc' _ (mem_insert_of_mem _ ⟨i, rfl⟩))
  have h2 : upto X d = n := by
    rw [upto, Finset.filter_true_of_mem fun i _ => hd' _ (mem_insert_of_mem _ ⟨i, rfl⟩)]; simp
  refine ⟨[(c, 0), (d, n)], ⟨by simp [hcd], ⟨_, rfl, rfl⟩, ⟨(d, n), rfl, rfl⟩, ?_, ?_⟩⟩
  · simp [hcD, hdD]
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨h1.le, Nat.zero_le _⟩
    · exact ⟨(FreeCuts.below_le_upto X d).trans (FreeCuts.upto_le X d), h2.ge⟩

/-- There are histograms arbitrarily close to the least loss. -/
theorem exists_near (hf : Density f) (hs : ∃ s, IsHist D X s) {ε : ℝ} (hε : 0 < ε) :
    ∃ s, Near f D X ε s := by
  obtain ⟨C, hC⟩ := loss_lower hf n
  let S : Set ℝ := loss f n '' {s | IsHist D X s}
  have hb : BddBelow S := ⟨-C, by rintro _ ⟨s, h, rfl⟩; exact hC X D s h⟩
  have hne : S.Nonempty := hs.elim fun s h => ⟨_, s, h, rfl⟩
  obtain ⟨_, ⟨s, h, rfl⟩, hlt⟩ := Real.lt_sInf_add_pos hne hε
  exact ⟨s, h, fun s' h' => hlt.le.trans (add_le_add (csInf_le hb ⟨s', h', rfl⟩) le_rfl)⟩

/-- Some contents occur arbitrarily close to the least loss, as soon as there is a histogram. -/
theorem best_nonempty_of_hist (hf : Density f) (hs : ∃ s, IsHist D X s) :
    (best f D X).Nonempty := by
  obtain ⟨c, hc, -⟩ := exists_best (P := fun _ => True) fun ε hε =>
    (exists_near hf hs hε).imp fun s h => ⟨h, trivial⟩
  exact ⟨c, hc⟩

/-- **Best histograms exist** for every sample in `D`, for every size of the sample. -/
theorem best_nonempty (hf : Density f) (hD : IsDomain f D) (hX : ∀ i, X i ∈ D) :
    (best f D X).Nonempty :=
  best_nonempty_of_hist hf (exists_hist (hf.exists_lt hD) hX)

/-- The least and the greatest count are the lengths of best contents. -/
theorem counts_attained (hf : Density f) (hD : IsDomain f D) (hX : ∀ i, X i ∈ D) :
    (∃ c ∈ best f D X, c.length = least f D X) ∧ (∃ c ∈ best f D X, c.length = greatest f D X) ∧
      least f D X ≤ greatest f D X ∧ greatest f D X ≤ n := by
  have h := best_nonempty hf hD hX
  obtain ⟨c, hc, h1⟩ := exists_least h
  obtain ⟨d, hd, h2⟩ := exists_greatest h
  exact ⟨⟨c, hc, h1⟩, ⟨d, hd, h2⟩, h1 ▸ le_greatest hc, h2 ▸ best_length hd⟩

/-! ## Almost every sample -/

theorem Density.prob (hf : Density f) : IsProbabilityMeasure (law f) where
  measure_univ := by
    rw [law, withDensity_apply _ .univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf.integrable (.of_forall hf.nonneg), hf.total,
      ENNReal.ofReal_one]

theorem Density.prob_samples (hf : Density f) (n : ℕ) : IsProbabilityMeasure (samples f n) := by
  have := hf.prob
  unfold samples; infer_instance

/-- The samples are the same as in `FreeCuts`. -/
theorem samples_eq (f : ℝ → ℝ) (n : ℕ) : samples f n = FreeCuts.sampleLaw f n := rfl

/-- Almost surely all observations have a property that holds almost everywhere on the support. -/
theorem ae_samples (hf : Density f) (n : ℕ) {P : ℝ → Prop} (h : ∀ᵐ x, f x ≠ 0 → P x) :
    ∀ᵐ X ∂samples f n, ∀ i, P (X i) := by
  have := hf.prob
  refine ae_all_iff.2 fun i => ?_
  refine (measurePreserving_eval (fun _ : Fin n => law f) i).quasiMeasurePreserving.ae ?_
  rw [law, ae_withDensity_iff hf.meas.ennreal_ofReal]
  filter_upwards [h] with x hx h0
  exact hx fun h' => h0 (by simp [h'])

theorem ae_mem (hf : Density f) (hD : IsDomain f D) (n : ℕ) :
    ∀ᵐ X ∂samples f n, ∀ i, X i ∈ D :=
  ae_samples hf n <| .of_forall fun x h => by
    by_contra hx; exact h (hD.support x hx)

theorem ae_injective (f : ℝ → ℝ) (n : ℕ) : ∀ᵐ X ∂samples f n, Function.Injective X :=
  FreeCuts.ae_injective f n

/-- **Almost surely there are best histograms**, finitely many contents of them, and the least and
the greatest count are attained. -/
theorem ae_best_nonempty (hf : Density f) (hD : IsDomain f D) (n : ℕ) :
    ∀ᵐ X ∂samples f n, (best f D X).Nonempty ∧ (best f D X).Finite ∧
      (∃ c ∈ best f D X, c.length = least f D X) ∧
      (∃ c ∈ best f D X, c.length = greatest f D X) ∧
      least f D X ≤ greatest f D X ∧ greatest f D X ≤ n := by
  filter_upwards [ae_mem hf hD n] with X hX
  exact ⟨best_nonempty hf hD hX, finite_best f D X, counts_attained hf hD hX⟩

end TameBins
