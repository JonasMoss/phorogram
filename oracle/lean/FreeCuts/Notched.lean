module

public import FreeCuts.BuildDensity
public import FreeCuts.BuildMean
public import FreeCuts.BuildSeq
public import FreeCuts.Chance
public import FreeCuts.NotchGap

/-!
# One fixed density with a gap above √n

The density is 1 with infinitely many short notches. Every interval contains a part of a notch, so
the density equals a positive constant on no interval. But for infinitely many sample sizes the
data do not see the later notches, and the free cuts of the flats that are left add up.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
@[expose] public section
namespace FreeCuts

/-- The sample size `n` is large enough for the flats of the plan `S`. -/
def Large (c : ℝ) (S : Plan) (_ n : ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ (∀ I ∈ S.flats, δ ≤ I.2 - I.1) ∧ (∀ J ∈ S.notches, δ ≤ (J.2 - J.1) / 4) ∧
    ∀ I ∈ S.flats, ENNReal.ofReal (c * √(n * (I.2 - I.1))) ≤
      ∫⁻ U, (goodMeetings (δ ^ 3 / 12288) I U : ℝ≥0∞) ∂unif n

theorem exists_lower (s : Finset (ℝ × ℝ)) (g : ℝ × ℝ → ℝ) (h : ∀ I ∈ s, 0 < g I) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ I ∈ s, δ ≤ g I := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨1, one_pos, by simp⟩
  · obtain ⟨I, hI, hm⟩ := s.exists_min_image g hs
    exact ⟨g I, h I hI, hm⟩

/-- All large sample sizes are large enough. -/
theorem exists_large : ∃ c : ℝ, 0 < c ∧ ∀ S : Plan, S.Ok → ∀ k, ∀ᶠ n in atTop, Large c S k n := by
  obtain ⟨c, hc, h⟩ := good_meetings
  refine ⟨c, hc, fun S hS k => ?_⟩
  obtain ⟨δ₁, h1, h2⟩ := exists_lower S.flats (fun I => I.2 - I.1)
    fun I hI => sub_pos.2 (hS.flat I hI).2.1
  obtain ⟨δ₂, h3, h4⟩ := exists_lower S.notches (fun J => (J.2 - J.1) / 4)
    fun J hJ => div_pos (sub_pos.2 (hS.notch J hJ).2.1) (by norm_num)
  have hδ : 0 < min δ₁ δ₂ := lt_min h1 h3
  have h5 : ∀ I ∈ S.flats, ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (c * √(n * (I.2 - I.1))) ≤
      ∫⁻ U, (goodMeetings (min δ₁ δ₂ ^ 3 / 12288) I U : ℝ≥0∞) ∂unif n := fun I hI => by
    obtain ⟨f1, f2, f3⟩ := hS.flat I hI
    obtain ⟨n₀, hn⟩ := h I.1 I.2 (min δ₁ δ₂ ^ 3 / 12288) f1 f2 f3 (by positivity)
    filter_upwards [eventually_ge_atTop n₀] with n hle
    refine (hn n hle).trans_eq (lintegral_congr fun U => ?_)
    unfold goodMeetings; split_ifs <;> simp
  filter_upwards [(eventually_all_finset _).2 h5] with n hn
  exact ⟨_, hδ, fun I hI => (min_le_left _ _).trans (h2 I hI),
    fun J hJ => (min_le_right _ _).trans (h4 J hJ), hn⟩

variable {P : Plan → ℕ → ℕ → Prop} {B : ℕ → ℝ × ℝ} {S : ℕ → Plan} {n : ℕ → ℕ}
  {I J : ℕ → ℝ × ℝ}

theorem Steps.isNotches (h : Steps P B S n I J) : Notches J :=
  ⟨h.lt, h.range, fun _ _ hij => h.disjoint hij, h.summable⟩

/-- For the sample size `n k` the density looks like the density of stage `k`. -/
theorem Steps.stage (h : Steps P B S n I J) (k : ℕ) {δ : ℝ} (h0 : 0 < δ)
    (h1 : ∀ K ∈ (S k).flats, δ ≤ K.2 - K.1) (h2 : ∀ K ∈ (S k).notches, δ ≤ (K.2 - K.1) / 4) :
    Stage (notched J) (n k) δ {x | notched J x = 0} (S k).flats fun j => J (k + j) where
  pos := h0
  le_three x := (h.isNotches.bound x).2
  sub K hK := ⟨((h.ok k).flat K hK).1, ((h.ok k).flat K hK).2.2⟩
  long := h1
  disj K hK K' hK' hne := ((h.ok k).apart K hK K' hK').resolve_left hne
  dipLeft K hK hne := by
    obtain ⟨K', hK', e⟩ := ((h.ok k).left K hK).resolve_left hne
    have hd := h2 K' hK'
    obtain ⟨j, _, rfl⟩ := (h.notches k K').1 hK'
    have hl := h.lt j
    have hz : ∀ x, (J j).2 - ((J j).2 - (J j).1) / 4 ≤ x → x ≤ (J j).2 → notched J x = 0 :=
      fun x h1 h2 => h.isNotches.eq_zero ⟨by linarith, h2⟩ (.inr h1)
    refine ⟨(J j).2 - ((J j).2 - (J j).1) / 4, hz _ le_rfl (by linarith),
      by rw [← e]; exact hz _ (by linarith) le_rfl, by rw [← e]; linarith, fun x hx => ?_,
      fun x hx => ?_⟩
    · rw [← e] at hx
      exact hz x hx.1.le hx.2.le
    · rw [← e] at hx
      have hx1 : (J j).2 - ((J j).2 - (J j).1) / 4 - ((J j).2 - (J j).1) / 32 < x := by
        linarith [hx.1]
      rw [h.isNotches.eq_ramp (by linarith) hx.2, ← mul_div_assoc,
        le_div_iff₀ (sub_pos.2 hl)]
      linarith
  dipRight K hK hne := by
    obtain ⟨K', hK', e⟩ := ((h.ok k).right K hK).resolve_left hne
    have hd := h2 K' hK'
    obtain ⟨j, _, rfl⟩ := (h.notches k K').1 hK'
    have hl := h.lt j
    have hz : ∀ x, (J j).1 ≤ x → x ≤ (J j).1 + ((J j).2 - (J j).1) / 4 → notched J x = 0 :=
      fun x h1 h2 => h.isNotches.eq_zero ⟨h1, by linarith⟩ (.inl h2)
    refine ⟨(J j).1 + ((J j).2 - (J j).1) / 4, hz _ (by linarith) le_rfl,
      by rw [← e]; exact hz _ le_rfl (by linarith), by rw [← e]; linarith, fun x hx => ?_,
      fun x hx => ?_⟩
    · rw [← e] at hx
      exact hz x hx.1.le hx.2.le
    · rw [← e] at hx
      have hx1 : x < (J j).1 + ((J j).2 - (J j).1) / 4 + ((J j).2 - (J j).1) / 32 := by
        linarith [hx.2]
      rw [h.isNotches.eq_ramp hx.1 (by linarith), ← mul_div_assoc,
        le_div_iff₀ (sub_pos.2 hl)]
      linarith [hx.1]
  notch_disj i j hij := by
    refine Set.disjoint_left.2 ?_
    rintro x hx hx'
    rcases h.disjoint (j := k + i) (k := k + j) (by simpa using hij) with h3 | h3 <;>
      linarith [hx.1, hx.2, hx'.1, hx'.2]
  fix K hK x hx hxn := by
    obtain ⟨f1, f2, f3⟩ := (h.ok k).flat K hK
    refine h.isNotches.cdf_eq ⟨f1.trans hx.1, hx.2.trans f3⟩ fun j hj => ?_
    rcases lt_or_ge j k with hjk | hjk
    · rcases (h.ok k).notch_flat _ (h.mem_notches hjk) K hK with h3 | h3
      · linarith [hj.2, hx.1]
      · linarith [hj.1, hx.2]
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hjk
      exact hxn i hj
  small K hK c i j hc hcn hi x hx := by
    have hm : K.1 + (i : ℝ) / c * (K.2 - K.1) ∈ places (n k) K := by
      simp only [places, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
      exact ⟨c, ⟨hc, hcn⟩, i, by omega, rfl⟩
    refine (h.short (Nat.le_add_right k j) hK hm hx).trans ?_
    have e : (1 / 2 : ℝ) ^ (j + 1) = 1 / 2 ^ (j + 1) := one_div_pow _ _
    have h3 : (1 : ℝ) / 2 ^ (k + j + 2) ≤ 1 / 2 ^ (j + 1) :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
    rw [e]
    calc 1 / (4 * (n k : ℝ) ^ 2) / 2 ^ (k + j + 2) * (x - (K.1 + (i : ℝ) / c * (K.2 - K.1))) ^ 2
        = 1 / 2 ^ (k + j + 2) *
            ((x - (K.1 + (i : ℝ) / c * (K.2 - K.1))) ^ 2 / (4 * (n k : ℝ) ^ 2)) := by ring
      _ ≤ _ := by gcongr

/-- **One fixed density with a gap above `√n`.** There is a density on [0,1], at most 3, that equals
a positive constant on no interval, and still the expected number of redundant bins is larger than
any multiple of `√n` for infinitely many `n`. -/
theorem exists_density_large_gap : ∃ f : ℝ → ℝ, IsDensity f ∧ (∀ x, f x ≤ 3) ∧
    (∀ a b v : ℝ, 0 ≤ a → a < b → b ≤ 1 → 0 < v → ¬ ∀ x ∈ Ioo a b, f x = v) ∧
    ∀ C : ℝ, ∃ᶠ n : ℕ in atTop, ENNReal.ofReal (C * √n) ≤
      ∫⁻ X, ((mMax f X : ℝ≥0∞) - (mMin f X : ℝ≥0∞)) ∂sampleLaw f n := by
  obtain ⟨c, hc, hP⟩ := exists_large
  obtain ⟨B, S, n, I, J, h, hB⟩ := exists_seq hP
  have hN := h.isNotches
  have hf := hN.isDensity
  refine ⟨notched J, hf, fun x => (hN.bound x).2, fun a b v ha hab hb hv =>
    hN.not_flat (fun x y h1 h2 h3 => h.dense hB h1 h2 h3) ha hab hb hv, fun C => ?_⟩
  -- flats so short that the constant is at least `C`
  let D := max C 1
  have hD : 0 < D := lt_of_lt_of_le one_pos (le_max_right _ _)
  let w := (c / (2 * D)) ^ 2
  have hw : 0 < w := by positivity
  have hwD : c / (2 * √w) = D := by
    rw [Real.sqrt_sq (by positivity)]; field_simp
  rw [frequently_atTop]
  intro N
  obtain ⟨k, hk1, hk2⟩ := ((h.flats_short hB hw).and (eventually_ge_atTop N)).exists
  have hn := h.size k
  refine ⟨n k, by omega, ?_⟩
  obtain ⟨δ, h0, h1, h2, h3⟩ := (h.step k).large
  have hst := h.stage k h0 h1 h2
  have key := gap_of_flats hf hc hw (fun K hK => ⟨((h.ok k).flat K hK).2.1, hk1 K hK⟩)
    (h.half k) h3 (by
      filter_upwards [ae_general_position hf countable_empty (n k)] with X hX
      have h4 := mMin_add_meetings_le hf hst (by omega) le_rfl
        (fun i => ⟨(hX i).1, (hX i).2.1, (hX i).2.1⟩)
        (exists_optimal hf (by omega) fun i => Ioo_subset_Icc_self (hX i).1)
      rw [Finset.sum_filter] at h4
      exact h4)
  rw [hwD] at key
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) key
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)

end FreeCuts
