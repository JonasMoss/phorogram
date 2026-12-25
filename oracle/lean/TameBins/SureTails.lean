module

public import TameBins.SureFewMain
public import TameBins.ProfileTailsMain
import Mathlib.Tactic

/-!
# The price of the arms and of the bounded part

The same bounds as in `ProfileTailsMain`, for prices, with an exponent `κ > 2 / 3` in place of
`2 / 3`: the shells of an arm (`part_price`), the inside and the outside of a leading end
(`lead_price`), the other ends (`other_price`) and the bounded part (`cheap_rest`).
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Sure
open TameBins.Sparse.Ends TameBins.Profile.Tails
open OracleCount (tailLaw)

variable {f ψ φ : ℝ → ℝ} {e : End} {D S S' : Set ℝ} {a b c p q s v x κ B C V R : ℝ} {A : ℕ → ℝ}

/-- The price of monotone pieces with the exponent `κ`. -/
structure Pieces (D : Set ℝ) (f : ℝ → ℝ) (κ : ℝ) : Prop where
  pos : 0 < κ
  le_one : κ ≤ 1
  price : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ a b M : ℝ, a ≤ b → MonoPiece f a b →
    (∀ x ∈ Ioo a b, f x ≤ M) →
      Price D f n (Ioo a b) (Ioo a b) (C * (n * ((b - a) * M)) ^ κ) 3

theorem pieces (hf : Density f) (hD : IsDomain f D) (hκ : 2 / 3 < κ) (hκ1 : κ ≤ 1) :
    Pieces D f κ := by
  obtain ⟨C, hC, h⟩ := few_price hκ hκ1
  exact ⟨by linarith, hκ1, C, hC, h.mono fun n h => h D f hf hD⟩

/-- The price of the first `K` shells. -/
theorem shells_price (hf : Density f) (hP : Pieces D f κ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (e : End) (a : ℝ), Arm f e a → ∀ K : ℕ,
      Price D f n (e.pt '' Ioo a (a + K * Real.log 2)) (e.pt '' Ioo a (a + K * Real.log 2))
        (C * ∑ k ∈ Finset.range K, (n * e.psi f (a + k * Real.log 2)) ^ κ) 3 := by
  obtain ⟨-, -, C, hC, h1⟩ := hP
  refine ⟨C, hC, ?_⟩
  filter_upwards [h1, eventually_gt_atTop 0] with n h1 hn e a h K
  have h0 : 0 < Real.log 2 := by linarith [log_two_ge]
  induction K with
  | zero => simpa using price_empty hf D hn (show (1 : ℝ) ≤ 3 by norm_num)
  | succ K ih =>
    have h3 : a ≤ a + K * Real.log 2 :=
      le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) h0.le)
    rw [Finset.sum_range_succ, mul_add, show a + ((K + 1 : ℕ) : ℝ) * Real.log 2 =
      a + K * Real.log 2 + Real.log 2 by push_cast; ring]
    set w := a + K * Real.log 2
    have hw : Price D f n (e.pt '' Ioo w (w + Real.log 2)) (e.pt '' Ioo w (w + Real.log 2))
        (C * (n * e.psi f w) ^ κ) 3 := by
      obtain ⟨m, hm0, hm1, hm2⟩ := shell_weight e w
      obtain ⟨b, c, hbc, h4, h5, -⟩ := e.slice_Ioo (v := w) (w := w + Real.log 2) (by linarith)
      have hsub : Ioo w (w + Real.log 2) ⊆ Ici a := fun u hu => h3.trans hu.1.le
      have h6 := h.nice hsub
      have h7 : ∀ x ∈ e.pt '' Ioo w (w + Real.log 2), f x ≤ m * e.psi f w := by
        rintro _ ⟨u, hu, rfl⟩
        rw [e.f_pt f u]
        exact mul_le_mul (hm2 u hu) (h.antitone h3 (hsub hu) hu.1.le) (psi_nonneg hf e u) hm0
      rw [h4] at h6 h7 ⊢
      refine (h1 b c _ hbc ⟨h6.pos, h6.smooth,
        h6.monotone isOpen_Ioo ordConnected_Ioo⟩ h7).weaken hf subset_rfl (by norm_num) le_rfl
          (le_of_eq ?_)
      rw [h5, ← mul_assoc |Real.exp _ - _|, hm1, one_mul]
    have hdis : Disjoint (e.pt '' Ioo a w) (e.pt '' Ioo w (w + Real.log 2)) :=
      (disjoint_image_iff e.injective_pt).2 (disjoint_left.2 fun u hu hu' => hu.2.not_gt hu'.1)
    refine ((ih.disj hf hw hdis).union_null hf (S' := {e.pt w}) ?_).mono hf ?_
      (e.measurableSet_slice measurableSet_Ioo) (wt_mono ?_ (by norm_num) le_rfl) le_rfl
    · filter_upwards [compl_mem_ae_iff.2 (measure_singleton (e.pt w))] with x hx hx' using
        (hx hx').elim
    · rintro _ ⟨u, hu, rfl⟩
      rcases lt_trichotomy u w with h4 | h4 | h4
      · exact .inl (.inl (mem_image_of_mem _ ⟨hu.1, h4⟩))
      · exact .inr (by rw [h4]; rfl)
      · exact .inl (.inr (mem_image_of_mem _ ⟨h4, hu.2⟩))
    · exact union_subset (image_mono (Ioo_subset_Ioo_right (by linarith)))
        (image_mono (Ioo_subset_Ioo_left h3))

/-- The part `a < u ≤ v` of an arm. -/
theorem part_price (hf : Density f) (hP : Pieces D f κ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (e : End) (a : ℝ), Arm f e a → ∀ v : ℝ,
      Price D f n (e.pt '' Ioc a v) univ (C * ∑ k ∈ Finset.range (shells a v),
        (n * e.psi f (a + k * Real.log 2)) ^ κ) 3 := by
  obtain ⟨C, hC, h⟩ := shells_price hf hP
  refine ⟨C, hC, h.mono fun n h e a h1 v => (h e a h1 _).mono hf ?_ .univ
    (wt_mono (subset_univ _) (by norm_num) le_rfl) le_rfl⟩
  exact image_mono fun u hu => ⟨hu.1, hu.2.trans_lt (lt_shells a v)⟩

theorem tally_price (hf : Density f) (D : Set ℝ) {n : ℕ} (hn : 0 < n) (hS : MeasurableSet S) :
    Price D f n S univ (n * ∫ x in S, f x) 1 := by
  rw [← hf.real_eq hS]
  exact (price_tally hf D hn hS).mono hf subset_rfl .univ
    (wt_mono (subset_univ _) zero_le_one le_rfl) le_rfl

/-- **The shells.** If `φ ≤ B u ^ (-q)` up to `V`, with `κ q < 1`. -/
theorem sum_shells (hκ : 0 < κ) (ha : 1 ≤ a) (hV : a ≤ V) (h0 : 0 ≤ q) (hq : κ * q < 1)
    (hB : 0 ≤ B) (hφ : ∀ u ∈ Icc a V, 0 ≤ φ u ∧ φ u ≤ B * u ^ (-q)) :
    ∑ k ∈ Finset.range (shells a V), φ (a + k * Real.log 2) ^ κ ≤
      2 / (1 - κ * q) * B ^ κ * V ^ (1 - κ * q) := by
  obtain ⟨s, hs⟩ : ∃ s, s = 1 - κ * q := ⟨_, rfl⟩
  have hs0 : 0 < s := by linarith
  have hs1 : s ≤ 1 := by nlinarith [mul_nonneg hκ.le h0]
  have hV0 : 0 < V := by linarith
  have hl : 0 < Real.log 2 := by linarith [log_two_ge]
  rw [← hs]
  have key : ∀ k ∈ Finset.range (shells a V), φ (a + k * Real.log 2) ^ κ ≤
      B ^ κ * 2 ^ (1 - s) * ((k : ℝ) + 1) ^ (s - 1) := by
    intro k hk
    have h2 := shell_start hV (Finset.mem_range.1 hk)
    have h3 : a ≤ a + k * Real.log 2 :=
      le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hl.le)
    obtain ⟨w, hw⟩ : ∃ w, w = a + k * Real.log 2 := ⟨_, rfl⟩
    rw [← hw] at h2 h3 ⊢
    have hw0 : 0 < w := by linarith
    have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h4 : ((k : ℝ) + 1) / 2 ≤ w := by
      have := mul_le_mul_of_nonneg_left log_two_ge (Nat.cast_nonneg (α := ℝ) k)
      linarith
    obtain ⟨h5, h6⟩ := hφ w ⟨h3, h2⟩
    calc φ w ^ κ ≤ (B * w ^ (-q)) ^ κ := by gcongr
      _ = B ^ κ * w ^ (s - 1) := by
        rw [Real.mul_rpow hB (by positivity), ← Real.rpow_mul hw0.le, hs]; ring_nf
      _ ≤ B ^ κ * (((k : ℝ) + 1) / 2) ^ (s - 1) := by
        gcongr ?_ * ?_
        exact Real.rpow_le_rpow_of_nonpos (by positivity) h4 (by linarith)
      _ = _ := by
        rw [Real.div_rpow hk0.le two_pos.le, show 1 - s = -(s - 1) by ring,
          Real.rpow_neg two_pos.le]
        ring
  refine (Finset.sum_le_sum key).trans ?_
  rw [← Finset.mul_sum]
  have h2 : ∑ k ∈ Finset.range (shells a V), ((k : ℝ) + 1) ^ (s - 1) ≤ (2 * V) ^ s / s :=
    (sum_pow_le' hs0 hs1 _).trans (by gcongr; exact shells_le ha hV)
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
  have h3 : (2 : ℝ) ^ (1 - s) * 2 ^ s = 2 := by rw [← Real.rpow_add two_pos]; simp
  rw [Real.mul_rpow two_pos.le hV0.le]
  calc _ = B ^ κ * (2 ^ (1 - s) * 2 ^ s) * V ^ s / s := by ring
    _ = _ := by rw [h3]; ring

/-- **Inside.** -/
theorem inside_sum (hκ : 0 < κ) (hκp : κ * (p / 2 + 3 / 4) < 1) (h : Power ψ p a)
    (hA : IsLevel ψ a A) (hx : 0 < x) (hx1 : x ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∑ k ∈ Finset.range (shells a (A n * x)),
      (n * ψ (a + k * Real.log 2)) ^ κ ≤
        2 / (1 - κ * (p / 2 + 3 / 4)) * x ^ (1 - κ * (p / 2 + 3 / 4)) * A n := by
  filter_upwards [hA, h.level_ge hA hx a] with n h1 h2
  have h0 : 0 < A n := h.a_pos.trans_le h1.1
  have h3 : A n * x ≤ A n := mul_le_of_le_one_right h0.le hx1
  have hp1 := h.one_lt
  have h4 := sum_shells (φ := fun u => n * ψ u) (q := p / 2 + 3 / 4) (B := A n ^ (p / 2 + 3 / 4))
    hκ h.one_le h2 (by linarith) hκp (by positivity) fun u hu => by
      have hu0 : 0 < u := h.a_pos.trans_le hu.1
      refine ⟨mul_nonneg (Nat.cast_nonneg n) (h.pos u hu.1).le, ?_⟩
      have h5 : u ^ (p / 2 + 3 / 4) * ψ u ≤ A n ^ (p / 2 + 3 / 4) * ψ (A n) :=
        h.mono hu.1 h1.1 (hu.2.trans h3)
      have h6 := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) n)
      rw [Real.rpow_neg hu0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hu0 _)]
      calc _ = (n : ℝ) * (u ^ (p / 2 + 3 / 4) * ψ u) := by ring
        _ ≤ _ := h6
        _ = _ := by linear_combination A n ^ (p / 2 + 3 / 4) * h1.2
  refine h4.trans (le_of_eq ?_)
  set t := p / 2 + 3 / 4
  have h8 : (A n ^ t) ^ κ * A n ^ (1 - κ * t) = A n := by
    rw [← Real.rpow_mul h0.le, ← Real.rpow_add h0, show t * κ + (1 - κ * t) = 1 by ring,
      Real.rpow_one]
  rw [Real.mul_rpow h0.le hx.le]
  linear_combination 2 / (1 - κ * t) * x ^ (1 - κ * t) * h8

/-- **The inside and the outside part** of a leading end. -/
theorem lead_price (hP : Pieces D f κ) (hκp : κ * (p / 2 + 3 / 4) < 1) (hf : Density f)
    (harm : Arm f e a) (h : Power (e.psi f) p a) (hA : IsLevel (e.psi f) a A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v ∈ Ioo (0 : ℝ) (1 / 4), ∀ᶠ n : ℕ in atTop,
      Price D f n (e.pt '' Ioc a (A n * (2 * v)) ∪ e.pt '' Ici (A n * (1 / v))) univ
        (K * ((2 * v) ^ (1 - κ * (p / 2 + 3 / 4)) + v ^ ((p - 1) / 2)) * A n) 4 := by
  obtain ⟨C₀, hC₀, h1⟩ := part_price hf hP
  have hp := h.one_lt
  set β := 1 - κ * (p / 2 + 3 / 4) with hβ
  have hβ0 : 0 < β := by linarith
  have hc : 0 ≤ C₀ * (2 / β) := by positivity
  have hc' : 0 ≤ 2 / (p - 1) := div_nonneg two_pos.le (by linarith)
  refine ⟨C₀ * (2 / β) + 2 / (p - 1), add_nonneg hc hc', fun v hv => ?_⟩
  have hv0 := hv.1
  filter_upwards [h1, inside_sum hP.pos hκp h hA (show 0 < 2 * v by linarith)
    (by linarith [hv.2]), h.outside hA, hA, eventually_gt_atTop 0] with n h1 h2 h3 h4 hn
  have h0 : 0 < A n := h.a_pos.trans_le h4.1
  refine ((h1 e a harm _).union hf (tally_price hf D hn
    (e.measurableSet_slice measurableSet_Ici))).weaken hf subset_rfl (by norm_num) (by norm_num) ?_
  rw [e.setIntegral_slice measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  have h5 := mul_le_mul_of_nonneg_left h2 hC₀.le
  have h6 := h3 v ⟨hv0, by linarith [hv.2]⟩
  have h7 : 0 ≤ (2 * v) ^ β * A n := by positivity
  have h8 : 0 ≤ v ^ ((p - 1) / 2) * A n := by positivity
  have h9 := mul_nonneg hc h8
  have h10 := mul_nonneg hc' h7
  refine (add_le_add h5 h6).trans ?_
  linarith

/-- An end below a power with exponent `-q` has the price `K n ^ (1 / q)`. -/
theorem other_price (hP : Pieces D f κ) (hf : Density f)
    (h : Arm f e a) (hC : 0 ≤ C) (hq : 1 < q) (hq' : κ * q < 1)
    (hb : ∀ u ∈ Ici a, e.psi f u ≤ C * u ^ (-q)) :
    ∃ K : ℝ, ∀ᶠ n : ℕ in atTop, Price D f n (e.arm a) univ (K * (n : ℝ) ^ (1 / q)) 4 := by
  obtain ⟨C₀, hC₀, h1⟩ := part_price hf hP
  have hκ0 := hP.pos
  have ha0 : 0 < a := one_pos.trans_le h.one_le
  have hq0 : 0 < q := by linarith
  have hV : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / q)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  refine ⟨C₀ * (2 / (1 - κ * q) * C ^ κ) + C / (q - 1), ?_⟩
  filter_upwards [h1, hV.eventually_ge_atTop a, eventually_gt_atTop 0] with n h1 h2 h3
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 h3
  obtain ⟨V, hVn⟩ : ∃ V, V = (n : ℝ) ^ (1 / q) := ⟨_, rfl⟩
  rw [← hVn] at h2 ⊢
  have hV0 : 0 < V := ha0.trans_le h2
  have hpow : ∀ t, V ^ t = (n : ℝ) ^ (1 / q * t) := fun t => by rw [hVn, ← Real.rpow_mul hn.le]
  rw [End.arm, ← Ioc_union_Ioi_eq_Ioi h2, image_union]
  refine ((h1 e a h V).union hf (tally_price hf D h3
    (e.measurableSet_slice measurableSet_Ioi))).weaken hf subset_rfl (by norm_num) (by norm_num) ?_
  rw [add_mul]
  refine add_le_add ?_ ?_
  · have h4 := sum_shells (φ := fun u => n * e.psi f u) (B := n * C) hκ0 h.one_le h2 hq0.le hq'
      (by positivity) fun u hu => ⟨mul_nonneg hn.le (psi_nonneg hf e u), by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hb u hu.1) hn.le⟩
    refine (mul_le_mul_of_nonneg_left h4 hC₀.le).trans (le_of_eq ?_)
    have h5 : (n : ℝ) ^ κ * V ^ (1 - κ * q) = V := by
      rw [hpow, hVn, ← Real.rpow_add hn]
      congr 1; field_simp; ring
    rw [Real.mul_rpow hn.le hC]
    calc _ = C₀ * (2 / (1 - κ * q) * C ^ κ) * ((n : ℝ) ^ κ * V ^ (1 - κ * q)) := by ring
      _ = _ := by rw [h5]
  · rw [e.setIntegral_slice measurableSet_Ioi]
    have h4 := mass_le hV0 hq (integrableOn_psi hf.integrable e measurableSet_Ioi)
      fun u hu => hb u (h2.trans (le_of_lt hu))
    refine (mul_le_mul_of_nonneg_left h4 hn.le).trans (le_of_eq ?_)
    have h5 : (n : ℝ) * V ^ (1 - q) = V := by
      rw [hpow, hVn]; nth_rewrite 1 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn]
      congr 1; field_simp; ring
    calc _ = C / (q - 1) * ((n : ℝ) * V ^ (1 - q)) := by ring
      _ = _ := by rw [h5]

/-! ### The bounded part -/

/-- `S` has the price `K n ^ κ`. -/
def Cheap (D : Set ℝ) (f : ℝ → ℝ) (κ : ℝ) (S : Set ℝ) : Prop := ∃ K M : ℝ, 0 ≤ K ∧ 0 ≤ M ∧
  ∀ᶠ n : ℕ in atTop, Price D f n S univ (K * (n : ℝ) ^ κ) M

theorem Cheap.mono (hf : Density f) (h : Cheap D f κ S) (hS : S' ⊆ S) : Cheap D f κ S' := by
  obtain ⟨K, M, h1, h2, h3⟩ := h
  exact ⟨K, M, h1, h2, h3.mono fun n h => h.weaken hf hS h2 le_rfl le_rfl⟩

theorem Cheap.union (hf : Density f) (h : Cheap D f κ S) (h' : Cheap D f κ S') :
    Cheap D f κ (S ∪ S') := by
  obtain ⟨K, M, h1, h2, h3⟩ := h
  obtain ⟨K', M', h1', h2', h3'⟩ := h'
  refine ⟨K + K', M + M', by positivity, by positivity, ?_⟩
  filter_upwards [h3, h3'] with n h h'
  rw [add_mul]; exact h.union hf h'

theorem cheap_null (hf : Density f) (h0 : ∀ᵐ x, x ∈ S → f x = 0) : Cheap D f κ S := by
  refine ⟨0, 1, le_rfl, zero_le_one, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact ((price_empty hf D hn le_rfl).union_null hf h0).mono hf subset_union_right .univ
    (wt_mono (empty_subset _) zero_le_one le_rfl) (by simp)

theorem cheap_piece (hP : Pieces D f κ) (hf : Density f)
    (h : MonoPiece f b c) (hC : 0 ≤ C) : Cheap D f κ (Ioo b c ∩ {x | f x ≤ C}) := by
  obtain ⟨hκ0, -, K, hK, h1⟩ := hP
  set S := Ioo b c ∩ {x | f x ≤ C}
  have hSo : S.OrdConnected := by
    refine ⟨fun x hx y hy z hz => ?_⟩
    have hz' : z ∈ Ioo b c := ⟨hx.1.1.trans_le hz.1, hz.2.trans_lt hy.1.2⟩
    rcases h.mono with h | h
    · exact ⟨hz', (h hz' hy.1 hz.2).trans hy.2⟩
    · exact ⟨hz', (h hx.1 hz' hz.1).trans hx.2⟩
  have h0 : 0 ≤ |c - b| * C := by positivity
  refine ⟨K * (|c - b| * C) ^ κ, 3, by positivity, by norm_num, ?_⟩
  filter_upwards [h1, eventually_gt_atTop 0] with n h1 hn
  refine (ord_price (S := S) (M := 3) hf (by positivity) hn (by norm_num) hSo
    ⟨b, fun x hx => hx.1.1.le⟩ ⟨c, fun x hx => hx.1.2.le⟩ fun α β hαβ hin hout => ?_).mono hf
      subset_rfl .univ (wt_mono (subset_univ _) (by norm_num) le_rfl) le_rfl
  refine (h1 α β C hαβ (Few.monoPiece_mono h fun x hx => (hin hx).1)
    fun x hx => (hin hx).2).weaken hf subset_rfl (by norm_num) le_rfl ?_
  have h3 : β - α ≤ |c - b| := by
    rcases hαβ.eq_or_lt with h | h
    · rw [h, sub_self]; exact abs_nonneg _
    · have h4 := (Ioo_subset_Ioo_iff h).1 fun x hx => (hin hx).1
      linarith [h4.1, h4.2, le_abs_self (c - b)]
  have h4 : 0 ≤ β - α := by linarith
  rw [mul_assoc, ← Real.mul_rpow h0 (Nat.cast_nonneg n), mul_comm (|c - b| * C)]
  gcongr

/-- One side of a point, where `f ≤ C`. -/
theorem cheap_side (hP : Pieces D f κ) (hf : Shape f)
    (hC : 0 ≤ C) (hρ : e.ρ = -1) : ∃ a, Cheap D f κ (e.arm a ∩ {x | f x ≤ C}) := by
  obtain ⟨a, -, h⟩ := near_end hf e
  refine ⟨a, ?_⟩
  obtain ⟨b, c, hbc, h1⟩ := arm_zero (e := e) (a := a) hρ
  rcases h with ⟨k, hk, h2⟩ | h2
  · rcases hk.eq_or_lt with h3 | h3
    · exact cheap_null hf.density (.of_forall fun x hx => by rw [h2 x hx.1, h3])
    · rw [h1] at h2 ⊢
      exact cheap_piece hP hf.density ⟨fun x hx => by rw [h2 x hx]; exact h3,
        contDiffOn_const.congr h2, .inl fun x hx y hy _ => by rw [h2 x hx, h2 y hy]⟩ hC
  · have h3 := h2.monotone (e.isOpen_arm a) (e.ordConnected_arm a)
    rw [h1] at h2 h3 ⊢
    exact cheap_piece hP hf.density ⟨h2.pos, h2.smooth, h3⟩ hC

/-- **The bounded part**, by compactness. -/
theorem cheap_rest (hP : Pieces D f κ) (hf : Shape f) {Q : Set ℝ}
    (hC : 0 ≤ C) (hQ : ∀ x ∈ Q, f x ≤ C) (hR : ∀ x ∈ Q, x ∉ Icc (-R) R → f x = 0) :
    Cheap D f κ Q := by
  have hd := hf.density
  have h1 : Cheap D f κ (Icc (-R) R ∩ {x | f x ≤ C}) := by
    refine isCompact_Icc.induction_on (p := fun S => Cheap D f κ (S ∩ {x | f x ≤ C})) ?_ ?_ ?_ ?_
    · exact cheap_null hd (by simp)
    · exact fun s t hst ht => ht.mono hd (inter_subset_inter_left _ hst)
    · exact fun s t hs ht => (hs.union hd ht).mono hd (union_inter_distrib_right _ _ _).subset
    intro z _
    obtain ⟨c, hc⟩ := cheap_side (e := sideOf z 1 (.inl rfl)) hP hf hC rfl
    obtain ⟨c', hc'⟩ := cheap_side (e := sideOf z (-1) (.inr rfl)) hP hf hC rfl
    have hz : Cheap D f κ ({z} : Set ℝ) := by
      refine cheap_null hd ?_
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton z)] with x hx hx' using (hx hx').elim
    refine ⟨{z} ∪ (sideOf z 1 (.inl rfl)).arm c ∪ (sideOf z (-1) (.inr rfl)).arm c',
      mem_nhdsWithin_of_mem_nhds ?_, ((hz.union hd hc).union hd hc').mono hd ?_⟩
    · refine Metric.mem_nhds_iff.2 ⟨min (Real.exp (-c)) (Real.exp (-c')),
        lt_min (Real.exp_pos _) (Real.exp_pos _), fun x hx => ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, lt_min_iff] at hx
      rcases lt_trichotomy x z with h2 | h2 | h2
      · rw [abs_of_neg (sub_neg.2 h2)] at hx
        refine .inr ((End.mem_arm_zero _ rfl).2 ?_)
        simp only [sideOf]
        constructor <;> linarith [hx.2]
      · exact .inl (.inl h2)
      · rw [abs_of_pos (sub_pos.2 h2)] at hx
        refine .inl (.inr ((End.mem_arm_zero _ rfl).2 ?_))
        simp only [sideOf]
        constructor <;> linarith [hx.1]
    · rintro x ⟨(h2 | h2) | h2, h3⟩
      exacts [.inl (.inl h2), .inl (.inr ⟨h2, h3⟩), .inr ⟨h2, h3⟩]
  have h2 : Cheap D f κ (Q \ Icc (-R) R) :=
    cheap_null hd (.of_forall fun x hx => hR x hx.1 hx.2)
  refine (h1.union hd h2).mono hd fun x hx => ?_
  by_cases h3 : x ∈ Icc (-R) R
  exacts [.inl ⟨h3, hQ x hx⟩, .inr ⟨hx, h3⟩]

end TameBins.Sure
