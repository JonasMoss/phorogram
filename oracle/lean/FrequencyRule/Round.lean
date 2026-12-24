module

public import FrequencyRule.Score

/-! # Partitions with short bins and knots in a countable set

Knots are rounded down to the union of two lattices of spacing w/G, one through 0 and one through
1. The rounding commutes with a shift by w, so no bin gets longer than w (`Short.round`). The
penalized criterion converges as G → ∞ (`exists_round`). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FrequencyRule
open GeneralPilot SharpRisk
variable {n : ℕ} {X : Fin n → ℝ} {B : Bins} {w x : ℝ} {m G : ℕ}

/-! ### The rounding -/

/-- The largest multiple of σ below x. -/
def low (σ x : ℝ) : ℝ := σ * ⌊x/σ⌋

/-- Rounding down to the lattices of spacing w/G through 0 and through 1. -/
def round (w : ℝ) (G : ℕ) (x : ℝ) : ℝ := max (low (w/G) x) (1 + low (w/G) (x-1))

theorem low_mono {σ : ℝ} (hσ : 0 < σ) : Monotone (low σ) := fun _ _ h =>
  mul_le_mul_of_nonneg_left (Int.cast_le.mpr (Int.floor_mono (div_le_div_of_nonneg_right h hσ.le)))
    hσ.le

theorem low_le {σ : ℝ} (hσ : 0 < σ) (x : ℝ) : low σ x ≤ x := by
  have := mul_le_mul_of_nonneg_left (Int.floor_le (x/σ)) hσ.le
  rwa [mul_div_cancel₀ _ hσ.ne'] at this

theorem lt_low {σ : ℝ} (hσ : 0 < σ) (x : ℝ) : x - σ < low σ x := by
  have := mul_lt_mul_of_pos_left (Int.sub_one_lt_floor (x/σ)) hσ
  rwa [mul_sub, mul_div_cancel₀ _ hσ.ne', mul_one] at this

theorem low_add {σ : ℝ} (hσ : 0 < σ) (x : ℝ) (G : ℕ) : low σ (x + G*σ) = low σ x + G*σ := by
  rw [low, add_div, mul_div_cancel_right₀ _ hσ.ne', Int.floor_add_natCast, low]
  push_cast; ring

section
variable (hw : 0 < w) (hG : 0 < G)
include hw hG

private theorem mesh_pos : 0 < w/G := div_pos hw (by exact_mod_cast hG)

theorem round_mono : Monotone (round w G) := fun _ _ h =>
  max_le_max (low_mono (mesh_pos hw hG) h)
    (add_le_add_right (low_mono (mesh_pos hw hG) (sub_le_sub_right h 1)) 1)

theorem round_le (x : ℝ) : round w G x ≤ x :=
  max_le (low_le (mesh_pos hw hG) x) (by linarith [low_le (mesh_pos hw hG) (x-1)])

theorem lt_round (x : ℝ) : x - w/G < round w G x :=
  (lt_low (mesh_pos hw hG) x).trans_le (le_max_left _ _)

theorem round_zero : round w G 0 = 0 :=
  le_antisymm (round_le hw hG 0) (le_max_of_le_left (by simp [low]))

theorem round_one : round w G 1 = 1 :=
  le_antisymm (round_le hw hG 1) (le_max_of_le_right (by simp [low]))

theorem round_add (x : ℝ) : round w G (x + w) = round w G x + w := by
  have hG' : (G:ℝ) ≠ 0 := by exact_mod_cast hG.ne'
  have e : w = G * (w/G) := by field_simp
  have h1 := low_add (mesh_pos hw hG) x G
  have h2 := low_add (mesh_pos hw hG) (x-1) G
  rw [← e] at h1 h2
  rw [round, h1, show x + w - 1 = x - 1 + w by ring, h2, ← add_assoc, max_add_add_right, round]

end

theorem round_tendsto (hw : 0 < w) (x : ℝ) : Tendsto (fun G => round w G x) atTop (𝓝 x) := by
  have h : Tendsto (fun G : ℕ => x - w/G) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).sub (tendsto_const_div_atTop_nhds_zero_nat w)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with G hG using (lt_round hw hG x).le
  · filter_upwards [eventually_gt_atTop 0] with G hG using round_le hw hG x

/-- The possible knots after rounding. -/
def knotSet (w : ℝ) : Set ℝ := ⋃ G : ℕ, ⋃ k : ℤ, {w/G * k, 1 + w/G * k}

theorem knotSet_countable (w : ℝ) : (knotSet w).Countable :=
  countable_iUnion fun _ => countable_iUnion fun _ => (toFinite _).countable

theorem round_mem (w : ℝ) (G : ℕ) (x : ℝ) : round w G x ∈ knotSet w := by
  simp only [knotSet, mem_iUnion]
  rcases max_choice (low (w/G) x) (1 + low (w/G) (x-1)) with h | h
  · exact ⟨G, ⌊x/(w/G)⌋, Or.inl h⟩
  · exact ⟨G, ⌊(x-1)/(w/G)⌋, Or.inr h⟩

/-! ### Rounded partitions -/

/-- A partition whose knots are moved down by a monotone map is again a partition. -/
theorem image_partition {ρ : ℝ → ℝ} (hm : Monotone ρ) (h0 : ρ 0 = 0) (h1 : ρ 1 = 1)
    (hle : ∀ x, ρ x ≤ x) (h : FreePartition B) (hp : ∀ e ∈ B, ρ e.1 < ρ e.2) :
    FreePartition (B.image (Prod.map ρ ρ)) ∧ InjOn (Prod.map ρ ρ) (↑B : Set (ℝ × ℝ)) := by
  have hsep (e : ℝ × ℝ) (he : e ∈ B) (f : ℝ × ℝ) (hf : f ∈ B) :
      e = f ∨ ρ e.2 ≤ ρ f.1 ∨ ρ f.2 ≤ ρ e.1 :=
    (h.sep e he f hf).imp_right (Or.imp (fun h => hm h) (fun h => hm h))
  refine ⟨⟨?_, fun _ _ => ⟨trivial, trivial⟩, ?_, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨h0.symm.trans_le (hm (h.proper e he).1), hp e he,
      (hm (h.proper e he).2.2).trans_eq h1⟩
  · intro a ha b hb
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hb
    exact (hsep e he f hf).imp_left (congrArg _)
  · intro t ht
    let S := B.filter fun e => ρ e.1 ≤ t
    obtain ⟨a, ha, hat⟩ := h.covers t ht
    have hS : S.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, (hle _).trans hat.1⟩⟩
    obtain ⟨e, he, hmax⟩ := Finset.exists_max_image S (fun e => ρ e.1) hS
    obtain ⟨heB, het⟩ := Finset.mem_filter.mp he
    refine ⟨_, Finset.mem_image_of_mem _ heB, het, ?_⟩
    change t < ρ e.2
    obtain ⟨hl, hlr, hr⟩ := h.proper e heB
    rcases hr.eq_or_lt with heq | hr'
    · rw [heq, h1]; exact ht.2
    by_contra! hle'
    obtain ⟨f, hf, hft⟩ := h.covers e.2 ⟨hl.trans hlr.le, hr'⟩
    have hfm : f ∈ S := Finset.mem_filter.mpr ⟨hf, (hm hft.1).trans hle'⟩
    have hef : e.2 ≤ f.1 := by
      rcases h.sep e heB f hf with rfl | h' | h'
      · exact (lt_irrefl _ hft.2).elim
      · exact h'
      · exact (hft.2.not_ge (h'.trans hlr.le)).elim
    exact (hp e heB).not_ge ((hm hef).trans (hmax f hfm))
  · intro e he f hf hef
    have heq : ρ e.1 = ρ f.1 := congrArg Prod.fst hef
    rcases hsep e he f hf with h' | h' | h'
    · exact h'
    · exact ((hp e he).not_ge (h'.trans_eq heq.symm)).elim
    · exact ((hp f hf).not_ge (h'.trans_eq heq)).elim

/-- Rounding keeps the bound on the length of the bins. -/
theorem Short.round (hw : 0 < w) (hG : 0 < G) (h : Short w B)
    (hp : ∀ e ∈ B, FrequencyRule.round w G e.1 < FrequencyRule.round w G e.2) :
    Short w (B.image (Prod.map (FrequencyRule.round w G) (FrequencyRule.round w G))) := by
  refine ⟨(image_partition (round_mono hw hG) (round_zero hw hG) (round_one hw hG)
    (round_le hw hG) h.1 hp).1, fun a ha => ?_⟩
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
  have h1 := round_mono hw hG (show e.2 ≤ e.1 + w by linarith [h.2 e he])
  rw [round_add hw hG] at h1
  simp only [Prod.map_fst, Prod.map_snd]
  linarith

theorem mass_round (hw : 0 < w) (h : FreePartition B) (X : Fin n → ℝ) :
    ∀ᶠ G : ℕ in atTop, ∀ e ∈ B, round w G e.1 < round w G e.2 ∧
      sampleMass X (round w G e.1) (round w G e.2) = sampleMass X e.1 e.2 := by
  have hcdf (x : ℝ) : ∀ᶠ G : ℕ in atTop, leftCDF X (round w G x) = leftCDF X x := by
    have he : ∀ᶠ G : ℕ in atTop, ∀ i, X i < round w G x ↔ X i < x := by
      refine eventually_all.mpr fun i => ?_
      by_cases hi : X i < x
      · filter_upwards [(round_tendsto hw x).eventually_const_lt hi] with G h
        exact iff_of_true h hi
      · filter_upwards [eventually_gt_atTop 0] with G hG
        exact iff_of_false (fun h => hi (h.trans_le (round_le hw hG x))) hi
    filter_upwards [he] with G hG
    simp_rw [leftCDF, hG]
  refine (eventually_all_finset B).mpr fun e he => ?_
  obtain ⟨-, hlr, -⟩ := h.proper e he
  filter_upwards [(round_tendsto hw e.1).eventually_lt (round_tendsto hw e.2) hlr,
    hcdf e.1, hcdf e.2] with G hG h1 h2
  refine ⟨hG, ?_⟩
  rw [sampleMass_eq X hG.le, sampleMass_eq X hlr.le, h1, h2]

/-! ### The criterion as a function of masses and knots -/

theorem coef_histogram (h : FreePartition B) (X : Fin n → ℝ) (k : ℕ) :
    coef (histogram X B) k = ∑ e ∈ B, sampleMass X e.1 e.2 / (e.2 - e.1) *
      (prim (cosB k) e.2 - prim (cosB k) e.1) := by
  rw [coef, (h.integrate X (fun c z => c * cosB k z) fun c => by fun_prop).2]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [intervalIntegral.integral_const_mul, prim_sub (cosB_cont k), sampleHeight]

/-- The criterion of a partition, from the masses and the knots. -/
theorem penCrit_eq (h : FreePartition B) (X : Fin n → ℝ) (m : ℕ) (Λ : ℝ) :
    penCrit X m Λ B = (Λ - 1) * (∑ e ∈ B, sampleMass X e.1 e.2 ^ 2 / (e.2 - e.1)) -
      Λ * ∑ k ∈ Finset.range (m+1), (∑ e ∈ B, sampleMass X e.1 e.2 / (e.2 - e.1) *
        (prim (cosB k) e.2 - prim (cosB k) e.1)) ^ 2 := by
  rw [penCrit, highEnergy, sqDist_lowPart (histogram_memLp X B), histogram_mean h, histogram_sq h]
  simp_rw [coef_histogram h]
  ring

theorem measurable_penCrit (h : FreePartition B) (m : ℕ) (Λ : ℝ) :
    Measurable fun X : Fin n → ℝ => penCrit X m Λ B := by
  simp_rw [fun X : Fin n → ℝ => penCrit_eq h X m Λ]
  have hs (e : ℝ × ℝ) := measurable_sampleMass n e.1 e.2
  refine ((Finset.measurable_sum _ fun e _ => ((hs e).pow_const 2).div_const _).const_mul _).sub
    ((Finset.measurable_sum _ fun k _ => (Finset.measurable_sum _ fun e _ =>
      ((hs e).div_const _).mul_const _).pow_const 2).const_mul _)

/-- **Rounding.** Every partition with short bins has a rounded one, again with short bins, whose
criterion is at most ε larger. -/
theorem exists_round (hw : 0 < w) (hB : Short w B) (X : Fin n → ℝ) (m : ℕ) (Λ : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ C, Short w C ∧ (↑C : Set (ℝ × ℝ)) ⊆ knotSet w ×ˢ knotSet w ∧
      penCrit X m Λ C < penCrit X m Λ B + ε := by
  have ht (e : ℝ × ℝ) (he : e ∈ B) : Tendsto (fun G => round w G e.2 - round w G e.1) atTop
      (𝓝 (e.2 - e.1)) := (round_tendsto hw _).sub (round_tendsto hw _)
  have hne (e : ℝ × ℝ) (he : e ∈ B) : e.2 - e.1 ≠ 0 := (sub_pos.mpr (hB.1.proper e he).2.1).ne'
  have hφ (k : ℕ) (x : ℝ) : Tendsto (fun G => prim (cosB k) (round w G x)) atTop
      (𝓝 (prim (cosB k) x)) := ((prim_cont (cosB_cont k)).tendsto x).comp (round_tendsto hw x)
  have h1 : Tendsto (fun G : ℕ =>
      (Λ - 1) * (∑ e ∈ B, sampleMass X e.1 e.2 ^ 2 / (round w G e.2 - round w G e.1)) -
      Λ * ∑ k ∈ Finset.range (m+1), (∑ e ∈ B,
        sampleMass X e.1 e.2 / (round w G e.2 - round w G e.1) *
        (prim (cosB k) (round w G e.2) - prim (cosB k) (round w G e.1))) ^ 2) atTop
      (𝓝 (penCrit X m Λ B)) := by
    rw [penCrit_eq hB.1]
    refine ((tendsto_finsetSum _ fun e he => tendsto_const_nhds.div (ht e he) (hne e he)).const_mul
      _).sub ((tendsto_finsetSum _ fun k _ => (tendsto_finsetSum _ fun e he => ?_).pow 2).const_mul _)
    exact (tendsto_const_nhds.div (ht e he) (hne e he)).mul ((hφ k _).sub (hφ k _))
  obtain ⟨G, h2, h3, hG⟩ := ((h1.eventually_lt_const (lt_add_of_pos_right _ hε)).and
    ((mass_round hw hB.1 X).and (eventually_gt_atTop 0))).exists
  have hp := fun e he => (h3 e he).1
  have hS := hB.round hw hG hp
  have hi := (image_partition (round_mono hw hG) (round_zero hw hG) (round_one hw hG)
    (round_le hw hG) hB.1 hp).2
  refine ⟨_, hS, ?_, ?_⟩
  · intro a ha
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨round_mem _ _ _, round_mem _ _ _⟩
  · refine lt_of_eq_of_lt ?_ h2
    rw [penCrit_eq hS.1, Finset.sum_image hi]
    congr 2
    · exact Finset.sum_congr rfl fun e he => by
        simp only [Prod.map_fst, Prod.map_snd, (h3 e he).2]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_image hi]
      congr 1
      exact Finset.sum_congr rfl fun e he => by
        simp only [Prod.map_fst, Prod.map_snd, (h3 e he).2]

/-! ### A lower bound -/

theorem mass_sum_le (h : FreePartition B) (X : Fin n → ℝ) :
    ∑ e ∈ B, sampleMass X e.1 e.2 ≤ 1 := by
  simp only [sampleMass]
  rw [← Finset.sum_div, Finset.sum_comm]
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg n)
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
  rw [Finset.sum_boole]
  have : (B.filter fun e => e.1 ≤ X i ∧ X i < e.2).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    simp only [Finset.mem_filter] at ha hb
    by_contra hab
    exact disjoint_left.mp (h.disjoint ha.1 hb.1 hab) ⟨ha.2.1, ha.2.2⟩ ⟨hb.2.1, hb.2.2⟩
  exact_mod_cast this

/-- The criterion is bounded below when Λ ≥ 1. -/
theorem penCrit_ge (h : FreePartition B) (X : Fin n → ℝ) (m : ℕ) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    -(Λ * ((m+1) * 4)) ≤ penCrit X m Λ B := by
  have hp (e : ℝ × ℝ) : 0 ≤ sampleMass X e.1 e.2 := by rw [sampleMass_card]; positivity
  have h1 : 0 ≤ (Λ - 1) * ∑ e ∈ B, sampleMass X e.1 e.2 ^ 2 / (e.2 - e.1) := by
    refine mul_nonneg (by linarith) (Finset.sum_nonneg fun e he => ?_)
    exact div_nonneg (sq_nonneg _) (sub_pos.mpr (h.proper e he).2.1).le
  have h2 (k : ℕ) : (∑ e ∈ B, sampleMass X e.1 e.2 / (e.2 - e.1) *
      (prim (cosB k) e.2 - prim (cosB k) e.1)) ^ 2 ≤ 4 := by
    have h3 : |∑ e ∈ B, sampleMass X e.1 e.2 / (e.2 - e.1) *
        (prim (cosB k) e.2 - prim (cosB k) e.1)| ≤ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun e => 2 * sampleMass X e.1 e.2) fun e he => ?_).trans ?_
      · have hl := sub_pos.mpr (h.proper e he).2.1
        have h4 : |prim (cosB k) e.2 - prim (cosB k) e.1| ≤ 2 * (e.2 - e.1) := by
          rw [prim_sub (cosB_cont k), ← Real.norm_eq_abs]
          refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2) fun t _ => ?_).trans_eq
            (by rw [abs_of_pos hl])
          rw [Real.norm_eq_abs]
          exact abs_le_of_sq_le_sq (by linarith [cosB_sq k t]) zero_le_two
        rw [abs_mul, abs_of_nonneg (div_nonneg (hp e) hl.le)]
        refine (mul_le_mul_of_nonneg_left h4 (div_nonneg (hp e) hl.le)).trans_eq ?_
        field_simp
      · rw [← Finset.mul_sum]; linarith [mass_sum_le h X]
    calc _ = |∑ e ∈ B, sampleMass X e.1 e.2 / (e.2 - e.1) *
        (prim (cosB k) e.2 - prim (cosB k) e.1)| ^ 2 := (sq_abs _).symm
      _ ≤ 2 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
      _ = 4 := by norm_num
  have h5 := Finset.sum_le_card_nsmul (Finset.range (m+1)) _ 4 fun k _ => h2 k
  simp only [Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h5
  have h6 := mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ Λ)
  rw [penCrit_eq h]
  linarith

end OracleCount.FrequencyRule
