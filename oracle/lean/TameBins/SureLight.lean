module

public import TameBins.SureLow
public import TameBins.TotalRange
public import TameBins.SureRest
public import TameBins.CriticalRangeHeavy
import Mathlib.Tactic

/-!
# The rest at index 3/2

All places that are not on an end with the limit `3/2` have a price of the order `n ^ (2/3)`:
`critical_rest`.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Sure
open TameBins.Profile TameBins.Profile.Tails TameBins.Sparse.Ends TameBins.Total
open TameBins.Sparse TameBins.Sparse.Step TameBins.Profile.Assembly

variable {f : ℝ → ℝ} {D : Set ℝ} {e : End} {a q C : ℝ} {H : Finset End}

/-- The exponent `2/3` for monotone pieces. -/
theorem sharp_pieces (hf : Shape f) (hD : IsDomain f D) : Pieces D f (2 / 3) := by
  obtain ⟨C, hC, h⟩ := mono_price hf
  exact ⟨by norm_num, by norm_num, C, hC, h.mono fun n h => h D hD⟩

/-- **A light end** has a price of the order `n ^ (2/3)`. -/
theorem light_price (hP : Pieces D f (2 / 3)) (hf : Density f) (h : Arm f e a) (hC : 0 ≤ C)
    (hq : 3 / 2 < q) (hb : ∀ u ∈ Ici a, e.psi f u ≤ C * u ^ (-q)) :
    Cheap D f (2 / 3) (e.arm a) := by
  obtain ⟨C₀, hC₀, h1⟩ := part_price hf hP
  have ha1 := h.one_le
  have ha0 : 0 < a := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hl : 0 < Real.log 2 := by linarith [log_two_ge]
  have hl1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  set s := q * (2 / 3) with hs
  have hs1 : 1 < s := by rw [hs]; linarith
  have hsm : Summable fun k : ℕ => (Real.log 2 * ((k + 1 : ℕ) : ℝ)) ^ (-s) := by
    refine (((summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith : -s < -1))).mul_left
      (Real.log 2 ^ (-s))).congr fun k => ?_
    rw [Real.mul_rpow hl.le (Nat.cast_nonneg _)]
  set S := ∑' k : ℕ, (Real.log 2 * ((k + 1 : ℕ) : ℝ)) ^ (-s)
  have hS0 : 0 ≤ S := tsum_nonneg fun k => by positivity
  have hV : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / (q - 1))) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  refine ⟨C₀ * (C ^ (2 / 3 : ℝ) * S) + C / (q - 1), 4, by positivity, by norm_num, ?_⟩
  filter_upwards [h1, hV.eventually_ge_atTop a, eventually_ge_atTop 1] with n h1 h2 h3
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h3
  have hn : (0 : ℝ) < n := by linarith
  obtain ⟨V, hVn⟩ : ∃ V, V = (n : ℝ) ^ (1 / (q - 1)) := ⟨_, rfl⟩
  rw [← hVn] at h2
  have hV0 : 0 < V := ha0.trans_le h2
  rw [End.arm, ← Ioc_union_Ioi_eq_Ioi h2, image_union]
  refine ((h1 e a h V).union hf (tally_price hf D (by omega)
    (e.measurableSet_slice measurableSet_Ioi))).weaken hf subset_rfl (by norm_num) (by norm_num) ?_
  have hn3 : 1 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
  rw [add_mul]
  refine add_le_add ?_ ?_
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC₀.le
    calc ∑ k ∈ Finset.range (shells a V), (n * e.psi f (a + k * Real.log 2)) ^ (2 / 3 : ℝ)
        ≤ ∑ k ∈ Finset.range (shells a V), (n : ℝ) ^ (2 / 3 : ℝ) * (C ^ (2 / 3 : ℝ) *
            (Real.log 2 * ((k + 1 : ℕ) : ℝ)) ^ (-s)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hu : a ≤ a + k * Real.log 2 := le_add_of_nonneg_right (by positivity)
          have hu0 : 0 < a + k * Real.log 2 := by linarith
          have h4 := hb _ hu
          have h5 : Real.log 2 * ((k + 1 : ℕ) : ℝ) ≤ a + k * Real.log 2 := by
            push_cast; linarith
          rw [Real.mul_rpow hn.le (psi_nonneg hf e _)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc _ ≤ (C * (a + k * Real.log 2) ^ (-q)) ^ (2 / 3 : ℝ) :=
                Real.rpow_le_rpow (psi_nonneg hf e _) h4 (by norm_num)
            _ = C ^ (2 / 3 : ℝ) * (a + k * Real.log 2) ^ (-s) := by
              rw [Real.mul_rpow hC (by positivity), ← Real.rpow_mul hu0.le]
              congr 2; rw [hs]; ring
            _ ≤ _ := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact Real.rpow_le_rpow_of_nonpos (by positivity) h5 (by linarith)
      _ = (n : ℝ) ^ (2 / 3 : ℝ) * (C ^ (2 / 3 : ℝ) *
            ∑ k ∈ Finset.range (shells a V), (Real.log 2 * ((k + 1 : ℕ) : ℝ)) ^ (-s)) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (n : ℝ) ^ (2 / 3 : ℝ) * (C ^ (2 / 3 : ℝ) * S) := by
          gcongr
          exact hsm.sum_le_tsum _ fun k _ => by positivity
      _ = _ := by ring
  · rw [e.setIntegral_slice measurableSet_Ioi]
    have h4 := mass_le hV0 (by linarith) (integrableOn_psi hf.integrable e measurableSet_Ioi)
      fun u hu => hb u (h2.trans (le_of_lt hu))
    refine (mul_le_mul_of_nonneg_left h4 hn.le).trans ?_
    have h5 : (n : ℝ) * V ^ (1 - q) = 1 := by
      rw [hVn, ← Real.rpow_mul hn.le, show 1 / (q - 1) * (1 - q) = -1 by field_simp; ring,
        Real.rpow_neg_one, mul_inv_cancel₀ hn.ne']
    calc _ = C / (q - 1) * ((n : ℝ) * V ^ (1 - q)) := by ring
      _ ≤ _ := by rw [h5]; gcongr

/-- **The rest.** -/
theorem critical_rest (hf : Shape f) (hl : LogShape f) (hD : IsDomain f D) (hidx : index f = 3 / 2)
    (hH : ∀ e, e ∈ H ↔ Leads f (3 / 2) e) :
    ∀ᶠ a in atTop, Cheap D f (2 / 3) (⋃ e ∈ H, e.arm a)ᶜ := by
  classical
  have hd := hf.density
  have hP := sharp_pieces hf hD
  obtain ⟨G, hG, hcov⟩ := Tails.exists_cover hf hl hD
  have hE : ∀ e ∈ G \ H, ∃ q C : ℝ, 3 / 2 < q ∧ 0 ≤ C ∧
      ∀ᶠ a in atTop, ∀ u ∈ Ici a, e.psi f u ≤ C * u ^ (-q) := by
    intro e he
    obtain ⟨he1, he2⟩ := Finset.mem_sdiff.1 he
    obtain ⟨L, hL⟩ := exists_drop_lim hl e
    have h3 : ((3 / 2 : ℝ) : EReal) < L := lt_of_le_of_ne (CritRange.three_halves_le hf hidx (hG e he1) hL)
      fun h => he2 ((hH e).2 ⟨hG e he1, by rw [h]; exact hL⟩)
    obtain ⟨q, h4, h5⟩ := EReal.lt_iff_exists_real_btwn.1 h3
    obtain ⟨C, hC, h6⟩ := exists_bound (hG e he1) hL h5
    exact ⟨q, C, EReal.coe_lt_coe_iff.1 h4, hC, h6⟩
  choose! q C hq hC hbound using hE
  filter_upwards [hcov, (Finset.eventually_all (G \ H)).2 hbound] with a hcov hbd
  obtain ⟨harm, -, ⟨B, hB0, hB, -⟩, R, hR⟩ := hcov
  have h3 : Cheap D f (2 / 3) (⋃ e ∈ G, e.arm a)ᶜ := cheap_rest hP hf hB0 hB hR
  have h5 : ∀ s ⊆ G \ H, Cheap D f (2 / 3) (⋃ e ∈ s, e.arm a) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; exact h3.mono hd (by simp)
    | insert e s _ ih =>
      intro hs
      have he := hs (Finset.mem_insert_self e s)
      rw [Finset.set_biUnion_insert]
      exact (light_price hP hd (harm e (Finset.mem_sdiff.1 he).1) (hC e he) (hq e he) (hbd e he)).union hd
        (ih fun x hx => hs (Finset.mem_insert_of_mem hx))
  refine (h3.union hd (h5 _ subset_rfl)).mono hd fun x hx => ?_
  by_cases h6 : x ∈ ⋃ e ∈ G, e.arm a
  · obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 h6
    exact .inr (mem_iUnion₂.2 ⟨e, Finset.mem_sdiff.2 ⟨he, fun h => hx (mem_iUnion₂.2 ⟨e, h, hxe⟩)⟩,
      hxe⟩)
  · exact .inl h6

end TameBins.Sure
