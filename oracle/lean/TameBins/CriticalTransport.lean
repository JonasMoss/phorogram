module

public import TameBins.CriticalUnit
public import SharpCount.Completion
import Mathlib.Tactic

/-!
# Moving a partition and its sample by an increasing map

S is an order isomorphism of the line that fixes 0 and 1 and carries the density G to the density F.
`Carry` collects the bounds that are needed: S' lies between 1/K and K, the increments of F ∘ S and
of G have a ratio between 1/K and K, and S' has a small Lipschitz constant. Then every bin loss
changes by a factor of at most K³ (`Carry.bin_le`, `Carry.bin_ge`). The bias is compared without
double integrals: the mean of a density on a bin is one of its values, and the mean is the best
constant.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.LineCount.CriticalTransport
open GeneralPilot SharpRisk SharpCount
variable {F G s : ℝ → ℝ} {S : ℝ ≃o ℝ} {K η l r x : ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins}

/-! ### Counts -/

theorem leftCDF_move (S : ℝ ≃o ℝ) (X : Fin n → ℝ) (x : ℝ) :
    leftCDF (fun i => S (X i)) (S x) = leftCDF X x := by simp [leftCDF]

theorem mass_move (S : ℝ ≃o ℝ) (X : Fin n → ℝ) (l r : ℝ) :
    sampleMass (fun i => S (X i)) (S l) (S r) = sampleMass X l r := by simp [sampleMass]

theorem pair_inj (S : ℝ ≃o ℝ) : Function.Injective fun b : ℝ × ℝ => (S b.1, S b.2) :=
  fun a b h => by simpa [Prod.ext_iff] using h

theorem move_symm (S : ℝ ≃o ℝ) (B : Bins) : moveBins S (moveBins S.symm B) = B := by
  simp [moveBins, Finset.image_image, Function.comp_def]

theorem move_free (h0 : S 0 = 0) (h1 : S 1 = 1) (hB : FreePartition B) :
    FreePartition (moveBins S B) := by
  refine ⟨?_, fun _ _ => ⟨trivial, trivial⟩, ?_, fun t ht => ?_⟩
  · intro e he
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨p1, p2, p3⟩ := hB.proper b hb
    exact ⟨h0 ▸ S.monotone p1, S.strictMono p2, h1 ▸ S.monotone p3⟩
  · intro e he f hf
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hf
    rcases hB.sep b hb c hc with h | h | h
    · exact .inl (by rw [h])
    · exact .inr (.inl (S.monotone h))
    · exact .inr (.inr (S.monotone h))
  · obtain ⟨u, rfl⟩ := S.surjective t
    have hu : u ∈ Ico (0:ℝ) 1 := by
      rw [← h0, ← h1] at ht
      exact ⟨S.le_iff_le.mp ht.1, S.lt_iff_lt.mp ht.2⟩
    obtain ⟨b, hb, hub⟩ := hB.covers u hu
    exact ⟨_, Finset.mem_image_of_mem _ hb, S.monotone hub.1, S.strictMono hub.2⟩

theorem occupied_move (S : ℝ ≃o ℝ) (X : Fin n → ℝ) (B : Bins) :
    occupied (fun i => S (X i)) (moveBins S B) = occupied X B := by
  rw [occupied, moveBins, Finset.filter_image, Finset.card_image_of_injective _ (pair_inj S)]
  simp only [mass_move, occupied]

theorem size_move (S : ℝ ≃o ℝ) (X : Fin n → ℝ) (B : Bins) (k : ℕ) :
    sizeCount (fun i => S (X i)) (moveBins S B) k = sizeCount X B k := by
  rw [sizeCount, moveBins, Finset.filter_image, Finset.card_image_of_injective _ (pair_inj S)]
  simp only [mass_move, sizeCount]

/-! ### One bin -/

/-- S carries G to F and is close to the identity. -/
structure Carry (F G s : ℝ → ℝ) (S : ℝ ≃o ℝ) (K η : ℝ) : Prop where
  contF : Continuous F
  contG : Continuous G
  zero : S 0 = 0
  one : S 1 = 1
  der : ∀ x, HasDerivAt S (s x) x
  conts : Continuous s
  cdf : ∀ x, prim F (S x) = prim G x
  hK : 1 ≤ K
  lo : ∀ x ∈ Icc (0:ℝ) 1, 1 ≤ K * s x
  hi : ∀ x ∈ Icc (0:ℝ) 1, s x ≤ K
  up : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |F (S x) - F (S y)| ≤ K * |G x - G y|
  dn : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |G x - G y| ≤ K * |F (S x) - F (S y)|
  lip : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |s x - s y| ≤ η * |x - y|

/-- The mean of a continuous function on a bin is one of its values. -/
theorem exists_mean {f : ℝ → ℝ} (hf : Continuous f) (hlr : l < r) :
    ∃ z ∈ Ioo l r, prim f r - prim f l = f z * (r - l) := by
  obtain ⟨z, hz, h⟩ := exists_hasDerivAt_eq_slope (prim f) f hlr
    (prim_cont hf).continuousOn fun x _ => prim_deriv hf x
  exact ⟨z, hz, by rw [h, div_mul_cancel₀ _ (sub_pos.mpr hlr).ne']⟩

theorem loss_mean {f : ℝ → ℝ} (hf : Continuous f) (hlr : l < r) {z : ℝ}
    (hz : prim f r - prim f l = f z * (r - l)) :
    binLossOf f X l r = (∫ x in l..r, (f x - f z)^2) + massErr f X l r ^ 2 / (r-l) := by
  rw [loss_centered hf hlr (f z), hz]; simp

theorem loss_any {f : ℝ → ℝ} (hf : Continuous f) (hlr : l < r) (c : ℝ) :
    binLossOf f X l r ≤ (∫ x in l..r, (f x - c)^2) + massErr f X l r ^ 2 / (r-l) := by
  rw [loss_centered hf hlr c]
  have : 0 ≤ (prim f r - prim f l - c*(r-l))^2/(r-l) :=
    div_nonneg (sq_nonneg _) (sub_pos.mpr hlr).le
  linarith

namespace Carry
variable (h : Carry F G s S K η)
include h

theorem slope (hlr : l < r) : ∃ z ∈ Ioo l r, S r - S l = s z * (r - l) := by
  obtain ⟨z, hz, h⟩ := exists_hasDerivAt_eq_slope S s hlr S.continuous.continuousOn
    fun x _ => h.der x
  exact ⟨z, hz, by rw [h, div_mul_cancel₀ _ (sub_pos.mpr hlr).ne']⟩

theorem length (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) :
    S r - S l ≤ K * (r-l) ∧ r - l ≤ K * (S r - S l) := by
  obtain ⟨z, hz, hs⟩ := h.slope hlr
  have hz' : z ∈ Icc (0:ℝ) 1 := ⟨hl.trans hz.1.le, hz.2.le.trans hr⟩
  have hw := (sub_pos.mpr hlr).le
  rw [hs]
  exact ⟨mul_le_mul_of_nonneg_right (h.hi z hz') hw, by
    have := mul_le_mul_of_nonneg_right (h.lo z hz') hw; linarith⟩

theorem subst (c : ℝ) (l r : ℝ) :
    (∫ y in S l..S r, (F y - c)^2) = ∫ x in l..r, (F (S x) - c)^2 * s x :=
  (intervalIntegral.integral_comp_mul_deriv (fun x _ => h.der x) h.conts.continuousOn
    (g := fun y => (F y - c)^2) ((h.contF.sub continuous_const).pow 2)).symm

theorem err (X : Fin n → ℝ) (l r : ℝ) :
    massErr F (fun i => S (X i)) (S l) (S r) = massErr G X l r := by
  rw [massErr, massErr, mass_move, h.cdf, h.cdf]

/-- The moved bin costs at most K³ times the bin. -/
theorem bin_le (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) (X : Fin n → ℝ) :
    binLossOf F (fun i => S (X i)) (S l) (S r) ≤ K^3 * binLossOf G X l r := by
  have hK := h.hK
  have sub : Icc l r ⊆ Icc 0 1 := Icc_subset_Icc hl hr
  obtain ⟨z, hz, hm⟩ := exists_mean h.contG hlr
  refine (loss_any h.contF (S.strictMono hlr) (F (S z))).trans ?_
  rw [loss_mean h.contG hlr hm, h.subst, h.err, mul_add, ← intervalIntegral.integral_const_mul]
  have cF := h.contF
  have cG := h.contG
  have cs := h.conts
  have cS := S.continuous
  refine add_le_add (intervalIntegral.integral_mono_on hlr.le
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx => ?_) ?_
  · have h1 := h.up x (sub hx) z (sub (Ioo_subset_Icc_self hz))
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [mul_pow, sq_abs, sq_abs] at h2
    calc _ ≤ (F (S x) - F (S z))^2 * K := mul_le_mul_of_nonneg_left (h.hi x (sub hx)) (sq_nonneg _)
      _ ≤ (K^2 * (G x - G z)^2) * K := mul_le_mul_of_nonneg_right h2 (by linarith)
      _ = _ := by ring
  · have hw := sub_pos.mpr hlr
    have hw' := sub_pos.mpr (S.strictMono hlr)
    calc _ ≤ K * (massErr G X l r ^ 2 / (r-l)) := by
          rw [div_le_iff₀ hw', mul_assoc, div_mul_eq_mul_div, mul_div_assoc', le_div_iff₀ hw]
          have := mul_le_mul_of_nonneg_left (h.length hl hlr hr).2 (sq_nonneg (massErr G X l r))
          linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_self_pow₀ hK three_ne_zero) (by positivity)

/-- The bin costs at most K³ times the moved bin. -/
theorem bin_ge (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) (X : Fin n → ℝ) :
    binLossOf G X l r ≤ K^3 * binLossOf F (fun i => S (X i)) (S l) (S r) := by
  have hK := h.hK
  have sub : Icc l r ⊆ Icc 0 1 := Icc_subset_Icc hl hr
  obtain ⟨y, hy, hm⟩ := exists_mean h.contF (S.strictMono hlr)
  obtain ⟨z, rfl⟩ := S.surjective y
  have hz : z ∈ Icc l r := ⟨S.le_iff_le.mp hy.1.le, S.le_iff_le.mp hy.2.le⟩
  refine (loss_any h.contG hlr (G z)).trans ?_
  rw [loss_mean h.contF (S.strictMono hlr) hm, h.subst, h.err, mul_add,
    ← intervalIntegral.integral_const_mul]
  have cF := h.contF
  have cG := h.contG
  have cs := h.conts
  have cS := S.continuous
  refine add_le_add (intervalIntegral.integral_mono_on hlr.le
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx => ?_) ?_
  · have h1 := h.dn x (sub hx) z (sub hz)
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [mul_pow, sq_abs, sq_abs] at h2
    have h3 := mul_le_mul_of_nonneg_left (h.lo x (sub hx))
      (show 0 ≤ K^2 * (F (S x) - F (S z))^2 by positivity)
    nlinarith
  · have hw := sub_pos.mpr hlr
    have hw' := sub_pos.mpr (S.strictMono hlr)
    calc _ ≤ K * (massErr G X l r ^ 2 / (S r-S l)) := by
          rw [div_le_iff₀ hw, mul_assoc, div_mul_eq_mul_div, mul_div_assoc', le_div_iff₀ hw']
          have := mul_le_mul_of_nonneg_left (h.length hl hlr hr).1 (sq_nonneg (massErr G X l r))
          linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_self_pow₀ hK three_ne_zero) (by positivity)

/-! ### All partitions at once -/

theorem hist (hB : FreePartition B) (X : Fin n → ℝ) :
    histLoss F (fun i => S (X i)) (moveBins S B) ≤ K^3 * histLoss G X B ∧
      histLoss G X B ≤ K^3 * histLoss F (fun i => S (X i)) (moveBins S B) := by
  rw [(move_free h.zero h.one hB).histLoss_cont _ h.contF, hB.histLoss_cont _ h.contG, lossOf,
    moveBins, Finset.sum_image (pair_inj S).injOn, lossOf, Finset.mul_sum, Finset.mul_sum]
  constructor <;> refine Finset.sum_le_sum fun e he => ?_ <;>
    obtain ⟨h1, h2, h3⟩ := hB.proper e he
  · exact h.bin_le h1 h2 h3 X
  · exact h.bin_ge h1 h2 h3 X

/-- S is a bijection of the partitions, so the least losses compare in the same way. -/
theorem oracle (X : Fin n → ℝ) :
    oracleLoss F (fun i => S (X i)) ≤ K^3 * oracleLoss G X ∧
      oracleLoss G X ≤ K^3 * oracleLoss F (fun i => S (X i)) := by
  have hK : 0 < K^3 := pow_pos (one_pos.trans_le h.hK) 3
  have hne : Nonempty {C : Bins // FreePartition C} :=
    ⟨⟨_, (unit_partition (G := 1) (by decide)).free⟩⟩
  constructor
  · rw [← div_le_iff₀' hK]
    refine le_ciInf fun C => ?_
    rw [div_le_iff₀' hK]
    exact (oracleLoss_le F _ (move_free h.zero h.one C.2)).trans (h.hist C.2 X).1
  · rw [← div_le_iff₀' hK]
    refine le_ciInf fun C => ?_
    rw [div_le_iff₀' hK]
    have hC : FreePartition (moveBins S.symm C.1) :=
      move_free (S.symm_apply_eq.mpr h.zero.symm) (S.symm_apply_eq.mpr h.one.symm) C.2
    have := (h.hist hC X).2
    rw [move_symm] at this
    exact (oracleLoss_le G _ hC).trans this

/-- The relative place in a bin moves by at most Kη times the length. -/
theorem place (hl : 0 ≤ l) (hr : r ≤ 1) (hx : x ∈ Ico l r) (hη : 0 ≤ η) :
    |(S x - S l)/(S r - S l) - (x-l)/(r-l)| ≤ K*η*(r-l) := by
  have hlr := hx.1.trans_lt hx.2
  have hw := sub_pos.mpr hlr
  have hw' := sub_pos.mpr (S.strictMono hlr)
  have hK := h.hK
  rcases hx.1.eq_or_lt with rfl | hlx
  · simp only [sub_self, zero_div, abs_zero]; positivity
  obtain ⟨a, ha, h1⟩ := h.slope hlx
  obtain ⟨b, hb, h2⟩ := h.slope hlr
  have e : (S x - S l)/(S r - S l) - (x-l)/(r-l) = (x-l)*(s a - s b)/(S r - S l) := by
    have : s b ≠ 0 := by rintro h0; rw [h0, zero_mul] at h2; exact hw'.ne' h2
    rw [h1, h2]; field_simp
  have h3 := h.lip a ⟨hl.trans ha.1.le, ha.2.le.trans (hx.2.le.trans hr)⟩ b
    ⟨hl.trans hb.1.le, hb.2.le.trans hr⟩
  have h4 : |a - b| ≤ r - l := by
    rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, hx.2]
  have h5 := h3.trans (mul_le_mul_of_nonneg_left h4 hη)
  rw [e, abs_div, abs_mul, abs_of_pos hw', abs_of_pos (sub_pos.mpr hlx), div_le_iff₀ hw']
  calc (x-l)*|s a - s b| ≤ (r-l)*(η*(r-l)) :=
        mul_le_mul (by linarith [hx.2]) h5 (abs_nonneg _) hw.le
    _ ≤ (K*(S r - S l))*(η*(r-l)) :=
        mul_le_mul_of_nonneg_right (h.length hl hlr hr).2 (by positivity)
    _ = _ := by ring

theorem gap_move (hB : FreePartition B) (hX : ∀ i, 0 ≤ X i) (hη : 0 ≤ η) {b : ℝ × ℝ} (hb : b ∈ B)
    (hx : x ∈ Ico b.1 b.2) :
    |gap (fun i => S (X i)) (moveBins S B) (S x) - gap X B x| ≤
      K*η*(n * sampleMass X b.1 b.2)*(b.2-b.1) := by
  obtain ⟨p1, p2, p3⟩ := hB.proper b hb
  have hX' : ∀ i, 0 ≤ S (X i) := fun i => h.zero ▸ S.monotone (hX i)
  have hm : 0 ≤ n * sampleMass X b.1 b.2 := by rw [sampleMass_card]; positivity
  have e : gap (fun i => S (X i)) (moveBins S B) (S x) - gap X B x =
      -((n * sampleMass X b.1 b.2) *
        ((S x - S b.1)/(S b.2 - S b.1) - (x-b.1)/(b.2-b.1))) := by
    rw [gap, gap, (move_free h.zero h.one hB).integral_eq_fittedCDF hX'
        (Finset.mem_image_of_mem _ hb) ⟨S.monotone hx.1, S.monotone hx.2.le⟩,
      hB.integral_eq_fittedCDF hX hb ⟨hx.1, hx.2.le⟩]
    simp only [fittedCDF, sampleHeight, leftCDF_move, mass_move]
    ring
  rw [e, abs_neg, abs_mul, abs_of_nonneg hm]
  have := mul_le_mul_of_nonneg_left (h.place p1 p3 hx hη) hm
  linarith

end Carry

end OracleCount.LineCount.CriticalTransport
