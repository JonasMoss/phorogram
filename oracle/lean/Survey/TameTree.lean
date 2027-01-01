import Survey.RoughRate
import Survey.BestRate
import PrunedTree.BinsTree
import PrunedTree.PlaceSum
import TameRate.Fewer
import LineUpper.Consec

/-! # The pruned tree for every density, and the best bins of a tame one

The pruned tree of `Survey.pruned_rate` knows nothing about f. Here are bounds for every density f with ∫f² finite.

* If 0 ≤ g ≤ f, the part g is paid by its roughness, the rest by ∫(f-g)². This is Theorem 11 of
  oracle/entries/roughness.md.
* Against any bins that are fixed before the data, chosen with f known, the tree loses a power of log n.

Both are in `every_density`. For tame f the tree has the loss of the best bins after the data up to (log n)^(2/3), also if
J(f) is infinite, `tame_tree`. This is Theorem 12 with fewer logarithms. Its proof is in `PrunedTree.PlaceSum`. -/

open MeasureTheory Set Filter FirstOrder
noncomputable section
namespace Survey
open OracleCount OracleCount.PrunedTree OracleCount.TameRisk

variable {lam : ℝ} {B : ∀ n, Sample n → Bins} {f : ℝ → ℝ}

/-- The sum of the heights of the bins: the averages of f over them. Divided by n, it bounds the noise of fixed bins. -/
def heights (f : ℝ → ℝ) (D : Bins) : ℝ := ∑ e ∈ D, (∫ x in e.1..e.2, f x) / (e.2 - e.1)

/-- From a tree to the mean loss. -/
theorem TreeBound.of_cost (hlam : 0 ≤ lam) (h4 : TreeBound lam B) (h : L2Dens f) {n : ℕ} (hn : 2 ≤ n) {K U : ℝ}
    (hU : 1/(n:ℝ) ≤ 3/2 * U)
    (ht : ∃ T, IsTree n T ∧ cost f n T ≤ K * (1 + ∫ x in (0:ℝ)..1, f x ^ 2) * Real.log n * U) :
    ∫ X, loss f (hist X (B n X)) ∂samples f n ≤
      (100 * K * lam + 72) * (1 + ∫ x in (0:ℝ)..1, f x ^ 2) * Real.log n * U := by
  obtain ⟨T, hT, hc⟩ := ht
  have h2 : MemLp f 2 (volume.restrict (Icc 0 1)) := by rw [unit_eq]; exact h.two
  refine ((h4 f (fun x _ => h.nonneg x) h.mass h2 n (by omega)).2 T hT).trans ?_
  rw [cost_eq hT h.mass h2]
  exact Good.absorb_split hn hlam (intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _) hU hc

/-- **Every density, split into two parts** (Theorem 11). -/
theorem TreeBound.split (hlam : 0 ≤ lam) (h4 : TreeBound lam B) (h : L2Dens f) {g : ℝ → ℝ} (hg : Measurable g)
    (h01 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ g x ∧ g x ≤ f x) (i4 : IntegrableOn (fun x => g x ^ 4) (Ioc 0 1))
    (hr : FiniteRoughness (2/3) fun x => g x ^ 2) {n : ℕ} (hn : 2 ≤ n) :
    ∫ X, loss f (hist X (B n X)) ∂samples f n ≤
      (26000 * lam + 72) * (1 + ∫ x in (0:ℝ)..1, f x ^ 2) * Real.log n *
        ((Real.log n / n)^(2/3:ℝ) * (roughness (2/3) fun x => g x ^ 2) + (∫ x in (0:ℝ)..1, (f x - g x)^2) + 1/n) := by
  have p : Good.Part f g := ⟨hg, fun x hx => (h01 x ⟨hx.1.le, hx.2⟩).1, fun x hx => (h01 x ⟨hx.1.le, hx.2⟩).2⟩
  have hV : ∀ S, RoughRisk.Family S → RoughRisk.rough (SquareRisk.sq g) S ≤ roughness (2/3) fun x => g x ^ 2 := by
    intro S hS
    have hS' : Disjoint01 S := ⟨hS.sub, hS.disj⟩
    obtain ⟨V, hV⟩ := hr
    have := le_ciSup (f := fun S : {S // Disjoint01 S} => roughSum (2/3) (fun x => g x ^ 2) S)
      ⟨V, by rintro _ ⟨S, rfl⟩; exact hV S.1 S.2⟩ ⟨S, hS'⟩
    change roughSum (2/3) _ S ≤ _ at this
    rwa [roughSum_eq (p.int_two h) hS'] at this
  have hU : 1/(n:ℝ) ≤ 3/2 * ((Real.log n / n)^(2/3:ℝ) * (roughness (2/3) fun x => g x ^ 2) +
      (∫ x in (0:ℝ)..1, (f x - g x)^2) + 1/n) := by
    have a1 := Good.nonneg_of_rough hV
    have a2 : 0 ≤ ∫ x in (0:ℝ)..1, (f x - g x)^2 :=
      intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
    have a3 : 0 ≤ Real.log n / n := div_nonneg (Real.log_natCast_nonneg n) n.cast_nonneg
    have a4 : 0 ≤ (Real.log n / n)^(2/3:ℝ) * roughness (2/3) fun x => g x ^ 2 := by positivity
    have a5 : 0 ≤ 1/(n:ℝ) := by positivity
    linarith
  have := h4.of_cost hlam h hn hU (Good.split_tree h p i4 hV hn)
  norm_num at this ⊢
  exact this

theorem steps_of (h : L2Dens f) {D : Bins} (hD : IsPartition D) :
    Good.Steps D (fun e => (∫ x in e.1..e.2, f x) / (e.2 - e.1)) (binMeans f D) where
  covers x hx := (hD.cover x hx).exists
  nonneg e he := div_nonneg (intervalIntegral.integral_nonneg_of_forall (hD.proper e he).2.1.le h.nonneg)
    (sub_pos.mpr (hD.proper e he).2.1).le
  eq e he x hx := by
    obtain ⟨h1, -, h3⟩ := hD.proper e he
    rw [binMeans, Finset.sum_eq_single_of_mem e he fun d hd hne => ?_, indicator_of_mem hx]
    refine indicator_of_notMem (fun hxd => hne ?_) _
    exact (hD.cover x ⟨h1.trans hx.1, hx.2.trans_le h3⟩).unique ⟨hd, hxd⟩ ⟨he, hx⟩
  two := memLp_finsetSum _ fun e _ => (memLp_const _).indicator measurableSet_Ico.nullMeasurableSet

/-- The heights have at least the sum 1. -/
theorem one_le_heights (h : L2Dens f) {D : Bins} (hD : IsPartition D) : 1 ≤ heights f D := by
  have hP := isPartition_iff.mp hD
  have hC : Patch (fun _ => True) 0 1 D := ⟨hP.proper, hP.knots, hP.sep, hP.covers⟩
  rw [← h.mass, ← hC.sum_integral zero_le_one
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr h.int_one), heights]
  refine Finset.sum_le_sum fun e he => ?_
  obtain ⟨h1, h2, h3⟩ := hD.proper e he
  exact le_div_self (intervalIntegral.integral_nonneg_of_forall h2.le h.nonneg) (sub_pos.mpr h2) (by linarith)

/-- **Every density, against any fixed bins D.** -/
theorem TreeBound.bins (hlam : 0 ≤ lam) (h4 : TreeBound lam B) (h : L2Dens f) {D : Bins} (hD : IsPartition D)
    {n : ℕ} (hn : 2 ≤ n) : ∫ X, loss f (hist X (B n X)) ∂samples f n ≤
      (32000 * lam + 72) * (1 + ∫ x in (0:ℝ)..1, f x ^ 2) * Real.log n *
        (loss f (binMeans f D) + Real.log n / n * heights f D) := by
  obtain ⟨T, hT, hc⟩ := (steps_of h hD).tree h hn
  obtain ⟨hL, hs, -, hL1, -⟩ := Good.rate_facts hn
  have h1 := one_le_heights h hD
  have h0 : 0 ≤ loss f (binMeans f D) := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  have hF : 0 ≤ ∫ x in (0:ℝ)..1, f x ^ 2 := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  have e : ∫ x in (0:ℝ)..1, (f x - binMeans f D x)^2 = loss f (binMeans f D) :=
    intervalIntegral.integral_congr fun x _ => by ring
  have hU : 1/(n:ℝ) ≤ 3/2 * (loss f (binMeans f D) + Real.log n / n * heights f D) := by
    have a1 : 1/(n:ℝ) ≤ 3/2 * (Real.log n / n) := by rw [← mul_div_assoc]; gcongr
    nlinarith
  have := h4.of_cost (K := 320) hlam h hn hU ⟨T, hT, hc.trans ?_⟩
  · norm_num at this ⊢
    exact this
  rw [e, show (320:ℝ) = 160 * 2 by norm_num]
  have a2 : loss f (binMeans f D) + Real.log n / n * (1 + heights f D) ≤
      2 * (loss f (binMeans f D) + Real.log n / n * heights f D) := by nlinarith
  calc _ ≤ 160 * (1 + ∫ x in (0:ℝ)..1, f x ^ 2) * Real.log n *
        (2 * (loss f (binMeans f D) + Real.log n / n * heights f D)) :=
          mul_le_mul_of_nonneg_left a2 (by positivity)
    _ = _ := by ring

/-- **Every density.** Let lam ≥ 60000. There is one pruned tree B, in the sense of `Survey.pruned_rate`, with the
following mean loss for every density f on [0,1] with ∫f² finite and every n ≥ 2.

* Let 0 ≤ g ≤ f, and let V = V_(2/3)(g²) be finite. Then it is at most
  (26000 lam + 72) (1 + ∫f²) log n ((log n / n)^(2/3) V + ∫(f-g)² + 1/n). This is Theorem 11.
* Let D be any bins. Then it is at most (32000 lam + 72) (1 + ∫f²) log n times the squared distance of f from its
  averages on D, plus log n / n times the sum of these averages.

B does not depend on f, g or D. As in `RoughOf`, the finite integral of g⁴ is stated. -/
theorem every_density {lam : ℝ} (hlam : 60000 ≤ lam) : ∃ B : ∀ n, Sample n → Bins, IsRule B ∧ PrunedRule lam B ∧
    ∀ f : ℝ → ℝ, Measurable f → (∀ x, 0 ≤ f x) → ∫ x in (0:ℝ)..1, f x = 1 → MemLp f 2 (volume.restrict (Ioc 0 1)) →
      ∀ n : ℕ, 2 ≤ n → Integrable (fun X => loss f (hist X (B n X))) (samples f n) ∧
      (∀ g : ℝ → ℝ, Measurable g → (∀ x ∈ Icc (0:ℝ) 1, 0 ≤ g x ∧ g x ≤ f x) →
        IntegrableOn (fun x => g x ^ 4) (Ioc 0 1) → FiniteRoughness (2/3) (fun x => g x ^ 2) →
        ∫ X, loss f (hist X (B n X)) ∂samples f n ≤
          (26000 * lam + 72) * (1 + ∫ x in (0:ℝ)..1, f x ^ 2) * Real.log n *
            ((Real.log n / n)^(2/3:ℝ) * (roughness (2/3) fun x => g x ^ 2) +
              (∫ x in (0:ℝ)..1, (f x - g x)^2) + 1/n)) ∧
      ∀ D, IsPartition D → ∫ X, loss f (hist X (B n X)) ∂samples f n ≤
        (32000 * lam + 72) * (1 + ∫ x in (0:ℝ)..1, f x ^ 2) * Real.log n *
          (loss f (binMeans f D) + Real.log n / n * heights f D) := by
  obtain ⟨B, h1, -, h3, h4⟩ := pruned_tree hlam
  have h0 : 0 ≤ lam := by linarith
  exact ⟨B, h1, h3, fun f hm hf h1 h2 n hn =>
    ⟨(h4 f (fun x _ => hf x) h1 (by rwa [unit_eq]) n (by omega)).1, fun g hg h01 i4 hr => TreeBound.split h0 h4 ⟨hm, hf, h2, h1⟩ hg h01 i4 hr hn,
      fun D hD => TreeBound.bins h0 h4 ⟨hm, hf, h2, h1⟩ hD hn⟩⟩

/-! ### Tame densities -/

/-- f on (0,1], and 0 elsewhere, has the same trees at the same cost. -/
theorem cost_cut {n : ℕ} {T : Finset (ℕ × ℕ)} (hT : IsTree n T) :
    cost (SquareRisk.Lower.cut f) n T = cost f n T := by
  have hm {j k : ℕ} (hk : k < 2^j) : mass (SquareRisk.Lower.cut f) (j,k) = mass f (j,k) :=
    setIntegral_congr_fun (Good.cell_meas _) fun x hx => SquareRisk.Lower.cut_eq (Good.cell_sub hk hx)
  have h2 : ∫ x in (0:ℝ)..1, SquareRisk.Lower.cut f x ^ 2 = ∫ x in (0:ℝ)..1, f x ^ 2 := by
    refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun x hx => ?_
    simp only [SquareRisk.Lower.cut_eq ⟨hx.1, hx.2.le⟩]
  have hk (i) (hi : i ∈ T) : i.2 < 2^i.1 := (hT i hi).1.1
  rw [cost, cost, PrunedTree.bias, PrunedTree.bias, h2]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have := hk i hi
    rw [coef, coef, hm (by rw [pow_succ]; omega), hm (by rw [pow_succ]; omega)]
  · exact Finset.sum_congr rfl fun i hi => by rw [price, price, show i = (i.1, i.2) from rfl, hm (hk i hi)]

theorem cut_l2 (h : L2Dens f) : L2Dens (SquareRisk.Lower.cut f) where
  meas := (Infinite.cut_sDens h).meas
  nonneg := (Infinite.cut_sDens h).nonneg
  two := h.two.ae_eq (SquareRisk.Lower.cut_ae f).symm
  mass := by
    have e : ∫ x in (0:ℝ)..1, SquareRisk.Lower.cut f x = ∫ x in (0:ℝ)..1, f x :=
      intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun x hx => SquareRisk.Lower.cut_eq ⟨hx.1, hx.2.le⟩
    exact e.trans h.mass

theorem few_tendsto : Tendsto (fun n : ℕ => ⌊(n:ℝ)/Real.log n⌋₊) atTop atTop := by
  have h1 : Tendsto (fun x : ℝ => x / Real.log x) atTop atTop := by
    have h2 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have h3 : Tendsto (fun x : ℝ => Real.log x / id x) atTop (nhdsWithin 0 (Ioi 0)) :=
      tendsto_nhdsWithin_iff.mpr ⟨h2, by
        filter_upwards [eventually_gt_atTop 1] with x hx
        exact div_pos (Real.log_pos hx) ((show (0:ℝ) < x by linarith))⟩
    refine h3.inv_tendsto_nhdsGT_zero.congr fun x => ?_
    exact inv_div _ _
  exact tendsto_nat_floor_atTop.comp (h1.comp tendsto_natCast_atTop_atTop)

/-- The bound with Mₙ, for a density with finitely many special places. -/
theorem TreeBound.of_places (hlam : 0 ≤ lam) (h4 : TreeBound lam B) (h : L2Dens f) {E : Finset ℝ}
    (hP : TameRate.Places (SquareRisk.Lower.cut f) E) (hM : 0 < M f 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∫ X, loss f (hist X (B n X)) ∂samples f n ≤ C * Real.log n ^ (2/3:ℝ) * M f n := by
  have hS := Infinite.cut_sDens h
  obtain ⟨K, hK, hb⟩ := Good.place_tree (cut_l2 h) hS hP
  have hF : 0 ≤ ∫ x in (0:ℝ)..1, f x ^ 2 := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  have hst : Tendsto (fun n : ℕ => Real.log n / n) atTop (nhdsWithin 0 (Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop, ?_⟩
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact (Good.rate_facts hn).2.1
  refine ⟨100*lam*(K*(1/M f 1 + 2)) + 32*(1 + ∫ x in (0:ℝ)..1, f x ^ 2)/M f 1, ?_, ?_⟩
  · have : 0 < 32*(1 + ∫ x in (0:ℝ)..1, f x ^ 2)/M f 1 := by positivity
    have : 0 ≤ 100*lam*(K*(1/M f 1 + 2)) := by positivity
    linarith
  filter_upwards [hst.eventually hb, few_tendsto.eventually_ge_atTop 1, eventually_ge_atTop 3] with n hc hm hn
  have hl := one_le_log hn
  have hl0 : 0 < Real.log n := by linarith
  have hn0 : (0:ℝ) < n := by positivity
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  set m := ⌊(n:ℝ)/Real.log n⌋₊
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h1 : (m:ℝ) ≤ n/Real.log n := Nat.floor_le (by positivity)
  have h2 : (n:ℝ)/Real.log n ≤ 2*m := by
    have := Nat.lt_floor_add_one ((n:ℝ)/Real.log n)
    have h3 : (1:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have h3 : (m:ℝ) * Real.log n ≤ n := (le_div_iff₀ hl0).mp h1
  have hmn : m ≤ n := by
    have : (m:ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  obtain ⟨T, hT, hcost⟩ := hc n m hn hm le_rfl (by rw [div_le_div_iff₀ hn0 hm']; linarith)
  rw [cost_cut hT, TameRate.M_cut] at hcost
  have hMn : 0 ≤ M f n := by
    change 0 ≤ TameRate.M f n
    rw [← TameRate.M_cut]
    exact TameRate.low_int_nonneg hS n zero_le_one
  set L := Real.log n ^ (2/3:ℝ) with hL
  have hL1 : 1 ≤ L := Real.one_le_rpow hl (by norm_num)
  have h5 : (n:ℝ)^(-(2/3):ℝ) ≤ 1/M f 1 * M f n := by
    have := TameRate.M_ge hS (by omega : 0 < n)
    rw [TameRate.M_cut, TameRate.M_cut] at this
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hM]; exact this
  have h6 : M f m ≤ 2 * (L * M f n) := by
    refine (TameRate.M_le h hm hmn).trans ?_
    change _ * M f n ≤ _
    have a1 : ((n:ℝ)/m)^(2/3:ℝ) ≤ (2 * Real.log n)^(2/3:ℝ) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      rw [div_le_iff₀ hm']
      rw [div_le_iff₀ hl0] at h2; linarith
    have a2 : (2:ℝ)^(2/3:ℝ) ≤ 2 := by
      calc _ ≤ (2:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    rw [Real.mul_rpow (by norm_num) hl0.le] at a1
    calc _ ≤ (2^(2/3:ℝ) * L) * M f n := by gcongr
      _ ≤ 2 * L * M f n := by gcongr
      _ = _ := by ring
  have h7 : (Real.log n / n)^(2/3:ℝ) ≤ 1/M f 1 * (L * M f n) := by
    rw [Real.div_rpow hl0.le hn0.le, div_eq_mul_inv, ← Real.rpow_neg hn0.le]
    calc _ ≤ L * (1/M f 1 * M f n) := by gcongr
      _ = _ := by ring
  have h8 : cost f n T ≤ K*(1/M f 1 + 2) * (L * M f n) := by
    calc _ ≤ K * ((Real.log n / n)^(2/3:ℝ) + M f m) := hcost
      _ ≤ K * (1/M f 1 * (L * M f n) + 2 * (L * M f n)) := by gcongr
      _ = _ := by ring
  have h9 : 32/(n:ℝ)^4 ≤ 32 * (1/M f 1 * (L * M f n)) := by
    rw [← mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc 1/(n:ℝ)^4 = (n:ℝ)^(-4:ℝ) := by rw [Real.rpow_neg hn0.le, one_div]; norm_num
      _ ≤ (n:ℝ)^(-(2/3):ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ ≤ 1/M f 1 * M f n := h5
      _ ≤ 1/M f 1 * (L * M f n) := by gcongr; exact le_mul_of_one_le_left hMn hL1
  have h2' : MemLp f 2 (volume.restrict (Icc 0 1)) := by rw [unit_eq]; exact h.two
  refine ((h4 f (fun x _ => h.nonneg x) h.mass h2' n (by omega)).2 T hT).trans ?_
  rw [cost_eq hT h.mass h2']
  calc _ ≤ 100 * lam * (K*(1/M f 1 + 2) * (L * M f n)) + 32 * (1/M f 1 * (L * M f n)) * (1 + ∫ x in (0:ℝ)..1, f x ^ 2) := by
        gcongr
    _ = _ := by ring

/-- **Tame densities** (Theorem 12 with the power 2/3). -/
theorem TreeBound.tame.{u, v} (hlam : 0 ≤ lam) (h4 : TreeBound lam B) (L : FirstOrder.Language.{u, v}) [L.Structure ℝ]
    (hL : TameBins.OMinimal L) (hf : TameBins.DefinableFun L f) (h0 : ∀ x, 0 ≤ f x)
    (h2 : MemLp f 2 (volume.restrict (Ioc 0 1))) (h1 : ∫ x in (0:ℝ)..1, f x = 1) (hne : ¬ PiecewiseConstant f) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∫ X, loss f (hist X (B n X)) ∂samples f n ≤ C * Real.log n ^ (2/3:ℝ) * M f n := by
  have h : L2Dens f := ⟨(tamePieces L hL f hf).1, h0, h2, h1⟩
  obtain ⟨E, hE⟩ := TameRate.places_tame hL hf h
  refine h4.of_places hlam h hE ?_
  have hS := Infinite.cut_sDens h
  have := TameRate.M_one_pos hS (TameRate.pieces_cut (tamePieces L hL f hf).2.1) fun h => hne (TameRate.const_cut h)
  rwa [TameRate.M_cut] at this

/-- From Mₙ to the loss of the best bins. -/
theorem to_best {a : ℕ → ℝ} {p : ℝ} (h : SameOrder (bestRisk f) (M f))
    (ha : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, a n ≤ C * Real.log n ^ p * M f n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, a n ≤ C * Real.log n ^ p * bestRisk f n := by
  obtain ⟨c, A, hc, h⟩ := h
  obtain ⟨C, hC, ha⟩ := ha
  refine ⟨C/c, by positivity, ?_⟩
  filter_upwards [h, ha] with n h1 h2
  have : 0 ≤ C * Real.log n ^ p := mul_nonneg hC.le (Real.rpow_nonneg (Real.log_natCast_nonneg n) _)
  calc _ ≤ C * Real.log n ^ p * M f n := h2
    _ ≤ C * Real.log n ^ p * (bestRisk f n / c) := by gcongr; rw [le_div_iff₀ hc]; linarith [h1.1]
    _ = _ := by ring

/-- **The pruned tree and the best bins.** There is one pruned tree B, a histogram computed from the sample that knows
nothing about f, with the following property. Let f be a density on [0,1] with ∫f² finite, definable in an o-minimal
structure on the reals, and not piecewise constant. Then for large n the mean loss of B is at most C (log n)^(2/3) times
the mean loss of the best bins after the data. Here C depends on f. The structure can be any, and J(f) can be infinite. -/
theorem tame_tree.{u, v} : ∃ B : ∀ n, Sample n → Bins, IsRule B ∧ PrunedRule 60000 B ∧
    ∀ (L : FirstOrder.Language.{u, v}) [L.Structure ℝ], TameBins.OMinimal L → ∀ f, TameBins.DefinableFun L f →
      (∀ x, 0 ≤ f x) → MemLp f 2 (volume.restrict (Ioc 0 1)) → ∫ x in (0:ℝ)..1, f x = 1 → ¬ PiecewiseConstant f →
      (∀ n ≥ 1, Integrable (fun X => loss f (hist X (B n X))) (samples f n)) ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        ∫ X, loss f (hist X (B n X)) ∂samples f n ≤ C * Real.log n ^ (2/3:ℝ) * bestRisk f n := by
  obtain ⟨B, h1, -, h3, h4⟩ := pruned_tree le_rfl
  exact ⟨B, h1, h3, fun L _ hL f hf h0 h2 hm hne =>
    ⟨fun n hn => (h4 f (fun x _ => h0 x) hm (by rwa [unit_eq]) n hn).1,
      to_best (best_rate L hL hf h0 h2 hm hne).1 (TreeBound.tame (by norm_num) h4 L hL hf h0 h2 hm hne)⟩⟩

end Survey
