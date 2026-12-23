module

public import LineThreshold.Unit

/-! # From bins on the line to a partition of [0,1]

`exists_consec`: finitely many disjoint bins are cut at 0 and 1, and the gaps are filled with empty
bins. `exists_part`: the cost of the new partition is at most n times the squared error of the old
step function on [l,1], up to terms that are small on the regular event. The step function has the
height given by the sample on bins inside (l,1), and any height on the bins that are cut. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.LineThreshold
open GeneralPilot AlmostSure Threshold SharpRisk
variable {B C : Bins} {φ γ G : ℝ → ℝ} {l v q y y' : ℝ} {n : ℕ} {Y : Fin n → ℝ}

/-! ### Cutting and filling -/

/-- Disjoint bins on the line give a partition of [0,1] with few bins. Each new bin lies in an old
bin or misses all of them, and only 0 and 1 are new knots. -/
theorem exists_consec (hp : ∀ e ∈ B, e.1 < e.2)
    (hs : ∀ e ∈ B, ∀ d ∈ B, e = d ∨ e.2 ≤ d.1 ∨ d.2 ≤ e.1) :
    ∃ C, FreePartition C ∧ C.card ≤ 2*B.card+2 ∧ ∀ e ∈ C,
      (∃ b ∈ B, b.1 ≤ e.1 ∧ e.2 ≤ b.2 ∧ (0 < e.1 → b.1 = e.1) ∧ (e.2 < 1 → b.2 = e.2)) ∨
        ∀ b ∈ B, Disjoint (Ico e.1 e.2) (Ico b.1 b.2) := by
  classical
  let E : Finset ℝ := insert 0 (insert 1 ((B.image Prod.fst ∪ B.image Prod.snd).filter
    fun x => 0 < x ∧ x < 1))
  have hE (x) : x ∈ E ↔ x = 0 ∨ x = 1 ∨ (∃ e ∈ B, e.1 = x ∨ e.2 = x) ∧ 0 < x ∧ x < 1 := by
    simp only [E, Finset.mem_insert, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
    grind
  have hP : Patch (fun _ => True) 0 1 (consec E) :=
    consec_patch ((hE 0).mpr (.inl rfl)) ((hE 1).mpr (.inr (.inl rfl))) fun x hx => by
      rcases (hE x).mp hx with rfl | rfl | ⟨-, h1, h2⟩
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨zero_le_one, le_rfl⟩
      · exact ⟨h1.le, h2.le⟩
  refine ⟨consec E, ⟨hP.proper, hP.knots, hP.sep, hP.covers⟩, ?_, fun e he => ?_⟩
  · have h1 : (consec E).card ≤ E.card :=
      Finset.card_le_card_of_injOn Prod.fst (fun e he => (mem_consec.mp he).1)
        fun e he d hd (h : e.1 = d.1) => by
          have h1 := (hP.proper e he).2.1
          have h2 := (hP.proper d hd).2.1
          rcases hP.sep e he d hd with h3 | h3 | h3
          · exact h3
          · linarith
          · linarith
    have h2 : E.card ≤ ((B.image Prod.fst ∪ B.image Prod.snd).card + 1) + 1 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_filter_le _ _) 1)) 1)
    have h3 : (B.image Prod.fst ∪ B.image Prod.snd).card ≤ B.card + B.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    omega
  · obtain ⟨h1, h2, h3, h4⟩ := mem_consec.mp he
    obtain ⟨g1, -, g2⟩ := hP.proper e he
    by_cases hd : ∀ b ∈ B, Disjoint (Ico e.1 e.2) (Ico b.1 b.2)
    · exact .inr hd
    push Not at hd
    obtain ⟨b, hb, hd⟩ := hd
    obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp hd
    have h5 : b.1 ≤ e.1 := by
      by_contra! h6
      have h7 : b.1 ∈ E := (hE _).mpr (.inr (.inr ⟨⟨b, hb, .inl rfl⟩, by linarith,
        by linarith [hx.2, hx'.1]⟩))
      rcases h4 _ h7 with h8 | h8 <;> linarith [hx.2, hx'.1]
    have h6 : e.2 ≤ b.2 := by
      by_contra! h6
      have h7 : b.2 ∈ E := (hE _).mpr (.inr (.inr ⟨⟨b, hb, .inr rfl⟩, by linarith [hx.1, hx'.2],
        by linarith⟩))
      rcases h4 _ h7 with h8 | h8 <;> linarith [hx.1, hx'.2]
    -- an end point of a bin is not inside b
    have h7 (z : ℝ) (hz : ∃ d ∈ B, d.1 = z ∨ d.2 = z) : z ≤ b.1 ∨ b.2 ≤ z := by
      obtain ⟨d, hd, hz⟩ := hz
      have := hp d hd
      have := hp b hb
      rcases hs d hd b hb with h8 | h8 | h8
      · subst h8; rcases hz with rfl | rfl <;> simp
      · left; rcases hz with rfl | rfl <;> linarith
      · right; rcases hz with rfl | rfl <;> linarith
    refine .inl ⟨b, hb, h5, h6, fun h8 => ?_, fun h8 => ?_⟩
    · rcases (hE _).mp h1 with h9 | h9 | ⟨h9, -⟩
      · exact absurd h9 h8.ne'
      · linarith
      · rcases h7 _ h9 with h10 | h10
        · exact le_antisymm h5 h10
        · linarith
    · rcases (hE _).mp h2 with h9 | h9 | ⟨h9, -⟩
      · linarith
      · exact absurd h9 h8.ne
      · rcases h7 _ h9 with h10 | h10
        · linarith
        · exact le_antisymm h10 h6

/-! ### The cost -/

/-- The cost of the restriction to [y,y'), as `Threshold.clip_cost` but for a step function G that
is the histogram only on the bins that are not cut. -/
theorem clip_cost_step (hf : Continuous φ) (hn : 0 < n) (hv : 0 < v) (hq : 0 ≤ q)
    (hR : RegAt φ n v q (draw n Y)) (hC : FreePartition C) (h0 : 0 ≤ y) (hyy : y ≤ y')
    (h1 : y' ≤ 1) (hl : ∀ e ∈ C, e.1 < y → y < e.2 → y + v ≤ e.2)
    (hr : ∀ e ∈ C, e.1 < y' → y' < e.2 → e.1 + v ≤ y') (hlr : y + v ≤ y')
    (hG : ∀ e ∈ C, ∃ h, (∀ x ∈ Ico e.1 e.2, G x = h) ∧
      (y ≤ e.1 → e.2 ≤ y' → h = sampleHeight Y e.1 e.2))
    (hi : IntervalIntegrable (fun x => (G x - φ x)^2) volume y y') :
    ∑ i ∈ clipBins y y' C, binCost φ n (draw n Y) i ≤ n * (∫ x in y..y', (G x - φ x)^2) + 2*q := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have hC' := PartOn.free.mpr hC
  have hP := clip_part hC' h0 h1
  have hinj : InjOn (fun e : ℝ × ℝ => (max y e.1, min y' e.2)) (clipSource y y' C) :=
    fun e he d hd h => by
      obtain ⟨he, h2⟩ := Finset.mem_filter.mp he
      obtain ⟨hd, h3⟩ := Finset.mem_filter.mp hd
      simp only [Prod.mk.injEq] at h
      rcases hC.sep e he d hd with h4 | h4 | h4
      · exact h4
      · linarith [min_le_right y' e.2, le_max_right y d.1, h.1, h.2]
      · linarith [min_le_right y' d.2, le_max_right y e.1, h.1, h.2]
  have key : ∀ e ∈ clipSource y y' C, binCost φ n (draw n Y) (max y e.1, min y' e.2) ≤
      n * (∫ x in max y e.1..min y' e.2, (G x - φ x)^2) +
        q * ((if e.1 < y ∧ y < e.2 then 1 else 0) + (if e.1 < y' ∧ y' < e.2 then 1 else 0)) := by
    intro e he
    obtain ⟨he, h2⟩ := Finset.mem_filter.mp he
    obtain ⟨h5, h6⟩ := lt_min_iff.mp h2
    have h7 := (le_max_right y e.1).trans_lt h5
    have h8 := (le_max_left y e.1).trans_lt h6
    obtain ⟨h, hh, hh'⟩ := hG e he
    have h3 : (∫ x in max y e.1..min y' e.2, (G x - φ x)^2) =
        ∫ x in max y e.1..min y' e.2, (φ x - h)^2 := by
      rw [intervalIntegral.integral_of_le h2.le, intervalIntegral.integral_of_le h2.le,
        ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
      refine setIntegral_congr_fun measurableSet_Ico fun x hx => ?_
      simp only [hh x ⟨(le_max_right _ _).trans hx.1, hx.2.trans_le (min_le_right _ _)⟩]
      ring
    rw [h3]
    by_cases hw : y ≤ e.1 ∧ e.2 ≤ y'
    · rw [ite_eq_right fun h => hw.1.not_gt h.1, ite_eq_right fun h => hw.2.not_gt h.2,
        hh' hw.1 hw.2, max_eq_right hw.1, min_eq_right hw.2, binCost, cnt_draw,
        mul_div_mul_left _ _ hn', add_zero, mul_zero, add_zero]
      exact le_rfl
    · have h4 : v ≤ min y' e.2 - max y e.1 ∧ 1 ≤ (if e.1 < y ∧ y < e.2 then (1:ℝ) else 0) +
          (if e.1 < y' ∧ y' < e.2 then 1 else 0) := by
        rcases le_or_gt y e.1 with h9 | h9
        · have h10 : y' < e.2 := not_le.mp fun h => hw ⟨h9, h⟩
          rw [max_eq_right h9, min_eq_left h10.le, ite_eq_right fun h => h9.not_gt h.1,
            ite_eq_left ⟨h7, h10⟩]
          exact ⟨by linarith [hr e he h7 h10], by norm_num⟩
        · rw [max_eq_left h9.le, ite_eq_left ⟨h9, h8⟩]
          refine ⟨?_, by split_ifs <;> norm_num⟩
          rcases le_or_gt e.2 y' with h10 | h10
          · rw [min_eq_right h10]; linarith [hl e he h9 h8]
          · rw [min_eq_left h10.le]; linarith
      have h5 := binCost_le hf hn hv hR (h0.trans (le_max_left y e.1))
        ((min_le_left y' e.2).trans h1) h4.1
      have h6 := freeCost_le_const hf n le_rfl h2.le le_rfl h
      nlinarith [mul_le_mul_of_nonneg_left h4.2 hq]
  have hsum : ∑ i ∈ clipBins y y' C, n * (∫ x in i.1..i.2, (G x - φ x)^2) =
      ∑ e ∈ clipSource y y' C, n * (∫ x in max y e.1..min y' e.2, (G x - φ x)^2) := by
    rw [clipBins, Finset.sum_image hinj]
  rw [← Finset.mul_sum, hP.sum_integral hyy hi] at hsum
  have hone (z : ℝ) : ∑ e ∈ clipSource y y' C, (if e.1 < z ∧ z < e.2 then (1:ℝ) else 0) ≤ 1 := by
    rw [Finset.sum_boole]
    exact_mod_cast (Finset.card_le_card (Finset.filter_subset_filter _
      (Finset.filter_subset _ _))).trans (hC'.card_over z)
  rw [clipBins, Finset.sum_image hinj]
  refine (Finset.sum_le_sum key).trans ?_
  rw [Finset.sum_add_distrib, ← hsum, ← Finset.mul_sum, Finset.sum_add_distrib]
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add (hone y) (hone y')) hq]

/-- A density with a square integrable slope is close to its value at the left end. -/
theorem start_le (hD : Dens φ γ) {a b : ℝ} (hab : a ≤ b) :
    (∫ x in a..b, (φ x - φ a)^2) ≤ (b-a)^2 * ∫ x in a..b, γ x ^ 2 := by
  have h0 {a b : ℝ} (hab : a ≤ b) : 0 ≤ ∫ x in a..b, γ x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall hab fun _ => sq_nonneg _
  have h1 : (∫ x in a..b, (φ x - φ a)^2) ≤ ∫ _ in a..b, (b-a) * ∫ x in a..b, γ x ^ 2 := by
    refine intervalIntegral.integral_mono_on hab (((hD.cont.sub continuous_const).pow
      2).intervalIntegrable _ _) intervalIntegrable_const fun x hx => ?_
    rcases hx.1.eq_or_lt with rfl | hlt
    · rw [sub_self, zero_pow two_ne_zero]
      exact mul_nonneg (sub_nonneg.mpr hab) (h0 hab)
    rw [hD.ftc]
    refine (integral_cauchy hlt (hD.int _ _) (hD.sq _ _)).trans ?_
    exact mul_le_mul (by linarith [hx.2]) (intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
      (Eventually.of_forall fun _ => sq_nonneg _) (hD.sq _ _)) (h0 hx.1) (sub_nonneg.mpr hab)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  exact h1.trans_eq (by ring)

/-- **The partition of [0,1].** The density φ is constant on [0,l]. The errors are four errors of
counts and the squared error of φ on two short bins near l and 1. -/
theorem exists_part (hD : Dens φ γ) (hn : 0 < n) (hv : 0 < v) (hq : 0 ≤ q)
    (hR : RegAt φ n v q (draw n Y)) (hC : FreePartition C) (hl0 : 0 ≤ l) (hl1 : l + 5*v ≤ 1)
    (hφ : ∀ y ∈ Icc 0 l, φ y = φ l)
    (hG : ∀ e ∈ C, ∃ h, (∀ x ∈ Ico e.1 e.2, G x = h) ∧
      (l < e.1 → e.2 < 1 → h = sampleHeight Y e.1 e.2))
    (hi : IntervalIntegrable (fun x => (G x - φ x)^2) volume l 1) :
    ∃ P, FreePartition P ∧ P.card ≤ C.card + 2 ∧
      n * histLoss φ Y P ≤ n * (∫ x in l..1, (G x - φ x)^2) + 4*q +
        4*(n*v^2)*((∫ x in l..l+2*v, γ x ^ 2) + ∫ x in 1-2*v..1, γ x ^ 2) := by
  have hf := hD.cont
  have hγ {a b c d : ℝ} (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d) :
      (∫ x in a..b, γ x ^ 2) ≤ ∫ x in c..d, γ x ^ 2 :=
    intervalIntegral.integral_mono_interval hca hab hbd
      (Eventually.of_forall fun _ => sq_nonneg _) (hD.sq _ _)
  obtain ⟨y, y1, y2, y3⟩ := exists_left hC hv hl0 (by linarith)
  obtain ⟨y', z1, z2, z3⟩ := exists_right hC hv (show 0 ≤ 1-v by linarith) le_rfl
  have hyy : y ≤ y' := by linarith
  have h0y : 0 < y := by linarith
  have hy1 : y' < 1 := by linarith
  have hi' : IntervalIntegrable (fun x => (G x - φ x)^2) volume y y' := hi.mono_set (by
    rw [uIcc_of_le hyy, uIcc_of_le (by linarith)]
    exact Icc_subset_Icc (by linarith) hy1.le)
  have hcost := clip_cost_step hf hn hv hq hR hC h0y.le hyy hy1.le (fun e he h1 h2 => (y3 e he h1
    h2).2) (fun e he h1 h2 => (z3 e he h1 h2).2) (by linarith) (fun e he => by
      obtain ⟨h, h1, h2⟩ := hG e he
      exact ⟨h, h1, fun h3 h4 => h2 (by linarith) (by linarith)⟩) hi'
  have hP1 := PartOn.single h0y
  have hP2 := clip_part (PartOn.free.mpr hC) h0y.le hy1.le
  have hP3 := PartOn.single hy1
  have hP4 := hP2.union hP3 hyy hy1.le
  have hP := hP1.union hP4 h0y.le (hyy.trans hy1.le)
  refine ⟨_, PartOn.free.mp hP, ?_, ?_⟩
  · have h1 : (clipBins y y' C).card ≤ C.card :=
      Finset.card_image_le.trans (Finset.card_filter_le _ _)
    have h2 := Finset.card_union_le {(0,y)} (clipBins y y' C ∪ {(y',1)})
    have h3 := Finset.card_union_le (clipBins y y' C) {(y',1)}
    rw [Finset.card_singleton] at h2 h3
    omega
  rw [← cost_eq hf hn Y (PartOn.free.mp hP), Finset.sum_union (hP1.disjoint hP4),
    Finset.sum_union (hP2.disjoint hP3), Finset.sum_singleton, Finset.sum_singleton]
  have hn0 : (0:ℝ) ≤ n := n.cast_nonneg
  -- the first bin
  have c1 : binCost φ n (draw n Y) (0,y) ≤ 4*(n*v^2)*(∫ x in l..l+2*v, γ x ^ 2) + q := by
    refine (binCost_le hf hn hv hR le_rfl (by linarith) (by linarith)).trans (add_le_add ?_ le_rfl)
    refine (freeCost_le_const hf n le_rfl h0y.le le_rfl (φ l)).trans ?_
    have hc (a b : ℝ) : IntervalIntegrable (fun x => (φ x - φ l)^2) volume a b :=
      ((hf.sub continuous_const).pow 2).intervalIntegrable _ _
    have h1 : ∫ x in (0:ℝ)..l, (φ x - φ l)^2 = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => 0) fun x hx => ?_,
        intervalIntegral.integral_zero]
      rw [uIcc_of_le hl0] at hx
      simp only [hφ x hx]; ring
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc 0 l) (hc l y), h1, zero_add]
    have h2 : (y-l)^2 ≤ 4*v^2 := by nlinarith
    calc _ ≤ n * ((4*v^2) * ∫ x in l..l+2*v, γ x ^ 2) := by
          refine mul_le_mul_of_nonneg_left ((start_le hD (by linarith)).trans (mul_le_mul h2
            (hγ le_rfl (by linarith) y2) ?_ (by positivity))) hn0
          exact intervalIntegral.integral_nonneg_of_forall (by linarith) fun _ => sq_nonneg _
      _ = _ := by ring
  -- the last bin
  have c2 : binCost φ n (draw n Y) (y',1) ≤ 4*(n*v^2)*(∫ x in 1-2*v..1, γ x ^ 2) + q := by
    refine (binCost_le hf hn hv hR (by linarith) le_rfl (by linarith)).trans
      (add_le_add ?_ le_rfl)
    refine (freeCost_le hD n hy1.le).trans ?_
    have h2 : (1-y')^2 ≤ 4*v^2 := by nlinarith
    calc _ ≤ n * ((4*v^2) * ∫ x in 1-2*v..1, γ x ^ 2) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul h2 (hγ z1 hy1.le le_rfl) ?_
            (by positivity)) hn0
          exact intervalIntegral.integral_nonneg_of_forall hy1.le fun _ => sq_nonneg _
      _ = _ := by ring
  have c3 : n * (∫ x in y..y', (G x - φ x)^2) ≤ n * ∫ x in l..1, (G x - φ x)^2 :=
    mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval (by linarith) hyy hy1.le
      (Eventually.of_forall fun _ => sq_nonneg _) hi) hn0
  linarith

end OracleCount.LineThreshold
