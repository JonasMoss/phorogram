import MenuOrder.Again

/-! # The mean price of one point at one pair of levels -/

open MeasureTheory ProbabilityTheory Set
open scoped Classical
noncomputable section
namespace OracleCount.MenuOrder
open SharpRisk MeshExcess GridGeneral

variable {f f' : ℝ → ℝ} {n N : ℕ} {a b i j k l r R₀ : ℕ} {X : Fin n → ℝ} {S : Finset ℕ}

/-! ### Measurability -/

theorem cnt_meas (n N a b : ℕ) : Measurable fun X : Fin n → ℝ => cnt X N a b :=
  Finset.measurable_sum _ fun i _ =>
    (measurable_const.indicator measurableSet_Ico).comp (measurable_pi_apply i)

theorem occ_meas (n N l : ℕ) : MeasurableSet {X : Fin n → ℝ | occ X N l} := by
  have : {X : Fin n → ℝ | occ X N l} = ⋃ i, (fun X => X i) ⁻¹' Ico (gp N l) (gp N (l+1)) := by
    ext X; simp [occ]
  rw [this]; exact MeasurableSet.iUnion fun i => measurable_pi_apply i measurableSet_Ico

theorem flag_meas (n N k : ℕ) : MeasurableSet {X : Fin n → ℝ | Flag X N k} :=
  (MeasurableSet.const _).inter ((occ_meas n N _).inter (occ_meas n N _))

theorem unit_meas (n : ℕ) : MeasurableSet {X : Fin n → ℝ | Unit X} := by
  have : {X : Fin n → ℝ | Unit X} = ⋂ i, (fun X => X i) ⁻¹' Ico (0:ℝ) 1 := by ext X; simp [Unit]
  rw [this]; exact MeasurableSet.iInter fun i => measurable_pi_apply i measurableSet_Ico

theorem calm_meas (f' : ℝ → ℝ) (n N a b i : ℕ) : MeasurableSet {X : Fin n → ℝ | Calm f' X N a b i} :=
  measurableSet_le ((cnt_meas n N a b).const_mul _) measurable_const

theorem late_meas (f' : ℝ → ℝ) (n N R₀ k i j : ℕ) :
    MeasurableSet {X : Fin n → ℝ | Late f' R₀ k i j N X} := by
  have h1 : MeasurableSet {X : Fin n → ℝ | LL f' R₀ X N k i} := by
    have : {X : Fin n → ℝ | LL f' R₀ X N k i} = {_X | rad R₀ i ≤ k} ∩
        ({X | Calm f' X N (k - rad R₀ i) k i} ∩ ⋂ i' ∈ Finset.range i,
          {X | Calm f' X N (k - rad R₀ i') k i'}ᶜ) := by ext X; simp [LL]
    rw [this]
    exact (MeasurableSet.const _).inter ((calm_meas _ _ _ _ _ _).inter
      (Finset.measurableSet_biInter _ fun i' _ => (calm_meas _ _ _ _ _ _).compl))
  have h2 : MeasurableSet {X : Fin n → ℝ | RR f' R₀ X N k j} := by
    have : {X : Fin n → ℝ | RR f' R₀ X N k j} = {_X | k + rad R₀ j ≤ N} ∩
        ({X | Calm f' X N k (k + rad R₀ j) j} ∩ ⋂ i' ∈ Finset.range j,
          {X | Calm f' X N k (k + rad R₀ i') i'}ᶜ) := by ext X; simp [RR]
    rw [this]
    exact (MeasurableSet.const _).inter ((calm_meas _ _ _ _ _ _).inter
      (Finset.measurableSet_biInter _ fun i' _ => (calm_meas _ _ _ _ _ _).compl))
  exact (flag_meas n N k).inter (h1.inter h2)

theorem psum_ga_meas (hn : 0 < n) (f f' : ℝ → ℝ) (N q : ℕ) :
    Measurable fun X : Fin n → ℝ => psum (ga f f' X N) q := by
  have : (fun X : Fin n → ℝ => psum (ga f f' X N) q) = fun X =>
      (thk f')⁻¹ * (N/n * cnt X N 0 q) - psum (al f f' N) q := by
    funext X
    have := ga_sub (f := f) (f' := f') hn X N (Nat.zero_le q)
    rw [psum_zero, psum_zero] at this; linarith
  rw [this]
  exact (((cnt_meas n N 0 q).const_mul _).const_mul _).sub_const _

theorem price_meas (S : Finset ℕ) (n N q : ℕ) : Measurable fun X : Fin n → ℝ => price S X N q :=
  Measurable.ite ((flag_meas n N q).inter (MeasurableSet.const _)) measurable_const measurable_const

theorem rul_meas (hn : 0 < n) (f f' : ℝ → ℝ) (S : Finset ℕ) (N i j : ℕ) :
    Measurable fun X : Fin n → ℝ => rul f f' S X N i j := by
  have h1 := psum_ga_meas hn f f' N i
  have h2 := psum_ga_meas hn f f' N j
  have h3 := price_meas S n N i
  have h4 := price_meas S n N j
  unfold rul ruled pen base
  fun_prop

theorem opt_rul_meas (hn : 0 < n) (f f' : ℝ → ℝ) (S : Finset ℕ) (N : ℕ) :
    Measurable fun X : Fin n → ℝ => opt (rul f f' S X N) N :=
  opt_measurable (fun i j => rul_meas hn f f' S N i j) N

theorem inn_meas (hn : 0 < n) (f f' : ℝ → ℝ) (S : Finset ℕ) (N l r : ℕ) :
    Measurable fun X : Fin n → ℝ => inn f f' S N l r X :=
  knotSum_measurable (h := fun _ i q j => if l < q ∧ q < r then ph (al f f' N) i q j else 0)
    (fun i j => rul_meas hn f f' S N i j) (fun _ _ _ => measurable_const) N

/-! ### One point -/

/-- The price of k. -/
def gap (f f' : ℝ → ℝ) (S : Finset ℕ) (N k : ℕ) (X : Fin n → ℝ) : ℝ :=
  opt (rul f f' (S.erase k) X N) N - opt (rul f f' (insert k S) X N) N

def part (f f' : ℝ → ℝ) (R₀ : ℕ) (S : Finset ℕ) (N k i j : ℕ) (X : Fin n → ℝ) : ℝ :=
  if Unit X ∧ Late f' R₀ k i j N X then max 0 (gap f f' S N k X) else 0

theorem part_nonneg (f f' : ℝ → ℝ) (R₀ : ℕ) (S : Finset ℕ) (N k i j : ℕ) (X : Fin n → ℝ) :
    0 ≤ part f f' R₀ S N k i j X := by unfold part; split_ifs; exacts [le_max_left _ _, le_rfl]

theorem part_meas (hn : 0 < n) (f f' : ℝ → ℝ) (R₀ : ℕ) (S : Finset ℕ) (N k i j : ℕ) :
    Measurable (part (n := n) f f' R₀ S N k i j) :=
  Measurable.ite ((unit_meas n).inter (late_meas f' n N R₀ k i j))
    (measurable_const.max ((opt_rul_meas hn _ _ _ _).sub (opt_rul_meas hn _ _ _ _))) measurable_const

theorem calm_two (hl : l ≤ k) (hr : k ≤ r) (h1 : Calm f' X N l k i)
    (h2 : Calm f' X N k r j) : N/n * cnt X N l r ≤ 162 * top f' * ((r:ℝ) - l) := by
  have a1 : (0:ℝ) ≤ (k:ℝ) - l := sub_nonneg.2 (by exact_mod_cast hl)
  have a2 : (0:ℝ) ≤ (r:ℝ) - k := sub_nonneg.2 (by exact_mod_cast hr)
  have b1 := mul_le_mul_of_nonneg_right (lim_le f' i) a1
  have b2 := mul_le_mul_of_nonneg_right (lim_le f' j) a2
  unfold Calm at h1 h2
  rw [cnt_add hl hr X N, mul_add]
  linarith

/-- Sum of the price over all levels. -/
theorem gap_le (hD : Dens f f') (hn : 0 < n) (hN : 0 < N) (h1 : ∀ x, 1 < x → f' x = 0) (hX : Unit X)
    (hR : 0 < R₀) (hRP : R₀ * (9 * top f') ≤ (N:ℝ)/n) (hkN : k < N) :
    gap f f' S N k X ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, part f f' R₀ S N k i j X := by
  have h0 := fun i (_ : i ∈ Finset.range N) => Finset.sum_nonneg fun j (_ : j ∈ Finset.range N) =>
    part_nonneg f f' R₀ S N k i j X
  by_cases h : opt (rul f f' (insert k S) X N) N < opt (rul f f' (S.erase k) X N) N
  · obtain ⟨hF, -, i, j, hi, hj, -⟩ := price_level hD hn hN h1 hX hR hRP hkN h
    refine le_trans ?_ (Finset.single_le_sum h0 (Finset.mem_range.2 (hi.lt hR hkN.le)))
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => part f f' R₀ S N k i j X)
      (fun j _ => part_nonneg f f' R₀ S N k i j X) (Finset.mem_range.2 (hj.lt hR)))
    unfold part
    rw [ite_eq_left ⟨hX, hF, hi, hj⟩]
    exact le_max_right _ _
  · exact (sub_nonpos.2 (not_lt.1 h)).trans (Finset.sum_nonneg h0)

namespace Spot
variable (s : Spot f f' n N R₀ k i j) (h1 : ∀ x, 1 < x → f' x = 0)
include s h1

theorem part_le (hbig : 162 * top f' < (N:ℝ)/n) (S : Finset ℕ) (X : Fin n → ℝ) : part f f' R₀ S N k i j X ≤
    30 * ((rad R₀ i:ℝ) + rad R₀ j) := by
  have hi0 := rad_pos s.odd i
  have hj0 := rad_pos s.odd j
  have hi1 := s.left
  have hj1 := s.right
  unfold part
  split_ifs with h
  · refine max_le (by positivity) ?_
    obtain ⟨hX, hF, hl, hr⟩ := h
    have h2 := price_block (S := insert k S) (S' := S.erase k) s.dens s.n0 s.N0 h1 hbig hX
      (Mixed.refl X N (k - rad R₀ i) k (k + rad R₀ j)) (by omega) (by omega) hj1
      (fun q hq => by simp [hq]) (calm_two (by omega) (by omega) hl.2.1 hr.2.1)
    have h3 := inn_le s.dens s.N0 h1 (insert k S) (k - rad R₀ i - 1) (k + rad R₀ j + 1) X
    have e : ((k + rad R₀ j : ℕ):ℝ) - ((k - rad R₀ i : ℕ):ℝ) = (rad R₀ i:ℝ) + rad R₀ j := by
      rw [Nat.cast_sub hi1]; push_cast; ring
    rw [e] at h2
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 240 * ((rad R₀ i:ℝ) + rad R₀ j) by positivity)
    unfold gap
    linarith
  · positivity

/-- **Any density.** -/
theorem part_any (hbig : 162 * top f' < (N:ℝ)/n) (S : Finset ℕ) : ∫ X, part f f' R₀ S N k i j X ∂iidLaw (densLaw f) n ≤
    30 * ((rad R₀ i:ℝ) + rad R₀ j) * (mea f N (k-1) * mea f N k / ((N:ℝ)/n)^2 * dec (max i j)) := by
  have hprob := s.dens.prob
  have hm := late_meas f' n N R₀ k i j
  have h2 : ∀ X : Fin n → ℝ, part f f' R₀ S N k i j X ≤
      {X | Late f' R₀ k i j N X}.indicator (fun _ => 30 * ((rad R₀ i:ℝ) + rad R₀ j)) X := fun X => by
    by_cases h : Late f' R₀ k i j N X
    · rw [indicator_of_mem (show X ∈ {X | Late f' R₀ k i j N X} from h)]; exact s.part_le h1 hbig S X
    · rw [indicator_of_notMem (show X ∉ {X | Late f' R₀ k i j N X} from h)]
      unfold part; rw [ite_eq_right fun a => h a.2]
  have i1 : Integrable (part f f' R₀ S N k i j) (iidLaw (densLaw f) n) :=
    Integrable.of_bound (part_meas s.n0 _ _ _ _ _ _ _ _).aestronglyMeasurable _ (ae_of_all _ fun X => by
      rw [Real.norm_of_nonneg (part_nonneg _ _ _ _ _ _ _ _ _)]; exact s.part_le h1 hbig S X)
  refine (integral_mono i1 ((integrable_const _).indicator hm) h2).trans ?_
  rw [integral_indicator_const _ hm, smul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left s.late_prob (by positivity)

/-- **Regular density.** -/
theorem part_reg (hl : Even f N (k - rad R₀ i) k i) (hr : Even f N k (k + rad R₀ j) j)
    (hP : 1218 * top f' ≤ (N:ℝ)/n) (S : Finset ℕ) :
    ∫ X, part f f' R₀ S N k i j X ∂iidLaw (densLaw f) n ≤
      2 * (240 * ((rad R₀ i:ℝ) + rad R₀ j) *
        ((203 * top f' / ((N:ℝ)/n)) * (203 * top f' / ((N:ℝ)/n)) * dec (max i j))) *
      ∫ X, inn f f' S N (k - rad R₀ i - 1) (k + rad R₀ j + 1) X ∂iidLaw (densLaw f) n := by
  have hprob := s.dens.prob
  have hi0 := rad_pos s.odd i
  have hj0 := rad_pos s.odd j
  have hi1 := s.left
  have hj1 := s.right
  have ht := top_ge f'
  have hbig : 162 * top f' < (N:ℝ)/n := by linarith
  have hm := late_meas f' n N R₀ k i j
  set b : ℝ := (rad R₀ i:ℝ) + rad R₀ j with hb
  have hb0 : 0 ≤ b := by positivity
  have e : ((k + rad R₀ j : ℕ):ℝ) - ((k - rad R₀ i : ℕ):ℝ) = b := by
    rw [Nat.cast_sub hi1, hb]; push_cast; ring
  refine exchange (U := lcell N R₀ k i) (V := rcell N R₀ k j) (K := 1/8 + 240*b)
    (F := part f f' R₀ S N k i j) (N := inn f f' S N (k - rad R₀ i - 1) (k + rad R₀ j + 1))
    (W := {X | Late f' R₀ k i j N X}.indicator fun _ => 240 * b)
    (𝒞 := {X | Unit X} ∩ ({X | Calm f' X N (k - rad R₀ i) k i} ∩ {X | Calm f' X N k (k + rad R₀ j) j}))
    (G := {X | Flag X N k}ᶜ ∩ ({X | Flag X N (k - rad R₀ i)}ᶜ ∩ {X | Flag X N (k + rad R₀ j)}ᶜ))
    measurableSet_Ico measurableSet_Ico (cells_disjoint _ _ _ _ _) (s.lne hl) (s.rne hr)
    (part_meas s.n0 _ _ _ _ _ _ _ _) (inn_meas s.n0 _ _ _ _ _ _) (measurable_const.indicator hm)
    ((unit_meas n).inter ((calm_meas _ _ _ _ _ _).inter (calm_meas _ _ _ _ _ _)))
    ((flag_meas _ _ _).compl.inter ((flag_meas _ _ _).compl.inter (flag_meas _ _ _).compl)) (part_nonneg _ _ _ _ _ _ _ _) (inn_nonneg _ _ _ _)
    (indicator_nonneg fun _ _ => by positivity)
    (fun X => (s.part_le h1 hbig S X).trans (by linarith))
    (fun X => (inn_le s.dens s.N0 h1 _ _ _ X).trans (by linarith))
    (indicator_le' (fun _ _ => by linarith) fun _ _ => by linarith)
    (by have := dec_pos (max i j); have := s.P0; positivity) (fun X hX => ?_) (fun X Y hY => ?_)
    (fun X Y hY hX hZ => ?_) (fun X hX => s.flag_new hl hr hP hX.2.1 hX.2.2) (fun X hX => ?_)
  · unfold part
    exact ite_eq_right fun h => hX ⟨h.1, h.2.2.1.2.1, h.2.2.2.2.1⟩
  · have hx := redraw_mixed (X := X) hY
    have c1 := hx.cnt (a := k - rad R₀ i) (b := k) (by omega) (by omega) (by omega) (by omega)
    have c2 := hx.cnt (a := k) (b := k + rad R₀ j) (by omega) (by omega) (by omega) (by omega)
    have c3 : Unit (redraw (lcell N R₀ k i) (rcell N R₀ k j) X Y) ↔ Unit X := forall_congr' fun p => by
      have := hx.mem (a := 0) (b := N) (by omega) (by omega) (by omega) (by omega) p
      rwa [gp_zero, gp_self s.N0] at this
    simp only [mem_inter_iff, mem_ofPred_eq, Calm, c1, c2, c3]
  · have hx := redraw_mixed (X := X) hY
    have n0 := inn_nonneg (f := f) (f' := f') S N (k - rad R₀ i - 1) (k + rad R₀ j + 1)
      (redraw (lcell N R₀ k i) (rcell N R₀ k j) X Y)
    by_cases h : Late f' R₀ k i j N X
    · rw [indicator_of_mem (show X ∈ {X | Late f' R₀ k i j N X} from h)]
      unfold part
      rw [ite_eq_left ⟨hX.1, h⟩]
      refine max_le (by positivity) ?_
      by_cases hg : opt (rul f f' (insert k S) X N) N < opt (rul f f' (S.erase k) X N) N
      · obtain ⟨hF, hO, i', j', hi, hj, hpi, hpj⟩ :=
          price_level s.dens s.n0 s.N0 h1 hX.1 (by have := s.odd; omega) s.low (by omega) hg
        obtain rfl := hi.uniq h.2.1
        obtain rfl := hj.uniq h.2.2
        have h2 := price_le s.dens s.n0 s.N0 h1 hbig hX.1 hx (by omega) (by omega) hj1
          (calm_two (by omega) (by omega) hX.2.1 hX.2.2) hO hpi hpj hZ.1 hZ.2.1 hZ.2.2
        rw [e] at h2
        unfold gap
        linarith
      · exact (sub_nonpos.2 (not_lt.1 hg)).trans (by positivity)
    · unfold part
      rw [ite_eq_right fun a => h a.2]
      exact mul_nonneg n0 (indicator_nonneg (fun _ _ => by positivity) _)
  · have hR := (redraw_measurable (n := n) (U := lcell N R₀ k i) (V := rcell N R₀ k j)
      measurableSet_Ico measurableSet_Ico).comp (measurable_prodMk_left (x := X))
    have h2 : ∀ Y, {X | Late f' R₀ k i j N X}.indicator (fun _ => 240 * b)
        (redraw (lcell N R₀ k i) (rcell N R₀ k j) X Y) =
        {Y | Late f' R₀ k i j N (redraw (lcell N R₀ k i) (rcell N R₀ k j) X Y)}.indicator
          (fun _ => 240 * b) Y := fun Y => rfl
    have hR' : MeasurableSet {Y : Fin n → ℝ × ℝ |
        Late f' R₀ k i j N (redraw (lcell N R₀ k i) (rcell N R₀ k j) X Y)} := hR hm
    simp only [h2]
    rw [integral_indicator_const _ hR', smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (s.late_new hl hr hX.2.1 hX.2.2) (by positivity)

end Spot

end OracleCount.MenuOrder
