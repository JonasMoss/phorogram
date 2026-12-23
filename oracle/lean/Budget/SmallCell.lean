module

public import Budget.SmallRedraw
public import Budget.SmallPattern
public import Budget.SmallGain
public import SharpRisk.MassVar
public import AlmostSure.RegProb
import Mathlib.Tactic

/-! # A promising cell often forces a knot

The cost with a price of a partition without a knot in the open cell (u,u+ℓ), and its gaps at the
two ends of the cell, depend only on the counts outside the cell and on the number of observations
in it. So they do not change if the observations in the cell are redrawn. With a probability that is
bounded below the redrawn observations have the pattern of `pattern_split`, and then three knots in
the cell are profitable. -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.Budget
open GeneralPilot SharpRisk AlmostSure

variable {n : ℕ} {u ℓ A s δ : ℝ} {w w' : Batch} {P : Bins}

/-! ### Partitions without a knot in a cell -/

/-- P has no knot inside (u,v). -/
def NoKnot (P : Bins) (u v : ℝ) : Prop := ∀ e ∈ P, e.1 ∉ Ioo u v ∧ e.2 ∉ Ioo u v

/-- n times the loss for the linear density, plus a price s per bin. -/
def val (s : ℝ) (n : ℕ) (w : Batch) (P : Bins) : ℝ := ∑ e ∈ P, binCost lin n w e + s*P.card

/-- Two samples with the same counts between points outside the open cell. -/
def SameOut (u v : ℝ) (w w' : Batch) : Prop :=
  ∀ l r, l ∉ Ioo u v → r ∉ Ioo u v → cnt w l r = cnt w' l r

/-- The gap of the bin e at the point z. -/
def binGap (w : Batch) (e : ℝ × ℝ) (z : ℝ) : ℝ :=
  cnt w e.1 z - cnt w e.1 e.2/(e.2-e.1)*(z-e.1)

/-- Some partition without a knot in the cell is good and has small gaps at the ends of the cell. -/
def Promising (s δ A u v : ℝ) (n : ℕ) (w : Batch) : Prop :=
  ∃ P, PartOn 0 1 P ∧ NoKnot P u v ∧ (∃ e ∈ P, e.1 ≤ u ∧ v ≤ e.2 ∧
    |binGap w e u| ≤ A ∧ |binGap w e v| ≤ A) ∧
    ∀ Q, PartOn 0 1 Q → NoKnot Q u v → val s n w P ≤ val s n w Q + δ

theorem SameOut.val_eq {v : ℝ} (h : SameOut u v w w') (hP : NoKnot P u v) :
    val s n w P = val s n w' P := by
  unfold val
  congr 1
  refine Finset.sum_congr rfl fun e he => ?_
  rw [binCost, binCost, h _ _ (hP e he).1 (hP e he).2]

theorem SameOut.promising {v : ℝ} (h : SameOut u v w w') (hw : Promising s δ A u v n w) :
    Promising s δ A u v n w' := by
  obtain ⟨P, h1, h2, ⟨e, he, h3, h4, h5, h6⟩, h7⟩ := hw
  have hu : u ∉ Ioo u v := fun h => lt_irrefl _ h.1
  have hv : v ∉ Ioo u v := fun h => lt_irrefl _ h.2
  refine ⟨P, h1, h2, ⟨e, he, h3, h4, ?_, ?_⟩, fun Q hQ hQ' => ?_⟩
  · rwa [binGap, ← h _ _ (h2 e he).1 hu, ← h _ _ (h2 e he).1 (h2 e he).2]
  · rwa [binGap, ← h _ _ (h2 e he).1 hv, ← h _ _ (h2 e he).1 (h2 e he).2]
  · rw [← h.val_eq h2, ← h.val_eq hQ']; exact h7 Q hQ hQ'

/-! ### The pattern -/

/-- The counts of the eight parts of the cell [u,u+ℓ) have the pattern of `pattern_split`. -/
def Pattern (n : ℕ) (u ℓ A : ℝ) (w : Batch) : Prop :=
  (∀ k ∈ ({1, 4, 6} : Finset ℕ),
    A ≤ cnt w u (u+k*(ℓ/8)) - cnt w u (u+ℓ)*(k/8:ℝ)) ∧
  ∀ k ∈ ({2, 5, 7} : Finset ℕ),
    cnt w u (u+k*(ℓ/8)) - cnt w u (u+ℓ)*(k/8:ℝ) ≤ -A - n*ℓ^2/256

/-- A near minimizer has a knot in a promising cell with the pattern. -/
theorem Promising.knot (h : Promising s δ A u (u+ℓ) n w) (hp : Pattern n u ℓ A w) (hn : 0 < n)
    (hℓ : 0 < ℓ) (hs : 3*s + 2*δ < n*ℓ^3/600) (hP : PartOn 0 1 P)
    (hm : ∀ Q, PartOn 0 1 Q → val s n w P ≤ val s n w Q + δ) : ¬ NoKnot P u (u+ℓ) := by
  intro hno
  obtain ⟨P₀, h1, h2, ⟨e, he, h3, h4, h5, h6⟩, h7⟩ := h
  have hlt := (h1.proper e he).2.1
  obtain ⟨P', p1, p2, p3⟩ := pattern_split (n := n) h1 he le_rfl le_rfl hn hℓ h3 h4
    (K := cnt w e.1 e.2/(e.2-e.1)) (by have := (sub_pos.mpr hlt).ne'; field_simp) h5 h6 hp.1 hp.2
  have h8 := h7 P hP hno
  have h9 := hm P' p1
  simp only [val, p2] at h8 h9
  push_cast at h9
  linarith

/-! ### Counts of the parts -/

/-- The part of the cell that contains z. -/
def partOf (u ℓ z : ℝ) : Fin 8 := ⟨min 7 ⌊(z-u)/(ℓ/8)⌋₊, by omega⟩

theorem partOf_measurable (u ℓ : ℝ) : Measurable (partOf u ℓ) := by
  have h1 : Measurable fun m : ℕ => (⟨min 7 m, by omega⟩ : Fin 8) := .of_discrete
  exact h1.comp (Nat.measurable_floor.comp (by fun_prop))

theorem partOf_lt (hℓ : 0 < ℓ) {z : ℝ} (hz : z ∈ Ico u (u+ℓ)) {k : ℕ} (_ : k ≤ 8) :
    (partOf u ℓ z : ℕ) < k ↔ z < u+k*(ℓ/8) := by
  have h8 : 0 < ℓ/8 := by positivity
  have h1 : ⌊(z-u)/(ℓ/8)⌋₊ < 8 := by
    rw [Nat.floor_lt (div_nonneg (by linarith [hz.1]) h8.le), div_lt_iff₀ h8]
    push_cast; linarith [hz.2]
  have h2 : (partOf u ℓ z : ℕ) = ⌊(z-u)/(ℓ/8)⌋₊ := by simp only [partOf]; omega
  rw [h2, Nat.floor_lt (div_nonneg (by linarith [hz.1]) h8.le), div_lt_iff₀ h8, sub_lt_iff_lt_add']

theorem lin_prim {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    prim lin r - prim lin l = (r-l)*(1/2+(l+r)/2) := by
  rw [prim_sub lin_dens.cont]
  have h1 : ∫ x in l..r, lin x = ∫ x in l..r, (1/2+x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hlr] at hx
    simp only [lin, ext_eq (show x ∈ Icc (0:ℝ) 1 from ⟨hl.trans hx.1, hx.2.trans hr⟩), density]
  rw [h1, intervalIntegral.integral_add (by simp) (by simp)]
  simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul]
  ring

/-- The conditional law of an observation in the cell. -/
abbrev cellLaw (u ℓ : ℝ) : Measure ℝ := (densLaw lin)[|Ico u (u+ℓ)]

theorem cell_pos (hu : 0 ≤ u) (hℓ : 0 < ℓ) (hv : u+ℓ ≤ 1) : densLaw lin (Ico u (u+ℓ)) ≠ 0 := by
  have := lin_dens.prob
  intro h
  have h1 := densLaw_Ico lin_dens hu (by linarith : u ≤ u+ℓ) hv
  rw [measureReal_def, h, ENNReal.toReal_zero, lin_prim hu (by linarith) hv] at h1
  have : 0 < (u+ℓ-u)*(1/2+(u+(u+ℓ))/2) := mul_pos (by linarith) (by linarith)
  linarith

/-- Each part has probability about 1/8. -/
theorem part_mass (hu : 0 ≤ u) (hℓ : 0 < ℓ) (hv : u+ℓ ≤ 1) (k : Fin 8) :
    |(cellLaw u ℓ).real (partOf u ℓ ⁻¹' {k}) - 1/8| ≤ ℓ/8 := by
  have := lin_dens.prob
  have hk : ((k:ℕ):ℝ) + 1 ≤ 8 := by exact_mod_cast k.2
  have hk0 : (0:ℝ) ≤ (k:ℕ) := Nat.cast_nonneg _
  have e1 : Ico u (u+ℓ) ∩ partOf u ℓ ⁻¹' {k} =
      Ico (u+(k:ℕ)*(ℓ/8)) (u+((k:ℕ)+1)*(ℓ/8)) := by
    ext z
    have a1 (hz : z ∈ Ico u (u+ℓ)) : partOf u ℓ z = k ↔
        ¬ z < u+(k:ℕ)*(ℓ/8) ∧ z < u+((k:ℕ)+1:ℕ)*(ℓ/8) := by
      rw [← partOf_lt hℓ hz (by omega), ← partOf_lt hℓ hz (by omega), Fin.ext_iff]; omega
    constructor
    · rintro ⟨hz, h1⟩
      have := (a1 hz).mp h1
      push_cast at this
      exact ⟨not_lt.mp this.1, this.2⟩
    · rintro ⟨h1, h2⟩
      have hz : z ∈ Ico u (u+ℓ) := ⟨by nlinarith, by nlinarith⟩
      refine ⟨hz, (a1 hz).mpr ⟨not_lt.mpr h1, ?_⟩⟩
      push_cast; exact h2
  have b1 : u+((k:ℕ)+1)*(ℓ/8) ≤ 1 := by nlinarith
  have b0 : 0 ≤ u+(k:ℕ)*(ℓ/8) := by positivity
  have b2 : u+(k:ℕ)*(ℓ/8) ≤ u+((k:ℕ)+1)*(ℓ/8) := by nlinarith
  rw [measureReal_def, cond_apply measurableSet_Ico, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, e1, densLaw_Ico lin_dens hu (by linarith) hv,
    densLaw_Ico lin_dens b0 b2 b1, lin_prim hu (by linarith) hv, lin_prim b0 b2 b1]
  have c1 : 0 < 1/2+(u+(u+ℓ))/2 := by linarith
  have e2 : ((u+ℓ-u)*(1/2+(u+(u+ℓ))/2))⁻¹*((u+((k:ℕ)+1)*(ℓ/8)-(u+(k:ℕ)*(ℓ/8)))*
      (1/2+(u+(k:ℕ)*(ℓ/8)+(u+((k:ℕ)+1)*(ℓ/8)))/2)) - 1/8 =
      ℓ/8*((2*(k:ℕ)-7)/16/(1/2+(u+(u+ℓ))/2)) := by
    have : u+ℓ-u = ℓ := by ring
    rw [this]
    field_simp
    ring
  rw [e2, abs_mul, abs_of_pos (by positivity : 0 < ℓ/8)]
  refine mul_le_of_le_one_right (by positivity) ?_
  rw [abs_div, abs_of_pos c1, div_le_one c1, abs_le]
  constructor <;> linarith

/-! ### The probability -/

theorem count_eq {S : Finset (Fin n)} {X Z : Fin n → ℝ} (hℓ : 0 < ℓ)
    (hS : ∀ i, i ∈ S ↔ X i ∈ Ico u (u+ℓ)) (hZ : ∀ i, Z i ∈ Ico u (u+ℓ)) {k : ℕ} (hk : k ≤ 8) :
    (cnt (draw n (redraw (Ico u (u+ℓ)) X Z)) u (u+k*(ℓ/8)) : ℝ) =
      partCount S (fun i => partOf u ℓ (Z i)) k := by
  classical
  have hk' : (k:ℝ) ≤ 8 := by exact_mod_cast hk
  rw [cnt_sum, partCount]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [indicator_apply]
  by_cases hi : X i ∈ Ico u (u+ℓ)
  · rw [redraw_of_mem hi]
    simp only [partOf_lt hℓ (hZ i) hk]
    have h2 : Z i ∈ Ico u (u+k*(ℓ/8)) ↔ i ∈ S ∧ Z i < u+k*(ℓ/8) :=
      ⟨fun h => ⟨(hS i).mpr hi, h.2⟩, fun h => ⟨(hZ i).1, h.2⟩⟩
    simp only [h2]
  · rw [redraw_of_notMem hi]
    have h2 : X i ∉ Ico u (u+k*(ℓ/8)) := fun h => hi ⟨h.1, h.2.trans_le (by nlinarith)⟩
    have h3 : ¬ (i ∈ S ∧ (partOf u ℓ (Z i):ℕ) < k) := fun h => hi ((hS i).mp h.1)
    simp only [h2, h3, ite_false]

theorem same_out {X Z : Fin n → ℝ} {v : ℝ} (hZ : ∀ i, Z i ∈ Ico u v) :
    SameOut u v (draw n X) (draw n (redraw (Ico u v) X Z)) := by
  classical
  intro l r hl hr
  have h0 : (cnt (draw n X) l r : ℝ) = cnt (draw n (redraw (Ico u v) X Z)) l r := ?_
  · exact_mod_cast h0
  rw [cnt_sum, cnt_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [indicator_apply, indicator_apply]
  by_cases hi : X i ∈ Ico u v
  · rw [redraw_of_mem hi]
    have key (x y : ℝ) (hx : x ∈ Ico u v) (hy : y ∈ Ico u v) (h : x ∈ Ico l r) : y ∈ Ico l r := by
      refine ⟨?_, ?_⟩
      · by_contra! h1
        exact hl ⟨hy.1.trans_lt h1, h.1.trans_lt hx.2⟩
      · by_contra! h1
        exact hr ⟨hx.1.trans_lt h.2, h1.trans_lt hy.2⟩
    have h2 : X i ∈ Ico l r ↔ Z i ∈ Ico l r := ⟨key _ _ hi (hZ i), key _ _ (hZ i) hi⟩
    simp only [h2]
  · rw [redraw_of_notMem hi]

/-- **The pattern has a probability that is bounded below**, whatever the sample outside is. -/
theorem cell_prob (M : ℝ) : ∃ (p₀ : ℝ) (N₀ : ℕ), 0 < p₀ ∧ 0 < N₀ ∧ ∀ (n : ℕ) (u ℓ A : ℝ), 0 ≤ u →
    0 < ℓ → ℓ ≤ 1/2 → u+ℓ ≤ 1 → n*ℓ^3 ≤ 8 → ∀ X : Fin n → ℝ,
    N₀ ≤ cnt (draw n X) u (u+ℓ) → (cnt (draw n X) u (u+ℓ) : ℝ) ≤ 3*(n*ℓ) →
    A + n*ℓ^2/256 ≤ M*√(cnt (draw n X) u (u+ℓ)) →
    p₀ ≤ (iidLaw (cellLaw u ℓ) n).real {Z |
      SameOut u (u+ℓ) (draw n X) (draw n (redraw (Ico u (u+ℓ)) X Z)) ∧
      Pattern n u ℓ A (draw n (redraw (Ico u (u+ℓ)) X Z))} := by
  classical
  obtain ⟨p₀, N₀, hp, hN, H⟩ := pattern_prob (|M|+4)
  refine ⟨p₀, N₀, hp, hN, fun n u ℓ A hu hℓ hℓ2 hv hnℓ X h1 h2 h3 => ?_⟩
  have := lin_dens.prob
  have hν : IsProbabilityMeasure (cellLaw u ℓ) := cond_isProbabilityMeasure (cell_pos hu hℓ hv)
  let S : Finset (Fin n) := Finset.univ.filter fun i => X i ∈ Ico u (u+ℓ)
  have hS (i) : i ∈ S ↔ X i ∈ Ico u (u+ℓ) := by simp [S]
  have hcard : cnt (draw n X) u (u+ℓ) = S.card := by rw [cnt, countIn_eq]; rfl
  rw [hcard] at h1 h2 h3
  let θ (j : ℕ) : ℝ := if j ∈ ({1, 4, 6} : Finset ℕ) then |M|+4 else
    if j ∈ ({2, 5, 7} : Finset ℕ) then -(|M|+4) else 0
  have hM4 : 0 ≤ |M|+4 := by positivity
  have key := H θ (by simp [θ]) (by simp [θ]) (fun j => by
      simp only [θ]
      split_ifs
      · rw [abs_of_nonneg hM4]
      · rw [abs_neg, abs_of_nonneg hM4]
      · simpa using hM4) n (cellLaw u ℓ) (partOf u ℓ) (partOf_measurable u ℓ) S h1 fun k => by
    have h4 := part_mass hu hℓ hv k
    refine ⟨by linarith [(abs_le.mp h4).1], ?_⟩
    have h5 : ((cellLaw u ℓ).real (partOf u ℓ ⁻¹' {k}) - 1/8)^2 ≤ (ℓ/8)^2 :=
      sq_le_sq' (abs_le.mp h4).1 (abs_le.mp h4).2
    calc (S.card:ℝ)*((cellLaw u ℓ).real (partOf u ℓ ⁻¹' {k}) - 1/8)^2
        ≤ 3*(n*ℓ)*(ℓ/8)^2 := by gcongr
      _ = 3/64*(n*ℓ^3) := by ring
      _ ≤ 1 := by linarith
  refine key.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
  have hin : ∀ᵐ Z ∂iidLaw (cellLaw u ℓ) n, ∀ i, Z i ∈ Ico u (u+ℓ) := ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun _ : Fin n => cellLaw u ℓ) i).quasiMeasurePreserving.ae
      (ae_cond_mem measurableSet_Ico)
  filter_upwards [hin] with Z hZ hZ'
  have h8 := count_eq (k := 8) hℓ hS hZ le_rfl
  have hall : partCount S (fun i => partOf u ℓ (Z i)) 8 = S.card := by
    have : ∀ i, ((partOf u ℓ (Z i) : ℕ) < 8) := fun i => (partOf u ℓ (Z i)).2
    simp [partCount, this]
  have e8 : u+((8:ℕ):ℝ)*(ℓ/8) = u+ℓ := by push_cast; ring
  rw [hall, e8] at h8
  have hR : 0 ≤ √(S.card:ℝ) := Real.sqrt_nonneg _
  have hMR := mul_le_mul_of_nonneg_right (le_abs_self M) hR
  have hy : 0 ≤ n*ℓ^2/256 := by positivity
  refine ⟨same_out hZ, fun k hk => ?_, fun k hk => ?_⟩
  · have hk7 : k ∈ Finset.Icc 1 7 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rw [Finset.mem_Icc]; omega
    have h4 := hZ' k hk7
    rw [count_eq hℓ hS hZ (by have := (Finset.mem_Icc.mp hk7).2; omega), h8]
    have h5 : θ k = |M|+4 := by simp only [θ, ite_eq_left hk]
    rw [h5] at h4
    linarith [(abs_le.mp h4).1]
  · have hk7 : k ∈ Finset.Icc 1 7 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rw [Finset.mem_Icc]; omega
    have h4 := hZ' k hk7
    rw [count_eq hℓ hS hZ (by have := (Finset.mem_Icc.mp hk7).2; omega), h8]
    have h6 : k ∉ ({1, 4, 6} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢; omega
    have h5 : θ k = -(|M|+4) := by simp only [θ, ite_eq_right h6, ite_eq_left hk]
    rw [h5] at h4
    linarith [(abs_le.mp h4).2]

/-- **Promising cells often contain a knot of the near minimizer.** The partition B X is any choice
of a near minimizer such that the event "B X has a knot in the cell" is measurable. -/
theorem promising_bound (M : ℝ) : ∃ (p₀ : ℝ) (N₀ : ℕ), 0 < p₀ ∧ 0 < N₀ ∧
    ∀ (n : ℕ) (u ℓ A s δ : ℝ), 0 < n → 0 ≤ u → 0 < ℓ → ℓ ≤ 1/2 → u+ℓ ≤ 1 → n*ℓ^3 ≤ 8 →
    3*s + 2*δ < n*ℓ^3/600 → ∀ B : (Fin n → ℝ) → Bins, (∀ X, PartOn 0 1 (B X)) →
    (∀ X Q, PartOn 0 1 Q → val s n (draw n X) (B X) ≤ val s n (draw n X) Q + δ) →
    MeasurableSet {X | ¬ NoKnot (B X) u (u+ℓ)} →
    ∃ E, MeasurableSet E ∧ p₀*(iidLaw (densLaw lin) n).real E ≤
        (iidLaw (densLaw lin) n).real {X | ¬ NoKnot (B X) u (u+ℓ)} ∧
      ∀ X, Promising s δ A u (u+ℓ) n (draw n X) → N₀ ≤ cnt (draw n X) u (u+ℓ) →
        (cnt (draw n X) u (u+ℓ) : ℝ) ≤ 3*(n*ℓ) →
        A + n*ℓ^2/256 ≤ M*√(cnt (draw n X) u (u+ℓ)) → X ∈ E := by
  obtain ⟨p₀, N₀, hp, hN, H⟩ := cell_prob M
  refine ⟨p₀, N₀, hp, hN, fun n u ℓ A s δ hn hu hℓ hℓ2 hv hnℓ hs B hB hm hC => ?_⟩
  have := lin_dens.prob
  have h0 := cell_pos hu hℓ hv
  have hν : IsProbabilityMeasure (cellLaw u ℓ) := cond_isProbabilityMeasure h0
  obtain ⟨E, h1, h2, h3⟩ := redraw_bound (n := n) (A := {X | Promising s δ A u (u+ℓ) n (draw n X) ∧
    N₀ ≤ cnt (draw n X) u (u+ℓ) ∧ (cnt (draw n X) u (u+ℓ) : ℝ) ≤ 3*(n*ℓ) ∧
    A + n*ℓ^2/256 ≤ M*√(cnt (draw n X) u (u+ℓ))}) measurableSet_Ico h0 hC hp
    fun X ⟨k1, k2, k3, k4⟩ => by
      refine (H n u ℓ A hu hℓ hℓ2 hv hnℓ X k2 k3 k4).trans (measureReal_mono fun Z hZ => ?_)
      exact (hZ.1.promising k1).knot hZ.2 hn hℓ hs (hB _) (hm _)
  exact ⟨E, h1, h3, fun X a1 a2 a3 a4 => h2 ⟨a1, a2, a3, a4⟩⟩

end OracleCount.Budget
