module

public import TautString.Majorant
public import TautString.Constant
public import TautString.Motion

/-! # The two sides for the limit process

Let V be a process with continuous paths and the law of the Gaussian model on every mesh, such as
W(t) - t². `side_right`, `side_left`: the probability that V has larger values on (u, u+K] than on
[u-K, u] is `winProb K u`, and one of the two sides wins almost surely (`side_ae`). The proof goes
from the meshes to the paths by uniform continuity and the lemma `gap`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.TautString
open SharpRisk MeshExcess

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {V : ℝ → Ω → ℝ} {F : ℝ → ℝ} {K : ℕ}
  {u η : ℝ}

/-! ### Sets that need not be measurable -/

theorem measure_eventually_le {B : ℕ → Set Ω} {c : ℝ≥0∞} (h : ∀ᶠ l in atTop, P (B l) ≤ c) :
    P {ω | ∀ᶠ l in atTop, ω ∈ B l} ≤ c := by
  have e : {ω | ∀ᶠ l in atTop, ω ∈ B l} = ⋃ N : ℕ, {ω | ∀ l ≥ N, ω ∈ B l} := by
    ext ω; simp only [mem_ofPred_eq, eventually_atTop, mem_iUnion]
  have hm : Monotone fun N : ℕ => {ω | ∀ l ≥ N, ω ∈ B l} := fun M N hMN ω hω l hl =>
    hω l (le_trans hMN hl)
  rw [e, hm.measure_iUnion]
  refine iSup_le fun N => ?_
  obtain ⟨l, h1, h2⟩ := (h.and (eventually_ge_atTop N)).exists
  have h3 : {ω | ∀ l ≥ N, ω ∈ B l} ⊆ B l := fun ω hω => hω l h2
  exact (measure_mono h3).trans h1

theorem cover_null [IsProbabilityMeasure P] {A B : Set Ω} (hAB : A ∪ B = univ)
    (h : P.real A + P.real B ≤ 1) : P (toMeasurable P A ∩ toMeasurable P B) = 0 := by
  have h1 := measureReal_union_add_inter (μ := P) (s := toMeasurable P A)
    (measurableSet_toMeasurable P B)
  have h2 : toMeasurable P A ∪ toMeasurable P B = univ := univ_subset_iff.mp
    (hAB ▸ union_subset_union (subset_toMeasurable P A) (subset_toMeasurable P B))
  rw [h2, probReal_univ, measureReal_def (μ := P) (s := toMeasurable P A),
    measureReal_def (μ := P) (s := toMeasurable P B), measure_toMeasurable, measure_toMeasurable] at h1
  change _ = P.real A + P.real B at h1
  refine (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm ?_ measureReal_nonneg)
  linarith

/-! ### From the meshes to the paths -/

/-- The mesh points. -/
def node (u : ℝ) (K l j : ℕ) : ℝ := u + ((j:ℝ) - (K*l:ℕ))/l

theorem node_close {l : ℕ} (hl : 0 < l) {y : ℝ} (h1 : u - K ≤ y) (h2 : y ≤ u + K) :
    ∃ i ≤ 2*(K*l), node u K l i ≤ y ∧ y < node u K l i + 1/l := by
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have h0 : 0 ≤ (y - (u-K))*l := mul_nonneg (by linarith) hl'.le
  refine ⟨⌊(y - (u-K))*l⌋₊, ?_, ?_, ?_⟩
  · refine Nat.floor_le_of_le ?_
    push_cast; nlinarith
  · have := Nat.floor_le h0
    simp only [node]
    rw [← le_sub_iff_add_le', div_le_iff₀ hl']; push_cast; linarith
  · have := Nat.lt_floor_add_one ((y - (u-K))*l)
    simp only [node]
    rw [add_assoc, ← sub_lt_iff_lt_add', ← add_div, lt_div_iff₀ hl']; push_cast; linarith

theorem node_mono (u : ℝ) (K l : ℕ) : Monotone (node u K l) := fun i j hij => by
  have : (i:ℝ) ≤ j := by exact_mod_cast hij
  simp only [node]; gcongr

theorem node_mid (u : ℝ) (K l : ℕ) : node u K l (K*l) = u := by simp [node]
theorem node_first {l : ℕ} (hl : 0 < l) : node u K l 0 = u - K := by
  have : (0:ℝ) < l := by exact_mod_cast hl
  simp only [node]; push_cast; field_simp; ring
theorem node_last {l : ℕ} (hl : 0 < l) : node u K l (2*(K*l)) = u + K := by
  have : (0:ℝ) < l := by exact_mod_cast hl
  simp only [node]; push_cast; field_simp; ring
theorem node_succ {l : ℕ} (i : ℕ) : node u K l (i+1) = node u K l i + 1/l := by
  simp only [node]; push_cast; ring

theorem steps_small (hF : Continuous F) (u : ℝ) (K : ℕ) (hη : 0 < η) :
    ∀ᶠ l : ℕ in atTop, 0 < l ∧ ∀ y ∈ Icc (u-K) (u+K), ∀ z ∈ Icc (u-K) (u+K),
      |y - z| ≤ 1/l → |F y - F z| < η := by
  have h := isCompact_Icc.uniformContinuousOn_of_continuous (hF.continuousOn (s := Icc (u-K) (u+K)))
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuousOn_iff.mp h η hη
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hδ] with l hl h2
  exact ⟨hl, fun y hy z hz h3 => h1 y hy z hz (h3.trans_lt h2)⟩

/-- If the right side does not win, it does not win clearly on fine meshes. -/
theorem mesh_right (hF : Continuous F) (hη : 0 < η) (h : ¬ RightUp F u K 0) :
    ∀ᶠ l : ℕ in atTop, ¬ Beat η (fun j => F (node u K l j)) (K*l) := by
  filter_upwards [steps_small hF u K hη] with l ⟨hl, h1⟩ ⟨j, hj, h2⟩
  have hK : (0:ℝ) ≤ K := Nat.cast_nonneg K
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  rw [Finset.mem_Ioc] at hj
  have hz : node u K l j ∈ Ioc u (u+K) := by
    refine ⟨?_, (node_mono u K l hj.2).trans_eq (node_last hl)⟩
    have h3 := node_mono u K l (Nat.succ_le_of_lt hj.1)
    rw [Nat.succ_eq_add_one, node_succ, node_mid] at h3
    have : 0 < 1/(l:ℝ) := by positivity
    linarith
  simp only [RightUp, zero_mul, sub_zero, not_exists, not_and, not_forall, not_lt] at h
  obtain ⟨y, hy, h3⟩ := h _ hz
  obtain ⟨i, -, h4, h5⟩ := node_close (u := u) hl hy.1 (by linarith [hy.2])
  have hi : i ≤ K*l := by
    by_contra! hi
    have h6 := node_mono u K l (Nat.succ_le_of_lt hi)
    rw [Nat.succ_eq_add_one, node_succ, node_mid] at h6
    have : 0 < 1/(l:ℝ) := by positivity
    linarith [hy.2]
  have h6 : u - K ≤ node u K l i := (node_first hl).symm.trans_le (node_mono u K l (Nat.zero_le i))
  have h7 := h1 y ⟨hy.1, by linarith [hy.2]⟩ (node u K l i) ⟨h6, by linarith [hy.2]⟩
    (abs_le.mpr ⟨by linarith [show 0 < 1/(l:ℝ) by positivity], by linarith⟩)
  have h8 := h2 i (Finset.mem_range.mpr (by omega))
  linarith [(abs_lt.mp h7).2]

/-- If the left side does not win, the right side nearly wins on fine meshes. -/
theorem mesh_left (hF : Continuous F) (hK : 0 < K) (hη : 0 < η) (h : ¬ LeftUp F u K 0) :
    ∀ᶠ l : ℕ in atTop, BeatEq (-η) (fun j => F (node u K l j)) (K*l) := by
  filter_upwards [steps_small hF u K hη] with l ⟨hl, h1⟩
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have hl1 : 0 < 1/(l:ℝ) := by positivity
  have hm : 0 < K*l := Nat.mul_pos hK hl
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  obtain ⟨i, hi, h2⟩ := Finset.exists_max_image (Finset.range (K*l+1))
    (fun j => F (node u K l j)) ⟨0, by simp⟩
  rw [Finset.mem_range] at hi
  simp only [LeftUp, zero_mul, sub_zero, not_exists, not_and, not_forall, not_lt] at h
  obtain ⟨t, ht, h3⟩ : ∃ t ∈ Icc u (u+K), F (node u K l i) ≤ F t := by
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | hi
    · exact ⟨u, ⟨le_rfl, by linarith⟩, by rw [node_mid]⟩
    · refine (h (node u K l i) ⟨(node_first hl).symm.trans_le (node_mono u K l (Nat.zero_le i)), ?_⟩).imp
        fun t ⟨a, b⟩ => ⟨a, b⟩
      have h4 := node_mono u K l (Nat.succ_le_of_lt hi)
      rw [Nat.succ_eq_add_one, node_succ, node_mid] at h4
      linarith
  obtain ⟨j, hj, h4, h5⟩ := node_close (u := u) (K := K) hl (by linarith [ht.1]) ht.2
  have key : ∃ q ∈ Finset.Ioc (K*l) (2*(K*l)), |t - node u K l q| ≤ 1/l := by
    rcases lt_or_ge (K*l) j with h6 | h6
    · exact ⟨j, Finset.mem_Ioc.mpr ⟨h6, hj⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · refine ⟨K*l+1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
      have h7 := node_mono u K l h6
      rw [node_mid] at h7
      rw [node_succ, node_mid, abs_le]
      constructor <;> linarith [ht.1]
  obtain ⟨q, hq, h6⟩ := key
  have hq' := Finset.mem_Ioc.mp hq
  refine ⟨q, hq, fun r hr => ?_⟩
  have h7 := h1 t ⟨by linarith [ht.1], ht.2⟩ (node u K l q)
    ⟨(node_first hl).symm.trans_le (node_mono u K l (Nat.zero_le q)),
      (node_mono u K l hq'.2).trans_eq (node_last hl)⟩ h6
  have h8 : F (node u K l r) ≤ F (node u K l i) := h2 r hr
  change F (node u K l r) + -η ≤ F (node u K l q)
  linarith [(abs_lt.mp h7).2]

/-! ### The probabilities -/

theorem beat_shift {m : ℕ} (t : ℝ) {Y Y' : ℕ → ℝ} {c : ℝ} (h : ∀ j ≤ 2*m, Y j = Y' j + c) :
    (Beat t Y m ↔ Beat t Y' m) ∧ (BeatEq t Y m ↔ BeatEq t Y' m) := by
  constructor <;>
  · refine exists_congr fun j => and_congr_right fun hj => forall₂_congr fun i hi => ?_
    rw [Finset.mem_Ioc] at hj
    rw [Finset.mem_range] at hi
    rw [h i (by omega), h j hj.2]
    constructor <;> intro h <;> linarith

/-- **The probabilities of the two sides.** -/
theorem side_prob [IsProbabilityMeasure P] (hV : Peak V P) (hK : 0 < K) (u : ℝ) :
    P.real {ω | ¬ RightUp (V · ω) u K 0} ≤ 1 - winProb K u ∧
      P.real {ω | ¬ LeftUp (V · ω) u K 0} ≤ winProb K u := by
  have hw := win_mem hK u
  have main {ε : ℝ} (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧ ∀ᶠ l : ℕ in atTop,
      P {ω | ¬ Beat η (fun j => V (node u K l j) ω) (K*l)} ≤
        ENNReal.ofReal (1 - winProb K u + 2*ε) ∧
      P {ω | BeatEq (-η) (fun j => V (node u K l j) ω) (K*l)} ≤
        ENNReal.ofReal (winProb K u + 2*ε) := by
    obtain ⟨η, hη, h1⟩ := gap hK u hε
    refine ⟨η, hη, ?_⟩
    filter_upwards [h1, Metric.tendsto_nhds.mp (win_tendsto hK u) ε hε, eventually_gt_atTop 0]
      with l h2 h3 hl
    rw [Real.dist_eq, abs_lt] at h3
    have hh := fun j => hill_measurable (K*l) l u j
    set A := {g | BeatEq (-η) (hill (K*l) l u g) (K*l) ∧ ¬ Beat η (hill (K*l) l u g) (K*l)}
    have h2 : gaussLaw.real A ≤ ε := h2.1
    have hB : MeasurableSet {g | Beat 0 (hill (K*l) l u g) (K*l)} := beat_measurable hh 0 _
    constructor
    · have e := hV.grid u (K*l) l hl (fun Y => ¬ Beat η Y (K*l)) (beat_measurable hh η _).compl
        fun Y Y' c h => not_congr (beat_shift η h).1
      refine e.trans_le ?_
      rw [← ofReal_measureReal]
      refine ENNReal.ofReal_le_ofReal ?_
      have h4 : gaussLaw.real {g | Beat 0 (hill (K*l) l u g) (K*l)}ᶜ = 1 - cross K l u :=
        probReal_compl_eq_one_sub hB
      refine (measureReal_mono fun g hg => ?_).trans
        ((measureReal_union_le {g | Beat 0 (hill (K*l) l u g) (K*l)}ᶜ A).trans (by linarith [h3.1]))
      by_cases h5 : Beat 0 (hill (K*l) l u g) (K*l)
      · refine .inr ⟨?_, hg⟩
        obtain ⟨j, hj, h6⟩ := h5.eq
        exact ⟨j, hj, fun i hi => by linarith [h6 i hi]⟩
      · exact .inl h5
    · have e := hV.grid u (K*l) l hl (fun Y => BeatEq (-η) Y (K*l)) (beatEq_measurable hh (-η) _)
        fun Y Y' c h => (beat_shift (-η) h).2
      refine e.trans_le ?_
      rw [← ofReal_measureReal]
      refine ENNReal.ofReal_le_ofReal ?_
      refine (measureReal_mono fun g hg => ?_).trans
        ((measureReal_union_le {g | Beat 0 (hill (K*l) l u g) (K*l)} A).trans
          (by change cross K l u + _ ≤ _; linarith [h3.2]))
      by_cases h5 : Beat 0 (hill (K*l) l u g) (K*l)
      · exact .inl h5
      · exact .inr ⟨hg, fun h6 => h5 (h6.anti hη.le)⟩
  constructor <;> refine le_of_forall_pos_le_add fun ε hε => ?_ <;>
    obtain ⟨η, hη, h1⟩ := main (half_pos hε) <;> rw [mul_div_cancel₀ _ two_ne_zero] at h1
  · refine ENNReal.toReal_le_of_le_ofReal (by linarith [hw.2]) (le_trans (measure_mono_ae ?_)
      (measure_eventually_le (h1.mono fun l h => h.1)))
    filter_upwards [hV.cont] with ω h2 h3
    exact mesh_right h2 hη h3
  · refine ENNReal.toReal_le_of_le_ofReal (by linarith [hw.1]) (le_trans (measure_mono_ae ?_)
      (measure_eventually_le (h1.mono fun l h => h.2)))
    filter_upwards [hV.cont] with ω h2 h3
    exact mesh_left h2 hK hη h3

theorem right_or_left : ¬ (RightUp F u K 0 ∧ LeftUp F u K 0) := by
  rintro ⟨⟨z, hz, h1⟩, y, hy, h2⟩
  exact lt_asymm (h1 y ⟨hy.1, hy.2.le⟩) (h2 z ⟨hz.1.le, hz.2⟩)

/-- Almost surely one of the sides wins. -/
theorem side_ae [IsProbabilityMeasure P] (hV : Peak V P) (hK : 0 < K) (u : ℝ) :
    ∀ᵐ ω ∂P, RightUp (V · ω) u K 0 ∨ LeftUp (V · ω) u K 0 := by
  obtain ⟨h1, h2⟩ := side_prob hV hK u
  have h3 := cover_null (P := P) (A := {ω | ¬ RightUp (V · ω) u K 0})
    (B := {ω | ¬ LeftUp (V · ω) u K 0})
    (eq_univ_of_forall fun ω => not_and_or.mp right_or_left) (by linarith)
  refine measure_mono_null (fun ω hω => ?_) h3
  have h4 := not_or.mp hω
  exact ⟨subset_toMeasurable _ _ h4.1, subset_toMeasurable _ _ h4.2⟩

end OracleCount.TautString
