module

public import MenuSharp.Moment
public import PhiFinite.LossSum
import Mathlib.Tactic

/-! # The loss of a long walk, summed over the places of its highest point

A coarse walk of n steps has a maximum. The allowed fine places X have a smaller one. `row` bounds
the mean of the difference by a sum over the place j of the maximum. For j away from both ends the
term is `peakMean`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpRisk MeshExcess PhiFinite

theorem lin_right {k : ℕ} (hk : 0 < k) (g : ℕ → ℝ) (j y : ℕ) :
    lin k (depR j g) y = MeshExcess.psum g j - lin k (MeshExcess.psum g) (k*j+y) := by
  have h1 : (k*j+y)/k = j+y/k := by rw [Nat.mul_add_div hk]
  have h2 : (k*j+y)%k = y%k := Nat.mul_add_mod _ _ _
  rw [lin, lin, h1, h2, depR, depR, add_assoc]; ring

theorem lin_left {k : ℕ} (hk : 0 < k) (g : ℕ → ℝ) {j y : ℕ} (hy : y ≤ k*j) :
    lin k (depL j g) y = MeshExcess.psum g j - lin k (MeshExcess.psum g) (k*j-y) := by
  have hb := Nat.mod_lt y hk
  have hy' := Nat.div_add_mod y k
  have hk0 : (k:ℝ) ≠ 0 := by positivity
  set a := y/k
  set b := y%k
  rcases Nat.eq_zero_or_pos b with h0 | h0
  · have h1 : k*j-y = k*(j-a) := by rw [Nat.mul_sub]; omega
    rw [h1, lin_coarse hk]
    have : lin k (depL j g) y = depL j g a := by
      change (1 - ((b:ℕ):ℝ)/k) * depL j g a + ((b:ℕ):ℝ)/k * depL j g (a+1) = _
      rw [h0]; simp
    rw [this, depL]
  · have h3 : a < j := by
      by_contra h
      have := Nat.mul_le_mul_left k (not_lt.1 h); omega
    obtain ⟨i, rfl⟩ : ∃ i, j = a+1+i := ⟨j-(a+1), by omega⟩
    have h1 : k*(a+1+i)-y = k*i+(k-b) := by
      have : k*(a+1+i) = k*a+k+k*i := by ring
      omega
    have h4 : (k*i+(k-b))/k = i := by rw [Nat.mul_add_div hk, Nat.div_eq_of_lt (by omega), add_zero]
    have h5 : (k*i+(k-b))%k = k-b := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    change (1 - ((b:ℕ):ℝ)/k) * depL (a+1+i) g a + ((b:ℕ):ℝ)/k * depL (a+1+i) g (a+1) = _
    rw [lin, h4, h5, depL, depL, show a+1+i-a = i+1 by omega, show a+1+i-(a+1) = i by omega,
      Nat.cast_sub hb.le]
    field_simp; ring

/-- The greatest value of the fine path on the places X. -/
def best' (k : ℕ) (X : Finset ℕ) (hX : X.Nonempty) (f : ℕ → ℝ) : ℝ :=
  X.sup' hX fun x => (√k)⁻¹ * MeshExcess.psum f x

/-- The loss of the places X. -/
def rowLoss (k n : ℕ) (X : Finset ℕ) (hX : X.Nonempty) (f : ℕ → ℝ) : ℝ :=
  top 0 (groupSum k f) n - best' k X hX f

theorem best'_measurable (k : ℕ) (X : Finset ℕ) (hX : X.Nonempty) : Measurable (best' k X hX) := by
  unfold best'
  have h (s : Finset ℕ) (hs : s.Nonempty) : Measurable fun f : ℕ → ℝ =>
        s.sup' hs fun x => (√(k:ℝ))⁻¹ * MeshExcess.psum f x := by
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a => simpa using (psum_measurable a).const_mul _
      | cons a s h1 hs ih =>
        simp only [Finset.sup'_cons hs]
        exact ((psum_measurable a).const_mul _).max ih
  exact h X hX

theorem rowLoss_measurable (k n : ℕ) (X : Finset ℕ) (hX : X.Nonempty) :
    Measurable (rowLoss k n X hX) :=
  ((top_measurable 0 n).comp (groupSum_measurable k)).sub (best'_measurable k X hX)

theorem peak_top {n j : ℕ} {g : ℕ → ℝ} (h : Peak n j g) : top 0 g n = MeshExcess.psum g j := by
  refine le_antisymm (top_le fun i hi => h.2 i hi) (le_top h.1)

variable {k n j G : ℕ} {B : ℤ → Prop} {z : ℤ} {X : Finset ℕ} {hX : X.Nonempty} {f : ℕ → ℝ}

/-- The loss is at most the depth of any place in X. -/
theorem row_right (hk : 0 < k) (h : Peak n j (groupSum k f)) {y : ℕ} (hy : k*j+y ∈ X) :
    rowLoss k n X hX f ≤ lin k (depR j (groupSum k f)) y - noise k f (k*j+y) := by
  have h1 : (√(k:ℝ))⁻¹ * MeshExcess.psum f (k*j+y) ≤ best' k X hX f :=
    Finset.le_sup' (fun x => (√(k:ℝ))⁻¹ * MeshExcess.psum f x) hy
  rw [fine_eq] at h1
  rw [rowLoss, peak_top h, lin_right hk]; linarith

theorem row_left (hk : 0 < k) (h : Peak n j (groupSum k f)) {y : ℕ} (hyj : y ≤ k*j)
    (hy : k*j-y ∈ X) :
    rowLoss k n X hX f ≤ lin k (depL j (groupSum k f)) y - noise k f (k*j-y) := by
  have h1 : (√(k:ℝ))⁻¹ * MeshExcess.psum f (k*j-y) ≤ best' k X hX f :=
    Finset.le_sup' (fun x => (√(k:ℝ))⁻¹ * MeshExcess.psum f x) hy
  rw [fine_eq] at h1
  rw [rowLoss, peak_top h, lin_left hk _ hyj]; linarith

/-- A mean over the paths with the highest point j, with the noise. -/
theorem peak_noise (hk : 0 < k) (hj : j ≤ n) {F : (ℕ → ℝ) → (ℕ → ℝ) → (ℕ → ℝ) → ℝ≥0∞}
    (hF : Measurable fun x : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) => F x.1 x.2.1 x.2.2)
    (u : ∀ ν q, Upto' j fun p => F ν p q) :
    ∫⁻ f, {g : ℕ → ℝ | Peak n j g}.indicator 1 (groupSum k f) *
      F (noise k f) (depL j (groupSum k f)) (depR j (groupSum k f)) ∂gaussLaw =
        up j * up (n-j) * ∫⁻ f, cmean2 j (n-j) (F (noise k f)) ∂gaussLaw := by
  have h0 : Measurable fun x : (ℕ → ℝ) × (ℕ → ℝ) =>
      {g : ℕ → ℝ | Peak n j g}.indicator (1 : (ℕ → ℝ) → ℝ≥0∞) x.1 *
        F x.2 (depL j x.1) (depR j x.1) := by
    refine ((measurable_one.indicator (peak_measurable n j)).comp measurable_fst).mul ?_
    have h1 : Measurable fun x : (ℕ → ℝ) × (ℕ → ℝ) => (x.2, depL j x.1, depR j x.1) :=
      measurable_snd.prodMk (((depL_measurable j).comp measurable_fst).prodMk
        ((depR_measurable j).comp measurable_fst))
    exact hF.comp h1
  have h := noise_fresh hk (F := fun g ν => {g : ℕ → ℝ | Peak n j g}.indicator 1 g *
    F ν (depL j g) (depR j g)) h0
  rw [h]
  have h2 (ν : ℕ → ℝ) : Measurable fun q : (ℕ → ℝ) × (ℕ → ℝ) => F ν q.1 q.2 :=
    hF.comp measurable_prodMk_left
  have h3 (f : ℕ → ℝ) := peak_mean hj (h2 (noise k f)) (u (noise k f))
  simp only [h3, two_eq _ _ _ (h2 _)]
  refine lintegral_const_mul _ ?_
  exact (cmean2_measurable j (n-j) (Φ := F) hF).comp (noise_measurable k)

theorem cut_num {T x : ℝ} (hT : 0 < T) : ENNReal.ofReal x ≤
    min (ENNReal.ofReal T) (ENNReal.ofReal x) + ENNReal.ofReal x ^ 2 / ENNReal.ofReal T := by
  rcases le_total x T with h | h
  · rw [min_eq_right (ENNReal.ofReal_le_ofReal h)]; exact le_self_add
  · have hx : 0 < x := hT.trans_le h
    refine le_add_left ?_
    rw [ENNReal.le_div_iff_mul_le (.inl (by simpa using hT)) (.inl ENNReal.ofReal_ne_top), sq]
    gcongr

theorem peak_ind_meas (k n j : ℕ) : Measurable fun f =>
    {g : ℕ → ℝ | Peak n j g}.indicator (1 : (ℕ → ℝ) → ℝ≥0∞) (groupSum k f) :=
  (measurable_one.indicator (peak_measurable n j)).comp (groupSum_measurable k)

theorem peak_first (hk : 0 < k) (hj : j ≤ n) :
    ∫⁻ f, {g : ℕ → ℝ | Peak n j g}.indicator 1 (groupSum k f) ∂gaussLaw = up j * up (n-j) := by
  have := peak_noise hk hj (F := fun _ _ _ => 1) measurable_const (fun _ _ _ _ _ => rfl)
  simpa [cmean2, cmean_const] using this

/-- The sum over the peaks of the coarse walk. -/
theorem peak_sum' (hk : 0 < k) (n : ℕ) {F : (ℕ → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ f, F f ∂gaussLaw = ∑ j ∈ Finset.range (n+1),
      ∫⁻ f, {g : ℕ → ℝ | Peak n j g}.indicator 1 (groupSum k f) * F f ∂gaussLaw := by
  have hm (j : ℕ) : Measurable fun f =>
      {g : ℕ → ℝ | Peak n j g}.indicator (1 : (ℕ → ℝ) → ℝ≥0∞) (groupSum k f) * F f :=
    (peak_ind_meas k n j).mul hF
  rw [← lintegral_finsetSum _ fun j _ => hm j]
  refine lintegral_congr_ae ?_
  have h1 : ∀ᵐ g ∂(gaussLaw.map (groupSum k)), ∑ j ∈ Finset.range (n+1),
      {g : ℕ → ℝ | Peak n j g}.indicator (1 : (ℕ → ℝ) → ℝ≥0∞) g = 1 := by
    rw [gaussLaw_group hk]; exact peak_one n
  filter_upwards [ae_of_ae_map (groupSum_measurable k).aemeasurable h1] with f hf
  rw [← Finset.sum_mul, hf, one_mul]

/-- One place j of the maximum, cut off at T. -/
theorem row_term {J K : ℕ} {T : ℝ} {ε : ℝ≥0∞} (hk : 0 < k)
    (hK : J + 1 ≤ K) (H : ∀ a b, K ≤ a → K ≤ b → ∀ (Φ : (ℕ → ℝ) → (ℕ → ℝ) → ℝ≥0∞),
      Measurable (fun q : (ℕ → ℝ) × (ℕ → ℝ) => Φ q.1 q.2) → (∀ p, Upto' (J+1) (Φ p)) →
      (∀ q, Upto' (J+1) fun p => Φ p q) → (∀ p q, Φ p q ≤ ENNReal.ofReal T) →
        cmean2 a b Φ ≤ cmean2 K K Φ + 2 * ε)
    (hXB : ∀ x ≤ k*n, B (z+x) → x ∈ X) (hjn : j ≤ n) :
    ∫⁻ f, {g : ℕ → ℝ | Peak n j g}.indicator 1 (groupSum k f) *
        min (ENNReal.ofReal T) (ENNReal.ofReal (rowLoss k n X hX f)) ∂gaussLaw ≤
      up j * up (n-j) * (if K ≤ j ∧ K ≤ n-j then
        peakMean k J K T B (z+(k*j : ℕ)) + 2*ε else ENNReal.ofReal T) := by
  split_ifs with hKj
  · have mm := miss_measurable k J T B (z+(k*j : ℕ)) (k*j)
    have h1 := peak_noise hk hjn (F := fun ν => miss k J T B (z+(k*j : ℕ)) ν (k*j)) mm
      (fun ν q p p' h => miss_congr (fun i hi => h i (by omega)) fun _ _ => rfl)
    have hJ1 : k*J ≤ k*j := Nat.mul_le_mul_left k (by omega)
    have hJ2 : k*j + k*J ≤ k*n := by rw [← mul_add]; exact Nat.mul_le_mul_left k (by omega)
    calc _ ≤ ∫⁻ f, {g : ℕ → ℝ | Peak n j g}.indicator 1 (groupSum k f) *
          miss k J T B (z+(k*j : ℕ)) (noise k f) (k*j) (depL j (groupSum k f))
            (depR j (groupSum k f)) ∂gaussLaw := by
          refine lintegral_mono fun f => ?_
          by_cases hp : Peak n j (groupSum k f)
          · refine mul_le_mul' le_rfl (le_miss (min_le_left _ _) (fun y hy hB => ?_)
              fun y hy hB => ?_)
            · refine (min_le_right _ _).trans (ENNReal.ofReal_le_ofReal
                (row_left hk hp (hy.trans hJ1) (hXB _ (by omega) ?_)))
              rw [Nat.cast_sub (hy.trans hJ1), ← add_sub_assoc]; exact hB
            · refine (min_le_right _ _).trans (ENNReal.ofReal_le_ofReal
                (row_right hk hp (hXB _ (by omega) ?_)))
              rw [Nat.cast_add, ← add_assoc]; exact hB
          · rw [indicator_of_notMem (show groupSum k f ∉ {g | Peak n j g} from hp)]; simp
      _ = _ := h1
      _ ≤ _ := by
          refine mul_le_mul' le_rfl ?_
          rw [← peakAt_eq hk (show J ≤ j by omega), peakAt,
            ← mul_one (2*ε), ← measure_univ (μ := gaussLaw), ← lintegral_const,
            ← lintegral_add_right _ measurable_const]
          refine lintegral_mono fun f => ?_
          have m1 : Measurable fun q : (ℕ → ℝ) × (ℕ → ℝ) =>
              miss k J T B (z+(k*j : ℕ)) (noise k f) (k*j) q.1 q.2 := by
            have := mm.comp (measurable_prodMk_left (x := noise k f))
            exact this
          refine H j (n-j) hKj.1 hKj.2 _ m1 (fun p q q' h => ?_)
            (fun q p p' h => ?_) miss_le
          · exact miss_congr (fun _ _ => rfl) h
          · exact miss_congr h fun _ _ => rfl
  · rw [← peak_first hk hjn, ← lintegral_mul_const _ (peak_ind_meas k n j)]
    exact lintegral_mono fun f => mul_le_mul' le_rfl (min_le_left _ _)

/-- One place j of the maximum: the second moment. -/
theorem row_square {C : ℝ≥0∞} (hk : 0 < k)
    (hC : ∀ (k y x a : ℕ), 0 < k → y ≤ k*G → G+1 ≤ a →
      ∫⁻ f, cmean a (fun p => ENNReal.ofReal (lin k p y - noise k f x)^2) ∂gaussLaw ≤ C)
    (hn : 2*(G+1) ≤ n) (hXB : ∀ x ≤ k*n, B (z+x) → x ∈ X)
    (hgap : ∀ t : ℤ, ∃ y : ℕ, y ≤ k*G ∧ B (t+y)) (hjn : j ≤ n) :
    ∫⁻ f, {g : ℕ → ℝ | Peak n j g}.indicator 1 (groupSum k f) *
        ENNReal.ofReal (rowLoss k n X hX f)^2 ∂gaussLaw ≤ up j * up (n-j) * C := by
  have ml (y x : ℕ) : Measurable fun q : (ℕ → ℝ) × (ℕ → ℝ) =>
      ENNReal.ofReal (lin k q.2 y - q.1 x)^2 := by
    have h1 : Measurable fun q : (ℕ → ℝ) × (ℕ → ℝ) => lin k q.2 y :=
      (lin_measurable k y).comp measurable_snd
    have h2 : Measurable fun q : (ℕ → ℝ) × (ℕ → ℝ) => q.1 x :=
      (measurable_pi_apply x).comp measurable_fst
    exact (h1.sub h2).ennreal_ofReal.pow_const 2
  rcases le_total (G+1) (n-j) with hG | hG
  · obtain ⟨y, hy, hB⟩ := hgap (z+(k*j : ℕ))
    have hyX : k*j+y ∈ X := by
      refine hXB _ ?_ (by rw [Nat.cast_add, ← add_assoc]; exact hB)
      have : k*j + k*G ≤ k*n := by rw [← mul_add]; exact Nat.mul_le_mul_left k (by omega)
      omega
    have m3 : Measurable fun x : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) =>
        ENNReal.ofReal (lin k x.2.2 y - x.1 (k*j+y))^2 := by
      have h4 : Measurable fun x : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) => (x.1, x.2.2) :=
        measurable_fst.prodMk (measurable_snd.comp measurable_snd)
      have h5 := (ml y (k*j+y)).comp h4
      exact h5
    have h1 := peak_noise hk hjn (F := fun ν _ q => ENNReal.ofReal (lin k q y - ν (k*j+y))^2) m3
      (fun _ _ _ _ _ => rfl)
    simp only [cmean2, cmean_const] at h1
    refine le_trans (lintegral_mono fun f => ?_) (h1.trans_le (mul_le_mul' le_rfl
      (hC k y (k*j+y) (n-j) hk hy hG)))
    by_cases hp : Peak n j (groupSum k f)
    · dsimp only
      gcongr
      exact row_right hk hp hyX
    · rw [indicator_of_notMem (show groupSum k f ∉ {g | Peak n j g} from hp)]; simp
  · have hGj : G+1 ≤ j := by omega
    obtain ⟨y', hy', hB⟩ := hgap (z+(k*j : ℕ)-(k*G : ℕ))
    obtain ⟨y, hy⟩ : ∃ y, y' + y = k*G := ⟨k*G-y', by omega⟩
    have hyj : y ≤ k*j := by
      have : k*G ≤ k*j := Nat.mul_le_mul_left k (by omega)
      omega
    have hyX : k*j-y ∈ X := by
      refine hXB _ ?_ ?_
      · have : k*j ≤ k*n := Nat.mul_le_mul_left k hjn
        omega
      · have e : z + ((k*j-y : ℕ):ℤ) = z+(k*j : ℕ)-(k*G : ℕ)+y' := by omega
        rw [e]; exact hB
    have m3 : Measurable fun x : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) =>
        ENNReal.ofReal (lin k x.2.1 y - x.1 (k*j-y))^2 := by
      have h4 : Measurable fun x : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) => (x.1, x.2.1) :=
        measurable_fst.prodMk (measurable_fst.comp measurable_snd)
      have h5 := (ml y (k*j-y)).comp h4
      exact h5
    have h1 := peak_noise hk hjn (F := fun ν p _ => ENNReal.ofReal (lin k p y - ν (k*j-y))^2) m3
      (fun ν _ p p' h => by
        have := lin_congr (J := G) (fun i hi => h i (by omega)) (show y ≤ k*G by omega)
        simp only [this])
    simp only [cmean2, cmean_const] at h1
    refine le_trans (lintegral_mono fun f => ?_) (h1.trans_le (mul_le_mul' le_rfl
      (hC k y (k*j-y) j hk (by omega) hGj)))
    by_cases hp : Peak n j (groupSum k f)
    · dsimp only
      gcongr
      exact row_left hk hp hyj hyX
    · rw [indicator_of_notMem (show groupSum k f ∉ {g | Peak n j g} from hp)]; simp

/-- **The loss of a row.** -/
theorem row {J K : ℕ} {T : ℝ} {C ε : ℝ≥0∞} (hk : 0 < k) (hT : 0 < T)
    (hC : ∀ (k y x a : ℕ), 0 < k → y ≤ k*G → G+1 ≤ a →
      ∫⁻ f, cmean a (fun p => ENNReal.ofReal (lin k p y - noise k f x)^2) ∂gaussLaw ≤ C)
    (hK : J + 1 ≤ K) (H : ∀ a b, K ≤ a → K ≤ b → ∀ (Φ : (ℕ → ℝ) → (ℕ → ℝ) → ℝ≥0∞),
      Measurable (fun q : (ℕ → ℝ) × (ℕ → ℝ) => Φ q.1 q.2) → (∀ p, Upto' (J+1) (Φ p)) →
      (∀ q, Upto' (J+1) fun p => Φ p q) → (∀ p q, Φ p q ≤ ENNReal.ofReal T) →
        cmean2 a b Φ ≤ cmean2 K K Φ + 2 * ε)
    (hn : 2*(G+1) ≤ n) (hXB : ∀ x ≤ k*n, B (z+x) → x ∈ X)
    (hgap : ∀ t : ℤ, ∃ y : ℕ, y ≤ k*G ∧ B (t+y)) :
    ∫⁻ f, ENNReal.ofReal (rowLoss k n X hX f) ∂gaussLaw ≤
      ∑ j ∈ Finset.range (n+1), up j * up (n-j) * (if K ≤ j ∧ K ≤ n-j then
        peakMean k J K T B (z+(k*j : ℕ)) + 2*ε else ENNReal.ofReal T) + C/ENNReal.ofReal T := by
  have hR' := (rowLoss_measurable k n X hX).ennreal_ofReal
  calc _ ≤ ∫⁻ f, min (ENNReal.ofReal T) (ENNReal.ofReal (rowLoss k n X hX f)) +
        ENNReal.ofReal (rowLoss k n X hX f)^2/ENNReal.ofReal T ∂gaussLaw :=
        lintegral_mono fun f => cut_num hT
    _ = ∫⁻ f, min (ENNReal.ofReal T) (ENNReal.ofReal (rowLoss k n X hX f)) ∂gaussLaw +
        (∫⁻ f, ENNReal.ofReal (rowLoss k n X hX f)^2 ∂gaussLaw)/ENNReal.ofReal T := by
        rw [lintegral_add_left (measurable_const.min hR')]
        congr 1
        simp only [div_eq_mul_inv]
        exact lintegral_mul_const _ (hR'.pow_const 2)
    _ ≤ _ := by
        refine add_le_add ?_ (ENNReal.div_le_div_right ?_ _)
        · rw [peak_sum' hk n (measurable_const.min hR')]
          exact Finset.sum_le_sum fun j hj => row_term hk hK H hXB (by
              have := Finset.mem_range.1 hj; omega)
        · rw [peak_sum' hk n (hR'.pow_const 2)]
          refine (Finset.sum_le_sum fun j hj => row_square hk hC hn hXB hgap (by
            have := Finset.mem_range.1 hj; omega)).trans ?_
          rw [← Finset.sum_mul, peak_total, one_mul]

end OracleCount.MenuSharp
