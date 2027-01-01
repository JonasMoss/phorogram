module

public import MenuSharp.Miss
public import MenuSharp.Argmax
public import PhiFinite.LevelErr
import Mathlib.Tactic

/-! # The mean loss in one window over a level

The level m of a window depends on the outside and on the sum of the steps inside. Given that the
highest point of the window is above the level, and given its place j, the two walks from it have the
law of `two` with a weight of the two ends. So `two_lower` gives `window_mean`: the mean of `miss`
is at least `peakMean` times the probability, for each j away from the ends. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpRisk MeshExcess PhiFinite

variable {a n j : ℕ} {m : (ℕ → ℝ) → ℝ}

/-- The level depends on the outside and on the total inside. -/
def OutLevel (a n : ℕ) (m : (ℕ → ℝ) → ℝ) : Prop := ∀ g g', m (PhiFinite.bend a n g g') = m g

/-- One path with the total x inside. -/
def spike (a : ℕ) (x : ℝ) (l : ℕ) : ℝ := if l = a then x else 0

theorem spike_end (hn : 0 < n) (x : ℝ) :
    MeshExcess.psum (spike a x) (a+n) - MeshExcess.psum (spike a x) a = x := by
  rw [MeshExcess.psum_sub _ (Nat.le_add_right a n)]
  simp only [spike]
  rw [Finset.sum_ite_eq' (Finset.Ico a (a+n)) a, ite_eq_left (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)]

/-- The level of a mixed path. -/
theorem level_mix (hn : 0 < n) (hm : OutLevel a n m) (g o : ℕ → ℝ) :
    m (mix a n g o) = m (mix a n (spike a (MeshExcess.psum (stepsFrom a g) n)) o) := by
  have h1 : PhiFinite.bend a n (mix a n (spike a (MeshExcess.psum (stepsFrom a g) n)) o)
      (stepsFrom a g) = mix a n g o := by
    funext l
    unfold PhiFinite.bend
    by_cases hl : a ≤ l ∧ l < a+n
    · rw [ite_eq_left hl, mix_end, spike_end hn, bridge]
      simp only [PhiFinite.mix, ite_eq_left hl, stepsFrom]
      rw [show a+(l-a) = l by omega]
      simp
    · simp only [ite_eq_right hl, PhiFinite.mix]
  rw [← h1, hm]

/-- The mean over the inside and the outside. -/
theorem mix_mean (a n : ℕ) {F : (ℕ → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ g, F g ∂gaussLaw = ∫⁻ o, ∫⁻ g, F (mix a n g o) ∂gaussLaw ∂gaussLaw := by
  have h1 : Measurable fun q : (ℕ → ℝ) × (ℕ → ℝ) => F (mix a n q.1 q.2) :=
    hF.comp (mix_measurable a n)
  rw [← (mix_fresh a n).lintegral_comp hF, lintegral_prod _ h1.aemeasurable]
  exact swap_mean (F := fun g o => F (mix a n g o)) h1

/-- The top of the window at its highest point. -/
theorem top_ends {s : ℕ → ℝ} (h : Peak n j s) :
    top 0 s n = depL j s j ∧ MeshExcess.psum s n = depL j s j - depR j s (n-j) := by
  have h0 : MeshExcess.psum s 0 = 0 := by simp [MeshExcess.psum]
  constructor
  · rw [depL, Nat.sub_self, h0, sub_zero]
    exact le_antisymm (PhiFinite.top_le h.2) (le_top (h := h.1))
  · rw [depL, depR, Nat.sub_self, h0, show j+(n-j) = n by have := h.1; omega]; ring

/-- The event that the window passes the level with its highest point at j. -/
def Pass (a n j : ℕ) (m : (ℕ → ℝ) → ℝ) : Set (ℕ → ℝ) :=
  {g | m g < top 0 (stepsFrom a g) n ∧ Peak n j (stepsFrom a g)}

theorem pass_measurable (hm : Measurable m) (a n j : ℕ) : MeasurableSet (Pass a n j m) :=
  (measurableSet_lt hm ((top_measurable 0 n).comp (steps_measurable a))).inter
    ((steps_measurable a) (peak_measurable n j))

/-- **The two walks from the highest point of a window**, for a fixed outside o. -/
theorem pass_two (hn : 0 < n) (hj : j ≤ n) (hm : Measurable m) (hO : OutLevel a n m) :
    ∃ w : (ℕ → ℝ) → ℝ → ℝ → ℝ≥0∞, (∀ o, Measurable fun q : ℝ × ℝ => w o q.1 q.2) ∧
      ∀ Φ : (ℕ → ℝ) → (ℕ → ℝ) → ℝ≥0∞, Measurable (fun q : (ℕ → ℝ) × (ℕ → ℝ) => Φ q.1 q.2) →
      (∀ q, Upto' j fun p => Φ p q) → ∀ o, ∫⁻ g, (Pass a n j m).indicator 1 (mix a n g o) *
        Φ (depL j (stepsFrom a g)) (depR j (stepsFrom a g)) ∂gaussLaw =
          two j (n-j) fun p q => w o (p j) (q (n-j)) * Φ p q := by
  classical
  let L (o : ℕ → ℝ) (x : ℝ) : ℝ := m (mix a n (spike a x) o)
  have mL (o : ℕ → ℝ) : Measurable (L o) := by
    refine hm.comp (measurable_pi_iff.2 fun l => ?_)
    unfold PhiFinite.mix spike
    split_ifs
    · exact measurable_id
    · exact measurable_const
    · exact measurable_const
  let w (o : ℕ → ℝ) (x y : ℝ) : ℝ≥0∞ := if L o (x-y) < x then 1 else 0
  have mw (o : ℕ → ℝ) : Measurable fun q : ℝ × ℝ => w o q.1 q.2 :=
    Measurable.ite (measurableSet_lt ((mL o).comp (measurable_fst.sub measurable_snd)) measurable_fst)
      measurable_const measurable_const
  refine ⟨w, mw, fun Φ hΦ u1 o => ?_⟩
  have hF : Measurable fun q : (ℕ → ℝ) × (ℕ → ℝ) => w o (q.1 j) (q.2 (n-j)) * Φ q.1 q.2 := by
    have h1 : Measurable fun q : (ℕ → ℝ) × (ℕ → ℝ) => (q.1 j, q.2 (n-j)) :=
      ((measurable_pi_apply j).comp measurable_fst).prodMk
        ((measurable_pi_apply (n-j)).comp measurable_snd)
    exact ((mw o).comp h1).mul hΦ
  rw [← peak_mean hj hF fun q p p' h => by
    show w o (p j) (q (n-j)) * Φ p q = w o (p' j) (q (n-j)) * Φ p' q
    rw [h j le_rfl, show Φ p q = Φ p' q from u1 q p p' h]]
  have hG : Measurable fun s : ℕ → ℝ => {g : ℕ → ℝ | Peak n j g}.indicator (1 : (ℕ → ℝ) → ℝ≥0∞) s *
      (w o (depL j s j) (depR j s (n-j)) * Φ (depL j s) (depR j s)) :=
    (measurable_one.indicator (peak_measurable n j)).mul
      (hF.comp ((depL_measurable j).prodMk (depR_measurable j)))
  rw [← steps_lint hG a]
  refine lintegral_congr fun g => ?_
  rw [← mul_assoc]
  congr 1
  have e1 : ∀ i ≤ n, MeshExcess.psum (stepsFrom a (mix a n g o)) i = MeshExcess.psum (stepsFrom a g) i := by
    intro i hi
    refine Finset.sum_congr rfl fun l hl => ?_
    have := Finset.mem_range.1 hl
    simp only [stepsFrom, PhiFinite.mix]
    rw [ite_eq_left (by omega)]
  have e2 : Peak n j (stepsFrom a (mix a n g o)) ↔ Peak n j (stepsFrom a g) := by
    unfold Peak
    refine and_congr_right fun h => forall_congr' fun i => forall_congr' fun hi => ?_
    rw [e1 i hi, e1 j h]
  by_cases hP : Peak n j (stepsFrom a g)
  · have hP' := e2.2 hP
    obtain ⟨t1, t2⟩ := top_ends hP
    have t3 := (top_ends hP').1
    have t4 : depL j (stepsFrom a (mix a n g o)) j = depL j (stepsFrom a g) j := by
      rw [depL, depL, e1 j hj, e1 _ (by omega)]
    rw [indicator_of_mem (show stepsFrom a g ∈ {g | Peak n j g} from hP)]
    have t5 : m (mix a n g o) = L o (depL j (stepsFrom a g) j - depR j (stepsFrom a g) (n-j)) := by
      rw [level_mix hn hO, t2]
    by_cases h5 : L o (depL j (stepsFrom a g) j - depR j (stepsFrom a g) (n-j)) <
        depL j (stepsFrom a g) j
    · rw [indicator_of_mem (show mix a n g o ∈ Pass a n j m from ⟨by rw [t5, t3, t4]; exact h5, hP'⟩)]
      simp only [w, Pi.one_apply]; rw [ite_eq_left h5, one_mul]
    · rw [indicator_of_notMem fun h6 : mix a n g o ∈ Pass a n j m => h5 (by
        have := h6.1; rw [t5, t3, t4] at this; exact this)]
      simp only [w]; rw [ite_eq_right h5, mul_zero]
  · rw [indicator_of_notMem (show stepsFrom a g ∉ {g | Peak n j g} from hP), zero_mul,
      indicator_of_notMem fun h6 : mix a n g o ∈ Pass a n j m => hP (e2.1 h6.2)]

theorem steps_const (a : ℕ) (g o : ℕ → ℝ) {i : ℕ} (hi : i ≤ n) :
    MeshExcess.psum (stepsFrom a (PhiFinite.mix a n g o)) i = MeshExcess.psum (stepsFrom a g) i := by
  refine Finset.sum_congr rfl fun l hl => ?_
  have := Finset.mem_range.1 hl
  simp only [stepsFrom, PhiFinite.mix]
  rw [ite_eq_left (by omega)]

variable {k J K m₀ : ℕ} {T : ℝ} {ε : ℝ≥0∞} {B : ℤ → Prop}

/-- What the allowed points near the top of the window at a miss, if the top is at j. -/
def winMiss (k J : ℕ) (T : ℝ) (B : ℤ → Prop) (t : ℤ) (a j : ℕ) (g ν : ℕ → ℝ) : ℝ≥0∞ :=
  miss k J T B t ν (k*(a+j)) (depL j (stepsFrom a g)) (depR j (stepsFrom a g))

theorem winMiss_measurable (k J : ℕ) (T : ℝ) (B : ℤ → Prop) (t : ℤ) (a j : ℕ) :
    Measurable fun q : (ℕ → ℝ) × (ℕ → ℝ) => winMiss k J T B t a j q.1 q.2 := by
  have h1 : Measurable fun q : (ℕ → ℝ) × (ℕ → ℝ) => stepsFrom a q.1 :=
    (steps_measurable a).comp measurable_fst
  have h2 := (depL_measurable j).comp h1
  have h3 := (depR_measurable j).comp h1
  have h4 := measurable_snd.prodMk (h2.prodMk h3)
  have h5 := (miss_measurable k J T B t (k*(a+j))).comp h4
  exact h5

/-- The conclusion of `two_lower` for walks of K steps. -/
def Lower (K m₀ : ℕ) (T : ℝ) (ε : ℝ≥0∞) : Prop :=
  ∀ m m', m₀ ≤ m → m₀ ≤ m' → ∀ (Φ : (ℕ → ℝ) → (ℕ → ℝ) → ℝ≥0∞),
    Measurable (fun q : (ℕ → ℝ) × (ℕ → ℝ) => Φ q.1 q.2) → (∀ p, Upto' K (Φ p)) →
    (∀ q, Upto' K fun p => Φ p q) → (∀ p, Monotone (Φ p)) → (∀ q, Monotone fun p => Φ p q) →
    (∀ p q, Φ p q ≤ ENNReal.ofReal T) → ∀ w : ℝ → ℝ → ℝ≥0∞, Measurable (fun q : ℝ × ℝ => w q.1 q.2) →
      cmean2 K K Φ * two (K+m) (K+m') (fun p q => w (p (K+m)) (q (K+m'))) ≤
        two (K+m) (K+m') (fun p q => w (p (K+m)) (q (K+m')) * Φ p q) +
          2 * ε * two (K+m) (K+m') (fun p q => w (p (K+m)) (q (K+m')))

/-- What a function of the two walks from the top needs. -/
structure Good (J : ℕ) (T : ℝ) (Φ : (ℕ → ℝ) → (ℕ → ℝ) → ℝ≥0∞) : Prop where
  meas : Measurable fun q : (ℕ → ℝ) × (ℕ → ℝ) => Φ q.1 q.2
  congr : ∀ p p' q q' : ℕ → ℝ, (∀ i ≤ J+1, p i = p' i) → (∀ i ≤ J+1, q i = q' i) → Φ p q = Φ p' q'
  mono : ∀ p p' q q' : ℕ → ℝ, p ≤ p' → q ≤ q' → Φ p q ≤ Φ p' q'
  le : ∀ p q, Φ p q ≤ ENNReal.ofReal T

theorem miss_good (hk : 0 < k) (t : ℤ) (ν : ℕ → ℝ) (c : ℕ) : Good J T (miss k J T B t ν c) where
  meas := by
    have h1 : Measurable fun q : (ℕ → ℝ) × (ℕ → ℝ) => (ν, q.1, q.2) := measurable_prodMk_left
    have h2 := (miss_measurable k J T B t c).comp h1
    exact h2
  congr _ _ _ _ h1 h2 := miss_congr h1 h2
  mono _ _ _ _ h1 h2 := miss_mono hk h1 h2
  le p q := miss_le p q

/-- One outside. -/
theorem pass_one {Φ : (ℕ → ℝ) → (ℕ → ℝ) → ℝ≥0∞} (hΦ : Good J T Φ) (hKJ : J+1 ≤ K)
    (H : Lower K m₀ T ε) (hj1 : K + m₀ ≤ j) (hj2 : j + (K + m₀) ≤ n) (hn : 0 < n)
    (hm : Measurable m) (hO : OutLevel a n m) (o : ℕ → ℝ) :
    cmean2 K K Φ * ∫⁻ g, (Pass a n j m).indicator 1 (PhiFinite.mix a n g o) ∂gaussLaw ≤
      ∫⁻ g, (Pass a n j m).indicator 1 (PhiFinite.mix a n g o) *
        Φ (depL j (stepsFrom a g)) (depR j (stepsFrom a g)) ∂gaussLaw +
      2*ε*∫⁻ g, (Pass a n j m).indicator 1 (PhiFinite.mix a n g o) ∂gaussLaw := by
  obtain ⟨w, mw, hw⟩ := pass_two (j := j) hn (by omega) hm hO
  have h1 := hw (fun _ _ => 1) measurable_const (fun _ _ _ _ => rfl) o
  simp only [mul_one] at h1
  have h2 := hw Φ hΦ.meas (fun q p p' h => hΦ.congr _ _ _ _ (fun i hi => h i (by omega))
    fun _ _ => rfl) o
  have a1 : ∀ p, Upto' K (Φ p) := fun p q q' h =>
    hΦ.congr p p q q' (fun _ _ => rfl) fun i hi => h i (hi.trans hKJ)
  have a2 : ∀ q, Upto' K fun p => Φ p q := fun q p p' h =>
    hΦ.congr p p' q q (fun i hi => h i (hi.trans hKJ)) fun _ _ => rfl
  have a3 : ∀ p, Monotone (Φ p) := fun p q q' h => hΦ.mono p p q q' le_rfl h
  have a4 : ∀ q, Monotone fun p => Φ p q := fun q p p' h => hΦ.mono p p' q q h le_rfl
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show K ≤ j by omega)
  obtain ⟨r', hr'⟩ := Nat.exists_eq_add_of_le (show K ≤ n-(K+r) by omega)
  have h3 := H r r' (by omega) (by omega) Φ hΦ.meas a1 a2 a3 a4 hΦ.le (w o) (mw o)
  rw [← hr'] at h3
  rw [h1, h2]
  exact h3

theorem mix_dep (hj : j + (J+1) ≤ n) {Φ : (ℕ → ℝ) → (ℕ → ℝ) → ℝ≥0∞} (hΦ : Good J T Φ)
    (g o : ℕ → ℝ) : Φ (depL j (stepsFrom a (PhiFinite.mix a n g o)))
      (depR j (stepsFrom a (PhiFinite.mix a n g o))) =
        Φ (depL j (stepsFrom a g)) (depR j (stepsFrom a g)) := by
  refine hΦ.congr _ _ _ _ (fun i hi => ?_) fun i hi => ?_
  · rw [depL, depL, steps_const a g o (by omega), steps_const a g o (by omega)]
  · rw [depR, depR, steps_const a g o (by omega), steps_const a g o (by omega)]

/-- The mean over the coarse walk. -/
theorem pass_mean {Φ : (ℕ → ℝ) → (ℕ → ℝ) → ℝ≥0∞} (hΦ : Good J T Φ) (hKJ : J+1 ≤ K)
    (H : Lower K m₀ T ε) (hj1 : K + m₀ ≤ j) (hj2 : j + (K + m₀) ≤ n) (hn : 0 < n)
    (hm : Measurable m) (hO : OutLevel a n m) :
    cmean2 K K Φ * gaussLaw (Pass a n j m) ≤
      ∫⁻ g, (Pass a n j m).indicator 1 g * Φ (depL j (stepsFrom a g)) (depR j (stepsFrom a g)) ∂gaussLaw +
        2*ε*gaussLaw (Pass a n j m) := by
  have mP := pass_measurable hm a n j
  have mI : Measurable ((Pass a n j m).indicator (1 : (ℕ → ℝ) → ℝ≥0∞)) := measurable_one.indicator mP
  have mD : Measurable fun g => Φ (depL j (stepsFrom a g)) (depR j (stepsFrom a g)) :=
    hΦ.meas.comp (((depL_measurable j).comp (steps_measurable a)).prodMk
      ((depR_measurable j).comp (steps_measurable a)))
  have mx := mix_measurable a n
  have m1 : Measurable fun o => ∫⁻ g, (Pass a n j m).indicator (1 : (ℕ → ℝ) → ℝ≥0∞)
      (PhiFinite.mix a n g o) ∂gaussLaw := (mI.comp mx).lintegral_prod_left'
  have m2 : Measurable fun o => ∫⁻ g, (Pass a n j m).indicator (1 : (ℕ → ℝ) → ℝ≥0∞)
      (PhiFinite.mix a n g o) * Φ (depL j (stepsFrom a (PhiFinite.mix a n g o)))
        (depR j (stepsFrom a (PhiFinite.mix a n g o))) ∂gaussLaw := by
    have h1 := (mI.mul mD).comp mx
    exact h1.lintegral_prod_left'
  have e1 : gaussLaw (Pass a n j m) = ∫⁻ o, ∫⁻ g, (Pass a n j m).indicator (1 : (ℕ → ℝ) → ℝ≥0∞)
      (PhiFinite.mix a n g o) ∂gaussLaw ∂gaussLaw := by
    rw [← lintegral_indicator_one mP, mix_mean a n mI]
  have e2 := mix_mean a n (mI.mul mD)
  simp only [Pi.mul_apply] at e2
  rw [e1, e2, ← lintegral_const_mul _ m1, ← lintegral_const_mul _ m1,
    ← lintegral_add_left m2]
  refine lintegral_mono fun o => ?_
  have h1 := pass_one hΦ hKJ H hj1 hj2 hn hm hO o
  simp only [mix_dep (a := a) (n := n) (by omega : j + (J+1) ≤ n) hΦ]
  exact h1

/-- **The mean of what is missed in one window**, for one place j of the top. -/
theorem window_mean (hk : 0 < k) (hKJ : J+1 ≤ K) (H : Lower K m₀ T ε)
    (hj1 : K + m₀ ≤ j) (hj2 : j + (K + m₀) ≤ n) (hm : Measurable m) (hO : OutLevel a n m) (t : ℤ) :
    peakMean k J K T B t * gaussLaw (Pass a n j m) ≤
      ∫⁻ f, (Pass a n j m).indicator 1 (groupSum k f) *
        winMiss k J T B t a j (groupSum k f) (noise k f) ∂gaussLaw + 2*ε*gaussLaw (Pass a n j m) := by
  have hn : 0 < n := by omega
  have mP := pass_measurable hm a n j
  have mI : Measurable ((Pass a n j m).indicator (1 : (ℕ → ℝ) → ℝ≥0∞)) := measurable_one.indicator mP
  have mF : Measurable fun q : (ℕ → ℝ) × (ℕ → ℝ) => (Pass a n j m).indicator (1 : (ℕ → ℝ) → ℝ≥0∞) q.1 *
      winMiss k J T B t a j q.1 q.2 := (mI.comp measurable_fst).mul (winMiss_measurable k J T B t a j)
  have e1 := noise_fresh hk (F := fun g ν => (Pass a n j m).indicator (1 : (ℕ → ℝ) → ℝ≥0∞) g *
    winMiss k J T B t a j g ν) mF
  have mF' : Measurable fun q : (ℕ → ℝ) × (ℕ → ℝ) => (Pass a n j m).indicator (1 : (ℕ → ℝ) → ℝ≥0∞) q.2 *
      winMiss k J T B t a j q.2 (noise k q.1) :=
    mF.comp (measurable_snd.prodMk ((noise_measurable k).comp measurable_fst))
  have m1 : Measurable fun f => ∫⁻ g, (Pass a n j m).indicator (1 : (ℕ → ℝ) → ℝ≥0∞) g *
      winMiss k J T B t a j g (noise k f) ∂gaussLaw := mF'.lintegral_prod_right'
  rw [e1, ← peakAt_eq hk (i := a+j) (by omega), peakAt,
    ← lintegral_mul_const _ (peak_integrand k J K T B t (k*(a+j)))]
  have e2 : 2*ε*gaussLaw (Pass a n j m) = ∫⁻ _f, 2*ε*gaussLaw (Pass a n j m) ∂gaussLaw := by
    rw [lintegral_const, measure_univ, mul_one]
  conv_rhs => rw [e2]
  rw [← lintegral_add_left m1]
  exact lintegral_mono fun f =>
    pass_mean (miss_good hk t (noise k f) (k*(a+j))) hKJ H hj1 hj2 hn hm hO

end OracleCount.MenuSharp
