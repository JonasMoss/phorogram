module
public import HistogramAIC.SmallWidth
public import Penalised.Secant
import Mathlib.Tactic

/-! Sparse samples, ordinary least squares. See oracle/notes/fit-then-count.md
section 6 and oracle/notes/count-optimism.md section 8.
The probability estimates for the point process and the sample remain on paper. -/

open Filter MeasureTheory
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.Clusters

/-- A cut can carry a short bin with s observations. -/
def base (s p : ℝ) := min p (2*p-s^2)

/-- An exceptional cluster offers reward g instead of s². -/
def bonus (s p g : ℝ) := max (g - max p (s^2)) 0

theorem price_eq (s p g : ℝ) :
    base s p - bonus s p g = min p (min (2*p-s^2) (2*p-g)) := by
  unfold base bonus
  simp only [min_def,max_def]
  split_ifs <;> linarith

/-- Adjacent occupied bins from a cluster of at most s+1 observations.
Each count lies in [1,s] since there are at least two such bins. -/
theorem split_reward {ι : Type*} (I : Finset ι) (r : ι → ℝ) {s : ℝ}
    (hs : 2 ≤ s) (hi : 2 ≤ (I.card : ℝ))
    (hr : ∀ i ∈ I, r i ∈ Set.Icc 1 s) (ht : ∑ i ∈ I, r i ≤ s+1) :
    ∑ i ∈ I, (r i)^2 ≤ s^2+1 := by
  have h : ∑ i ∈ I, (r i)^2 ≤ ∑ i ∈ I, ((s+1)*r i-s) := by
    refine Finset.sum_le_sum fun i h => ?_
    obtain ⟨hl,hu⟩ := hr i h
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h
  nlinarith [mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ s+1),
    mul_le_mul_of_nonneg_right hi (by linarith : 0 ≤ s)]

theorem split_price {s p g k : ℝ} (hs : 2 ≤ s) (hp : s^2/2 < p)
    (hk : 2 ≤ k) (hg : g ≤ s^2+1) :
    base s p ≤ p + (p*k-g) := by
  apply (min_le_right _ _).trans
  have hp' : 1 < p := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hk (show 0 ≤ p by linarith)]

/-- An unmarked stretch of length proportional to u. The real optimum
is u equal pieces. b is the common effective price per piece. -/
def stretch (b u k : ℝ) : ℝ := b * u^3 / (2*k^2) + b*k

theorem stretch_gap {b u k : ℝ} (hk : 0 < k) :
    stretch b u k - 3*b*u/2 = b*(k-u)^2*(2*k+u)/(2*k^2) := by
  unfold stretch
  field_simp
  ring

theorem stretch_floor {b u k : ℝ} (hb : 0 ≤ b) (hu : 0 < u) (hk : 0 < k) :
    3*b*u/2 ≤ stretch b u k := by
  rw [← sub_nonneg, stretch_gap hk]
  positivity

theorem stretch_ceil {b u : ℝ} (hb : 0 ≤ b) (hu : 0 < u) :
    stretch b u ⌈u⌉₊ - 3*b*u/2 ≤ 3*b/(2*u) := by
  let k : ℝ := ⌈u⌉₊
  have h : u ≤ k := Nat.le_ceil u
  have h' : k < u+1 := Nat.ceil_lt_add_one hu.le
  have hk : 0 < k := hu.trans_le h
  have ha : (k-u)^2 ≤ 1 := by nlinarith [sq_nonneg (k-u)]
  change stretch b u k - _ ≤ _
  rw [stretch_gap hk]
  calc
    _ ≤ b*1*(3*k)/(2*k^2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left ha hb) (by linarith)
        (by positivity) (by positivity)
    _ = 3*b/(2*k) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

/-- An isolated reward forces a cut, uniformly over the old count k,
as soon as it exceeds the two rounding errors. -/
theorem force_cut {b u v k g : ℝ} (hb : 0 ≤ b) (hu : 0 < u)
    (hv : 0 < v) (hk : 0 < k) (hg : 3*b/(2*u) + 3*b/(2*v) < g) :
    stretch b u ⌈u⌉₊ + stretch b v ⌈v⌉₊ - g < stretch b (u+v) k := by
  linarith [stretch_ceil hb hu,stretch_ceil hb hv,stretch_floor hb (add_pos hu hv) hk]

/-- Lower comparisons at fixed bias tilts and recovery at zero suffice.
Unlike the noncritical case the limiting priced value need not be a power. -/
theorem score_to_bias {H : ℝ → ℝ} {b : ℝ} {B S : ℕ → ℝ}
    (hH : HasDerivAt H b 0) (hs : Tendsto S atTop (𝓝 (H 0)))
    (ht : ∀ q : ℝ, |q| ≤ 1/2 → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, H q - ε ≤ S n + q * B n) :
    Tendsto B atTop (𝓝 b) := by
  let F := fun n q => min (H q) (S n + q * B n)
  have h : ∀ q : ℝ, |q| ≤ 1/2 → Tendsto (fun n => F n q) atTop (𝓝 (H q)) := by
    intro q hq
    refine tendsto_order.mpr ⟨?_,?_⟩
    · intro a ha
      filter_upwards [ht q hq ((H q-a)/2) (by linarith)] with n hn
      exact lt_min ha (by linarith)
    · exact fun a ha => Eventually.of_forall fun n => (min_le_left _ _).trans_lt ha
  have he := hs.sub (h 0 (by norm_num))
  rw [sub_self] at he
  apply Penalised.Local.secant_limit h hH he
  intro n q _
  simp [F]

theorem score_to_risk {H : ℝ → ℝ} {b p x : ℝ} {B S X z : ℕ → ℝ}
    (hH : HasDerivAt H b 0) (hs : Tendsto (fun n => S n + p*z n) atTop (𝓝 (H 0)))
    (hz : Tendsto z atTop (𝓝 x)) (hx : Tendsto X atTop (𝓝 0))
    (ht : ∀ q : ℝ, |q| ≤ 1/2 → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, H q - ε ≤ S n + p*z n + q * B n) :
    Tendsto (fun n => 2*B n - S n + 2*X n) atTop (𝓝 (2*b - (H 0 - p*x))) := by
  have hb := score_to_bias hH hs ht
  have h := hs.sub (hz.const_mul p)
  simp only [add_sub_cancel_right] at h
  simpa using ((hb.const_mul 2).sub h).add (hx.const_mul 2)

/-- The eighth power pays for a large deviation. -/
private theorem pay {x r : ℝ} (hr : 0 < r) (h : r ≤ 4 * |x|) :
    r ≤ 4^8 * x^8 / r^7 := by
  rw [le_div_iff₀ (by positivity), ← pow_succ']
  simpa [mul_pow, ← abs_pow, abs_of_nonneg (by positivity : 0 ≤ x^8)] using pow_le_pow_left₀ hr.le h 8

/-- Uniform approximation is needed only for low mean losses.
Outside them an eighth-moment bound on training errors controls selection.
W allows a separate exception to the deterministic loss bound. -/
theorem selective_bound {ι : Type*} (ρ e D : ι → ℝ) (a j : ι)
    (I : Finset ι) {L U Y C W : ℝ}
    (hc : 0 ≤ C) (hw : 0 ≤ W) (hu : 0 ≤ U) (hy : 0 ≤ Y)
    (hj : ρ j ∈ Set.Icc 0 L)
    (ha : ∀ i, ρ a + e a ≤ ρ i + e i)
    (hlo : ∀ i, ρ i ≤ 2*L → D i ≤ ρ i + U ∧ |e i| ≤ Y)
    (hhi : ∀ i, 2*L < ρ i → i ∈ I ∧ D i ≤ C * ρ i + W)
    (hi : ∀ i ∈ I, 0 < ρ i) :
    D a ≤ ρ j + U + 2*Y + W +
      C * ∑ i ∈ I, 4^8 * ((e i)^8 + (e j)^8) / (ρ i)^7 := by
  let g (i : ι) := 4^8 * ((e i)^8 + (e j)^8) / (ρ i)^7
  have hn : ∀ i ∈ I, 0 ≤ g i := by
    intro i hii
    have := hi i hii
    unfold g
    positivity
  obtain ⟨hp,hq⟩ := hj
  by_cases h : ρ a ≤ 2*L
  · obtain ⟨h₁,h₂⟩ := hlo a h
    have h₃ := (hlo j (by linarith)).2
    apply le_add_of_le_of_nonneg _ (mul_nonneg hc (Finset.sum_nonneg hn))
    linarith [ha j,(abs_le.mp h₂).1,(abs_le.mp h₃).2]
  · obtain ⟨hm,hd⟩ := hhi a (lt_of_not_ge h)
    have hr := hi a hm
    have hb : ρ a ≤ 4*|e a| ∨ ρ a ≤ 4*|e j| := by
      by_contra! hf
      linarith [ha j,neg_le_abs (e a),le_abs_self (e j)]
    have he : ρ a ≤ g a := by
      unfold g
      rcases hb with h|h
      · exact (pay hr h).trans (by gcongr; linarith [show 0 ≤ (e j)^8 by positivity])
      · exact (pay hr h).trans (by gcongr; linarith [show 0 ≤ (e a)^8 by positivity])
    have hh := mul_le_mul_of_nonneg_left (he.trans (Finset.single_le_sum hn hm)) hc
    change D a ≤ ρ j + U + 2*Y + W + C * ∑ i ∈ I, g i
    linarith

/-- No logarithmic loss from the number of candidates. Up to n²
terms are allowed, with the lower envelope saturated at n. -/
theorem count_sum (I : Finset ℕ) {n : ℕ} (hn : 1 ≤ n)
    (hi : I ⊆ Finset.Ico 1 (n^2+1)) (Q : ℕ → ℝ)
    (hq : ∀ i ∈ I, min (i : ℝ) (n : ℝ) ≤ Q i) :
    ∑ i ∈ I, 1 / (Q i)^3 ≤ 3 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  let f := fun i : ℕ => -2 / (i : ℝ)
  have hf (i : ℕ) (h : 1 ≤ i) :
      1/(i : ℝ)^3 ≤ f (i+1) - f i := by
    have h' : (1:ℝ) ≤ i := by exact_mod_cast h
    have h0 : (0:ℝ) < i := by linarith
    simp only [f,Nat.cast_add,Nat.cast_one]
    field_simp
    nlinarith
  have hsum : (∑ i ∈ I, 1 / (Q i)^3) ≤
      ∑ i ∈ Finset.Ico 1 (n^2+1), (f (i+1) - f i + 1/(n:ℝ)^3) := by
    refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset_of_nonneg hi ?_)
    · intro i hii
      have h := (Finset.mem_Ico.mp (hi hii)).1
      have h' : (1:ℝ) ≤ i := by exact_mod_cast h
      have hl := hq i hii
      rcases le_total (i:ℝ) n with hle|hle
      · rw [min_eq_left hle] at hl
        exact (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀
          (by linarith : (0:ℝ) ≤ i) hl 3)).trans
            ((hf i h).trans (le_add_of_nonneg_right (by positivity)))
      · rw [min_eq_right hle] at hl
        exact (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hn0.le hl 3)).trans
          (le_add_of_nonneg_left (le_trans (by positivity) (hf i h)))
    · intro i hii _
      exact add_nonneg (le_trans (by positivity) (hf i (Finset.mem_Ico.mp hii).1)) (by positivity)
  apply hsum.trans
  rw [Finset.sum_add_distrib,Finset.sum_Ico_sub _ (by omega),Finset.sum_const,
    Nat.card_Ico,Nat.add_sub_cancel,nsmul_eq_mul,Nat.cast_pow]
  have hterm : (n:ℝ)^2*(1/(n:ℝ)^3) ≤ 1 := by field_simp; linarith
  have hneg : f (n^2+1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  have he : f 1 = -2 := by norm_num [f]
  linarith

/-- Expected cost of the large-mean-risk term of selective_bound.
hρ is only required on the tail I. The moment constant may absorb
the factor 4^8, the benchmark error and the fixed comparison constants. -/
theorem eighth_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (I : Finset ℕ) {n : ℕ} (hn : 1 ≤ n)
    (hi : I ⊆ Finset.Ico 1 (n^2+1)) {c d K : ℝ} (hc : 0 < c)
    (hd : 0 < d) (hk : 0 ≤ K) (ρ : ℕ → ℝ) (e : Ω → ℕ → ℝ) (j : ℕ)
    (hρ : ∀ i ∈ I, c * min (i:ℝ) (n:ℝ) ≤ d * ρ i)
    (hei : ∀ i ∈ I, Integrable (fun ω => 4^8 * (e ω i ^ 8 + e ω j ^ 8)) μ)
    (he : ∀ i ∈ I, (∫ ω, 4^8 * (e ω i ^ 8 + e ω j ^ 8) ∂μ) ≤ K * ρ i ^ 4 / d^4) :
    (∫ ω, ∑ i ∈ I, 4^8 * (e ω i ^ 8 + e ω j ^ 8) / ρ i ^ 7 ∂μ) ≤
      3*K/(c^3*d) := by
  let Q := fun i => d * ρ i / c
  have hq : ∀ i ∈ I, min (i:ℝ) (n:ℝ) ≤ Q i := by
    intro i hii
    rw [show Q i = d * ρ i / c from rfl,le_div_iff₀ hc,mul_comm]
    exact hρ i hii
  rw [integral_finsetSum I (fun i hii => (hei i hii).div_const (ρ i ^ 7))]
  have hk' : 0 ≤ K/(c^3*d) := by positivity
  calc
    _ ≤ ∑ i ∈ I, (K/(c^3*d))*(1/Q i^3) := by
      refine Finset.sum_le_sum fun i hii => ?_
      have hp : 0 < i := (Finset.mem_Ico.mp (hi hii)).1
      have hn' : 0 < n := hn
      have hr : 0 < ρ i := pos_of_mul_pos_right
        (lt_of_lt_of_le (by positivity) (hρ i hii)) hd.le
      rw [integral_div]
      apply (div_le_div_of_nonneg_right (he i hii) (by positivity : 0 ≤ ρ i ^ 7)).trans
      unfold Q
      exact le_of_eq (by field_simp)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply (mul_le_mul_of_nonneg_left (count_sum I hn hi Q hq) hk').trans
      exact le_of_eq (by ring)

/-- Finite-sample mean bound for the entire growing list. Only the
high-risk counts in I need moment bounds, and only the low-risk counts
need a simultaneous approximation of loss by its mean. Extend the list
outside the feasible range by copies of j if needed. -/
theorem selected_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (I : Finset ℕ) {n : ℕ} (hn : 1 ≤ n)
    (hi : I ⊆ Finset.Ico 1 (n^2+1)) {c d K C L : ℝ} (hc : 0 < c)
    (hd : 0 < d) (hk : 0 ≤ K) (hC : 0 ≤ C)
    (ρ : ℕ → ℝ) (e D : Ω → ℕ → ℝ) (a : Ω → ℕ) (j : ℕ) (U Y W : Ω → ℝ)
    (hj : ρ j ∈ Set.Icc 0 L)
    (hρ : ∀ i ∈ I, c * min (i:ℝ) (n:ℝ) ≤ d * ρ i)
    (hei : ∀ i ∈ I, Integrable (fun ω => 4^8 * (e ω i ^ 8 + e ω j ^ 8)) μ)
    (he : ∀ i ∈ I, (∫ ω, 4^8 * (e ω i ^ 8 + e ω j ^ 8) ∂μ) ≤ K * ρ i ^ 4 / d^4)
    (ha : ∀ᵐ ω ∂μ, ∀ i, ρ (a ω) + e ω (a ω) ≤ ρ i + e ω i)
    (hlo : ∀ᵐ ω ∂μ, ∀ i, ρ i ≤ 2*L → D ω i ≤ ρ i + U ω ∧ |e ω i| ≤ Y ω)
    (hhi : ∀ᵐ ω ∂μ, ∀ i, 2*L < ρ i → i ∈ I ∧ D ω i ≤ C * ρ i + W ω)
    (hnn : ∀ᵐ ω ∂μ, 0 ≤ W ω ∧ 0 ≤ U ω ∧ 0 ≤ Y ω)
    (ia : Integrable (fun ω => D ω (a ω)) μ)
    (iu : Integrable U μ) (iy : Integrable Y μ) (iw : Integrable W μ) :
    (∫ ω, D ω (a ω) ∂μ) ≤ ρ j + (∫ ω, U ω ∂μ) + 2*(∫ ω, Y ω ∂μ) +
      (∫ ω, W ω ∂μ) + C*(3*K/(c^3*d)) := by
  let V := fun ω => ∑ i ∈ I, 4^8 * (e ω i ^ 8 + e ω j ^ 8) / ρ i ^ 7
  have iv : Integrable V μ :=
    integrable_finsetSum I (fun i hii => (hei i hii).div_const (ρ i ^ 7))
  have hpos (i : ℕ) (h : i ∈ I) : 0 < ρ i := by
    have : 0 < i := (Finset.mem_Ico.mp (hi h)).1
    exact pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) (hρ i h)) hd.le
  have hw : ∀ᵐ ω ∂μ, D ω (a ω) ≤ ρ j + U ω + 2*Y ω + W ω + C*V ω := by
    filter_upwards [ha,hlo,hhi,hnn] with ω h₁ h₂ h₃ h₄
    exact selective_bound ρ (e ω) (D ω) (a ω) j I hC h₄.1 h₄.2.1 h₄.2.2 hj h₁ h₂ h₃ hpos
  have ib := (integrable_const (ρ j) (μ := μ)).add iu
  have iy' := iy.const_mul 2
  have hm := integral_mono_ae ia (((ib.add iy').add iw).add (iv.const_mul C)) hw
  rw [integral_add' ((ib.add iy').add iw) (iv.const_mul C),
    integral_add' (ib.add iy') iw,integral_add' ib iy',integral_add' (integrable_const _) iu,
    integral_const,probReal_univ,one_smul,integral_const_mul,integral_const_mul] at hm
  exact hm.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (eighth_tail I hn hi hc hd hk ρ e j hρ hei he) hC) _)

end OracleCount.HistogramAIC.Clusters
