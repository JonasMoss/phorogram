module

public import RegularSecond.Split.LensBump

/-! # The response of one derivative to a fixed-origin histogram

At most one edge can hit the support of the primitive. If an edge hits
its flat part, the two adjacent cells give the full response. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Split.Focus
open LineValues

variable {θ θ₁ θ₂ : ℝ → ℝ} {C D L b h : ℝ} {N : ℕ} {k j : ℤ}

def spot (L : ℝ) (N : ℕ) (h : ℝ) (k : ℤ) := coord L N (k*h)

def power (θ : ℝ → ℝ) (L : ℝ) (N : ℕ) (h : ℝ) :=
  ∑' k : ℤ, θ (spot L N h k)^2

theorem unique (hL : 4 ≤ L) (hw : Win N h)
    (hk : |spot L N h k| ≤ 1) (hj : |spot L N h j| ≤ 1) : k = j := by
  have he : spot L N h k - spot L N h j = (k-j:ℝ)*(L*(N*h)) := by
    unfold spot coord; ring
  have hg : 3 ≤ L*(N*h) := by nlinarith [hw.bounds.2.2.2.1]
  have ht := abs_sub_le (spot L N h k) 0 (spot L N h j)
  rw [sub_zero,zero_sub,abs_neg,he,abs_mul,abs_of_pos (by linarith : 0 < L*(N*h))] at ht
  by_contra hc
  have : (1:ℝ) ≤ |(k:ℝ)-j| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hc)
  nlinarith

theorem hit (P : Prof C (fun _ => 8) θ θ₁ θ₂) (hL : 4 ≤ L) (hw : Win N h)
    (hk : |spot L N h k| ≤ 1) : power θ L N h = θ (spot L N h k)^2 := by
  refine tsum_eq_single k fun j hj => ?_
  have : 1 < |spot L N h j| := not_le.mp fun hc => hj (unique hL hw hc hk)
  simp [P.z _ this.le]

theorem miss (P : Prof C (fun _ => 8) θ θ₁ θ₂)
    (hz : ∀ k, 1 < |spot L N h k|) : power θ L N h = 0 := by
  have : ∀ k, θ (spot L N h k) = 0 := fun k => P.z _ (hz k).le
  simp [power,this]

theorem cap (P : Prof C (fun _ => 8) θ θ₁ θ₂) (hL : 4 ≤ L)
    (hw : Win N h) : power θ L N h ≤ 8 := by
  by_cases hx : ∃ k, |spot L N h k| ≤ 1
  · obtain ⟨k,hk⟩ := hx
    rw [hit P hL hw hk]
    exact P.le hk (by norm_num)
  · push Not at hx
    rw [miss P hx]; norm_num

theorem response (P : Prof C (fun _ => 8) θ θ₁ θ₂) (hL : 4 ≤ L)
    (hN : (0:ℝ) < N) (hb : b^2 = D*LineValues.scale N/(16*N)) (hw : Win N h) :
    proj (packet (b*(L*N)) L N θ₁) h 0 =
      D*LineValues.scale N*(1/h/N)/8 * power θ L N h := by
  let φ := packet b L N θ
  let r := packet (b*(L*N)) L N θ₁
  have hd : ∀ x, HasDerivAt φ (r x) x := packet_deriv P.d1 b L N
  have hr : Continuous r := continuous_iff_continuousAt.mpr fun x =>
    (packet_deriv P.d2 (b*(L*N)) L N x).continuousAt
  have hfar (x : ℝ) (hx : 1+1/(N:ℝ) < |x|) : φ x = 0 :=
    packet_zero hL hN (fun w h => P.z w h.le) b (far hN x hx)
  have eq := bias_deriv (a := 0) hw.1 hd hr (R := 1+1/(N:ℝ)) fun x hx =>
    packet_zero hL hN (fun w h => (P.z1 w h).1) _ (far hN x hx)
  have hsum : Summable fun k : ℤ => φ (0+k*h)^2 := summable_edges hw.1 0
    (F := fun x => φ x^2) (R := 1+1/(N:ℝ)) fun x hx => by simp [hfar x hx]
  have hn (k : ℤ) (hk : φ (0+k*h) ≠ 0) : |spot L N h k| ≤ 1 := by
    by_contra! hc
    have := P.z _ hc.le
    unfold spot at this
    exact hk (by simp [φ,packet,this])
  have he := tsum_diff_sq (t := fun k : ℤ => φ (0+k*h)) hsum fun k => by
    by_contra hc
    have := unique hL hw (hn k (left_ne_zero_of_mul hc)) (hn (k+1) (right_ne_zero_of_mul hc))
    omega
  push_cast at he
  have hp : ∑' k : ℤ, φ (0+k*h)^2 = b^2 * power θ L N h := by
    rw [power,← tsum_mul_left]
    simp [φ,packet,spot,mul_pow]
  rw [he,hp] at eq
  change proj r h 0 = _
  unfold proj
  rw [eq,hb]
  have hh := hw.1
  field_simp
  ring

end OracleCount.RegularSecond.Split.Focus
