import StringBins.EdgeEvent
import TautString.Pair
import Mathlib.Tactic

/-! # The probability of an edge near a point

At almost every x with f'(x) ≠ 0 the event that the slopes at x ± ρ₀ n^(-1/3) differ is local
(`edge_localized`), and for small ρ₀ its probability is asymptotically at least
(2G - η) θ(x) 2ρ₀ with θ = (f'²/f)^(1/3) (`edge_prob`). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.StringBins
open TautString GeneralPilot SharpRisk StringShare
open OracleCount.Penalised.Local (Path)

variable {f : ℝ → ℝ} {n : ℕ} {x d ρ₀ r δ c a : ℝ} {lo hi : ℕ → ℝ} {S : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ}

/-- The length scale at x. -/
def len (a d : ℝ) : ℝ := (4*a/|d|^2)^(1/3:ℝ)

theorem len_pos (ha : 0 < a) (hd : d ≠ 0) : 0 < len a d := by
  have : 0 < |d| := abs_pos.2 hd
  unfold len; positivity

theorem side_prob (hf : H1Density f) (hx : x ∈ Ioo (0:ℝ) 1) (hd : HasDerivAt f d x) (hd0 : d ≠ 0)
    (hr : 0 < r) (hrρ : r < ρ₀/len (f x) d) {K : ℕ} (hK : 0 < K) (hrK : r ≤ K) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, motion.real {w | Peaked r w} - δ ≤
      (sampleLaw f n).real {X | Side X x d (width (len (f x) d) K n) (ρ₀/cube n)} := by
  have hpos := pos_of_deriv hf hx hd hd0
  have e : ext f x = f x := ext_eq (Ioo_subset_Icc_self hx)
  have hd' : HasDerivAt (ext f) d x := hd.congr_of_eventuallyEq (ext_near f hx)
  have hθ : 0 < |d| := abs_pos.2 hd0
  have hlam := len_pos hpos hd0
  have hs : |d|^2*len (f x) d^3 = 4*f x := by
    have h3 : len (f x) d^3 = 4*f x/|d|^2 := by
      rw [len, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [h3]; field_simp
  have hρ (n : ℕ) : ρ₀/len (f x) d*(len (f x) d/cube n) = ρ₀/cube n := by field_simp
  simp only [Side]
  rcases hd0.lt_or_gt with hneg | hpos'
  · have hF : Falls (ext f) _ x |d| (len (f x) d) :=
      ⟨hf.dens, hx, by rwa [abs_of_neg hneg, neg_neg], hθ, by rwa [e], hlam, by rw [e]; exact hs⟩
    have h := sample_peak hF hK hr hrK hrρ hδ
    simp only [hρ, hf.law_ext] at h
    simpa only [ite_eq_left hneg] using h
  · have hd2 : HasDerivAt (fun y => ext f (1-y)) (-|d|) (1-x) := by
      rw [abs_of_pos hpos']
      have h4 : HasDerivAt (ext f) d (1-(1-x)) := by rwa [sub_sub_cancel]
      exact h4.comp_const_sub 1 (1-x)
    have hF : Falls (fun y => ext f (1-y)) _ (1-x) |d| (len (f x) d) :=
      ⟨dens_flip hf.dens, ⟨by linarith [hx.2], by linarith [hx.1]⟩, hd2, hθ,
        by simpa only [sub_sub_cancel, e] using hpos, hlam, by simpa only [sub_sub_cancel, e] using hs⟩
    have h := sample_peak hF hK hr hrK hrρ hδ
    simp only [hρ, ← sample_flip hf.dens, hf.law_ext] at h
    simp only [ite_eq_right hpos'.not_gt]; exact h

/-- The slopes at the distance ρ₀ n^(-1/3) on the two sides of x differ. -/
def Edge (S : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ) (ρ₀ : ℝ) (n : ℕ) (x : ℝ) : Set (Fin n → ℝ) :=
  {X | S n X (x-ρ₀/cube n) ≠ S n X (x+ρ₀/cube n)}

/-- What `edge_event` says about the point x. -/
def Seen (f : ℝ → ℝ) (S : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ) (x d : ℝ) : Prop :=
  ∀ ρ₀ : ℝ, 0 < ρ₀ → ∀ η : ℝ, 0 < η → ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K ≥ K₀, ∀ᶠ n : ℕ in atTop,
    (sampleLaw f n).real {X | ¬ (X ∈ Edge S ρ₀ n x ↔ Side X x d (K/cube n) (ρ₀/cube n))} ≤ η

theorem edge_localized (h : Seen f S x d) (hρ : 0 < ρ₀) : Localized f x fun n => Edge S ρ₀ n x := by
  intro η hη
  obtain ⟨K₀, hK₀, h⟩ := h ρ₀ hρ η hη
  refine ⟨max K₀ ρ₀, lt_max_of_lt_left hK₀, fun K hK => ?_⟩
  filter_upwards [h K ((le_max_left _ _).trans hK), eventually_gt_atTop 0] with n h1 hn
  exact ⟨_, side_near (d := d) (div_pos hρ (cube_pos hn))
    (div_le_div_of_nonneg_right ((le_max_right _ _).trans hK) (cube_nonneg n)), h1⟩

theorem edge_peaked (hf : H1Density f) (hx : x ∈ Ioo (0:ℝ) 1) (hd : HasDerivAt f d x) (hd0 : d ≠ 0)
    (h : Seen f S x d) (hρ : 0 < ρ₀) (hr : 0 < r) (hrρ : r < ρ₀/len (f x) d) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, motion.real {w | Peaked r w} - δ ≤ (sampleLaw f n).real (Edge S ρ₀ n x) := by
  have := hf.prob
  have hlam := len_pos (pos_of_deriv hf hx hd hd0) hd0
  obtain ⟨K₀, hK₀, h⟩ := h ρ₀ hρ (δ/2) (by positivity)
  obtain ⟨K, k1, k2, k3⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop r).and
    ((tendsto_natCast_atTop_atTop.atTop_mul_const hlam).eventually_ge_atTop K₀))).exists
  filter_upwards [h _ k3, side_prob hf hx hd hd0 hr hrρ k1 k2 (half_pos hδ)] with n h1 h2
  rw [show (K:ℝ)*len (f x) d/cube n = width (len (f x) d) K n from mul_div_assoc _ _ _] at h1
  have h3 := (measureReal_mono (μ := sampleLaw f n)
    (s₁ := {X | Side X x d (width (len (f x) d) K n) (ρ₀/cube n)})
    (s₂ := Edge S ρ₀ n x ∪ {X | ¬ (X ∈ Edge S ρ₀ n x ↔
      Side X x d (width (len (f x) d) K n) (ρ₀/cube n))}) fun X hX => by
        by_cases hE : X ∈ Edge S ρ₀ n x
        · exact .inl hE
        · exact .inr fun h => hE (h.2 hX)).trans (measureReal_union_le _ _)
  linarith

/-- **The rate of edges at x.** -/
theorem edge_prob (hf : H1Density f) (hx : x ∈ Ioo (0:ℝ) 1) (hd : HasDerivAt f d x) (hd0 : d ≠ 0)
    (h : Seen f S x d) (hc : c < 2*tautG*(|d|^2/f x)^(1/3:ℝ)) : ∀ᶠ ρ₀ in 𝓝[>] (0:ℝ),
      ∀ᶠ n : ℕ in atTop, c*(2*ρ₀) ≤ (sampleLaw f n).real (Edge S ρ₀ n x) := by
  have hpos := pos_of_deriv hf hx hd hd0
  have hθ : 0 < |d| := abs_pos.2 hd0
  have hlam := len_pos hpos hd0
  set lam := len (f x) d
  have e : (|d|^2/f x)^(1/3:ℝ) = (4:ℝ)^(1/3:ℝ)/lam := by
    rw [eq_div_iff hlam.ne', show lam = (4*f x/|d|^2)^(1/3:ℝ) from rfl,
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; field_simp
  rw [e] at hc
  have hc' : c*lam < 2*(4^(1/3:ℝ)*tautG) := by
    have := mul_lt_mul_of_pos_right hc hlam
    rwa [show 2*tautG*(4^(1/3:ℝ)/lam)*lam = 2*(4^(1/3:ℝ)*tautG) by field_simp] at this
  set A := 2*(4^(1/3:ℝ)*tautG)
  obtain ⟨s, hs, hs1, hs0⟩ : ∃ s : ℝ, c*lam < (A-s)*(1-s) - s ∧ s < 1 ∧ 0 < s := by
    have h1 : ContinuousAt (fun s : ℝ => (A-s)*(1-s) - s) 0 := by fun_prop
    have h2 := h1.eventually_const_lt (show c*lam < (A-0)*(1-0) - 0 by linarith)
    exact (((h2.and (eventually_lt_nhds one_pos)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0:ℝ)))).exists.imp fun s h => ⟨h.1.1, h.1.2, h.2⟩
  have ht : Tendsto (fun ρ₀ => (1-s)*(ρ₀/lam)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : Continuous fun ρ₀ => (1-s)*(ρ₀/lam) := by fun_prop
      have := h1.tendsto 0
      rw [zero_div, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ρ₀ h1
      exact mul_pos (sub_pos.2 hs1) (div_pos h1 hlam)
  filter_upwards [ht.eventually (peaked_rate hs0), self_mem_nhdsWithin] with ρ₀ h1 hρ
  have hρ : 0 < ρ₀ := hρ
  have hq : 0 < ρ₀/lam := div_pos hρ hlam
  filter_upwards [edge_peaked hf hx hd hd0 h hρ (mul_pos (sub_pos.2 hs1) hq)
    (by nlinarith : (1-s)*(ρ₀/lam) < ρ₀/lam) (show 0 < 2*s*(ρ₀/lam) by positivity)] with n h2
  have h3 : c*(2*ρ₀) = c*lam*(2*(ρ₀/lam)) := by field_simp
  have h4 := mul_le_mul_of_nonneg_right hs.le (show 0 ≤ 2*(ρ₀/lam) by positivity)
  rw [h3]
  linarith

end OracleCount.StringBins
