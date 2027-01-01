module

public import TameBins.CriticalUnifEvents
public import TameBins.CriticalUnifTube
public import TameBins.CriticalUnifContacts
import Mathlib.Tactic

/-!
# The law on [0,1], uniformly for densities close to a smooth one

Proposition A1 of `oracle/notes/contents-proof.md`, given the transport of `TransportGoal`. The
upper bound of the count and the contents come from the fixed density φ, where the transported
partition has small excess. The lower bound of the count compares up-crossings with tube time for
the density g itself, and the tube time is carried to φ.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.LineCount.Unif
open GeneralPilot SharpRisk SharpCount

/-- Small excess is carried over. Here h, o are the losses, and h', o' those after the transport. -/
theorem excess_move {n T M e s h h' o o' : ℝ} (hn : 0 ≤ n) (hT : 0 ≤ T) (he : e ≤ 1) (hs : 0 ≤ s)
    (hse : s*(2*M+1) ≤ e) (h1 : |h' - h| ≤ s*h) (h2 : |o' - o| ≤ s*o) (h3 : n*h ≤ n*o + e*T)
    (h4 : n*o ≤ M*T) : n*h' ≤ n*o' + 2*e*T := by
  have k1 := mul_le_mul_of_nonneg_left (abs_le.mp h1).2 hn
  have k2 := mul_le_mul_of_nonneg_left (abs_le.mp h2).1 hn
  have k3 := mul_le_mul_of_nonneg_left h3 hs
  have k4 := mul_le_mul_of_nonneg_left h4 hs
  have k5 := mul_le_mul_of_nonneg_right hse hT
  have k6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hT) hs
  linarith

/-- Contents from the completion, if there are few contacts. -/
theorem contents_end {n : ℕ} {X : Fin n → ℝ} {B : Bins} {A R : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hB : FreePartition B) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hi : Function.Injective X)
    (h : ∀ C, FreePartition C → (∀ x ∈ Ico (0:ℝ) 1, histogram X C x = histogram X B x) →
      occupied X C = ups X B univ → |(sizeCount X C k : ℝ) - borelMass k*occupied X C| ≤ R)
    (hA : (ups X B univ : ℝ) - occupied X B ≤ A) :
    |(sizeCount X B k : ℝ) - borelMass k*occupied X B| ≤ R + 3*A := by
  obtain ⟨C, hC, hh, hCo, hle, hCs⟩ := exists_completion hB hX hi
  have h6 := h C hC hh hCo
  have h7 := hCs k hk
  have hd : (occupied X C : ℝ) - occupied X B ≤ A := by rw [hCo]; exact hA
  have hd0 : (occupied X B : ℝ) ≤ occupied X C := by exact_mod_cast hle
  have hp1 := mul_le_mul_of_nonneg_right (borelMass_le_one hk) (sub_nonneg.mpr hd0)
  have hp2 := mul_nonneg (borelMass_nonneg k) (sub_nonneg.mpr hd0)
  rw [abs_le] at h6 h7 ⊢
  constructor <;> linarith [h6.1, h6.2, h7.1, h7.2]

/-- The transported sample lies in (0,1) and has no ties. -/
theorem moved {n : ℕ} {S : ℝ → ℝ} {X : Fin n → ℝ} (hS : StrictMonoOn S (Icc 0 1)) (h0 : S 0 = 0)
    (h1 : S 1 = 1) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hi : Function.Injective X) :
    (∀ i, S (X i) ∈ Ioo (0:ℝ) 1) ∧ Function.Injective fun i => S (X i) := by
  have hm (i) := Ioo_subset_Icc_self (hX i)
  refine ⟨fun i => ⟨?_, ?_⟩, fun i j hij => hi (hS.injOn (hm i) (hm j) hij)⟩
  · rw [← h0]; exact hS ⟨le_rfl, zero_le_one⟩ (hm i) (hX i).1
  · rw [← h1]; exact hS (hm i) ⟨zero_le_one, le_rfl⟩ (hX i).2

/-- What is needed from the fixed density φ. All constants come before the densities near φ. -/
structure Fixed (φ : ℝ → ℝ) (θ δ d a e : ℝ) (K n : ℕ) : Prop where
  ups : Ev φ n δ fun X => ∀ B, Excess φ X B (2*e) →
    (ups X B univ : ℝ) ≤ (countC*(∫ x in (0:ℝ)..1, rate φ x) + θ)*cube n^2
  tube : Ev φ n δ fun X => ∀ B, Excess φ X B (2*e) →
    countC*(∫ x in (0:ℝ)..1, rate φ x) - 3*θ ≤ histTube a φ X B (2*d) (1-2*d)/cube n
  borel : Ev φ n δ fun X => ∀ k < K, ∀ B C, Excess φ X B 1 → FreePartition C →
    (∀ x ∈ Ico (0:ℝ) 1, histogram X C x = histogram X B x) →
    occupied X C = SharpCount.ups X B univ →
    |(sizeCount X C (k+1) : ℝ) - borelMass (k+1)*occupied X C| ≤ θ*cube n^2

/-- The choice of d, a and e. -/
theorem exists_fixed {φ : ℝ → ℝ} (h : Smooth01 φ) {θ δ a₀ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (ha₀ : 0 < a₀) (K : ℕ) : ∃ d a e : ℝ, 0 < d ∧ d ≤ 1/8 ∧ 0 < a ∧ a ≤ a₀ ∧ 0 < e ∧ e ≤ 1/2 ∧
      ∀ᶠ n : ℕ in atTop, Fixed φ θ δ d a e K n := by
  have hκ := countC_pos
  obtain ⟨d, hd, hd1, hmid⟩ := rate_middle h (show 0 < θ/countC by positivity)
  have hpos : ∀ x ∈ Icc (2*d) (1-2*d), 0 < φ x := fun x hx =>
    h.pos x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hl : 0 ≤ 2*d := by positivity
  have hlr : 2*d < 1-2*d := by linarith
  have hr : 1-2*d ≤ 1 := by linarith
  have hlim := tubeRate_lim h.h1 hl hlr hr hpos
  obtain ⟨a, ha1, ha, ha2⟩ := ((hlim.eventually_const_lt (sub_lt_self _ hθ)).and
    (Ioc_mem_nhdsGT ha₀)).exists
  obtain ⟨e₁, he₁, k1⟩ := ups_limit h.h1 hθ hδ
  obtain ⟨e₂, he₂, k2⟩ := tube_limit h.h1 ha hl hlr hr hpos hθ hδ
  have k3 := (WHP.ball (Finset.range K) fun k _ =>
    completed_borel (k := k+1) h.h1 (by omega) hθ).mostly hδ
  refine ⟨d, a, min (1/2) (min (e₁/2) (e₂/2)), hd, hd1, ha, ha2, by positivity, min_le_left _ _, ?_⟩
  have m1 : 2*min (1/2) (min (e₁/2) (e₂/2)) ≤ e₁ := by
    linarith [(min_le_right (1/2) (min (e₁/2) (e₂/2))).trans (min_le_left _ _)]
  have m2 : 2*min (1/2) (min (e₁/2) (e₂/2)) ≤ e₂ := by
    linarith [(min_le_right (1/2) (min (e₁/2) (e₂/2))).trans (min_le_right _ _)]
  filter_upwards [k1, k2, k3, eventually_gt_atTop 0] with n k1 k2 k3 hn
  have hT : 0 < cube n := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  obtain ⟨E₁, a1, a2, a3⟩ := k1
  obtain ⟨E₂, b1, b2, b3⟩ := k2
  obtain ⟨E₃, c1, c2, c3⟩ := k3
  refine ⟨⟨E₁, a1, a2, fun X hX B hB => ?_⟩, ⟨E₂, b1, b2, fun X hX B hB => ?_⟩,
    ⟨E₃, c1, c2, fun X hX k hk B C hB hC hh ho => ?_⟩⟩
  · have := (abs_le.mp (a3 X hX B (hB.mono m1))).2
    rw [cube_sq] at this
    change _ - countC*(∫ x in (0:ℝ)..1, rate φ x) ≤ θ at this
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)] at this
    linarith
  · have k4 := (abs_le.mp (b3 X hX B (hB.mono m2))).1
    change -θ ≤ histTube a φ X B (2*d) (1-2*d)/cube n -
      ∫ x in (2*d)..(1-2*d), tubeRate tubeDensity a |deriv φ x| (φ x) at k4
    change countC*(∫ x in (2*d)..(1-2*d), rate φ x) - θ < _ at ha1
    have k5 := mul_le_mul_of_nonneg_left hmid hκ.le
    rw [mul_add, mul_div_cancel₀ _ hκ.ne'] at k5
    linarith
  · have := c3 X hX k (Finset.mem_range.mpr hk) B C hB hC hh ho
    rwa [cube_sq] at this

/-- The choice of the size of the transport. -/
theorem exists_size {M e θ hi a c : ℝ} (hM : 0 ≤ M) (he : 0 < e) (hθ : 0 < θ) (hhi : 1 ≤ hi)
    (ha : 0 < a) (hc : 0 < c) : ∃ s : ℝ, 0 < s ∧ s*(2*M+1) ≤ e ∧
      hi*(4*s/a + 48*hi*s*(M+1)/(a^2*c^2)) ≤ θ/2 := by
  let D := hi*(4/a + 48*hi*(M+1)/(a^2*c^2))
  have hD : 0 < D := by positivity
  refine ⟨min (e/(2*M+1)) (θ/2/D), by positivity, ?_, ?_⟩
  · rw [← le_div_iff₀ (by positivity)]; exact min_le_left _ _
  · have : min (e/(2*M+1)) (θ/2/D) ≤ θ/2/D := min_le_right _ _
    rw [le_div_iff₀ hD] at this
    refine le_trans (le_of_eq ?_) this
    simp only [D]; ring

/-- **Proposition A1**, given the transport. The constants are chosen in the order θ; M; a₀, β; d,
a, e; s; σ, N₀. -/
theorem _root_.OracleCount.LineCount.unit_unif_of (h : TransportGoal) : UnitUnif := by
  intro φ hφ ε δ hε hδ K
  have hκ := countC_pos
  let θ := ε/28
  have hθ : 0 < θ := by positivity
  have hδ' : 0 < δ/8 := by positivity
  obtain ⟨lo, hi, c, σ₁, hlo, hhi, hc, hσ₁, m, b, hm, hb, hnice⟩ := exists_nice hφ
  obtain ⟨M, hM, hleast⟩ := least_unif (hi^2) (δ/8) hδ'
  have hM1 : 0 ≤ M+1 := by positivity
  obtain ⟨a₀, ha₀, htube⟩ := tube_unif (M+1) (δ/8*θ) lo hM1 (by positivity) hlo
  obtain ⟨β₀, hβ₀, n₁, hrob⟩ := robust_unif (M+1) (δ/8*θ) lo hM1 (by positivity) hlo
  obtain ⟨d, a, e, hd, hd1, ha, haa, he, he1, hfix⟩ := exists_fixed hφ hθ hδ' ha₀ K
  obtain ⟨n₂, htube⟩ := htube a ha haa
  obtain ⟨c₁, hc₁, hcon⟩ := contacts_few hc hhi (show 0 < min β₀ (1/2) by positivity)
    ((min_le_right _ _).trans_lt (by norm_num)) hm hb
  obtain ⟨s, hs, hse, hsθ⟩ := exists_size hM he hθ hhi ha hc
  obtain ⟨σ₂, hσ₂, htrans⟩ := h φ hφ s hs
  obtain ⟨σ₃, hσ₃, hrate⟩ := rate_close hφ (show 0 < θ/countC by positivity)
  let Q := 6*m + 2*(M+1) + 2 + 2/c₁
  have hc₁' : 0 ≤ 2/c₁ := by positivity
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hfix.and (hcon.and ((eventually_ge_atTop n₁).and
    ((eventually_ge_atTop n₂).and ((eventually_gt_atTop 0).and
    ((cube_atTop.eventually_ge_atTop 1).and ((cube_atTop.eventually_ge_atTop (1/d)).and
    ((cube_atTop.eventually_ge_atTop (Q/θ)).and
      (cube_atTop.eventually_ge_atTop (hi*(M+1)/a/(θ/2)))))))))))
  refine ⟨d, e, min σ₁ (min σ₂ σ₃), N₀, hd, by linarith, he, by positivity,
    fun g hg hn N hN => ?_⟩
  obtain ⟨hF, hcon, hn₁, hn₂, hN0, t1, t2, t3, t4⟩ := hN₀ N hN
  obtain ⟨hgN, hgb⟩ := hnice g hg (near_mono hn (min_le_left _ _))
  have hgr := hrate g hg (near_mono hn ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨S, hSm, hSmono, -, hS0, hS1, hSx, hSn⟩ :=
    htrans g hg (near_mono hn ((min_le_right _ _).trans (min_le_left _ _)))
  have hone := law_one hg.h1 hφ.h1 hSm fun n => (hSn n).1
  obtain ⟨hmap, hdet⟩ := hSn N
  have hT : 0 < cube N := by linarith
  have hN' : (0:ℝ) < N := by exact_mod_cast hN0
  -- the seven events
  have hE := (ev_regular hg.h1 N).and ((hF.ups.pull hSm hmap).and ((hF.tube.pull hSm hmap).and
    ((hF.borel.pull hSm hmap).and ((Ev.of_bad (hleast g hg.h1 hgN.energy N hN0)).and
    ((ev_tube hg.h1 hgN hlo hN0 hθ (show 0 ≤ 2*d by positivity) (show 2*d ≤ 1-2*d by linarith)
      (by linarith) (fun f g hi l r h1 h2 h3 h4 h5 =>
        htube f g hi l r h1 h2 h3 h4 h5 N hn₂)).and
    (ev_robust hg.h1 hgN hlo hN0 hθ (min_le_left β₀ (1/2)) (fun f g hi h1 h2 =>
        hrob f g hi h1 h2 N hn₁)))))))
  obtain ⟨E, hEm, hEp, hE⟩ := hE
  refine ⟨E, hEm, hEp.trans (by linarith), fun X hX B hB => ?_⟩
  obtain ⟨⟨hXm, hXi⟩, e1, e2, e3, e4, e5, e6⟩ := hE X hX
  obtain ⟨hor, hall⟩ := hdet X hXm
  obtain ⟨hB', hlo', hoc, hsz, hgap⟩ := hall B hB.excess.1
  obtain ⟨hXm', hXi'⟩ := moved hSmono hS0 hS1 hXm hXi
  set X' : Fin N → ℝ := fun i => S (X i)
  set B' := moveBins S B
  -- Step 1: the excess for φ, and the loss for g
  have hex : Excess φ X' B' (2*e) :=
    ⟨hB', excess_move hN'.le hT.le (by linarith) hs.le hse hlo' hor hB.excess.2 e4⟩
  have hL : N*histLoss g X B ≤ (M+1)*cube N := by
    have h1 : N*histLoss g X B ≤ N*oracleLoss g X + e*cube N := hB.excess.2
    have h2 := mul_le_mul_of_nonneg_right (he1.trans (by norm_num : (1/2:ℝ) ≤ 1)) hT.le
    linarith
  have hL2 : cube N^2*histLoss g X B ≤ M+1 := by
    refine le_of_mul_le_mul_left ?_ hT
    calc _ = cube N^3*histLoss g X B := by ring
      _ = N*histLoss g X B := by rw [cube_pow]
      _ ≤ _ := by linarith
  -- Step 2: the upper bound
  have u1 := e1 B' hex
  have u2 : (occupied X B : ℝ) ≤ ups X' B' univ := by
    rw [ups_eq hB' hXm' hXi', hoc]; push_cast
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  -- Step 3: the tube time
  have v1 := e2 B' hex
  have v2 := (abs_le.mp (tube_shift (l := 2*d) (r := 1-2*d) hg.h1 hφ.h1 hgN hhi hc hs.le ha hT
    (cube_pow N).symm hSm (fun x hx => (hSx x hx).1) hone hB.excess.1 hgap (by positivity)
    (by linarith) (by linarith) hL2)).2
  have v3 : hi*(4*s/a + 48*hi*s*(M+1)/(a^2*c^2) + (M+1)/(a*cube N^2)) ≤ θ := by
    have h1 : hi*((M+1)/(a*cube N^2)) ≤ θ/2 := by
      rw [div_le_iff₀ (by positivity)] at t4
      have h2 : cube N ≤ cube N^2 := le_self_pow₀ t1 two_ne_zero
      rw [← mul_div_assoc, ← div_div, div_le_iff₀ (by positivity)]
      nlinarith
    rw [mul_add]; linarith
  have v4 : (countC*(∫ x in (0:ℝ)..1, rate φ x) - 4*θ)*cube N^2 ≤
      cube N*histTube a g X B (2*d) (1-2*d) := by
    have h1 : countC*(∫ x in (0:ℝ)..1, rate φ x) - 4*θ ≤ histTube a g X B (2*d) (1-2*d)/cube N := by
      linarith
    calc _ ≤ histTube a g X B (2*d) (1-2*d)/cube N*cube N^2 := by gcongr
      _ = _ := by field_simp
  have v5 := e5 B hB.excess.1 hL
  -- Step 4: the contacts, and the lower bound
  have w1 := hcon g hg.h1 hgN hgb X B d e hXm hXi hB hd1
    (by rw [div_le_iff₀ hT]; rw [div_le_iff₀ hd] at t2; linarith)
  have w2 := e6 B hB.excess.1 hL
  have w3 : 6*m + 2*((M+1)*cube N) + 2*cube N + 2/c₁ ≤ θ*cube N^2 := by
    rw [div_le_iff₀ hθ] at t3
    have h1 := mul_le_mul_of_nonneg_right t3 hT.le
    have h2 := mul_le_mul_of_nonneg_left t1 (show (0:ℝ) ≤ 6*m + 2/c₁ by positivity)
    simp only [Q] at h1
    linarith
  have w4 : (countC*(∫ x in (0:ℝ)..1, rate φ x) - 8*θ)*cube N^2 ≤ occupied X B := by linarith
  -- the count for g
  have r1 : |countC*(∫ x in (0:ℝ)..1, rate g x) - countC*(∫ x in (0:ℝ)..1, rate φ x)| ≤ θ := by
    rw [← mul_sub, abs_mul, abs_of_pos hκ, ← le_div_iff₀' hκ]; exact hgr
  have r2 := mul_le_mul_of_nonneg_right (abs_le.mp r1).1 (sq_nonneg (cube N))
  have r3 := mul_le_mul_of_nonneg_right (abs_le.mp r1).2 (sq_nonneg (cube N))
  have hεθ : ε*cube N^2 = 28*(θ*cube N^2) := by simp only [θ]; ring
  have hp : 0 < θ*cube N^2 := by positivity
  refine ⟨?_, fun k hk => ?_⟩
  · rw [cube_sq, hεθ, abs_le]
    constructor <;> linarith
  -- Step 5: the contents
  · have := contents_end (k := k+1) (A := 9*(θ*cube N^2)) (by omega) hB' hXm' hXi'
      (fun C hC hh ho => e3 k hk B' C (hex.mono (by linarith)) hC hh ho) (by rw [hoc]; linarith)
    rw [hoc, hsz] at this
    rw [cube_sq, hεθ]
    linarith

end OracleCount.LineCount.Unif
