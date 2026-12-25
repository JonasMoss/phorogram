module

public import TameBins.FewCount
public import TameBins.FewMain
public import TameBins.FewFlat
public import TameBins.FewNear
public import TameBins.NearEvents
import Mathlib.Tactic

/-!
# Few bins where f is constant

`flat_goal`: the number of bins on an interval where f is constant is o(n^(2/3)). A window a little
smaller than the interval is rescaled to [0,1], where the density is uniform. The two short ends
have few bins by `few_goal`.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Few
open OracleCount (tailLaw meets ext SubSample)
open OracleCount.LineCount
open OracleCount.SharpCount (cube cube_pow cube_sq cube_atTop)
variable {f : ℝ → ℝ} {D : Set ℝ} {a b c u w q ε δ e : ℝ}

/-- The count in a window, given the event for the observations in it. -/
theorem flat_count {n N : ℕ} {X : Fin n → ℝ} {Y : Fin N → ℝ} (hD : D.OrdConnected) (hf : Density f)
    (hW : Win f u w q) (h1 : ∀ x ∈ Icc (0:ℝ) 1, unitFun f u w q x = 1) (hS : SubSample X Y u w)
    (hn : 0 < n) (hN : 0 < N) (hNn : N ≤ n) (hε : 0 < ε) (hδ : 0 < δ) (hnq : 8/δ ≤ n*q)
    (hc : ((N:ℝ) - n*q)^2 ≤ 2*(n*q)/δ) (heN : 24/δ + 1 ≤ e*cube N)
    (hY : FlatEvent (unitFun f u w q) ε e N Y) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ B, NearD D f X τ B →
      (meets X B (Ico u (u+w)) : ℝ) ≤ ε*(n:ℝ)^(2/3:ℝ) := by
  have hw := hW.hw
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hq : 0 < n*q := mul_pos hn' hW.hq
  have hNq : n*q ≤ 2*N := by
    by_contra! hlt
    have h2 : (n*q/2)^2 < ((N:ℝ) - n*q)^2 := by nlinarith
    have h3 : 2*(n*q)/δ = 8/δ*(n*q)/4 := by ring
    rw [h3] at hc
    nlinarith
  have hmono : ε*cube N^2 ≤ ε*(n:ℝ)^(2/3:ℝ) := by
    rw [← cube_sq]; gcongr
  obtain ⟨d, W, S, hd, hd2, g1, g2, g3, g4⟩ := hY
  refine ⟨N/(2*n^2*w), by positivity, fun B hB => le_trans ?_ hmono⟩
  rcases count_split hB hD hf hW hS hn hN hd hd2 g1 g2 with h2 | ⟨P, hP, h2, h3⟩
  · exact h2.trans g3
  · refine h2.trans (g4 P hP (h3.trans ?_))
    have e1 : (∫ x in (0:ℝ)..1, ext (unitFun f u w q) x^2) = 1 := by simp [ext_one h1]
    have e2 : N*(6*(q*n/N-1)^2*1 + 2*((n/N:ℝ)^2*w*(N/(2*n^2*w)))) =
        6*((N:ℝ) - n*q)^2/N + 1 := by field_simp; ring
    rw [e1, e2]
    have h4 : 6*((N:ℝ) - n*q)^2/N ≤ 24/δ := by
      rw [div_le_iff₀ hN']
      calc 6*((N:ℝ) - n*q)^2 ≤ 6*(2*(n*q)/δ) := by gcongr
        _ ≤ 6*(2*(2*N)/δ) := by gcongr
        _ = _ := by ring
    linarith

/-- The window. -/
theorem flat_window (hf : Density f) (hD : IsDomain f D) (hW : Win f u w q)
    (h1 : ∀ x ∈ Icc (0:ℝ) 1, unitFun f u w q x = 1) (hε : 0 < ε) (hδ : 0 < δ) :
    LMostly f δ fun n X => ∃ τ : ℝ, 0 < τ ∧ ∀ B, NearD D f X τ B →
      (meets X B (Ico u (u+w)) : ℝ) ≤ ε*(n:ℝ)^(2/3:ℝ) := by
  have h5 : 0 < δ/5 := by positivity
  obtain ⟨e, he, hY⟩ := flat_events hW.h1 h1 hε h5
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((cube_atTop.eventually_ge_atTop
    ((24/(δ/5)+1)/e)).and (eventually_gt_atTop 0))
  refine (((win_transfer hW hf h5 hY h5.le).and (win_count hW hf h5) (by positivity) h5.le).and
    (win_count_large hW hf h5 N₀) (by positivity) h5.le).transfer (by linarith) ?_
  have hlim : Tendsto (fun n : ℕ => (n:ℝ)*q) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hW.hq
  filter_upwards [hlim.eventually_ge_atTop (8/(δ/5)), eventually_gt_atTop 0] with n hn hn0 X
    ⟨⟨g1, g2⟩, g3⟩
  obtain ⟨h6, h7⟩ := hN₀ _ g3
  rw [div_le_iff₀ he, mul_comm] at h6
  exact flat_count hD.interval hf hW h1 (OracleCount.sub_subSample X u hW.hw) hn0 h7
    ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n)) hε h5 hn g2 h6 g1

/-- A flat interval is a monotone piece. -/
theorem flat_mono (hc : 0 < c) (h : ∀ x ∈ Ioo a b, f x = c) : MonoPiece f a b :=
  ⟨fun x hx => by rw [h x hx]; exact hc, contDiffOn_const.congr h,
    .inl fun x hx y hy _ => by rw [h x hx, h y hy]⟩

/-- **Part C.** -/
theorem _root_.TameBins.flat_goal : FlatGoal := by
  obtain ⟨C, hC, hfew⟩ := few_goal
  intro f D hf hD a b c hab hc h ε hε
  refine mostly_of_all fun δ hδ => ?_
  -- the length κ of the ends
  let y := δ/3*(ε/3)/C
  have hy : 0 < y := by positivity
  let κ := min ((b-a)/2) (y^(3/2:ℝ)/c)
  have hκ : 0 < κ := lt_min (by linarith) (by positivity)
  have hκ1 : κ ≤ (b-a)/2 := min_le_left _ _
  have hκ2 : κ*c ≤ y^(3/2:ℝ) := (le_div_iff₀ hc).mp (min_le_right _ _)
  have hκ3 : C*(κ*c)^(2/3:ℝ) ≤ δ/3*(ε/3) := by
    have h2 : (κ*c)^(2/3:ℝ) ≤ y := by
      refine (Real.rpow_le_rpow (by positivity) hκ2 (by norm_num)).trans_eq ?_
      rw [← Real.rpow_mul hy.le]; norm_num
    calc C*(κ*c)^(2/3:ℝ) ≤ C*y := by gcongr
      _ = _ := by simp only [y]; field_simp
  have hend (α β : ℝ) (hαβ : β - α = κ) (hs : Ioo α β ⊆ Ioo a b) :
      LMostly f (δ/3) fun n X => ∃ τ : ℝ, 0 < τ ∧ ∀ B, NearD D f X τ B →
        (meets X B (Ioo α β) : ℝ) ≤ ε/3*(n:ℝ)^(2/3:ℝ) := by
    refine mostly_of_meetD hf hD (c := fun n => C*(n*((β-α)*c))^(2/3:ℝ)) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    refine ⟨hfew f D hf hD α β c (by linarith) (monoPiece_mono (flat_mono hc h) hs)
      (fun x hx => (h x (hs hx)).le) n, by positivity, ?_⟩
    rw [hαβ, Real.mul_rpow hn'.le (by positivity)]
    calc C*((n:ℝ)^(2/3:ℝ)*(κ*c)^(2/3:ℝ)) = C*(κ*c)^(2/3:ℝ)*(n:ℝ)^(2/3:ℝ) := by ring
      _ ≤ δ/3*(ε/3)*(n:ℝ)^(2/3:ℝ) := by gcongr
      _ = _ := by ring
  -- the window
  set u := a + κ/2 with hu
  set w := b - a - κ with hwd
  have hw : 0 < w := by linarith
  have hin : ∀ x ∈ Icc u (u+w), f x = c := fun x hx => h x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hW := win_of_smooth hf (flat_mono hc h).smooth (flat_mono hc h).pos hw
    (show a < u by linarith) (show u+w < b by linarith)
  have hq : (∫ x in u..u+w, f x) = w*c := by
    rw [intervalIntegral.integral_congr (g := fun _ => c) fun x hx => hin x (by
      rwa [uIcc_of_le (by linarith)] at hx), intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hq] at hW
  have h1 : ∀ x ∈ Icc (0:ℝ) 1, unitFun f u w (w*c) x = 1 := fun x hx => by
    rw [unitFun, hin _ ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩]; field_simp
  refine (((hend a (a+κ) (by ring) (Ioo_subset_Ioo le_rfl (by linarith))).and
    (hend (b-κ) b (by ring) (Ioo_subset_Ioo (by linarith) le_rfl)) (by positivity)
    (by positivity)).and (flat_window hf hD hW h1 (show 0 < ε/3 by positivity)
    (show 0 < δ/3 by positivity)) (by positivity) (by positivity)).transfer (by linarith) ?_
  refine Eventually.of_forall fun n X ⟨⟨⟨τ₁, t1, g1⟩, ⟨τ₂, t2, g2⟩⟩, ⟨τ₃, t3, g3⟩⟩ =>
    ⟨min τ₁ (min τ₂ τ₃), by positivity, fun B hB => ?_⟩
  have k1 := g1 B (hB.mono (min_le_left _ _))
  have k2 := g2 B (hB.mono ((min_le_right _ _).trans (min_le_left _ _)))
  have k3 := g3 B (hB.mono ((min_le_right _ _).trans (min_le_right _ _)))
  have hsub : Ioo a b ⊆ (Ioo a (a+κ) ∪ Ioo (b-κ) b) ∪ Ico u (u+w) := fun x hx => by
    rcases lt_or_ge x u with h2 | h2
    · exact .inl (.inl ⟨hx.1, by linarith⟩)
    rcases lt_or_ge x (u+w) with h3 | h3
    · exact .inr ⟨h2, h3⟩
    · exact .inl (.inr ⟨by linarith, hx.2⟩)
  have k4 : (meets X B (Ioo a b) : ℝ) ≤ meets X B (Ioo a (a+κ)) + meets X B (Ioo (b-κ) b) +
      meets X B (Ico u (u+w)) := by
    exact_mod_cast (OracleCount.meets_mono hsub).trans ((OracleCount.meets_union _ _ _ _).trans
      (Nat.add_le_add_right (OracleCount.meets_union _ _ _ _) _))
  linarith

end TameBins.Few
