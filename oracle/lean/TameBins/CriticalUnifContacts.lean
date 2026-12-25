module

public import TameBins.CriticalUnifSmooth
import Mathlib.Tactic

/-!
# Few contacts, uniformly in the density

For g close to a smooth density the derivative is nearly constant on m fixed intervals. So
`contacts_card` applies with no exceptional set. The up-crossings near the ends of [0,1] appear on
both sides and cancel.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.LineCount.Unif
open GeneralPilot SharpRisk SharpCount
variable {g : ℝ → ℝ} {lo hi c β : ℝ} {m : ℕ} {a : ℝ → ℝ}

/-- The slope of g is close to a on each of the m intervals. -/
def Slopes (g a : ℝ → ℝ) (m : ℕ) : Prop := ∀ j < m, ∀ z ∈ Ioo (0:ℝ) 1,
  z ∈ Icc ((j:ℝ)/m) ((j+1)/m) → |deriv g z - a (j/m)| ≤ |a (j/m)|/4

/-- The m equal intervals. -/
def cells (m : ℕ) : Finset (ℝ × ℝ) := (Finset.range m).image fun j : ℕ => ((j:ℝ)/m, ((j:ℝ)+1)/m)

theorem cells_cover (hm : 0 < m) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    x ∈ ⋃ p ∈ cells m, Icc p.1 p.2 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h0 : 0 ≤ x*m := mul_nonneg hx.1.le hm'.le
  have h1 := Nat.floor_le h0
  have h2 := Nat.lt_floor_add_one (x*m)
  refine mem_iUnion₂.mpr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (?_ : ⌊x*m⌋₊ < m)),
    ?_, ?_⟩
  · rw [Nat.floor_lt h0]; nlinarith [hx.2]
  · simp only; rwa [div_le_iff₀ hm']
  · simp only; rw [le_div_iff₀ hm']; exact h2.le

/-- **Few contacts.** -/
theorem contacts_few (hc : 0 < c) (hhi : 1 ≤ hi) (hβ : 0 < β) (hβ1 : β < 1) (hm : 0 < m)
    (ha : ∀ j < m, c ≤ |a (j/m)|) : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ᶠ n : ℕ in atTop, ∀ g, H1Density g →
      Nice g lo hi c → Slopes g a m → ∀ (X : Fin n → ℝ) (B : Bins) (d e : ℝ),
      (∀ i, X i ∈ Ioo (0:ℝ) 1) → Function.Injective X → UnitNear g X d e B → d ≤ 1/8 →
      1/cube n ≤ d →
      (ups X B (Ioo (2*d) (1-2*d)) : ℝ) ≤ occupied X B + (6*m + 2*(n*histLoss g X B) + 2*cube n +
        2*weakUps β X B (Icc 0 1) + 2/c₁) := by
  classical
  have hM : 0 < 2*hi := by positivity
  obtain ⟨c₁, hc₁, hgain⟩ := card_between (half_pos hc) hM hβ hβ1
  refine ⟨c₁, hc₁, ?_⟩
  filter_upwards [hgain, eventually_gt_atTop 0] with n hgain hn g hg hN hslope X B d e hX hinj hU
    hd hTd
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hT0 : 0 < cube n := Real.rpow_pos_of_pos hn' _
  have hB := hU.excess.1
  obtain ⟨c', a', b', τ, hc1, hc2, ha0, had, hbd, hb1, hτ, hnear⟩ := hU.between
  have hc0 : 0 < c' := by linarith
  have hcell {p : ℝ × ℝ} (hp : p ∈ cells m) : c ≤ |a p.1| ∧ 0 ≤ p.1 ∧ p.2 ≤ 1 ∧
      ∀ z ∈ Ioo (0:ℝ) 1, z ∈ Icc p.1 p.2 → |deriv g z - a p.1| ≤ |a p.1|/4 := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
    have hj := Finset.mem_range.mp hj
    refine ⟨ha j hj, by positivity, ?_, hslope j hj⟩
    rw [div_le_one hm']; exact_mod_cast hj
  have hcount := contacts_card (f := g) (g := g) (K := {(0,1)}) (G := cells m) (D := ∅) (S := ∅)
    (a := fun p => a p.1) (c := c) (T := cube n) (d := d) (U := 2) hB hX hinj hg.dens.cont
    (M := 2*hi) (fun x => by linarith [hN.upper _ (clip_mem x), show ext g x = g _ from rfl]) hM
    hβ1 hT0 hc₁ hTd
    (fun p hp => ⟨(hcell hp).1, (0,1), by simp, (hcell hp).2.1, (hcell hp).2.2.1⟩)
    (fun P N u v h' s hP hh hfine hN' => by
      have k1 := knot_refine hfine hnear.1
      have k2 := knot_refine hfine hnear.2.1
      have hab : a' < b' := by linarith
      have hcont : Continuous (ext fun x => c'*g x) := by
        rw [ext_const_mul]; exact continuous_const.mul hg.dens.cont
      have hacg : AbsolutelyContinuousOnInterval (fun x => c'*g x) 0 1 := by
        simpa using hg.ac.const_mul c'
      refine (hgain X (fun x => c'*g x) P τ a' b' N u v h' (fun x => c'*s x) hacg hP ha0 hab hb1
        ⟨k1, k2, fun D hD => ?_⟩ fun x hx => ?_).trans (by linarith)
      · rw [inside_congr hB hP ha0 hab hb1 hh ⟨hnear.1, hnear.2.1⟩ ⟨k1, k2⟩ hcont]
        exact hnear.2.2 D hD
      · obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := hN' x hx
        refine ⟨had.trans n1, n2.trans hbd, n3, ?_, n5, ?_, fun h0 => n7 ?_, fun h0 => n8 ?_⟩
        · rw [abs_mul, abs_of_pos hc0]; nlinarith [abs_nonneg (s x)]
        · have h1 : ∀ z, |deriv (fun x => c'*g x) z - c'*s x| = c'*|deriv g z - s x| := fun z => by
            rw [deriv_const_mul_field, ← mul_sub, abs_mul, abs_of_pos hc0]
          simp only [h1]
          rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_pos hc0]
          calc _ ≤ c'*(|s x|/4*(v x - u x)) := mul_le_mul_of_nonneg_left n6 hc0.le
            _ = _ := by ring
        · exact (pos_iff_pos_of_mul_pos h0).mp hc0
        · exact neg_of_mul_neg_right h0 hc0.le)
    (fun p hp u v hu hv huv _ _ hlt => by
      refine absurd hlt (not_lt.mpr ?_)
      obtain ⟨-, p1, p2, p3⟩ := hcell hp
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const_ae (C := |a p.1|/4) ?_).trans_eq
        (by rw [abs_of_pos (sub_pos.mpr huv)])
      have h3 : ∀ᵐ x : ℝ, x ≠ v := by simp [ae_iff, measure_singleton]
      filter_upwards [h3] with x hx1 hx
      rw [uIoc_of_le huv.le] at hx
      have := hx.2.lt_of_ne hx1
      rw [norm_abs_eq_norm, Real.norm_eq_abs]
      exact p3 x ⟨by linarith [hx.1], by linarith⟩ ⟨by linarith [hx.1], by linarith⟩)
  -- collect the terms
  have h1 : ups X B (⋃ p ∈ cells m, Icc p.1 p.2)ᶜ = 0 := by
    refine (ncard_eq_zero (Set.toFinite _)).mpr (eq_empty_of_forall_notMem fun i hi => ?_)
    exact hi.1 (cells_cover hm (hX i))
  have h2 : ((cells m).card : ℝ) ≤ m := by
    exact_mod_cast Finset.card_image_le.trans (Finset.card_range m).le
  have h3 : badUps g X B β (cube n) ∅ ∅ (0,1) = 2*weakUps β X B (Icc 0 1) := by
    simp [badUps, ups]
  have h4 : 4*(n*histLoss g X B)/(2*hi) ≤ 2*(n*histLoss g X B) := by
    have : 0 ≤ n*histLoss g X B := mul_nonneg hn'.le (histLoss_nonneg _ _ _)
    rw [div_le_iff₀ hM]; nlinarith
  have h5 : ups X B (Ioo (2*d) (1-2*d)) + ups X B (Icc 0 (2*d) ∪ Icc (1-2*d) 1) ≤
      occupied X B + (contacts X B).ncard := by
    rw [← ups_eq hB hX hinj, ← ups_disjoint X B]
    · exact ups_mono X B (subset_univ _)
    · refine Set.disjoint_left.mpr fun x hx hx' => ?_
      rcases hx' with hx' | hx'
      · linarith [hx.1, hx'.2]
      · linarith [hx.2, hx'.1]
  have h5' : (ups X B (Ioo (2*d) (1-2*d)) : ℝ) + ups X B (Icc 0 (2*d) ∪ Icc (1-2*d) 1) ≤
      occupied X B + (contacts X B).ncard := by exact_mod_cast h5
  rw [h1, Finset.sum_singleton, h3] at hcount
  push_cast at hcount
  linarith

end OracleCount.LineCount.Unif
