module

public import TameBins.ArmThinCalc

/-!
# Short arms are thin

The statement `ArmThin` of `ZoneInterface.lean` (section 1 of `oracle/notes/tame-variance-soft.md`).
With the power bound of `ArmThinCalc.lean` the peaks of the shells are at most `C 2^(-a |j|)`, `a > 0`,
near the end. So the sum of `peak^(1/4)` over a short arm is a part of a convergent series.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Zone
open Rest (End CurvedEnd arm_small)
open Exhaust (Nice view)

variable {f : ℝ → ℝ} {e : End}

namespace Calc

/-- The place from which the distance is measured. -/
def base : End → ℝ
  | .top | .bot => 0
  | .right z | .left z => z

/-- The direction in which the distance grows. -/
def side : End → ℝ
  | .top | .right _ => 1
  | .bot | .left _ => -1

/-- Where the distances of points near the end are. -/
def near : End → Filter ℝ
  | .top | .bot => atTop
  | .right _ | .left _ => 𝓝[>] 0

theorem pt_eq (t : ℝ) (e : End) : pt t e = base e + side e * t := by
  cases e <;> simp [pt, base, side, sub_eq_add_neg]

theorem abs_side (e : End) : |side e| = 1 := by cases e <;> simp [side]

theorem dist_eq (e : End) : dist e = fun x => |x - base e| := by
  cases e <;> simp [dist, base]

theorem isEnd (e : End) : IsEnd e.filter (dist e) := by
  cases e with
  | top => exact .inl ⟨.inl rfl, rfl⟩
  | bot => exact .inl ⟨.inr rfl, rfl⟩
  | right z => exact .inr ⟨z, .inl rfl, rfl⟩
  | left z => exact .inr ⟨z, .inr rfl, rfl⟩

theorem near_cases (e : End) : near e = atTop ∨ near e = 𝓝[>] 0 := by cases e <;> simp [near]

theorem near_pos (e : End) : ∀ᶠ t in near e, 0 < t := by
  rcases near_cases e with h | h <;> rw [h]
  exacts [eventually_gt_atTop 0, self_mem_nhdsWithin]

theorem tendsto_near (e : End) : Tendsto (fun t => base e + side e * t) (near e) e.filter := by
  have h0 (z σ : ℝ) : Tendsto (fun t => z + σ * t) (𝓝[>] 0) (𝓝 z) := by
    have : Continuous fun t => z + σ * t := by fun_prop
    simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  cases e with
  | top => exact tendsto_id.congr fun t => by simp [base, side]
  | bot => exact tendsto_neg_atTop_atBot.congr fun t => by simp [base, side]
  | right z =>
    refine tendsto_nhdsWithin_iff.2 ⟨h0 _ _, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simpa [base, side] using ht
  | left z =>
    refine tendsto_nhdsWithin_iff.2 ⟨h0 _ _, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simpa [base, side] using ht

/-- What holds near the end holds for all distances in short arms. -/
theorem eventually_times (e : End) {P : ℝ → Prop} (h : ∀ᶠ t in near e, P t) :
    ∀ᶠ J in deep e, ∀ t ∈ times J e, P t := by
  have h1 : Tendsto (fun J : ℤ => (2 : ℝ) ^ J) atTop atTop := tendsto_pt .top
  have h2 : Tendsto (fun J : ℤ => (2 : ℝ) ^ J) atBot (𝓝[>] 0) := by
    simpa [pt, deep, End.filter] using tendsto_pt (.right 0)
  have k1 (h : ∀ᶠ t in atTop, P t) : ∀ᶠ J : ℤ in atTop, ∀ t ∈ Ici ((2 : ℝ) ^ J), P t := by
    obtain ⟨c, hc⟩ := eventually_atTop.1 h
    filter_upwards [h1.eventually_ge_atTop c] with J hJ t ht using hc t (hJ.trans ht)
  have k2 (h : ∀ᶠ t in 𝓝[>] 0, P t) : ∀ᶠ J : ℤ in atBot, ∀ t ∈ Ioc 0 ((2 : ℝ) ^ J), P t := by
    obtain ⟨d, hd, h3⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
    filter_upwards [h2.eventually (Ioo_mem_nhdsGT (show (0 : ℝ) < d from hd))] with J hJ t ht
    exact h3 ⟨ht.1, ht.2.trans_lt hJ.2⟩
  cases e
  exacts [k1 h, k1 h, k2 h, k2 h]

theorem shell_times {J j : ℤ} (hj : j ∈ shells J e) :
    (2 : ℝ) ^ j ∈ times J e ∧ (2 : ℝ) ^ (j + 1) ∈ times J e := by
  have k {i j : ℤ} (h : i ≤ j) : (2 : ℝ) ^ i ≤ 2 ^ j := zpow_le_zpow_right₀ one_le_two h
  have p (j : ℤ) : (0 : ℝ) < 2 ^ j := by positivity
  cases e <;> simp only [shells, times, mem_Ici, mem_Iio, mem_Ioc] at hj ⊢
  exacts [⟨k hj, k (by omega)⟩, ⟨k hj, k (by omega)⟩, ⟨⟨p _, k hj.le⟩, p _, k (by omega)⟩,
    ⟨⟨p _, k hj.le⟩, p _, k (by omega)⟩]

/-- The part of a convergent series that belongs to a short arm is small. -/
theorem tail_small {b : ℤ → ℝ} (hb : Summable b) (h0 : ∀ j, 0 ≤ b j) (e : End) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ J in deep e, ∑' j : shells J e, b j ≤ η := by
  obtain ⟨s, hs⟩ := ((tendsto_tsum_compl_atTop_zero b).eventually (gt_mem_nhds hη)).exists
  have key : ∀ᶠ J in deep e, shells J e ⊆ {x | x ∉ s} := by
    have k1 : ∀ᶠ J : ℤ in atTop, Ici J ⊆ {x | x ∉ s} := by
      obtain ⟨M, hM⟩ := s.bddAbove
      filter_upwards [eventually_gt_atTop M] with J hJ j hj hjs
      exact absurd (hM hjs) (not_le.2 (hJ.trans_le hj))
    have k2 : ∀ᶠ J : ℤ in atBot, Iio J ⊆ {x | x ∉ s} := by
      obtain ⟨M, hM⟩ := s.bddBelow
      filter_upwards [eventually_le_atBot M] with J hJ j hj hjs
      exact absurd (hM hjs) (not_le.2 (lt_of_lt_of_le hj hJ))
    cases e
    exacts [k1, k1, k2, k2]
  filter_upwards [key] with J hJ
  refine le_trans ?_ hs.le
  exact (hb.subtype _).tsum_le_tsum_of_inj (inclusion hJ) (inclusion_injective hJ)
    (fun c _ => h0 _) (fun _ => le_rfl) (hb.subtype _)

theorem summable_pow {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) : Summable fun j : ℤ => ρ ^ |j| := by
  refine Summable.of_nat_of_neg ?_ ?_ <;>
  · refine (summable_geometric_of_lt_one h0.le h1).congr fun n => ?_
    simp [abs_neg]

theorem peak_nonneg (hf0 : ∀ x, 0 ≤ f x) (j : ℤ) : 0 ≤ peak f e j :=
  mul_nonneg (by positivity) (le_max_of_le_left (hf0 _))

/-- With a power bound the peaks are small powers. -/
theorem peak_le_pow (hf0 : ∀ x, 0 ≤ f x) {C γ : ℝ} (hγ : (near e = atTop ∧ 1 < γ) ∨ (near e = 𝓝[>] 0 ∧ γ < 1))
    (h : ∀ᶠ t in near e, f (pt t e) ≤ C * t ^ (-γ)) : ∃ (B ρ : ℝ), 0 < ρ ∧ ρ < 1 ∧ 0 ≤ B ∧
      ∀ᶠ J in deep e, ∀ j ∈ shells J e, peak f e j ^ (1 / 4 : ℝ) ≤ B * ρ ^ |j| := by
  set A := |C| * 2 ^ |γ|
  have hA : 0 ≤ A := by positivity
  refine ⟨A ^ (1 / 4 : ℝ), 2 ^ (-(|1 - γ| / 4)), by positivity, ?_, by positivity, ?_⟩
  · refine Real.rpow_lt_one_of_one_lt_of_neg one_lt_two ?_
    have : 0 < |1 - γ| := abs_pos.2 (by rcases hγ with ⟨-, h⟩ | ⟨-, h⟩ <;> linarith)
    linarith
  have hsgn : ∀ᶠ J in deep e, ∀ j ∈ shells J e, (j : ℝ) * (1 - γ) = -(|1 - γ| * |(j : ℝ)|) := by
    have k1 (hγ : 1 < γ) : ∀ᶠ J : ℤ in atTop, ∀ j ∈ Ici J,
        (j : ℝ) * (1 - γ) = -(|1 - γ| * |(j : ℝ)|) := by
      filter_upwards [eventually_ge_atTop 0] with J hJ j hj
      have : (0 : ℝ) ≤ j := by exact_mod_cast hJ.trans hj
      rw [abs_of_nonneg this, abs_of_neg (by linarith)]; ring
    have k2 (hγ : γ < 1) : ∀ᶠ J : ℤ in atBot, ∀ j ∈ Iio J,
        (j : ℝ) * (1 - γ) = -(|1 - γ| * |(j : ℝ)|) := by
      filter_upwards [eventually_le_atBot 0] with J hJ j hj
      have : (j : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt hj).trans hJ
      rw [abs_of_nonpos this, abs_of_pos (by linarith)]; ring
    have n1 : (atTop : Filter ℝ) ≠ 𝓝[>] 0 := fun h =>
      line_ne_point (l := atTop) (.inl rfl) ⟨0, .inl h⟩
    cases e with
    | top => exact k1 (hγ.resolve_right fun h => n1 h.1).2
    | bot => exact k1 (hγ.resolve_right fun h => n1 h.1).2
    | right z => exact k2 (hγ.resolve_left fun h => n1 h.1.symm).2
    | left z => exact k2 (hγ.resolve_left fun h => n1 h.1.symm).2
  filter_upwards [eventually_times e (h.and (near_pos e)), hsgn] with J hJ hs j hj
  obtain ⟨h1, h2⟩ := shell_times hj
  have h2j : (0 : ℝ) < 2 ^ j := by positivity
  have p1 : ((2 : ℝ) ^ j) ^ (-γ) = 2 ^ (-(j * γ) : ℝ) := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul two_pos.le]; ring_nf
  have b1 : f (pt (2 ^ j) e) ≤ A * 2 ^ (-(j * γ) : ℝ) := by
    refine (hJ _ h1).1.trans ?_
    rw [p1]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (le_abs_self C).trans (le_mul_of_one_le_right (abs_nonneg _)
      (Real.one_le_rpow one_le_two (abs_nonneg _)))
  have b2 : f (pt (2 ^ (j + 1)) e) ≤ A * 2 ^ (-(j * γ) : ℝ) := by
    refine (hJ _ h2).1.trans ?_
    have : ((2 : ℝ) ^ (j + 1)) ^ (-γ) = 2 ^ (-γ) * 2 ^ (-(j * γ) : ℝ) := by
      rw [← Real.rpow_intCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
      push_cast; ring_nf
    rw [this, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine mul_le_mul (le_abs_self C) (Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_abs γ))
      (by positivity) (abs_nonneg _)
  have b3 : peak f e j ≤ A * 2 ^ (-(|1 - γ| * |(j : ℝ)|)) := by
    calc peak f e j ≤ 2 ^ j * (A * 2 ^ (-(j * γ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (max_le b1 b2) h2j.le
      _ = A * 2 ^ ((j : ℝ) * (1 - γ)) := by
          rw [← Real.rpow_intCast, mul_left_comm, ← Real.rpow_add two_pos]; ring_nf
      _ = _ := by rw [hs j hj]
  refine (Real.rpow_le_rpow (peak_nonneg hf0 j) b3 (by norm_num)).trans (le_of_eq ?_)
  rw [Real.mul_rpow hA (by positivity), ← Real.rpow_intCast, ← Real.rpow_mul two_pos.le,
    ← Real.rpow_mul two_pos.le]
  push_cast; ring_nf

/-- The function near the end, seen from the end. -/
theorem nice_near (he : CurvedEnd f e) : ∃ U ∈ e.filter, IsOpen U ∧ U.OrdConnected ∧ Nice f U ∧
    ∀ a ∈ U, ∀ b ∈ U, a < b → Curved f a b := by
  obtain ⟨U, hU, hc, h⟩ := he
  refine ⟨interior U, (isEnd e).side.interior_mem hU, isOpen_interior, hc.interior, ?_,
    fun a ha b hb => h a (interior_subset ha) b (interior_subset hb)⟩
  have key : ∀ x ∈ interior U, ∃ a b, x ∈ Ioo a b ∧ Curved f a b := by
    intro x hx
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
    rw [Real.ball_eq_Ioo] at hb
    have h1 : x - ε / 2 ∈ U := interior_subset (hb ⟨by linarith, by linarith⟩)
    have h2 : x + ε / 2 ∈ U := interior_subset (hb ⟨by linarith, by linarith⟩)
    exact ⟨_, _, ⟨by linarith, by linarith⟩, h _ h1 _ h2 (by linarith)⟩
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩ <;> obtain ⟨a, b, h1, h2⟩ := key x hx
  · exact h2.pos x h1
  · exact ((h2.smooth.contDiffAt (Ioo_mem_nhds h1.1 h1.2)).of_le one_le_two).contDiffWithinAt
  · exact h2.slope x h1

/-- **The power bound** at the ends that are not critical. -/
theorem exists_pow (hf : Shape f) (he : CurvedEnd f e) (hc : ¬Critical f e) : ∃ C γ : ℝ,
    ((near e = atTop ∧ 1 < γ) ∨ (near e = 𝓝[>] 0 ∧ γ < 1)) ∧
      ∀ᶠ t in near e, f (pt t e) ≤ C * t ^ (-γ) := by
  obtain ⟨U, hU, -, -, hn, -⟩ := nice_near he
  obtain ⟨L, hL⟩ := hf.order_lim _ _ (isEnd e)
  have hL' := hL
  rw [dist_eq] at hL'
  have hv := Exhaust.order_view (tendsto_near e) (near_pos e) (abs_side e) hL'
  have hnv := hn.view (z := base e) (abs_side e)
  have hi := (Exhaust.integrable_view (z := base e) hf.density.integrable (abs_side e))
  have hT := (tendsto_near e).eventually hU
  have back1 (h1 : L = 1) : Tendsto (order f (dist e)) e.filter (𝓝 1) := by
    rw [h1, ← EReal.coe_one] at hL; exact EReal.tendsto_coe.1 hL
  -- a function of the distance tends to infinity with the function itself
  have back2 : Tendsto (view f (base e) (side e)) (𝓝[>] 0) atTop → near e = 𝓝[>] 0 →
      Tendsto f e.filter atTop := by
    intro h hne
    have h1 : Tendsto (fun x => dist e x) e.filter (near e) := by
      have h2 (z : ℝ) : Tendsto (fun x => |x - z|) (𝓝 z) (𝓝 0) := by
        have : Continuous fun x => |x - z| := by fun_prop
        simpa using this.tendsto z
      cases e with
      | top => exact tendsto_abs_atTop_atTop
      | bot => exact tendsto_abs_atBot_atTop
      | right z =>
        refine tendsto_nhdsWithin_iff.2 ⟨(h2 z).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with x (hx : z < x)
        exact abs_pos.2 (sub_pos.2 hx).ne'
      | left z =>
        refine tendsto_nhdsWithin_iff.2 ⟨(h2 z).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with x (hx : x < z)
        exact abs_pos.2 (sub_neg.2 hx).ne
    refine ((hne ▸ h).comp h1).congr' ?_
    cases e with
    | top => filter_upwards [eventually_ge_atTop 0] with x hx
             simp [view, base, side, dist, abs_of_nonneg hx]
    | bot => filter_upwards [eventually_le_atBot 0] with x hx
             simp [view, base, side, dist, abs_of_nonpos hx]
    | right z => filter_upwards [self_mem_nhdsWithin] with x (hx : z < x)
                 simp [view, base, side, dist, abs_of_pos (sub_pos.2 hx)]
    | left z => filter_upwards [self_mem_nhdsWithin] with x (hx : x < z)
                simp [view, base, side, dist, abs_of_neg (sub_neg.2 hx)]
  simp only [pt_eq]
  rcases near_cases e with hne | hne
  · rw [hne] at hv hT ⊢
    obtain ⟨b, hb⟩ := eventually_atTop.1 hT
    have n1 : (𝓝[>] (0 : ℝ)) ≠ atTop := fun h =>
      line_ne_point (l := atTop) (.inl rfl) ⟨0, .inl h.symm⟩
    have h1 : L ≠ 1 := fun h => hc ⟨back1 h, by
      cases e
      exacts [trivial, trivial, absurd hne n1, absurd hne n1]⟩
    obtain ⟨C, γ, h2, h3⟩ := pow_top_end (b := max b 0) (hnv.mono fun t ht =>
      hb t ((le_max_left _ _).trans (le_of_lt ht))) (le_max_right _ _)
      (hi.integrableAtFilter _) hv h1
    exact ⟨C, γ, .inl ⟨rfl, h2⟩, h3⟩
  · rw [hne] at hv hT ⊢
    obtain ⟨b, hb, hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hT
    obtain ⟨C, γ, h2, h3⟩ := pow_zero_end (b := b) (hnv.mono hb') hb
      (hi.integrableAtFilter _) hv fun h => hc ⟨back1 h.1, by
        have := back2 h.2 hne
        cases e
        exacts [trivial, trivial, this, this]⟩
    exact ⟨C, γ, .inr ⟨rfl, h2⟩, h3⟩

/-- The sum over one arm. -/
theorem thin_sums (hf0 : ∀ x, 0 ≤ f x) {b : ℤ → ℝ} (hs : Summable b) {J : ℤ} {Λ : ℝ}
    (k1 : ∀ j ∈ shells J e, peak f e j ^ (1 / 4 : ℝ) ≤ b j)
    (k3 : ∑' j : shells J e, b j ≤ min Λ 1) : (∀ j ∈ shells J e, peak f e j ≤ 1) ∧
      Summable (fun j : shells J e => peak f e j ^ (1 / 4 : ℝ)) ∧
      ∑' j : shells J e, peak f e j ^ (1 / 4 : ℝ) ≤ Λ := by
  have q0 (j : ℤ) : 0 ≤ peak f e j ^ (1 / 4 : ℝ) := Real.rpow_nonneg (peak_nonneg hf0 j) _
  have hs' : Summable fun j : shells J e => b j := hs.comp_injective Subtype.val_injective
  have hsum : Summable fun j : shells J e => peak f e j ^ (1 / 4 : ℝ) :=
    Summable.of_nonneg_of_le (fun j => q0 j.1) (fun j => k1 j.1 j.2) hs'
  have hle : ∑' j : shells J e, peak f e j ^ (1 / 4 : ℝ) ≤ min Λ 1 :=
    (Summable.tsum_mono hsum hs' fun j => k1 j.1 j.2).trans k3
  refine ⟨fun j hj => ?_, hsum, hle.trans (min_le_left _ _)⟩
  have h2 : peak f e j ^ (1 / 4 : ℝ) ≤ 1 := by
    have h3 := hsum.le_tsum ⟨j, hj⟩ fun i _ => q0 i.1
    exact h3.trans (hle.trans (min_le_right _ _))
  by_contra hlt
  exact absurd h2 (not_le.2 (Real.one_lt_rpow (not_le.1 hlt) (by norm_num)))

end Calc
open Calc

/-- **Short arms are thin.** -/
theorem armThin : ArmThin := by
  intro f e hf he hc Λ hΛ
  obtain ⟨C, γ, hγ, hC⟩ := exists_pow hf he hc
  obtain ⟨B, ρ, h0, h1, hB, hp⟩ := peak_le_pow hf.density.nonneg hγ hC
  have hs := (summable_pow h0 h1).mul_left B
  have h0' (j : ℤ) : 0 ≤ B * ρ ^ |j| := by positivity
  obtain ⟨U, hU, hUo, hUc, -, hcv⟩ := nice_near he
  have hU' := eventually_times e ((tendsto_near e).eventually hU)
  have hhalf := (tendsto_pt e).eventually (arm_small hf.density e one_half_pos)
  filter_upwards [hp, hU', tail_small hs h0' e (lt_min hΛ one_pos), hhalf] with J k1 k2 k3 k4
  obtain ⟨r1, r2, r3⟩ := thin_sums hf.density.nonneg hs k1 k3
  exact ⟨⟨U, hUo, hUc, hcv, fun t ht => pt_eq t e ▸ k2 t ht⟩, k4, r1, r2, r3⟩

end TameBins.Zone
