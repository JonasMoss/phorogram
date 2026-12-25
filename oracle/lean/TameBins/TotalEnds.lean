module

public import TameBins.TotalInterface
import Mathlib.Tactic

/-!
# The ends that matter for the formula

`exists_split`: off the arms of the live ends with a limit of at most 3/2 the integral of
`(f |f'|)^(1/3)` is finite. So the formula gives `O(n^(2/3))` bins there, and the rest of the formula
is a sum over these ends. On such an arm the distance to `0` and the poles is the distance to the
end up to a constant (`exists_gap`), and `θ → 1` (`theta_lim`).
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Total
open TameBins.Profile TameBins.Profile.Tails TameBins.Sparse.Ends
open TameBins.Profile.Tails.CritShape TameBins.Profile.Tails.CritRange
open TameBins.Exhaust (Nice)

variable {ρ : ℕ → ℝ → ℝ} {f g : ℝ → ℝ} {D : Set ℝ} {e : End} {n k : ℕ} {u a p : ℝ} {L : EReal}

/-! ### Integrability from the arms -/

/-- The filter of an end, and its arms. -/
theorem end_filter (e : End) : ∃ l, IsEnd l (fun x => |x - e.z|) ∧ Tendsto e.pt atTop l ∧
    (∀ a, e.arm a ∈ l) ∧ (e.ρ = -1 → l = 𝓝[>] e.z ∨ l = 𝓝[<] e.z) := by
  have h0 : Tendsto (fun u : ℝ => Real.exp (-1 * u)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero
  have near : ∀ l, l ≤ 𝓝 e.z → e.ρ = -1 → (∀ᶠ x in l, 0 < e.σ * (x - e.z)) → ∀ a, e.arm a ∈ l :=
    fun l hl h1 h2 a => by
      have h4 : ∀ᶠ x in 𝓝 e.z, e.σ * (x - e.z) < Real.exp (-a) :=
        (by fun_prop : ContinuousAt (fun x => e.σ * (x - e.z)) e.z).eventually_lt_const
          (by simpa using Real.exp_pos _)
      filter_upwards [h2, h4.filter_mono hl] with x hx hx' using (e.mem_arm_zero h1).2 ⟨hx, hx'⟩
  have tend : e.ρ = -1 → Tendsto e.pt atTop (𝓝 e.z) := fun h1 => by
    have := (h0.const_mul e.σ).const_add e.z
    rw [mul_zero, add_zero] at this
    exact this.congr fun u => by rw [End.pt, h1]
  have no : e.ρ = 1 → e.ρ = -1 → False := fun h h' => by rw [h] at h'; norm_num at h'
  rcases e.kind with ⟨h1, h2⟩ | h1 <;> rcases e.dir with h3 | h3
  · refine ⟨atTop, .inl ⟨.inl rfl, by simp [h2]⟩,
      Real.tendsto_exp_atTop.congr fun u => by simp [End.pt, h1, h2, h3], fun a => ?_,
      fun h => (no h1 h).elim⟩
    filter_upwards [eventually_gt_atTop (Real.exp a)] with x hx
    rw [e.mem_arm_top h1, h3, one_mul]; exact hx
  · refine ⟨atBot, .inl ⟨.inr rfl, by simp [h2]⟩,
      (tendsto_neg_atTop_atBot.comp Real.tendsto_exp_atTop).congr fun u => by
        simp [End.pt, h1, h2, h3], fun a => ?_, fun h => (no h1 h).elim⟩
    filter_upwards [eventually_lt_atBot (-Real.exp a)] with x hx
    rw [e.mem_arm_top h1, h3]; linarith
  · refine ⟨𝓝[>] e.z, .inr ⟨e.z, .inl rfl, rfl⟩, tendsto_nhdsWithin_iff.2 ⟨tend h1,
      .of_forall fun u => by simp [End.pt, h3, Real.exp_pos]⟩,
      near _ nhdsWithin_le_nhds h1 ?_, fun _ => .inl rfl⟩
    filter_upwards [self_mem_nhdsWithin] with x (hx : e.z < x); rw [h3]; linarith
  · refine ⟨𝓝[<] e.z, .inr ⟨e.z, .inr rfl, rfl⟩, tendsto_nhdsWithin_iff.2 ⟨tend h1,
      .of_forall fun u => by simp [End.pt, h3, Real.exp_pos]⟩,
      near _ nhdsWithin_le_nhds h1 ?_, fun _ => .inr rfl⟩
    filter_upwards [self_mem_nhdsWithin] with x (hx : x < e.z); rw [h3]; linarith

/-- A function that is integrable on an arm of each end is integrable. -/
theorem integrable_of_arms (h : ∀ e : End, ∃ b, IntegrableOn g (e.arm b)) : Integrable g := by
  have line : ∀ (σ : ℝ) (h : σ = 1 ∨ σ = -1) (l : Filter ℝ),
      (∀ c, ∀ᶠ x in l, c < σ * x) → IntegrableAtFilter g l := fun σ hσ l h2 => by
    obtain ⟨b, hb⟩ := h (lineEnd σ hσ)
    refine ⟨_, ?_, hb⟩
    filter_upwards [h2 (Real.exp b)] with x hx using ((lineEnd σ hσ).mem_arm_top rfl).2 hx
  have side : ∀ z (σ : ℝ) (h : σ = 1 ∨ σ = -1) (l : Filter ℝ), l ≤ 𝓝 z →
      (∀ᶠ x in l, 0 < σ * (x - z)) → IntegrableAtFilter g l := fun z σ hσ l h1 h2 => by
    obtain ⟨b, hb⟩ := h (sideOf z σ hσ)
    refine ⟨_, ?_, hb⟩
    have h4 : ∀ᶠ x in 𝓝 z, σ * (x - z) < Real.exp (-b) :=
      (by fun_prop : ContinuousAt (fun x => σ * (x - z)) z).eventually_lt_const
        (by simpa using Real.exp_pos _)
    filter_upwards [h2, h4.filter_mono h1] with x hx hx'
      using ((sideOf z σ hσ).mem_arm_zero rfl).2 ⟨hx, hx'⟩
  refine integrable_iff_integrableAtFilter_atBot_atTop.2 ⟨⟨line (-1) (.inr rfl) _ fun c => ?_,
    line 1 (.inl rfl) _ fun c => ?_⟩, fun z => ?_⟩
  · filter_upwards [eventually_lt_atBot (-c)] with x hx; linarith
  · filter_upwards [eventually_gt_atTop c] with x hx; linarith
  have h1 := side z 1 (.inl rfl) (𝓝[>] z) nhdsWithin_le_nhds (by
    filter_upwards [self_mem_nhdsWithin] with x (hx : z < x); linarith)
  have h2 := side z (-1) (.inr rfl) (𝓝[<] z) nhdsWithin_le_nhds (by
    filter_upwards [self_mem_nhdsWithin] with x (hx : x < z); linarith)
  have h3 : IntegrableAtFilter g (𝓝[{z}] z) :=
    ⟨{z}, self_mem_nhdsWithin, integrableOn_singleton
      (hx := by rw [Real.volume_singleton]; exact ENNReal.zero_lt_top)⟩
  rw [← nhdsNE_sup_pure, ← nhdsLT_sup_nhdsGT, ← nhdsWithin_singleton]
  exact IntegrableAtFilter.sup_iff.2 ⟨IntegrableAtFilter.sup_iff.2 ⟨h2, h1⟩, h3⟩

/-- The ends that matter. -/
def Heavy (f : ℝ → ℝ) (e : End) : Prop :=
  Live f e ∧ ∃ p : ℝ, 1 ≤ p ∧ p ≤ 3 / 2 ∧ HasLim f e (p : EReal)

/-- At all other ends `(f |f'|)^(1/3)` is integrable. -/
theorem rate_arm (hf : Shape f) (hl : LogShape f) (e : End) (h : ¬Heavy f e) :
    ∃ b, IntegrableOn (rate f) (e.arm b) := by
  obtain ⟨l, h1, h2, h3, h4⟩ := end_filter e
  suffices h5 : IntegrableAtFilter (rate f) l by
    obtain ⟨S, hS, h6⟩ := h5
    obtain ⟨b, hb⟩ := mem_atTop_sets.1 (h2 hS)
    exact ⟨b, h6.mono_set (image_subset_iff.2 fun u hu => hb u (le_of_lt hu))⟩
  have hD : IsDomain f univ := ⟨isClosed_univ, ordConnected_univ, fun x hx => (hx trivial).elim⟩
  by_cases he : e.ρ = 1 ∨ e.z ∈ poles f
  · rcases dead_or_falls hf hD e with ⟨a, ⟨C, -, hC, -⟩, h0⟩ | h5
    · rcases e.rho with h6 | h6
      · refine ⟨e.arm a, h3 a, (integrableOn_zero : IntegrableOn (fun _ => (0 : ℝ)) _ _).congr_fun
          (fun x hx => ?_) (e.isOpen_arm a).measurableSet⟩
        exact (Exhaust.rate_eq_zero (.inl (h0 h6 x hx))).symm
      · exact rate_at_bounded hf (h4 h6) (eventually_of_mem (h3 a) hC)
    · have hlive : Live f e := ⟨he, h5⟩
      obtain ⟨L, hL⟩ := exists_drop_lim hl e
      rcases lt_or_ge ((3 / 2 : ℝ) : EReal) L with h6 | h6
      · exact rate_light hf hlive hL h6 h1 h3
      · obtain ⟨a, -, hn, hs⟩ := h5
        have h7 := one_le_lim hf.density.integrable hn hs hL
        have h8 : L ≠ ⊤ := (h6.trans_lt (EReal.coe_lt_top _)).ne
        have h9 : L ≠ ⊥ := ((EReal.bot_lt_coe 1).trans_le h7).ne'
        lift L to ℝ using ⟨h8, h9⟩
        exact (h ⟨hlive, L, by exact_mod_cast h7, by exact_mod_cast h6, hL⟩).elim
  · push Not at he
    obtain ⟨M, hM⟩ : ∃ M, ∀ᶠ x in 𝓝 e.z, f x ≤ M := not_not.1 he.2
    have h5 := h4 (e.rho.resolve_left he.1)
    refine rate_at_bounded hf h5 (hM.filter_mono ?_)
    rcases h5 with h5 | h5 <;> rw [h5] <;> exact nhdsWithin_le_nhds

/-- **The split.** -/
theorem exists_split (hf : Shape f) (hl : LogShape f) : ∃ G : Finset End,
    (∀ e, e ∈ G ↔ Heavy f e) ∧ ∀ᶠ a in atTop, (∀ e ∈ G, Arm f e a) ∧
      (∀ e ∈ G, ∀ e' ∈ G, e ≠ e' → Disjoint (e.arm a) (e'.arm a)) ∧
      IntegrableOn (rate f) (⋃ e ∈ G, e.arm a)ᶜ := by
  classical
  set G := (finite_ends hf).toFinset.filter fun e => Heavy f e with hGdef
  have hG : ∀ e, e ∈ G ↔ Heavy f e := fun e => by
    rw [hGdef, Finset.mem_filter, and_iff_right_iff_imp]
    exact fun h => (finite_ends hf).mem_toFinset.2 h.1.1
  refine ⟨G, hG, ?_⟩
  have h1 : ∀ᶠ b in atTop, ∀ e ∈ G, Arm f e b :=
    (Finset.eventually_all G).2 fun e he => ((hG e).1 he).1.arm hf hl
  have h3 : ∀ᶠ b in atTop, ∀ e ∈ G, ∀ e' ∈ G, e ≠ e' → Disjoint (e.arm b) (e'.arm b) :=
    (Finset.eventually_all G).2 fun e _ => (Finset.eventually_all G).2 fun e' _ => by
      by_cases h : e = e'
      · exact .of_forall fun b h' => (h' h).elim
      · exact (arms_disjoint h).mono fun b hb _ => hb
  filter_upwards [h1, h3] with a h4 h5
  refine ⟨h4, h5, ?_⟩
  have hm : MeasurableSet (⋃ e ∈ G, e.arm a) := Finset.measurableSet_biUnion _ fun e _ =>
    (e.isOpen_arm a).measurableSet
  rw [← integrable_indicator_iff hm.compl]
  refine integrable_of_arms fun e => ?_
  by_cases he : e ∈ G
  · refine ⟨a, (integrableOn_zero : IntegrableOn (fun _ => (0 : ℝ)) _ _).congr_fun (fun x hx => ?_)
      (e.isOpen_arm a).measurableSet⟩
    exact (indicator_of_notMem (notMem_compl_iff.2 (mem_iUnion₂.2 ⟨e, he, hx⟩)) _).symm
  · obtain ⟨b, hb⟩ := rate_arm hf hl e fun h => he ((hG e).2 h)
    exact ⟨b, hb.indicator hm.compl⟩

/-! ### The distance on an arm -/

/-- Far out the distance to `0` and the poles is the distance to the end minus a constant, and the
constant is 0 at a pole. -/
theorem exists_gap (hf : Shape f) (he : e.ρ = 1 ∨ e.z ∈ poles f) : ∃ c : ℝ, (e.ρ = -1 → c = 0) ∧
    ∀ᶠ u in atTop, gap f (e.pt u) = Real.exp (e.ρ * u) - c := by
  have hne : (insert 0 (poles f)).Nonempty := insert_nonempty _ _
  rcases e.kind with ⟨h, hz⟩ | h
  · obtain ⟨s, hs, hmax⟩ := (finite_places hf).exists_maximalFor (fun s => e.σ * s) _ hne
    have hmax : ∀ t ∈ insert 0 (poles f), e.σ * t ≤ e.σ * s := fun t ht =>
      (le_total (e.σ * t) (e.σ * s)).elim id fun h => hmax ht h
    have hd : ∀ u t, e.σ * (e.pt u - t) = Real.exp (e.ρ * u) - e.σ * t := fun u t => by
      have := e.mul_pt u
      rw [hz, sub_zero] at this
      rw [mul_sub, this]
    have ha : ∀ x, |x| = |e.σ * x| := fun x => by rw [abs_mul, e.abs_dir, one_mul]
    refine ⟨e.σ * s, fun h' => by rw [h] at h'; norm_num at h', ?_⟩
    filter_upwards [Real.tendsto_exp_atTop.eventually_ge_atTop (e.σ * s)] with u hu
    rw [← one_mul u, ← h] at hu
    refine le_antisymm ?_ ((Metric.le_infDist hne).2 fun t ht => ?_)
    · refine (Metric.infDist_le_dist_of_mem hs).trans (le_of_eq ?_)
      rw [Real.dist_eq, ha, hd, abs_of_nonneg (sub_nonneg.2 hu)]
    · rw [Real.dist_eq, ha, hd]
      exact le_trans (by linarith [hmax t ht]) (le_abs_self _)
  · refine ⟨0, fun _ => rfl, ?_⟩
    have key : ∀ s ∈ insert 0 (poles f), ∀ᶠ u in atTop, Real.exp (e.ρ * u) ≤ dist (e.pt u) s := by
      intro s _
      by_cases hs : s = e.z
      · exact .of_forall fun u => by rw [hs, Real.dist_eq, e.dist_pt]
      have h3 : 0 < |e.z - s| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hs))
      filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const (half_pos h3)]
        with u hu
      have h1 := e.dist_pt u
      have h2 := abs_sub_le e.z (e.pt u) s
      rw [abs_sub_comm e.z (e.pt u)] at h2
      rw [Real.dist_eq]
      rw [h, neg_one_mul] at h1 ⊢
      linarith
    filter_upwards [(finite_places hf).eventually_all.2 key] with u hu
    rw [sub_zero]
    exact le_antisymm (gap_le he u) ((Metric.le_infDist hne).2 hu)

/-- The distance to `0` and the poles, divided by the distance to the end. -/
def bend (f : ℝ → ℝ) (e : End) (u : ℝ) : ℝ := gap f (e.pt u) / Real.exp (e.ρ * u)

theorem bend_lim (hf : Shape f) (he : e.ρ = 1 ∨ e.z ∈ poles f) :
    Tendsto (bend f e) atTop (𝓝 1) := by
  obtain ⟨c, hc, h⟩ := exists_gap hf he
  have h1 : Tendsto (fun u : ℝ => 1 - c * Real.exp (-u)) atTop (𝓝 1) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul c).const_sub 1
  refine h1.congr' ?_
  filter_upwards [h] with u hu
  rw [bend, hu, sub_div, div_self (Real.exp_pos _).ne']
  rcases e.rho with h2 | h2
  · rw [h2, one_mul, Real.exp_neg, div_eq_mul_inv]
  · rw [hc h2]; simp

theorem level_pt (e : End) (f : ℝ → ℝ) (n : ℕ) (u : ℝ) :
    level f n (e.pt u) = n * (bend f e u * e.psi f u) := by
  rw [level, bend, End.psi]; field_simp

/-- `θ` at the point `u` of an arm. -/
def theta (f : ℝ → ℝ) (e : End) (u : ℝ) : ℝ := order f (gap f) (e.pt u)

theorem theta_eq (e : End) (f : ℝ → ℝ) (u : ℝ) : theta f e u = bend f e u * ord f e u := by
  rw [theta, bend, ord, order, order, e.dist_pt]; field_simp

theorem theta_lim (hf : Shape f) (h : Live f e) (hL : HasLim f e (p : EReal)) :
    Tendsto (theta f e) atTop (𝓝 1) := by
  have h1 : Tendsto (ord f e) atTop (𝓝 1) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [cell_near hf.density.integrable h hL (half_pos hε)] with u hu
    rw [Real.dist_eq]
    linarith [(hu u ⟨le_rfl, by linarith [step_pos]⟩).2.2]
  have h2 := (bend_lim hf h.1).mul h1
  rw [mul_one] at h2
  exact h2.congr fun u => (theta_eq e f u).symm

/-- The integrand of the formula on an arm. -/
theorem psi_dens (e : End) (ρ : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (n k : ℕ) (u : ℝ) : e.psi (dens ρ f n k) u =
    n * e.psi f u * ρ k (n * (bend f e u * e.psi f u)) * theta f e u ^ (1 / 3 : ℝ) := by
  rw [← level_pt, theta, End.psi, dens, End.psi]; ring

end TameBins.Total
