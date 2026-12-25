module

public import TameBins.SureTails
public import TameBins.SureLln
public import TameBins.TotalMain
import Mathlib.Tactic

/-!
# The parts of a density with index between 1 and 3/2, off rare events

`rest_price`: all places that are not on a leading end have a small price. `window_sure`: the numbers
of bins with `1, ..., K` observations in the window of a leading end.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Sure
open TameBins.Profile TameBins.Profile.Tails TameBins.Sparse.Ends TameBins.Total
open TameBins.Sparse TameBins.Sparse.Step TameBins.Profile.Assembly

variable {ρ : ℕ → ℝ → ℝ} {f ψ : ℝ → ℝ} {D S S' : Set ℝ} {e : End} {a p s v κ : ℝ} {A : ℕ → ℝ}
  {H : Finset End}

/-! ### Small prices -/

/-- `S` has the price `o(A n)`. -/
def FewS (D : Set ℝ) (f : ℝ → ℝ) (A : ℕ → ℝ) (S : Set ℝ) : Prop := ∃ M : ℝ, 0 ≤ M ∧
  ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, Price D f n S univ (η * A n) M

theorem FewS.union (hf : Density f) (h : FewS D f A S) (h' : FewS D f A S') :
    FewS D f A (S ∪ S') := by
  obtain ⟨M, h1, h2⟩ := h
  obtain ⟨M', h1', h2'⟩ := h'
  refine ⟨M + M', by positivity, fun η hη => ?_⟩
  filter_upwards [h2 _ (half_pos hη), h2' _ (half_pos hη)] with n h h'
  exact (h.union hf h').weaken hf subset_rfl (by positivity) le_rfl (by linarith)

theorem FewS.mono (hf : Density f) (h : FewS D f A S) (hS : S' ⊆ S) : FewS D f A S' := by
  obtain ⟨M, h1, h2⟩ := h
  exact ⟨M, h1, fun η hη => (h2 η hη).mono fun n h => h.weaken hf hS h1 le_rfl le_rfl⟩

theorem FewS.biUnion {ι : Type*} (hf : Density f) (s : Finset ι) {S : ι → Set ℝ}
    (h0 : FewS D f A ∅) (h : ∀ i ∈ s, FewS D f A (S i)) : FewS D f A (⋃ i ∈ s, S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert]
    exact (h i (Finset.mem_insert_self _ _)).union hf
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A power of `n` below `1 / p` is small against the level. -/
theorem power_few (hf : Density f) (h : Power ψ p a) (hA : IsLevel ψ a A) (hs : s * p < 1)
    {K M : ℝ} (hM : 0 ≤ M) (hS : ∀ᶠ n : ℕ in atTop, Price D f n S univ (K * (n : ℝ) ^ s) M) :
    FewS D f A S := by
  refine ⟨M, hM, fun η hη => ?_⟩
  have hp : 0 < p := one_pos.trans h.one_lt
  obtain ⟨t, h1, h2⟩ := exists_between ((lt_div_iff₀ hp).2 hs)
  have h3 : Tendsto (fun n : ℕ => (n : ℝ) ^ (t - s)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hS, h.level_pow hA ((lt_div_iff₀ hp).1 h2), h3.eventually_ge_atTop (K / η),
    eventually_gt_atTop 0] with n h4 h5 h6 h7
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 h7
  refine h4.weaken hf subset_rfl hM le_rfl ?_
  rw [div_le_iff₀ hη] at h6
  have h8 : (n : ℝ) ^ t = (n : ℝ) ^ (t - s) * (n : ℝ) ^ s := by
    rw [← Real.rpow_add hn]; ring_nf
  calc K * (n : ℝ) ^ s ≤ (n : ℝ) ^ (t - s) * η * (n : ℝ) ^ s := by gcongr
    _ = η * (n : ℝ) ^ t := by rw [h8]; ring
    _ ≤ η * A n := by gcongr

/-- Off the leading ends the price is small. -/
theorem rest_price (hκ : 2 / 3 < κ) (hκ1 : κ ≤ 1)
    (hκp : κ * ((index f).toReal / 2 + 3 / 4) < 1) (hf : Shape f) (hl : LogShape f)
    (hD : IsDomain f D) (h1 : 1 < index f) (h2 : index f < 3 / 2)
    (hH : ∀ e, e ∈ H ↔ Leads f (index f).toReal e) {e₀ : End}
    (he₀ : e₀ ∈ H) {A : ℕ → ℝ} (hA : Level f e₀ A) :
    ∀ᶠ a in atTop, FewS D f A (⋃ e ∈ H, e.arm a)ᶜ := by
  classical
  have hd := hf.density
  obtain ⟨hp1, hp2⟩ := index_real h1 h2
  have hidx : ENNReal.ofReal (index f).toReal = index f := ENNReal.ofReal_toReal h2.ne_top
  set p := (index f).toReal
  have hκ0 : 0 < κ := by linarith
  have hκp' : κ * p < 1 := by nlinarith
  have hpκ : p < 1 / κ := by rw [lt_div_iff₀ hκ0]; linarith
  obtain ⟨G, hG, hcov⟩ := Tails.exists_cover hf hl hD
  have hE : ∀ e ∈ G \ H, ∃ q C : ℝ, p < q ∧ κ * q < 1 ∧ 0 ≤ C ∧
      ∀ᶠ a in atTop, ∀ u ∈ Ici a, e.psi f u ≤ C * u ^ (-q) := by
    intro e he
    obtain ⟨he1, he2⟩ := Finset.mem_sdiff.1 he
    obtain ⟨L, hL⟩ := exists_drop_lim hl e
    have h3 : (p : EReal) < L := by
      refine lt_of_le_of_ne ?_ fun h => he2 ((hH e).2 ⟨hG e he1, by rw [h]; exact hL⟩)
      by_contra! h3
      obtain ⟨r, h4, h5⟩ := EReal.lt_iff_exists_real_btwn.1 h3
      have h6 := index_le hf (hG e he1) hL h4
      rw [← hidx] at h6
      exact h6.not_gt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by exact_mod_cast h5))
    obtain ⟨q, h4, h5⟩ := EReal.lt_iff_exists_real_btwn.1
      (lt_min h3 (EReal.coe_lt_coe_iff.2 hpκ : (p : EReal) < ((1 / κ : ℝ) : EReal)))
    obtain ⟨C, hC, h6⟩ := exists_bound (hG e he1) hL (h5.trans_le (min_le_left _ _))
    have h7 : q < 1 / κ := EReal.coe_lt_coe_iff.1 (h5.trans_le (min_le_right _ _))
    rw [lt_div_iff₀ hκ0] at h7
    exact ⟨q, C, EReal.coe_lt_coe_iff.1 h4, by linarith, hC, h6⟩
  choose! q C hq hq' hC hbound using hE
  filter_upwards [hcov, ((hH e₀).1 he₀).1.power hf ((hH e₀).1 he₀).2 hp1 hp2,
    (Finset.eventually_all (G \ H)).2 hbound] with a hcov hP hbd
  obtain ⟨harm, -, ⟨B, hB0, hB, -⟩, R, hR⟩ := hcov
  have hA' := hA.isLevel a
  have h3 : FewS D f A (⋃ e ∈ G, e.arm a)ᶜ := by
    obtain ⟨K, M, -, hM, h⟩ := cheap_rest (pieces hd hD hκ hκ1) hf hB0 hB hR
    exact power_few hd hP hA' hκp' hM h
  have h5 : FewS D f A (⋃ e ∈ (G \ H : Finset End), e.arm a) :=
    FewS.biUnion hd _ (h3.mono hd (empty_subset _)) fun e he => by
      have h5 : 1 < q e := hp1.trans (hq e he)
      obtain ⟨B, h6⟩ := other_price (pieces hd hD hκ hκ1) hd (harm e (Finset.mem_sdiff.1 he).1) (hC e he) h5
        (hq' e he) (hbd e he)
      refine power_few hd hP hA' ?_ (by norm_num) h6
      rw [one_div_mul_eq_div, div_lt_one (by linarith)]; exact hq e he
  refine (h3.union hd h5).mono hd fun x hx => ?_
  by_cases h6 : x ∈ ⋃ e ∈ G, e.arm a
  · obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 h6
    exact .inr (mem_iUnion₂.2 ⟨e, Finset.mem_sdiff.2 ⟨he, fun h => hx (mem_iUnion₂.2 ⟨e, h, hxe⟩)⟩,
      hxe⟩)
  · exact .inl h6

/-! ### The windows -/

/-- **The law of large numbers for the profile**, off a rare event, in windows with at least
`n ^ (5 / 8)` observations. The centre is known from the convergence in probability. -/
theorem profile_sure (hρ : IsProfile ρ) {ε M η z : ℝ} {r₀ : ℕ → ℝ} {r₁ : ℕ → EReal}
    {Y α β : ℕ → ℝ} (hε : 0 < ε) (hM : ε ≤ M) (hη : 0 < η) (hw : Window f D ε M z r₀ r₁ Y α β)
    (hpow : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (5 / 8 : ℝ) ≤ β n - α n) (k : ℕ) :
    AllBut f fun n X => ∃ τ : ℝ, 0 < τ ∧ ∀ P, NearD D f X τ P →
      |(tallyAt f (r₀ n) (r₁ n) (Ioo (α n) (β n)) X P k : ℝ) -
        total (ρ k) f n z (r₀ n) (r₁ n) (α n) (β n)| ≤ η * (β n - α n) := by
  obtain ⟨m, hm⟩ := hw.frame.exists
  have hf := hm.density
  obtain ⟨G, s, L, -, h⟩ := core (ζ := η / 4) hε hM (by positivity)
  have h1 := h f D z r₀ r₁ Y α β hw hpow k
  have h2 := hρ.law ε M hε hM f D z r₀ r₁ Y α β hw k (η / 4) (by positivity)
  refine h1.mono hf ?_
  filter_upwards [h1.tendsto.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num),
    h2.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)] with n h3 h4 X ⟨τ, hτ, h5⟩
  obtain ⟨X₀, P₀, ⟨⟨a1, -⟩, a2⟩, -⟩ := Rho.exists_fit hf hm.domain (Q := fun _ => True)
    ((Rho.fail_and hf).trans_lt ((add_lt_add h3 h4).trans_eq (by norm_num))) (by simp)
  refine ⟨τ, hτ, fun P hP => ?_⟩
  have h6 := (h5 P hP).1
  rw [abs_le] at a1 a2 h6 ⊢
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, h6.1, h6.2]

/-- **One leading end**, off a rare event. -/
theorem window_sure (hρ : IsProfile ρ) (hf : Density f) (hD : IsDomain f D) (harm : Arm f e a)
    (hs : Falls f e a) (h : Power (e.psi f) p a) {A : ℕ → ℝ} (hA : IsLevel (e.psi f) a A)
    (hv : v ∈ Ioo (0 : ℝ) (1 / 4)) {θ : ℝ} (hθ : 0 < θ) (K : ℕ) : ∃ l r : ℕ → ℝ,
      (∀ᶠ n in atTop, side e.σ (l n) (r n) = e.pt '' Ioo (A n * (2 * v)) (A n * (1 / v))) ∧
      AllBut f fun n X => ∃ τ : ℝ, 0 < τ ∧ ∀ B, NearD D f X τ B → ∀ k ∈ Finset.range K,
        |(tally n (endIn e.σ (l n) (r n) X B) k : ℝ) -
          (∫ w in 2 * v..1 / v, ρ k (w ^ (-p)) * w ^ (-p)) * A n| ≤ θ * A n := by
  have hv0 := hv.1
  have hvv : v < 2 * v := by linarith
  have hv2 : v < 1 / v := by rw [lt_div_iff₀ hv0]; nlinarith [hv.2]
  have hvw : 2 * v < 1 / v := by rw [lt_div_iff₀ hv0]; nlinarith [hv.2]
  have hε : 0 < v ^ p / 2 := half_pos (Real.rpow_pos_of_pos hv0 p)
  have hM : v ^ p / 2 ≤ v ^ (-p) + 1 := by
    have h3 : v ^ p ≤ 1 := Real.rpow_le_one hv0.le (by linarith [hv.2]) (by linarith [h.one_lt])
    linarith [Real.rpow_nonneg hv0.le (-p)]
  have hw := window hf hD harm hs h hA hv
  have hone := total_lim h hA hv (g := fun _ => 1) continuousOn_const
  have hlim := fun k => total_lim h hA hv (hρ.cont k)
  have hord := window_order hw
  have hAtop := h.level_top hA
  set I : ℕ → ℝ := fun k => ∫ w in 2 * v..1 / v, ρ k (w ^ (-p)) * w ^ (-p)
  set c := ∫ w in 2 * v..1 / v, (1 : ℝ) * w ^ (-p)
  have hc : 0 < c := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun w hw => ?_) hvw
    · refine ContinuousOn.intervalIntegrable fun w hw => ?_
      rw [uIcc_of_le hvw.le] at hw
      have : 0 < w := by linarith [hw.1]
      exact (continuousAt_const.mul (Real.continuousAt_rpow_const _ _
        (.inl this.ne'))).continuousWithinAt
    · have : 0 < w := by linarith [hw.1]
      positivity
  set f' := fun x => f (e.σ * x)
  set R := fun n => left e (A n * v)
  set R₁ := fun n => right e (A n * v)
  set α := fun n => winLeft f e A v n
  set β := fun n => winRight f e A v n
  have hlen : ∀ᶠ n in atTop, c / 2 * A n ≤ β n - α n ∧ β n - α n ≤ 2 * c * A n := by
    filter_upwards [hord, hAtop.eventually_gt_atTop 0,
      hone.eventually (Icc_mem_nhds (half_lt_self hc) (by linarith : c < 2 * c))]
      with n ⟨w1, w2, w3, w4⟩ h0 h1
    rw [total_one w1 w2.le w3.le w4.le] at h1
    exact ⟨(le_div_iff₀ h0).1 h1.1, (div_le_iff₀ h0).1 h1.2⟩
  have hpow : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (5 / 8 : ℝ) ≤ β n - α n := by
    have hp := h.lt
    have hT : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 72 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hlen, h.level_pow hA (s := 23 / 36) (by linarith),
      hT.eventually_ge_atTop (2 / c), eventually_gt_atTop 0] with n h1 h2 h3 h4
    have hn : (0 : ℝ) < n := by exact_mod_cast h4
    have h5 : (n : ℝ) ^ (23 / 36 : ℝ) = (n : ℝ) ^ (1 / 72 : ℝ) * (n : ℝ) ^ (5 / 8 : ℝ) := by
      rw [← Real.rpow_add hn]; norm_num
    rw [div_le_iff₀ hc] at h3
    have h6 : 0 < (n : ℝ) ^ (5 / 8 : ℝ) := by positivity
    have h7 := mul_le_mul_of_nonneg_left h2 (half_pos hc).le
    rw [h5] at h7
    nlinarith [mul_le_mul_of_nonneg_right h3 h6.le]
  have hb : ∀ᶠ n in atTop, ∃ lr : ℝ × ℝ, side e.σ lr.1 lr.2 =
      e.pt '' Ioo (A n * (2 * v)) (A n * (1 / v)) ∧ ∀ (X : Fin n → ℝ) P,
        tallyAt f' (R n) (R₁ n) (Ioo (α n) (β n)) X P = tally n (lastIn lr.1 lr.2 X P) := by
    filter_upwards [h.window_bounds hA hv, hord] with n ⟨k1, k2, k3, _⟩ hord
    obtain ⟨l, r, h2, h3⟩ := between_seg hord.1 (hε.trans_le hM) hord.2.1 hord.2.2.1 hord.2.2.2
    refine ⟨(l, r), ?_, h3⟩
    ext x
    have h4 : x ∈ side e.σ l r ↔ e.σ * x ∈ TameBins.Exhaust.seg l r := Iff.rfl
    rw [h4, ← h2, mem_between h k1 k3 (by gcongr) (by gcongr), ← mul_assoc e.σ, e.sq_dir, one_mul]
  obtain ⟨lr, hlr⟩ := hb.choice
  refine ⟨fun n => (lr n).1, fun n => (lr n).2, hlr.mono fun n h => h.1, ?_⟩
  have hf' : Density f' := by obtain ⟨n, hn⟩ := hord.exists; exact hn.1.density
  set η := θ / (4 * c) with hη
  have hη0 : 0 < η := by positivity
  have hall := AllBut.forall_finset hf' (Finset.range K) fun k _ =>
    profile_sure hρ hε hM hη0 hw hpow k
  have hback : AllBut f fun n X => ∀ k ∈ Finset.range K, ∃ τ : ℝ, 0 < τ ∧ ∀ P,
      NearD {x | e.σ * x ∈ D} f' (fun j => e.σ * X j) τ P →
        |(tallyAt f' (R n) (R₁ n) (Ioo (α n) (β n)) (fun j => e.σ * X j) P k : ℝ) -
          total (ρ k) f' n (e.σ * e.z) (R n) (R₁ n) (α n) (β n)| ≤ η * (β n - α n) := by
    refine AllBut.of_bound hall (.of_forall fun n => le_of_eq ?_)
    exact congrArg ENNReal.toReal (samples_side hf e.dir n {X | ¬∀ k ∈ Finset.range K, ∃ τ : ℝ,
      0 < τ ∧ ∀ P, NearD {x | e.σ * x ∈ D} f' X τ P →
        |(tallyAt f' (R n) (R₁ n) (Ioo (α n) (β n)) X P k : ℝ) -
          total (ρ k) f' n (e.σ * e.z) (R n) (R₁ n) (α n) (β n)| ≤ η * (β n - α n)})
  have hI : ∀ᶠ n in atTop, ∀ k ∈ Finset.range K,
      |total (ρ k) f' n (e.σ * e.z) (R n) (R₁ n) (α n) (β n) / A n - I k| < θ / 2 := by
    refine (Finset.eventually_all _).2 fun k _ => ?_
    refine ((hlim k).eventually (Metric.ball_mem_nhds _ (half_pos hθ))).mono fun n hn => ?_
    rw [Real.dist_eq] at hn
    exact hn
  refine hback.transfer hf ?_
  filter_upwards [hlr, hlen, hI, hAtop.eventually_gt_atTop 0] with n h1 h2 h3 h0
  filter_upwards [ae_not_first hf hD n, Finite.ae_not_last hf D n, ae_mem hf hD n]
    with X g2 g3 g4 hX
  obtain ⟨τ, hτ, h4⟩ := Finite.common_tol (Finset.range K) hX
  refine region_tol hf.integrable hD.interval g2 (fun j => g3 j (g4 j)) e.dir
    (Q := fun u => ∀ k ∈ Finset.range K, |(tally n u k : ℝ) - I k * A n| ≤ θ * A n)
    ⟨τ, hτ, fun P hP k hk => ?_⟩
  have h5 := h4 P hP k hk
  rw [h1.2] at h5
  have h6 := h3 k hk
  have h7 : |total (ρ k) f' n (e.σ * e.z) (R n) (R₁ n) (α n) (β n) - I k * A n| ≤ θ / 2 * A n := by
    have e1 : total (ρ k) f' n (e.σ * e.z) (R n) (R₁ n) (α n) (β n) - I k * A n =
        (total (ρ k) f' n (e.σ * e.z) (R n) (R₁ n) (α n) (β n) / A n - I k) * A n := by field_simp
    rw [e1, abs_mul, abs_of_pos h0]
    exact mul_le_mul_of_nonneg_right h6.le h0.le
  have h8 : η * (β n - α n) ≤ θ / 2 * A n := by
    refine (mul_le_mul_of_nonneg_left h2.2 hη0.le).trans_eq ?_
    rw [hη]; field_simp; norm_num
  linarith [abs_sub_le (tally n (lastIn (lr n).1 (lr n).2 (fun j => e.σ * X j) P) k : ℝ)
    (total (ρ k) f' n (e.σ * e.z) (R n) (R₁ n) (α n) (β n)) (I k * A n)]

end TameBins.Sure
