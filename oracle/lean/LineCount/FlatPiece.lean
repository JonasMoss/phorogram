module

public import LineCount.PieceCount
import Mathlib.Tactic

/-! # The mean number of bins in an interval where f is monotone and nearly constant

`flat_piece`: the bound C (nq)^{2/3} with a universal constant, for the number of bins that meet an
interval of mass q. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.LineCount
open GeneralPilot SharpRisk SharpCount
variable {f : ℝ → ℝ} {J S S' : Set ℝ} {u w q c c' : ℝ} {n : ℕ}

/-- The number of bins that meet S is bounded in mean by c, for all fits close enough to the
least loss. -/
def MeetBound (J : Set ℝ) (f : ℝ → ℝ) (n : ℕ) (S : Set ℝ) (c : ℝ) : Prop :=
  ∃ U : (Fin n → ℝ) → ℝ, Integrable U (OracleCount.sampleLaw n (tailLaw f)) ∧
    (∫ X, U X ∂OracleCount.sampleLaw n (tailLaw f)) ≤ c ∧
    ∀ᵐ X ∂OracleCount.sampleLaw n (tailLaw f), ∃ τ : ℝ, 0 < τ ∧
      ∀ B, NearIn J f X τ B → (meets X B S : ℝ) ≤ U X

theorem NearIn.mono {X : Fin n → ℝ} {τ τ' : ℝ} {B : Bins} (h : NearIn J f X τ B) (hτ : τ ≤ τ') :
    NearIn J f X τ' B := ⟨h.1, fun C hC => (h.2 C hC).trans (by linarith)⟩

theorem MeetBound.mono (h : MeetBound J f n S c) (hS : S' ⊆ S) (hc : c ≤ c') :
    MeetBound J f n S' c' := by
  obtain ⟨U, h1, h2, h3⟩ := h
  refine ⟨U, h1, h2.trans hc, h3.mono fun X ⟨τ, hτ, hX⟩ => ⟨τ, hτ, fun B hB => ?_⟩⟩
  exact (Nat.cast_le.mpr (meets_mono hS)).trans (hX B hB)

theorem MeetBound.union (h : MeetBound J f n S c) (h' : MeetBound J f n S' c') :
    MeetBound J f n (S ∪ S') (c+c') := by
  obtain ⟨U, h1, h2, h3⟩ := h
  obtain ⟨U', h1', h2', h3'⟩ := h'
  refine ⟨fun X => U X + U' X, h1.add h1', ?_, ?_⟩
  · rw [integral_add h1 h1']; exact add_le_add h2 h2'
  · filter_upwards [h3, h3'] with X ⟨τ, hτ, hX⟩ ⟨τ', hτ', hX'⟩
    refine ⟨min τ τ', lt_min hτ hτ', fun B hB => ?_⟩
    refine (Nat.cast_le.mpr (meets_union X B S S')).trans ?_
    push_cast
    exact add_le_add (hX B (hB.mono (min_le_left _ _))) (hX' B (hB.mono (min_le_right _ _)))

theorem MeetBound.tally (hf : SquareDensity f) (hS : MeasurableSet S) :
    MeetBound J f n S (n*(tailLaw f).real S) := by
  have := hf.prob
  obtain ⟨m1, m2, -, -⟩ := tally_moments (n := n) (ν := tailLaw f) hS
  exact ⟨_, m1, m2.le, ae_of_all _ fun X => ⟨1, one_pos, fun B hB => by
    exact_mod_cast meets_le_tally hB.1.1 S⟩⟩

theorem MeetBound.iUnion {S : ℕ → Set ℝ} {c : ℕ → ℝ} (hf : SquareDensity f)
    (h : ∀ k, MeetBound J f n (S k) (c k)) (m : ℕ) :
    MeetBound J f n (⋃ k ∈ Finset.range m, S k) (∑ k ∈ Finset.range m, c k) := by
  induction m with
  | zero =>
    refine (MeetBound.tally hf MeasurableSet.empty).mono (by simp) (by simp)
  | succ m ih =>
    rw [Finset.sum_range_succ]
    refine (ih.union (h m)).mono (fun x hx => ?_) le_rfl
    simp only [mem_iUnion, Finset.mem_range, exists_prop, mem_union] at hx ⊢
    obtain ⟨k, hk, hx⟩ := hx
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h1 | rfl
    · exact .inl ⟨k, h1, hx⟩
    · exact .inr hx

/-! ### One interval -/

/-- The total variation of a flat density is at most 3/2. -/
theorem Flat.variation {φ γ : ℝ → ℝ} (h : Flat φ) (hD : Dens φ γ)
    (hγ : ∀ x ∈ Ioo (0:ℝ) 1, γ x = deriv φ x) : (∫ x in (0:ℝ)..1, |γ x|) ≤ 3/2 := by
  have h0 := h.bounds 0 ⟨le_rfl, zero_le_one⟩
  have h1 := h.bounds 1 ⟨zero_le_one, le_rfl⟩
  have hae : ∀ᵐ x : ℝ, x ≠ 1 := by simp [ae_iff, measure_singleton]
  have key (s : ℝ) (hs : ∀ x ∈ Ioo (0:ℝ) 1, |γ x| = s*γ x) (hs1 : s = 1 ∨ s = -1) :
      (∫ x in (0:ℝ)..1, |γ x|) ≤ 3/2 := by
    have e1 : (∫ x in (0:ℝ)..1, |γ x|) = s*(φ 1 - φ 0) := by
      rw [hD.ftc, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae (hae.mono fun x hx1 hx => ?_)
      rw [uIoc_of_le zero_le_one] at hx
      exact hs x ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩
    rw [e1]
    rcases hs1 with rfl | rfl <;> linarith
  rcases h.mono with hm | hm
  · refine key 1 (fun x hx => ?_) (.inl rfl)
    have h2 := hm.derivWithin_nonneg (x := x)
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2), ← hγ x hx] at h2
    rw [abs_of_nonneg h2, one_mul]
  · refine key (-1) (fun x hx => ?_) (.inr rfl)
    have h2 := hm.derivWithin_nonpos (x := x)
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2), ← hγ x hx] at h2
    rw [abs_of_nonpos h2]; ring

/-- Monotone on the window, and the values differ by a factor of at most two. -/
structure FlatOn (f : ℝ → ℝ) (a b : ℝ) : Prop where
  mono : MonotoneOn f (Icc a b) ∨ AntitoneOn f (Icc a b)
  ratio : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, f x ≤ 2*f y

theorem FlatOn.flat (h : FlatOn f u (u+w)) (hW : Win f u w q) : Flat (ext (unitFun f u w q)) := by
  have hw := hW.hw
  have hq := hW.hq
  have hmem {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : u+w*x ∈ Icc u (u+w) := by
    constructor <;> nlinarith [hx.1, hx.2]
  have hval {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : ext (unitFun f u w q) x = w/q*f (u+w*x) := ext_eq hx
  have hwq : 0 < w/q := by positivity
  have hrat {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
      ext (unitFun f u w q) x ≤ 2*ext (unitFun f u w q) y := by
    rw [hval hx, hval hy]
    have := mul_le_mul_of_nonneg_left (h.ratio _ (hmem hx) _ (hmem hy)) hwq.le
    linarith
  have hD := hW.h1.dens
  refine ⟨?_, fun x hx => ?_⟩
  · refine h.mono.imp (fun h x hx y hy hxy => ?_) fun h x hx y hy hxy => ?_
    all_goals
      rw [hval hx, hval hy]
      exact mul_le_mul_of_nonneg_left (h (hmem hx) (hmem hy) (by gcongr)) hwq.le
  · have hc := hD.cont.intervalIntegrable (μ := volume) 0 1
    constructor
    · have h1 := intervalIntegral.integral_mono_on (g := fun _ => 2*ext (unitFun f u w q) x)
        zero_le_one hc intervalIntegrable_const fun y hy => hrat hy hx
      rw [hD.mass, intervalIntegral.integral_const, smul_eq_mul] at h1
      linarith
    · have h1 := intervalIntegral.integral_mono_on (f := fun _ => ext (unitFun f u w q) x)
        zero_le_one intervalIntegrable_const (hc.const_mul 2) fun y hy => hrat hx hy
      rw [intervalIntegral.integral_const_mul, hD.mass, intervalIntegral.integral_const,
        smul_eq_mul] at h1
      linarith

/-- Statistics of a sample from a flat density on [0,1]. -/
theorem flat_stat : ∃ C : ℝ, 0 < C ∧ ∀ (φ γ : ℝ → ℝ), Dens φ γ → Flat φ →
    (∫ x in (0:ℝ)..1, |γ x|) ≤ 3/2 → ∀ k : ℕ, ∃ Q : (Fin k → ℝ) → ℝ,
      Integrable Q (iidLaw (densLaw φ) k) ∧
      (∫ Y, Q Y ∂iidLaw (densLaw φ) k) ≤ C*(k:ℝ)^(2/3:ℝ) ∧
      ∀ᵐ Y ∂iidLaw (densLaw φ) k, 0 ≤ Q Y ∧ (2 ≤ cube k → ∃ W V : ℝ, 0 ≤ V ∧
        V + 3*W + 24*cube k*(6*W) ≤ Q Y ∧
        (∀ a b, 0 ≤ a → b ≤ 1 → 1/cube k^2 ≤ b-a →
          ∃ D, Patch (fun _ => True) a b D ∧ k*lossOf φ Y D ≤ W) ∧
        (∀ l r, 0 ≤ l → l ≤ r → r ≤ 1 → r-l ≤ 1/cube k^2 → k*sampleMass Y l r ≤ W) ∧
        ∀ P, FreePartition P → (occupied Y P:ℝ) ≤ V + 24*cube k*(k*histLoss φ Y P)) := by
  obtain ⟨C₁, hC₁, h1⟩ := flat_unit
  obtain ⟨C₂, hC₂, h2⟩ := uniform_majorant
  refine ⟨3*C₂+147*C₁, by positivity, fun φ γ hD hφ hγ k => ?_⟩
  rcases lt_or_ge (cube k) 2 with hk | hk
  · exact ⟨fun _ => 0, integrable_zero _ _ _, by rw [integral_zero]; positivity,
      ae_of_all _ fun Y => ⟨le_rfl, fun h => (hk.not_ge h).elim⟩⟩
  obtain ⟨W, w0, wi, we, hW⟩ := h1 φ γ hD hφ k hk
  obtain ⟨V, v0, vi, ve, hV⟩ := h2 φ γ hD k (cube k) hk (cube_pow k).symm
  have hT : 0 < cube k := by linarith
  refine ⟨fun Y => V Y + (3*W Y + 24*cube k*(6*W Y)),
    vi.add ((wi.const_mul 3).add ((wi.const_mul 6).const_mul _)), ?_, ?_⟩
  · have e1 := integral_add (f := V) (g := fun Y => 3*W Y + 24*cube k*(6*W Y)) vi
      ((wi.const_mul 3).add ((wi.const_mul 6).const_mul _))
    rw [e1, integral_add (wi.const_mul 3) ((wi.const_mul 6).const_mul _), integral_const_mul,
      integral_const_mul, integral_const_mul, cube_sq]
    have e2 : (∫ Y, V Y ∂iidLaw (densLaw φ) k) ≤ 3*C₂*cube k^2 := by
      refine ve.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have := mul_le_mul_of_nonneg_left hγ hC₂.le
      linarith
    have e3 : 3*(∫ Y, W Y ∂iidLaw (densLaw φ) k) ≤ 3*C₁*cube k^2 := by
      have : cube k ≤ cube k^2 := by nlinarith
      have := mul_le_mul_of_nonneg_left this hC₁.le
      linarith
    have e4 : 24*cube k*(6*(∫ Y, W Y ∂iidLaw (densLaw φ) k)) ≤ 144*C₁*cube k^2 := by
      calc _ ≤ 24*cube k*(6*(C₁*cube k)) := by gcongr
        _ = _ := by ring
    linarith
  · filter_upwards [w0, hW, hV] with Y y0 ⟨y1, y2⟩ y3
    have := v0 Y
    exact ⟨by positivity, fun _ => ⟨W Y, V Y, v0 Y, by linarith, y1, y2,
      fun P hP => y3 _ P hP⟩⟩

/-- **One interval.** -/
theorem flat_piece : ∃ C : ℝ, 0 < C ∧ ∀ {J : Set ℝ} {f : ℝ → ℝ}, H1On J f → ∀ u ∈ J, ∀ w > 0,
    0 < (∫ x in u..u+w, f x) → FlatOn f u (u+w) → ∀ n : ℕ,
      MeetBound J f n (Ico u (u+w)) (C*(n*∫ x in u..u+w, f x)^(2/3:ℝ)) := by
  obtain ⟨C, hC, hstat⟩ := flat_stat
  refine ⟨2*C+2324, by positivity, fun {J f} h u huJ w hw hq hflat n => ?_⟩
  have hf := h.density
  have := hf.prob
  have hW := h.win huJ hw hq
  set q := ∫ x in u..u+w, f x
  have hφ := hflat.flat hW
  have hD := hW.h1.dens
  set φ := ext (unitFun f u w q) with hφd
  set ν := n*q
  have hν0 : 0 ≤ ν := by positivity
  rcases le_or_gt ν 1 with hν | hν
  · refine (MeetBound.tally (n := n) hf measurableSet_Ico).mono le_rfl ?_
    rw [hW.real]
    have h1 : ν ≤ ν^(2/3:ℝ) := by
      rcases hν0.eq_or_lt with h0 | h0
      · rw [← h0, Real.zero_rpow (by norm_num)]
      · calc ν = ν^(1:ℝ) := (Real.rpow_one ν).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge h0 hν (by norm_num)
    exact h1.trans (le_mul_of_one_le_left (by positivity) (by linarith))
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => by
    simp only [ν, h0, Nat.cast_zero, zero_mul] at hν; linarith
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hν1 : 0 < ν := by linarith
  have hvar := hφ.variation hD fun x hx => by
    rw [indicator_of_mem (show x ∈ Ioc (0:ℝ) 1 from ⟨hx.1, hx.2.le⟩)]
    refine (Filter.EventuallyEq.deriv_eq ?_).symm
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy using ext_eq hy
  choose Q q1 q2 q3 using hstat _ _ hD hφ hvar
  obtain ⟨i1, i2⟩ := hW.piece.sub_integral (n := n) hf q1 q2
  obtain ⟨m1, m2, m3, m4⟩ := tally_moments (n := n) (ν := tailLaw f)
    (measurableSet_Ico (a := u) (b := u+w))
  rw [hW.real] at m2 m3 m4
  set R := ν^(2/3:ℝ)
  have hR0 : 0 < R := Real.rpow_pos_of_pos hν1 _
  have hR1 : 1 ≤ R := Real.one_le_rpow hν.le (by norm_num)
  have hRν : R ≤ ν := by
    calc R ≤ ν^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hν.le (by norm_num)
      _ = ν := Real.rpow_one ν
  have hR2 : ν/R ≤ R := by
    rw [div_le_iff₀ hR0]
    calc ν = ν^(1:ℝ) := (Real.rpow_one ν).symm
      _ ≤ ν^(2/3+2/3:ℝ) := Real.rpow_le_rpow_of_exponent_le hν.le (by norm_num)
      _ = R*R := Real.rpow_add hν1 _ _
  refine ⟨fun X => Q _ (sub u w (inside X (Ico u (u+w))) X) +
    (12 + (4/ν+1152/R)*((tally X (Ico u (u+w)):ℝ) - ν)^2), i1.add ((integrable_const _).add
      (m3.const_mul _)), ?_, ?_⟩
  · have e1 := integral_add (f := fun X : Fin n → ℝ => Q _ (sub u w (inside X (Ico u (u+w))) X))
      (g := fun X => 12 + (4/ν+1152/R)*((tally X (Ico u (u+w)):ℝ) - ν)^2) i1
      ((integrable_const _).add (m3.const_mul _))
    rw [e1, integral_add (integrable_const _) (m3.const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul]
    have e2 : (∫ X, C*(tally X (Ico u (u+w)):ℝ)^(2/3:ℝ) ∂OracleCount.sampleLaw n (tailLaw f)) ≤
        2*C*R := by
      have hdom (X : Fin n → ℝ) : C*(tally X (Ico u (u+w)):ℝ)^(2/3:ℝ) ≤
          C*R + C*R/ν*(tally X (Ico u (u+w)):ℝ) := by
        set N : ℝ := (tally X (Ico u (u+w)):ℝ)
        have hN : 0 ≤ N := Nat.cast_nonneg _
        have h1 : N^(2/3:ℝ) ≤ R*(1+N/ν) := by
          have h2 : N^(2/3:ℝ) = R*(N/ν)^(2/3:ℝ) := by
            rw [← Real.mul_rpow hν0 (by positivity), mul_div_cancel₀ _ hν1.ne']
          rw [h2]
          refine mul_le_mul_of_nonneg_left ?_ hR0.le
          have h3 := (abs_le.mp (rpow_near_one (x := N/ν) (by positivity))).2
          rcases le_total (N/ν) 1 with h4 | h4
          · have := Real.rpow_le_one (show 0 ≤ N/ν by positivity) h4 (show (0:ℝ) ≤ 2/3 by norm_num)
            have : 0 ≤ N/ν := by positivity
            linarith
          · rw [abs_of_nonneg (by linarith)] at h3; linarith
        calc _ ≤ C*(R*(1+N/ν)) := mul_le_mul_of_nonneg_left h1 hC.le
          _ = _ := by ring
      have hint : Integrable (fun X : Fin n → ℝ => C*R + C*R/ν*(tally X (Ico u (u+w)):ℝ))
          (OracleCount.sampleLaw n (tailLaw f)) := (integrable_const _).add (m1.const_mul _)
      refine (integral_mono_of_nonneg (ae_of_all _ fun X => by positivity) hint
        (ae_of_all _ hdom)).trans ?_
      rw [integral_add (integrable_const _) (m1.const_mul _), integral_const, probReal_univ,
        one_smul, integral_const_mul, m2]
      refine le_of_eq ?_
      field_simp; ring
    have e3 : (4/ν+1152/R)*(∫ X, ((tally X (Ico u (u+w)):ℝ) - ν)^2
        ∂OracleCount.sampleLaw n (tailLaw f)) ≤ 8 + 2304*R := by
      calc _ ≤ (4/ν+1152/R)*(2*ν) := by gcongr
        _ = 8 + 2304*(ν/R) := by field_simp; ring
        _ ≤ _ := by linarith
    linarith [i2.trans e2]
  · filter_upwards [hW.piece.sub_ae hf q3] with X ⟨hQ0, hX⟩
    have hS := sub_subSample X u hw
    set N := (inside X (Ico u (u+w))).card
    have hNt : tally X (Ico u (u+w)) = N := rfl
    rw [hNt]
    set Y := sub u w (inside X (Ico u (u+w))) X
    have hmt (B) (hB : NearIn J f X 1 B) : (meets X B (Ico u (u+w)):ℝ) ≤ N := by
      exact_mod_cast meets_le_tally hB.1.1 _
    have p1 : 0 ≤ 4/ν*((N:ℝ)-ν)^2 := by positivity
    have p2 : 0 ≤ 1152/R*((N:ℝ)-ν)^2 := by positivity
    rcases lt_or_ge (cube N) 2 with h2 | h2
    · refine ⟨1, one_pos, fun B hB => (hmt B hB).trans ?_⟩
      have h3 : (N:ℝ) ≤ 8 := by
        rw [← cube_pow N]
        calc cube N^3 ≤ 2^3 := pow_le_pow_left₀ (cube_nonneg N) h2.le 3
          _ = 8 := by norm_num
      linarith
    rcases lt_or_ge (N:ℝ) (ν/2) with h3 | h3
    · refine ⟨1, one_pos, fun B hB => (hmt B hB).trans ?_⟩
      have h4 : ν ≤ 4/ν*((N:ℝ)-ν)^2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hν1]
        nlinarith
      linarith
    have hN' : (0:ℝ) < N := by linarith
    have hN : 0 < N := by exact_mod_cast hN'
    have hT : 0 < cube N := by linarith
    obtain ⟨W, V, hV0, hsum, w1, w2, hV⟩ := hX h2
    let K := 24*cube N*(N*(2*((n/N:ℝ)^2*w)))
    have hK : 0 ≤ K := by positivity
    refine ⟨1/(K+1), by positivity, fun B hB => ?_⟩
    have hcount := hB.count h.upper hf hW huJ hS hn hN (by positivity)
      (show 0 < 1/cube N^2 by positivity)
      (by rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith)
      (show 0 ≤ 24*cube N by positivity) hV0 w1 w2 hV
    refine hcount.trans ?_
    have hF : (∫ x in (0:ℝ)..1, φ x^2) ≤ 4 := by
      have h4 := intervalIntegral.integral_mono_on (g := fun _ => (4:ℝ)) zero_le_one
        ((hD.cont.pow 2).intervalIntegrable (μ := volume) 0 1) intervalIntegrable_const
        fun x hx => by
          have := hφ.bounds x hx
          show φ x^2 ≤ 4
          nlinarith
      simpa using h4
    have hr1 : 24*cube N*(N*(6*(q*n/N-1)^2*(∫ x in (0:ℝ)..1, φ x^2))) ≤
        1152/R*((N:ℝ)-ν)^2 := by
      have h4 : (q*n/N-1)^2 = ((N:ℝ)-ν)^2/N^2 := by
        simp only [ν]; field_simp; ring
      rw [h4]
      have h5 : cube N/N ≤ 2/R := by
        rw [div_le_div_iff₀ hN' hR0]
        have h6 : R ≤ 2*cube N^2 := by
          have h7 : R ≤ (2*(N:ℝ))^(2/3:ℝ) := Real.rpow_le_rpow hν0 (by linarith) (by norm_num)
          rw [Real.mul_rpow (by norm_num) hN'.le, cube_sq] at h7
          have h8 : (2:ℝ)^(2/3:ℝ) ≤ 2 := by
            calc (2:ℝ)^(2/3:ℝ) ≤ 2^(1:ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
          exact h7.trans (by gcongr)
        rw [← cube_pow N]
        nlinarith [mul_le_mul_of_nonneg_left h6 hT.le]
      calc _ ≤ 24*cube N*(N*(6*(((N:ℝ)-ν)^2/N^2)*4)) := by gcongr
        _ = 576*((N:ℝ)-ν)^2*(cube N/N) := by field_simp; ring
        _ ≤ 576*((N:ℝ)-ν)^2*(2/R) := by gcongr
        _ = _ := by ring
    have hr2 : 24*cube N*(N*(2*((n/N:ℝ)^2*w*(1/(K+1))))) ≤ 1 := by
      have h4 : 24*cube N*(N*(2*((n/N:ℝ)^2*w*(1/(K+1))))) = K/(K+1) := by
        simp only [K]; ring
      rw [h4, div_le_one (by positivity)]; linarith
    linarith

end OracleCount.LineCount
