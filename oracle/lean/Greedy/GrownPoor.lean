import Greedy.GrownNumbers
import Greedy.GrownTheorem

/-!
# CART without a floor

`poor_event`: if the rule allows cuts within a share 1/M of the scale n^(-1/3), then with probability
close to one every pruning of every grown tree has loss at least c (log log M)^(2/3) n^(-2/3).
Theorem 2, part 3, of oracle/entries/fitted-trees.md, for both kinds of rules at once.
-/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace GrownTree
open GreedyStuck OracleCount OracleCount.Penalised GrownNoise

variable {f : ℝ → ℝ} {n : ℕ}

/-- The rule for the cuts puts no floor above n^(-1/3)/M: it is `floorRule` or `realRule` with
M n^(1/3) h ≤ 1, where h = max(w, k/n), or h = w for cuts at every real number. -/
def LowFloor (n : ℕ) (M : ℝ) {X : List ℝ} (A : Rule X) : Prop :=
  (∃ (w : ℝ) (k : ℕ), M * ((n:ℝ)^(1/3:ℝ) * max w (k/n)) ≤ 1 ∧ A = floorRule w k) ∨
    ∃ w : ℝ, M * ((n:ℝ)^(1/3:ℝ) * w) ≤ 1 ∧ A = realRule w

theorem SmoothDensity.shape (hf : SmoothDensity f) : ∃ b B K, Shape (ext f) b B K := by
  obtain ⟨b, hb, hlow⟩ := hf.lower
  obtain ⟨K, hK⟩ := hf.smooth.exists_lipschitzOnWith one_ne_zero (convex_Icc 0 1) isCompact_Icc
  have hlip : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |f x - f y| ≤ K*|x-y| := fun x hx y hy => by
    simpa [Real.dist_eq] using hK.dist_le_mul x hx y hy
  refine ⟨b, max 1 (f 0 + K), K, hf.h1.dens.cont, hb, H1Density.lower_le_one hf.h1 hlow,
    le_max_left _ _, K.2, fun x hx => ?_, fun x hx => ?_, fun x hx y hy => ?_, hf.h1.dens.prim_one⟩
  · rw [ext_eq hx]; exact hlow x hx
  · rw [ext_eq hx]
    refine le_max_of_le_right ?_
    have h1 := (abs_le.mp (hlip x hx 0 ⟨le_rfl, zero_le_one⟩)).2
    rw [sub_zero, abs_of_nonneg hx.1] at h1
    have h2 : (K:ℝ)*x ≤ K := mul_le_of_le_one_right K.2 hx.2
    linarith
  · rw [ext_eq hx, ext_eq hy]; exact hlip x hx y hy

theorem SlopeOn.ext {u v κ : ℝ} (hs : SlopeOn f u v κ) : SlopeOn (OracleCount.ext f) u v κ := by
  have e : ∀ x, u ≤ x → x ≤ v → OracleCount.ext f x = f x := fun x h1 h2 =>
    ext_eq ⟨hs.left.trans h1, h2.trans hs.right⟩
  refine ⟨hs.left, hs.lt, hs.right, hs.pos, hs.slope.imp ?_ ?_⟩ <;>
  · intro h x y h1 h2 h3
    rw [e x h1 (h2.trans h3), e y (h1.trans h2) h3]
    exact h x y h1 h2 h3

/-- Both rules offer cuts near every place away from the ends. -/
theorem LowFloor.rich {X : List ℝ} {A : Rule X} {b B K r M : ℝ} {τ : ℕ → ℝ} (h : LowFloor n M A)
    (hf : Shape f b B K) (hR : Reads f X τ) (hX : X.length = n) (hn : 0 < n)
    (hr : (n:ℝ)^(1/3:ℝ) = r^2) (hrn : r^6 = n) (hM : 0 < M) (hMr : M ≤ r^2) (r6 : 6 ≤ r)
    (r7 : 12*B/b ≤ r) (hp : 8*B/b ≤ √M) (hγ : 2*testGap b r ≤ testLen B M r)
    (hF : Full n ⌈r⌉₊ τ) :
    (∀ l c r, A l c r → Inside l c r) ∧ Rich A (testLen B M r) (testGap b r) := by
  have hb := hf.pos
  have hB := hf.one_le
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hr0 : 0 < r := by linarith
  set p := √M
  have hp2 : p^2 = M := Real.sq_sqrt hM.le
  have hp0 : 0 < p := Real.sqrt_pos.mpr hM
  have hpr : p ≤ r := Real.sqrt_le_iff.mpr ⟨hr0.le, hMr⟩
  have hγ0 : 0 < testGap b r := by unfold testGap; positivity
  have hh0 : 0 < testLen B M r := by unfold testLen; positivity
  have hpb : 8*B ≤ p*b := by rwa [div_le_iff₀ hb] at hp
  have small {w : ℝ} (hw : M*((n:ℝ)^(1/3:ℝ)*w) ≤ 1) : w ≤ testLen B M r/2 := by
    have h1 : w ≤ 1/(p^2*r^2) := by
      rw [le_div_iff₀ (by positivity), hp2]; rw [hr] at hw; linarith
    refine h1.trans ?_
    have h2 : 4*B*p ≤ p^2 := by
      have := hf.le_one
      have : p*b ≤ p := mul_le_of_le_one_right hp0.le this
      nlinarith
    calc 1/(p^2*r^2) ≤ 1/(4*B*p*r^2) := by gcongr
      _ = _ := by unfold testLen; ring
  rcases h with ⟨w, k, hw, rfl⟩ | ⟨w, hw, rfl⟩
  · refine ⟨fun _ _ _ h => h.1, ?_⟩
    have hG1 : r ≤ ⌈r⌉₊ := Nat.le_ceil _
    have hG2 : (⌈r⌉₊:ℝ) < r+1 := Nat.ceil_lt_add_one hr0.le
    have hG3 : 3 ≤ ⌈r⌉₊ := by
      have : (3:ℝ) ≤ ⌈r⌉₊ := by linarith
      exact_mod_cast this
    refine rich_floor hf hR (by intro h; rw [h] at hX; simp at hX; omega) hG3 (by rw [hX]; exact hF)
      ?_ ?_ ?_
    · have : n*b*testGap b r = 6*r := by rw [testGap, ← hrn]; field_simp
      rw [hX, this]; linarith
    · linarith [(le_max_left _ _).trans (small hw)]
    · rw [hX]
      have h1 : n*b*testLen B M r = b*r^4/(2*B*p) := by
        rw [testLen, ← hrn]; change r^6*b*(1/(2*B*p*r^2)) = _; field_simp
      have h2 : (k:ℝ)/n ≤ 1/(p^2*r^2) := by
        rw [hr] at hw
        have := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_max_right w ((k:ℝ)/n))
          (sq_nonneg r)) hM.le).trans hw
        rw [le_div_iff₀ (by positivity), hp2]; linarith
      have h3 : (k:ℝ) ≤ r^4/p^2 := by
        rw [div_le_iff₀ hn'] at h2
        refine h2.trans (le_of_eq ?_); rw [← hrn]; field_simp
      have h4 : 2*(r^4/p^2) ≤ b*r^4/(4*B*p) := by
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
        calc 2*r^4*(4*B*p) = 8*B*(r^4*p) := by ring
          _ ≤ p*b*(r^4*p) := by gcongr
          _ = _ := by ring
      have h5 : 3*r ≤ b*r^4/(4*B*p) := by
        rw [div_le_iff₀ hb] at r7
        rw [le_div_iff₀ (by positivity)]
        calc 3*r*(4*B*p) = 12*B*(r*p) := by ring
          _ ≤ r*b*(r*r) := by gcongr
          _ = b*r^3 := by ring
          _ ≤ _ := by gcongr <;> first | linarith | norm_num
      have h6 : b*r^4/(2*B*p) = b*r^4/(4*B*p) + b*r^4/(4*B*p) := by field_simp; norm_num
      rw [h1, h6]; linarith
  · exact ⟨fun _ _ _ h => h.1, rich_real (by linarith [small hw]) hh0 hγ0.le⟩

/-- **CART without a floor, however it is pruned.** Let f be a positive, nonconstant C^1 density on
[0,1]. There is c > 0 such that, for large n and M ≤ n^(1/3) not too small, the following holds with
probability at least 1 - ε for all rules with M n^(1/3) h ≤ 1 at once. Every pruning of every tree
grown by least squares or likelihood has loss at least c (log log M)^(2/3) n^(-2/3). -/
theorem poor_event (hf : SmoothDensity f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ f 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ (M₀ : ℝ) (N : ℕ), ∀ n : ℕ, N ≤ n → ∀ M : ℝ, M₀ ≤ M →
      M ≤ (n:ℝ)^(1/3:ℝ) → ∃ D : Set (Fin n → ℝ), MeasurableSet D ∧
        1-ε ≤ (iidLaw (densLaw f) n).real D ∧ ∀ᵐ Y ∂iidLaw (densLaw f) n, Y ∈ D →
          ∀ (A : Rule (List.ofFn Y)) (s : Cut (List.ofFn Y) → Cut (List.ofFn Y) → ℝ)
            (l r : Cut (List.ofFn Y)) (T P : Tree (List.ofFn Y)), LowFloor n M A →
            (s = lsScore ∨ s = logScore) → Root l r → Grown A (scoreGain s) l T r → Prunes P T →
            c * Real.log (Real.log M) ^ (2/3:ℝ) * (n:ℝ)^(-(2/3):ℝ) ≤ treeLoss f l P r := by
  obtain ⟨b, B, K, hS⟩ := hf.shape
  obtain ⟨u, v, κ, hs₀⟩ := exists_slopeOn hf.smooth hne
  have hs := hs₀.ext
  have hprob := hf.h1.dens.prob
  have hb := hS.pos
  have hB := hS.one_le
  have huv := sub_pos.mpr hs.lt
  have huv1 : v-u ≤ 1 := by linarith [hs.left, hs.right]
  obtain ⟨ε₀, β, ξ, c₀, k₁, D₀, q₁, hε0, hβ0, hξ0, hk1, Y, hY, H⟩ := numbers hb hS.le_one hB
    hS.lip_pos hs.pos (show 0 < (v-u)/4 by linarith) (by linarith)
  refine ⟨k₁*ξ^2*((v-u)/4), by positivity, fun ε hε => ?_⟩
  set η := min ε (b*(v-u)/8)
  have hη : 0 < η := by positivity
  obtain ⟨L, Λ₀, R, hL, hΛ₀, hR, HN⟩ := nice_prob (K := ⌈2*B+3⌉₊) (Nat.ceil_pos.mpr (by linarith))
    (show 0 < ε₀/16 by positivity) (show 0 ≤ 6*B/b+9 by positivity)
    (show 0 ≤ 6*B/b+5 by positivity) hη
  obtain ⟨Y', hY'⟩ : ∃ Y' : ℝ, max (max Y (Λ₀/ξ)) (max (max R (12*B/b)) (max (6/ε₀) (ξ+1))) ≤ Y' :=
    ⟨_, le_rfl⟩
  simp only [max_le_iff] at hY'
  obtain ⟨⟨y1, y2⟩, ⟨y3, y4⟩, y5, y6⟩ := hY'
  refine ⟨Real.exp (max L (Real.exp (Y'^3))), ⌈Y'^6⌉₊, fun n hn M hM hMn => ?_⟩
  have hY0 : 28 ≤ Y' := hY.trans y1
  have hM0 : 0 < M := (Real.exp_pos _).trans_le hM
  have hlM := (Real.le_log_iff_exp_le hM0).mpr hM
  obtain ⟨m1, m2⟩ := max_le_iff.mp hlM
  have hn1 : Y'^6 ≤ n := Nat.ceil_le.mp hn
  have hn' : (0:ℝ) < n := lt_of_lt_of_le (by positivity) hn1
  have hn0 : 0 < n := by exact_mod_cast hn'
  -- r is the sixth root of n
  obtain ⟨r, hr0, hrn, hr13, hr23⟩ : ∃ r : ℝ, 0 < r ∧ r^6 = n ∧ (n:ℝ)^(1/3:ℝ) = r^2 ∧
      (n:ℝ)^(-(2/3):ℝ) = 1/r^4 := by
    refine ⟨(n:ℝ)^(1/6:ℝ), by positivity, ?_, ?_, ?_⟩
    · rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
    · rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
    · rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le, Real.rpow_neg hn'.le, one_div]; norm_num
  have hrY : Y' ≤ r := le_of_pow_le_pow_left₀ (by norm_num : 6 ≠ 0) hr0.le (by rw [hrn]; exact hn1)
  have hMr : M ≤ r^2 := by rw [← hr13]; exact hMn
  have hl1 : 1 ≤ Real.log M := hL.trans m1
  have hll0 : 0 ≤ Real.log (Real.log M) := Real.log_nonneg hl1
  -- y is the cube root of log log M
  obtain ⟨y, hy0, hy, hy2⟩ : ∃ y : ℝ, 0 ≤ y ∧ y^3 = Real.log (Real.log M) ∧
      Real.log (Real.log M)^(2/3:ℝ) = y^2 := by
    refine ⟨Real.log (Real.log M)^(1/3:ℝ), by positivity, ?_, ?_⟩
    · rw [← Real.rpow_natCast, ← Real.rpow_mul hll0]; norm_num
    · rw [← Real.rpow_natCast, ← Real.rpow_mul hll0]; norm_num
  obtain ⟨z1, z2, z3⟩ := big_facts Y' hY0 hM0 hy0 hy m2
  have hYY : Real.exp (Y^3) ≤ Real.log M := by
    refine le_trans (Real.exp_le_exp.mpr ?_) m2
    have : 0 ≤ Y := by linarith
    gcongr
  obtain ⟨S1, S2⟩ := H n r M y (y1.trans hrY) hrn hM0 hMr hy0 hy hYY
  have hy1 : 1 ≤ y := by linarith
  have hyl : ξ*y ≤ Real.log M := by
    calc ξ*y ≤ y*y := by gcongr; linarith
      _ ≤ y^3 := by nlinarith [mul_nonneg (mul_nonneg hy0 hy0) (sub_nonneg.mpr hy1)]
      _ ≤ _ := z2
  have hΛ : Λ₀ ≤ ξ*y := by
    have := y2.trans z1
    rw [div_le_iff₀ hξ0] at this; linarith
  have hprob' := HN n r M (ξ*y) (y3.trans hrY) hrn m1 hM0 hMr hΛ hyl
  set Q : (ℕ → ℝ) → Prop := Nice n r M (ξ*y) ⌈2*B+3⌉₊ (ε₀/16) (6*B/b+9) (6*B/b+5) η
  have hU := uniform_law hf.h1.dens n
  have hQ := tal_measurable hn0 Q
  refine ⟨unif (ext f) ⁻¹' {u | Q (tal u)}, hU.measurable hQ, ?_, ?_⟩
  · rw [← hf.h1.law_ext, hU.measureReal_preimage hQ.nullMeasurableSet]
    have h1 := probReal_compl_eq_one_sub (μ := iidLaw uniformTime n) hQ
    have h2 : {u : Fin n → ℝ | Q (tal u)}ᶜ = {u | ¬ Q (tal u)} := rfl
    rw [h2] at h1
    have h3 : η ≤ ε := min_le_left _ _
    linarith
  have hns : NullSingletonClass (densLaw f) := ⟨fun x =>
    ((withDensity_absolutelyContinuous _ _).trans
      Measure.restrict_le_self.absolutelyContinuous) (measure_singleton (μ := volume) x)⟩
  have hprob2 : IsProbabilityMeasure (densLaw f) := by rw [← hf.h1.law_ext]; exact hprob
  have hmem := mem_unit hf.h1.dens n
  rw [hf.h1.law_ext] at hmem
  filter_upwards [pi_ae_injective (μ := densLaw f) n, hmem] with S hinj hu hSD A s l r' T P hA hsc
    hroot hT hP
  have hNice : Q (tal (unif (ext f) S)) := hSD
  have hlen : (List.ofFn S).length = n := by simp
  have hreads := reads_tal hS hn0 hinj hu
  have hrr : 1 ≤ r := by linarith
  have hsl := S2.ρ0
  have hpM : 12*B/b ≤ √M := by
    have : y ≤ y^3 := le_self_pow₀ hy1 (by norm_num)
    linarith
  obtain ⟨hin, hrich⟩ := hA.rich hS hreads hlen hn0 hr13 hrn hM0 hMr (by linarith)
    (y4.trans hrY) (le_trans (by gcongr; norm_num) hpM) S1.half hNice.1
  -- the good places
  have e1 : n*shortLen ξ y r = ξ*y*r^4 := by rw [shortLen, ← hrn]; field_simp
  have hΛ1 : 1 ≤ ξ*y := hΛ₀.trans hΛ
  have hr4 : 1 ≤ r^4 := one_le_pow₀ hrr
  have h1r : 1 ≤ ξ*y*r^4 := one_le_mul_of_one_le_of_one_le hΛ1 hr4
  have hM1 : 1 ≤ M := by
    rw [← Real.exp_log hM0]; exact Real.one_le_exp (by linarith)
  have hceil : ((blockSteps r (ξ*y) : ℕ):ℝ) < ξ*y*r^4+1 := Nat.ceil_lt_add_one (by positivity)
  have hlr : Real.log M ≤ r := by
    have : √M ≤ r := Real.sqrt_le_iff.mpr ⟨hr0.le, hMr⟩
    linarith
  obtain ⟨Z, Z1, Z2, Z3, Z4⟩ := good_places hS hreads hlen hs (ρ := shortLen ξ y r) (ε := ε₀) hNice
    hsl (by rw [e1]; exact h1r) (by rw [e1]; exact Nat.le_ceil _) (by rw [e1]; linarith)
    (Nat.ceil_le_ceil ((div_le_self (by positivity) hM1).trans
      (le_mul_of_one_le_left (by positivity) hΛ1))) S1.t0 (by
      refine Nat.ceil_le.mpr ?_
      rw [← hrn]
      calc ξ*y*r^4 ≤ r*r^4 := by gcongr; exact hyl.trans hlr
        _ = r^5 := by ring
        _ ≤ r^6 := pow_le_pow_right₀ hrr (by norm_num))
    (Nat.le_ceil _) (by linarith) (by positivity) (by
      have h6 := y5.trans hrY
      rw [div_le_iff₀ hε0] at h6
      rw [shortLen, ← hrn, div_le_iff₀ (by positivity)]
      calc (3:ℝ) ≤ r*ε₀/2 := by linarith
        _ ≤ r^2*ε₀/2 := by gcongr; exact le_self_pow₀ hrr (by norm_num)
        _ = ε₀/2*(1/r^2)^2*r^6 := by field_simp
        _ ≤ _ := by gcongr) hη.le (by
      have : η ≤ b*(v-u)/8 := min_le_right _ _
      rw [div_le_iff₀ hb]; linarith)
  have hroot1 : l.x < r'.x := by rw [hroot.left, hroot.right]; exact zero_lt_one
  have hρ1 : shortLen ξ y r ≤ 1 := by
    rw [shortLen, div_le_one (by positivity)]
    calc ξ*y ≤ r := hyl.trans hlr
      _ ≤ _ := le_self_pow₀ hrr (by norm_num)
  have main := cost_lower hS hreads hlen hs S1 S2 hsc hin hrich Z1 Z2 Z3 hP hT hroot.left.ge
    hroot.right.le (by rw [hroot.left, hroot.right, sub_zero]; exact hρ1)
  have hlegal := hT.legal.prune hP
  have ii (a b : ℝ) : IntervalIntegrable (OracleCount.ext f) volume a b :=
    hS.cont.intervalIntegrable _ _
  have ii2 (a b : ℝ) : IntervalIntegrable (fun x => OracleCount.ext f x ^ 2) volume a b :=
    (hS.cont.pow 2).intervalIntegrable _ _
  rw [← treeLoss_ext hroot, treeLoss_eq hlegal hin hroot1 (ii _ _) (ii2 _ _),
    loss_cost hS.cont (hlegal.inside hin hroot1)]
  have h7 : 0 ≤ err (OracleCount.ext f) l r'^2/(r'.x-l.x) :=
    div_nonneg (sq_nonneg _) (sub_pos.mpr hroot1).le
  have h8 := mul_le_mul_of_nonneg_left (Z4 l r' hroot.left hroot.right) S2.k0
  have h9 : k₁*ξ^2*((v-u)/4)*Real.log (Real.log M)^(2/3:ℝ)*(n:ℝ)^(-(2/3):ℝ) =
      k₁*shortLen ξ y r^2*((v-u)/4) := by
    rw [hy2, hr23, shortLen]; field_simp
  rw [h9]; linarith

end GrownTree
