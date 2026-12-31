import Greedy.FewRepair
import Greedy.GrownReads
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# A condition on the counts that makes a place good

`Tame`: between two indices the centred counts follow a given shape, and outside they grow slowly. The
shape is 0 near the multiples of the spacings and high elsewhere. If the counts of the transformed
sample are tame near x, then x is a good place (`tame_good`).
-/

open MeasureTheory Set OracleCount GreedyStuck GreedyAffine GreedyLimits GreedyPool GrownNoise GrownTree
noncomputable section
namespace GreedyFew

variable {n κ M : ℕ} {b A x : ℝ} {X : Fin n → ℝ} {Gs : Finset ℝ} {V0 k0 I0 I1 : ℕ}

/-- The centred counts τ follow the shape y from I0 to I1 and grow slowly outside, on the scales Ks. -/
structure Tame (n V0 : ℕ) (Ks : Set ℕ) (I0 I1 : ℕ) (T θ : ℝ) (y τ : ℕ → ℝ) : Prop where
  shape : ∀ i, I0 ≤ i → i ≤ I1 → |τ i - τ I0 - (y i - y I0)| ≤ θ*T
  right : ∀ k ∈ Ks, ∀ v ≤ 2^k*V0, I1+v ≤ n → |τ (I1+v) - τ I1| ≤ θ*T*(5/3)^k
  left : ∀ k ∈ Ks, ∀ v ≤ 2^k*V0, v ≤ I0 → |τ (I0-v) - τ I0| ≤ θ*T*(5/3)^k

/-- All multiples of the spacings. -/
def grid (Gs : Finset ℝ) : Set ℝ := {t | ∃ g ∈ Gs, ∃ m : ℤ, t = g*m}

theorem grid_nonempty (h : Gs.Nonempty) : (grid Gs).Nonempty := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g*(0:ℤ), g, hg, 0, rfl⟩

/-- 0 up to distance one from the grid, and H from distance two on. -/
def bump (H : ℝ) (Gs : Finset ℝ) (t : ℝ) : ℝ := H * min 1 (max 0 (Metric.infDist t (grid Gs) - 1))

theorem bump_mem {H : ℝ} (hH : 0 ≤ H) (t : ℝ) : 0 ≤ bump H Gs t ∧ bump H Gs t ≤ H := by
  have h1 : 0 ≤ min 1 (max 0 (Metric.infDist t (grid Gs) - 1)) := le_min zero_le_one (le_max_left _ _)
  exact ⟨mul_nonneg hH h1, mul_le_of_le_one_right hH (min_le_left _ _)⟩

theorem bump_lip {H : ℝ} (hH : 0 ≤ H) (s t : ℝ) : |bump H Gs s - bump H Gs t| ≤ H*|s-t| := by
  unfold bump
  rw [← mul_sub, abs_mul, abs_of_nonneg hH]
  refine mul_le_mul_of_nonneg_left ?_ hH
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  refine max_le (abs_nonneg _) ((abs_max_sub_max_le_max _ _ _ _).trans ?_)
  rw [sub_self, abs_zero]
  refine max_le (abs_nonneg _) ?_
  rw [sub_sub_sub_cancel_right]
  have h1 := Metric.infDist_le_infDist_add_dist (s := grid Gs) (x := s) (y := t)
  have h2 := Metric.infDist_le_infDist_add_dist (s := grid Gs) (x := t) (y := s)
  rw [Real.dist_eq] at h1 h2
  rw [abs_sub_comm] at h2
  rw [abs_le]; constructor <;> linarith

theorem bump_near (H : ℝ) {t : ℝ} (h : ∃ g ∈ Gs, ∃ m : ℤ, |t - g*m| ≤ 1) : bump H Gs t = 0 := by
  obtain ⟨g, hg, m, hm⟩ := h
  have h1 := Metric.infDist_le_dist_of_mem (s := grid Gs) (x := t) (y := g*m) ⟨g, hg, m, rfl⟩
  rw [Real.dist_eq] at h1
  unfold bump
  rw [max_eq_left (by linarith), min_eq_right zero_le_one, mul_zero]

theorem bump_far (H : ℝ) (hGs : Gs.Nonempty) {t : ℝ} (h : ∀ g ∈ Gs, ∀ m : ℤ, 2 ≤ |t - g*m|) : bump H Gs t = H := by
  have h1 : 2 ≤ Metric.infDist t (grid Gs) := by
    refine (Metric.le_infDist (grid_nonempty hGs)).mpr ?_
    rintro _ ⟨g, hg, m, rfl⟩
    rw [Real.dist_eq]; exact h g hg m
  unfold bump
  rw [min_eq_left (le_max_of_le_right (by linarith)), mul_one]

/-! ### Places and indices -/

/-- The mean number of observations up to the place s. -/
def idx (b : ℝ) (n : ℕ) (s : ℝ) : ℝ := n*GreedyAffine.cdf b (s/scale n)

theorem idx_diff (hn : 0 < n) (s t : ℝ) :
    idx b n t - idx b n s = scale n^2*((t-s)*(1 + b*((s+t)/scale n - 1)/2)) := by
  have hT := scale_pos hn
  have h3 := GreedyEmpirical.cube n
  unfold idx GreedyAffine.cdf
  rw [← h3]; field_simp; ring

theorem idx_le (hb : 0 < b) (hb' : b ≤ 2) (hn : 0 < n) {s t : ℝ} (h0 : 0 ≤ s) (hst : s ≤ t) (h1 : t ≤ scale n) :
    0 ≤ idx b n t - idx b n s ∧ idx b n t - idx b n s ≤ 2*scale n^2*(t-s) := by
  have hT := scale_pos hn
  rw [idx_diff hn]
  have a1 : 0 ≤ (s+t)/scale n := div_nonneg (by linarith) hT.le
  have a2 : (s+t)/scale n ≤ 2 := (div_le_iff₀ hT).mpr (by linarith)
  have a3 : 0 ≤ 1 + b*((s+t)/scale n - 1)/2 := by nlinarith
  have a4 : 1 + b*((s+t)/scale n - 1)/2 ≤ 2 := by nlinarith
  have a5 : 0 ≤ t-s := by linarith
  refine ⟨by positivity, ?_⟩
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a4 a5) (sq_nonneg (scale n))
  linarith

theorem idx_low (hb : 0 < b) (hb' : b ≤ 2) (hn : 0 < n) {s t : ℝ} (h0 : scale n/4 ≤ s) (hst : s ≤ t) :
    scale n^2/2*(t-s) ≤ idx b n t - idx b n s := by
  have hT := scale_pos hn
  rw [idx_diff hn]
  have a1 : 1/2 ≤ (s+t)/scale n := (le_div_iff₀ hT).mpr (by linarith)
  have a3 : 1/2 ≤ 1 + b*((s+t)/scale n - 1)/2 := by nlinarith
  have a5 : 0 ≤ t-s := by linarith
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a3 a5) (sq_nonneg (scale n))
  linarith

theorem idx_ends (hn : 0 < n) : idx b n 0 = 0 ∧ idx b n (scale n) = n := by
  have hT := scale_pos hn
  unfold idx GreedyAffine.cdf; rw [div_self hT.ne']; constructor <;> simp

/-- Every index belongs to a place. -/
theorem exists_place (hn : 0 < n) {i : ℕ} (hi : i ≤ n) : ∃ s ∈ Icc 0 (scale n), idx b n s = i := by
  have hT := scale_pos hn
  have hc : ContinuousOn (idx b n) (Icc 0 (scale n)) := by unfold idx GreedyAffine.cdf; fun_prop
  have h := intermediate_value_Icc hT.le hc
  rw [(idx_ends hn).1, (idx_ends hn).2] at h
  exact h ⟨Nat.cast_nonneg i, by exact_mod_cast hi⟩

open Classical in
/-- The place of an index. -/
def place (b : ℝ) (n i : ℕ) : ℝ := if h : ∃ s ∈ Icc 0 (scale n), idx b n s = i then h.choose else 0

theorem place_spec (hn : 0 < n) {i : ℕ} (hi : i ≤ n) :
    place b n i ∈ Icc 0 (scale n) ∧ idx b n (place b n i) = i := by
  have h := exists_place (b := b) hn hi
  unfold place; rw [dite_eq_left h]; exact h.choose_spec

/-- The shape as a function of the index, in units of one observation. -/
def shape (b : ℝ) (κ : ℕ) (Gs : Finset ℝ) (n i : ℕ) : ℝ := scale n*bump (high b κ) Gs (place b n i)

/-! ### Counts of a sample -/

theorem cdf_strict (hb : 0 < b) (hb' : b ≤ 2) {s t : ℝ} (h0 : 0 ≤ s) (hst : s < t) : GreedyAffine.cdf b s < GreedyAffine.cdf b t := by
  have e : GreedyAffine.cdf b t - GreedyAffine.cdf b s = (t-s)*(1 - b/2 + b/2*(s+t)) := by unfold GreedyAffine.cdf; ring
  have h2 : 0 < 1 - b/2 + b/2*(s+t) := by
    have : 0 < b/2*(s+t) := mul_pos (by linarith) (by linarith)
    linarith
  have := mul_pos (sub_pos.mpr hst) h2
  linarith

/-- The centred counts of the sample after the transform by its distribution function. -/
def counts (b : ℝ) (X : Fin n → ℝ) : ℕ → ℝ := tal (unif (ext (line b)) X)

/-- The noise at a cut, from the counts at the next indices. -/
theorem noise_read (hb : 0 < b) (hb' : b ≤ 2) (hn : 0 < n) (hX : Function.Injective X)
    (hu : ∀ i, X i ∈ Icc (0:ℝ) 1) {c : Cut (List.ofFn X)} (h0 : 0 ≤ c.x) (h1 : c.x ≤ 1) {ζ E : ℝ}
    (hE : ∀ i ≤ n, idx b n (pos c) - 1 < i → (i:ℝ) < idx b n (pos c) + 1 → |counts b X i - scale n*ζ| ≤ scale n*E) :
    |noiseAt b c - ζ| ≤ E + 2/scale n := by
  have hT := scale_pos hn
  have hR : Reads (ext (line b)) (List.ofFn X) (counts b X) := reads_strict (fun x y h0 hxy h1 => by
    rw [GreedyEmpirical.prim_line_ext b ⟨h0, by linarith⟩, GreedyEmpirical.prim_line_ext b ⟨by linarith, h1⟩]
    exact cdf_strict hb hb' h0 hxy) hn hX hu
  have hlen : (List.ofFn X).length = n := by simp
  have e : (n:ℝ)*prim (ext (line b)) c.x = idx b n (pos c) := by
    rw [GreedyEmpirical.prim_line_ext b ⟨h0, h1⟩, idx, pos, mul_div_cancel_left₀ _ hT.ne']
  have p0 : 0 ≤ pos c := mul_nonneg hT.le h0
  have p1 : pos c ≤ scale n := mul_le_of_le_one_right hT.le h1
  have f0 := (idx_le hb hb' hn le_rfl p0 p1).1
  have f1 := (idx_le hb hb' hn p0 p1 le_rfl).1
  rw [(idx_ends hn).1, sub_zero] at f0
  rw [(idx_ends hn).2] at f1
  set F := idx b n (pos c)
  have a5 : ⌈F⌉₊ ≤ n := Nat.ceil_le.mpr (by linarith)
  have a1 := Nat.floor_le f0
  have a6 : ⌊F⌋₊ ≤ n := by exact_mod_cast a1.trans (by linarith : F ≤ n)
  have b1 := hR.low c ⌊F⌋₊ (by omega) h0 h1 (by rw [hlen, e]; exact a1)
  have b2 := hR.high c ⌈F⌉₊ (by omega) h0 h1 (by rw [hlen, e]; exact Nat.le_ceil _)
  have a4 := Nat.ceil_lt_add_one f0
  have a2 := Nat.lt_floor_add_one F
  have r1 := abs_le.mp (hE _ a6 (by linarith) (by linarith))
  have r2 := abs_le.mp (hE _ a5 (by linarith [Nat.le_ceil F]) a4)
  have ez : scale n*(noiseAt b c - ζ) = c.k - F - scale n*ζ := by
    have : noiseAt b c = ((c.k:ℝ) - n*GreedyAffine.cdf b c.x)/scale n := rfl
    rw [this, show F = n*GreedyAffine.cdf b c.x by simp only [F, idx, pos]; rw [mul_div_cancel_left₀ _ hT.ne']]
    field_simp
  refine le_of_mul_le_mul_left ?_ hT
  rw [← abs_of_pos hT, ← abs_mul, abs_of_pos hT, ez, mul_add, mul_div_cancel₀ _ hT.ne', abs_le]
  constructor <;> linarith [r1.1, r1.2, r2.1, r2.2, Nat.le_ceil F]

/-- Indices next to a cut belong to places next to it. -/
theorem place_near (hb : 0 < b) (hb' : b ≤ 2) (hn : 0 < n) (hT : 2 ≤ scale n) {t : ℝ} (h0 : scale n/4 + 1 ≤ t)
    (h1 : t ≤ scale n) {i : ℕ} (hi : i ≤ n) (i1 : idx b n t - 1 < i) (i2 : (i:ℝ) < idx b n t + 1) :
    |place b n i - t| ≤ 2/scale n^2 := by
  obtain ⟨⟨s0, s1⟩, s2⟩ := place_spec (b := b) hn hi
  set s := place b n i
  have hT2 : 0 < scale n^2 := by positivity
  rw [le_div_iff₀ hT2]
  rcases le_total t s with h | h
  · have := idx_low hb hb' hn (by linarith) h
    rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonpos (by linarith)]
    rcases le_total (scale n/4) s with h2 | h2
    · have := idx_low hb hb' hn h2 h
      linarith
    · have a1 := (idx_le hb hb' hn s0 h2 (by linarith)).1
      have a2 := idx_low (t := t) hb hb' hn le_rfl (by linarith)
      nlinarith

/-- **Tame counts make a good place.** -/
theorem tame_good (hb : 0 < b) (hb' : b ≤ 2) (hn : 0 < n) (hκ : 1 ≤ κ) (hX : Function.Injective X)
    (hu : ∀ i, X i ∈ Icc (0:ℝ) 1) (hGs : Gs.Nonempty) (hT : 2 ≤ scale n)
    (hTb : high b κ*(2/scale n^2) + 2/scale n ≤ tol b κ/4) (h0 : scale n/4 + 1 ≤ x-A)
    (h1 : x + len κ M + A ≤ scale n) (hI0 : (I0:ℝ) ≤ idx b n (x-A)) (hI0' : idx b n (x-A) < I0+1)
    (hI1 : idx b n (x+len κ M+A) ≤ I1) (hI1n : I1 ≤ n) (hV : 12*wid κ*scale n^2 + 1 ≤ V0)
    (hk : 8*high b κ ≤ tol b κ*(5/3)^k0) (hA : A = 6*wid κ*2^k0)
    (h : Tame n V0 (Ici k0) I0 I1 (scale n) (tol b κ/4) (shape b κ Gs n) (counts b X)) :
    ∃ ζ, Good b A κ M Gs x ζ X := by
  have hT0 := scale_pos hn
  have hw := (wid_big hκ).1
  have ht := tol_pos hb hκ
  have hH : 0 ≤ high b κ := by linarith [(tol_high hb hκ).2]
  have hl : 0 < len κ M := by have := len_pos (M := M) hκ; linarith
  have hA0 : 0 < A := by rw [hA]; positivity
  set τ := counts b X
  set ζ := (τ I0 - shape b κ Gs n I0)/scale n with hζ
  have eζ : scale n*ζ = τ I0 - shape b κ Gs n I0 := by rw [hζ]; field_simp
  have sh (i : ℕ) : 0 ≤ shape b κ Gs n i ∧ shape b κ Gs n i ≤ scale n*high b κ :=
    ⟨mul_nonneg hT0.le (bump_mem hH _).1, mul_le_mul_of_nonneg_left (bump_mem hH _).2 hT0.le⟩
  have rd (i : ℕ) (i0 : I0 ≤ i) (i1 : i ≤ I1) : |τ i - scale n*ζ - shape b κ Gs n i| ≤ tol b κ/4*scale n := by
    have := h.shape i i0 i1
    rwa [eζ, show τ i - (τ I0 - shape b κ Gs n I0) - shape b κ Gs n i =
      τ i - τ I0 - (shape b κ Gs n i - shape b κ Gs n I0) by ring]
  have win (c : Cut (List.ofFn X)) (c0 : 0 ≤ c.x) (c1 : c.x ≤ 1) (l1 : x-A ≤ pos c) (l2 : pos c ≤ x+len κ M+A) :
      |noiseAt b c - (ζ + bump (high b κ) Gs (pos c))| ≤ tol b κ/2 := by
    refine (noise_read hb hb' hn hX hu c0 c1 (E := tol b κ/4 + high b κ*(2/scale n^2)) fun i hi i1 i2 => ?_).trans (by linarith)
    have m1 := (idx_le hb hb' hn (by linarith) l1 (by linarith)).1
    have m2 := (idx_le hb hb' hn (by linarith) l2 h1).1
    have j0 : I0 ≤ i := by
      have : (I0:ℝ) < i+1 := by linarith
      exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
    have j1 : i ≤ I1 := by
      have : (i:ℝ) < I1+1 := by linarith
      exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
    have r := abs_le.mp (rd i j0 j1)
    have p1 := place_near hb hb' hn hT (by linarith) (by linarith) hi i1 i2
    have p2 := abs_le.mp ((bump_lip (Gs := Gs) hH (place b n i) (pos c)).trans (mul_le_mul_of_nonneg_left p1 hH))
    have p3 := mul_le_mul_of_nonneg_left p2.1 hT0.le
    have p4 := mul_le_mul_of_nonneg_left p2.2 hT0.le
    change |τ i - _| ≤ _
    unfold shape at r
    rw [abs_le]; constructor <;> linarith [r.1, r.2]
  refine ⟨ζ, fun c c0 c1 l1 l2 hg => ?_, fun c c0 c1 l1 l2 hg => ?_, fun c c0 c1 l1 l2 => ?_, fun i c c0 c1 hc hi => ?_⟩
  · have := win c c0 c1 l1 l2
    rw [bump_near _ hg, add_zero] at this
    linarith
  · have := win c c0 c1 l1 l2
    rw [bump_far _ hGs hg, ← sub_sub] at this
    linarith
  · have h2 := abs_le.mp (win c c0 c1 l1 l2)
    have h3 := bump_mem (Gs := Gs) hH (pos c)
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
  · have hc0 : 0 ≤ pos c := mul_nonneg hT0.le c0
    have hc1 : pos c ≤ scale n := mul_le_of_le_one_right hT0.le c1
    have hki : k0 ≤ i := by
      by_contra hlt
      have h2 : (2:ℝ)^i ≤ 2^k0 := pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 6*wid κ)
      have h4 := abs_le.mp hi
      rcases hc with h | h <;> linarith [h4.1, h4.2]
    have g1 : (5/3:ℝ)^k0 ≤ (5/3)^i := pow_le_pow_right₀ (by norm_num) hki
    have g2 := hk.trans (mul_le_mul_of_nonneg_left g1 ht.le)
    have g3 := le_mul_of_one_le_right ht.le (one_growth i)
    have h2i : (1:ℝ) ≤ 2^i := one_le_pow₀ (by norm_num)
    have hVi : 2*scale n^2*(6*wid κ*2^i) + 1 ≤ ((2^i*V0:ℕ):ℝ) := by
      push_cast
      have := mul_le_mul_of_nonneg_left hV (by positivity : (0:ℝ) ≤ 2^i)
      linarith
    have hh : high b κ*(2/scale n^2) ≥ 0 := by positivity
    refine (noise_read hb hb' hn hX hu c0 c1 (E := tol b κ/4 + tol b κ/4*(5/3)^i + high b κ) fun j hj i1 i2 => ?_).trans (by linarith)
    change |τ j - _| ≤ _
    have grow : 0 ≤ tol b κ/4*(5/3)^i := by positivity
    have inside (j0 : I0 ≤ j) (j1 : j ≤ I1) : |τ j - scale n*ζ| ≤ scale n*(tol b κ/4 + tol b κ/4*(5/3)^i + high b κ) := by
      have r := abs_le.mp (rd j j0 j1)
      have s := sh j
      have := mul_nonneg hT0.le grow
      rw [abs_le]; constructor <;> linarith [r.1, r.2, s.1, s.2]
    have I01 : I0 ≤ I1 := by
      have := (idx_le hb hb' hn (by linarith : 0 ≤ x-A) (by linarith : x-A ≤ x+len κ M+A) h1).1
      exact_mod_cast (by linarith : (I0:ℝ) ≤ I1)
    rcases le_total j I0 with j0 | j0
    · have hv : I0 - j ≤ 2^i*V0 := by
        have m : idx b n (x-A) - idx b n (pos c) ≤ 2*scale n^2*(6*wid κ*2^i) := by
          rcases le_total (pos c) (x-A) with h2 | h2
          · refine (idx_le hb hb' hn hc0 h2 (by linarith)).2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
            linarith [(abs_le.mp hi).1]
          · have := (idx_le hb hb' hn (by linarith) h2 hc1).1
            have : 0 ≤ 2*scale n^2*(6*wid κ*2^i) := by positivity
            linarith
        rw [← Nat.cast_le (α := ℝ), Nat.cast_sub j0]; linarith
      have g := abs_le.mp (h.left i hki _ hv (Nat.sub_le _ _))
      rw [Nat.sub_sub_self j0] at g
      have r := abs_le.mp (rd I0 le_rfl I01)
      have s := sh I0
      rw [abs_le]; constructor <;> linarith [g.1, g.2, r.1, r.2, s.1, s.2]
    · rcases le_total j I1 with j1 | j1
      · exact inside j0 j1
      · have hv : j - I1 ≤ 2^i*V0 := by
          have m : idx b n (pos c) - idx b n (x+len κ M+A) ≤ 2*scale n^2*(6*wid κ*2^i) := by
            rcases le_total (x+len κ M+A) (pos c) with h2 | h2
            · refine (idx_le hb hb' hn (by linarith) h2 hc1).2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
              linarith [(abs_le.mp hi).2]
            · have := (idx_le hb hb' hn hc0 h2 h1).1
              have : 0 ≤ 2*scale n^2*(6*wid κ*2^i) := by positivity
              linarith
          rw [← Nat.cast_le (α := ℝ), Nat.cast_sub j1]; linarith
        have g := abs_le.mp (h.right i hki _ hv (by omega))
        rw [Nat.add_sub_cancel' j1] at g
        have r := abs_le.mp (rd I1 I01 le_rfl)
        have s := sh I1
        rw [abs_le]; constructor <;> linarith [g.1, g.2, r.1, r.2, s.1, s.2]

end GreedyFew
