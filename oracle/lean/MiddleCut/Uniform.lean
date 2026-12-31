import MiddleCut.Frame

/-! # All blocks are good, and every pruning pays the charges -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace MiddleCut
open OracleCount GrownTree

variable {f : ℝ → ℝ} {k : ℕ → ℕ} {b : ℕ → ℕ → ℝ}

theorem mass_near {g : ℝ → ℝ} (hg : Continuous g) {l r v e : ℝ} (hlr : l ≤ r) (h : ∀ x ∈ Icc l r, |g x - v| ≤ e) :
    |(prim g r - prim g l) - (r-l)*v| ≤ e*(r-l) := by
  have h1 : (prim g r - prim g l) - (r-l)*v = ∫ x in l..r, (g x - v) := by
    rw [intervalIntegral.integral_sub (hg.intervalIntegrable _ _) intervalIntegrable_const, prim_sub hg]
    simp
  rw [h1]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := l) (b := r) (C := e) (f := fun x => g x - v) fun x hx => by
    rw [uIoc_of_le hlr] at hx
    exact h x ⟨hx.1.le, hx.2⟩
  rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlr)] at this

/-- What holds for every block of a large sample. -/
structure Tidy (f : ℝ → ℝ) (n : ℕ) (s₀ η : ℝ) (k : ℕ) (b : ℕ → ℝ) (i : ℕ) : Prop where
  short : Short (ext f) n s₀ η (b i) (b (i+1)) (f (b i)) (slope f (b i))
  wide : ∀ m : ℕ, 2 ≤ m → m ≤ 3 → i+m ≤ k → 16*m*f (b i)*(1-5*η) ≤ n*SharpRisk.bias (ext f) (b i) (b (i+m))
  high : ∀ j ≤ 2, i+j < k → height (ext f) (b (i+j)) (b (i+j+1)) ≤ (1+3*η)*f (b i)
  spots : ∀ p ∈ Icc (0:ℝ) 1, |share (prim (ext f)) (b i) (b (i+1)) p - p| ≤ 3*η

theorem share_near {g : ℝ → ℝ} (hg : Continuous g) {l r v η p : ℝ} (hlr : l < r) (hv : 0 < v) (hη : 0 < η) (h1 : η ≤ 1/10)
    (h : ∀ x ∈ Icc l r, |g x - v| ≤ η*v) (hp : p ∈ Icc (0:ℝ) 1) : |share (prim g) l r p - p| ≤ 3*η := by
  have w := sub_pos.mpr hlr
  have u1 : l ≤ l+(r-l)*p := by have := mul_nonneg w.le hp.1; linarith
  have u2 : l+(r-l)*p ≤ r := by have := mul_le_of_le_one_right w.le hp.2; linarith
  have a1 := mass_near hg u1 fun x hx => h x ⟨hx.1, hx.2.trans u2⟩
  have a2 := mass_near hg hlr.le h
  rw [add_sub_cancel_left] at a1
  set d := prim g r - prim g l
  set u := prim g (l+(r-l)*p) - prim g l
  have wv := mul_pos w hv
  have hd : (1-η)*((r-l)*v) ≤ d := by linarith [(abs_le.mp a2).1]
  have d0 : 0 < d := lt_of_lt_of_le (mul_pos (by linarith) wv) hd
  have e : share (prim g) l r p - p = ((u - (r-l)*p*v) - p*(d - (r-l)*v))/d := by
    change u/d - p = _; field_simp; ring
  rw [e, abs_div, abs_of_pos d0, div_le_iff₀ d0]
  have a3 : |p*(d - (r-l)*v)| ≤ η*v*(r-l) := by
    rw [abs_mul, abs_of_nonneg hp.1]; exact (mul_le_of_le_one_left (abs_nonneg _) hp.2).trans a2
  have a4 : η*v*((r-l)*p) ≤ η*v*(r-l) := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right w.le hp.2) (by positivity)
  have a5 : 3*η*((1-η)*((r-l)*v)) ≤ 3*η*d := by gcongr
  refine (abs_sub _ _).trans ?_
  have a6 : 2*η*((r-l)*v) ≤ 3*η*((1-η)*((r-l)*v)) := by nlinarith [mul_pos hη wv]
  linarith

theorem Blocks.tidy (H : Blocks f k b) (hf : SmoothDensity f) (hs : ∀ x ∈ Icc (0:ℝ) 1, slope f x ≠ 0) :
    ∃ s₀ > 0, ∀ η > 0, η ≤ 1/10 → ∀ᶠ n : ℕ in atTop, ∀ i < k n, Tidy f n s₀ η (k n) (b n) i := by
  obtain ⟨s₀, v₀, S, V, h1, h2, h3⟩ := bounds hf hs
  refine ⟨s₀, h1, fun η hη hη1 => ?_⟩
  have hg := hf.h1.dens.cont
  set ζ := min (η*s₀/7) (η*v₀) with hζ
  have ζ0 : 0 < ζ := by positivity
  have z1 : ζ ≤ η*s₀/7 := min_le_left _ _
  have z2 : ζ ≤ η*v₀ := min_le_right _ _
  obtain ⟨Δ, hΔ, md⟩ := modulus hf ζ0
  filter_upwards [H.short hf hs (Δ := Δ/3) (by positivity), H.width (48*η*v₀) (by positivity)] with n w1 w2 i hi
  have mi := H.mem n hi.le
  obtain ⟨q1, q2, q3, q4⟩ := h3 _ mi
  have v0 : 0 < f (b n i) := h2.trans_le q2
  -- the distance of nearby ends
  have dist (j : ℕ) (hj : j ≤ 3) (hk : i+j ≤ k n) : b n (i+j) - b n i ≤ j*(Δ/3) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have := ih (by omega) (by omega)
      have := w1 (i+j) (by omega)
      rw [← add_assoc]; push_cast; linarith
  have near {x : ℝ} {j : ℕ} (hj : j ≤ 3) (hk : i+j ≤ k n) (hx : x ∈ Icc (b n i) (b n (i+j))) :
      |slope f x - slope f (b n i)| ≤ ζ ∧ |f x - f (b n i)| ≤ ζ ∧ |f x - (f (b n i) + slope f (b n i)*(x-b n i))| ≤ ζ*(x-b n i) := by
    have hj' : (j:ℝ) ≤ 3 := by exact_mod_cast hj
    have := dist j hj hk
    have : (j:ℝ)*(Δ/3) ≤ Δ := by nlinarith
    exact md _ mi x ⟨hx.1, hx.2.trans (H.mem n hk).2⟩ (by linarith [hx.2])
  have exte {x : ℝ} {j : ℕ} (hk : i+j ≤ k n) (hx : x ∈ Icc (b n i) (b n (i+j))) : ext f x = f x :=
    ext_eq ⟨mi.1.trans hx.1, hx.2.trans (H.mem n hk).2⟩
  have line (j : ℕ) (hj : j ≤ 3) (hk : i+j ≤ k n) : Line (ext f) (b n i) (b n (i+j)) (f (b n i)) (slope f (b n i)) (η*s₀/7*(b n (i+j) - b n i)) := by
    intro x hx
    rw [exte hk hx]
    refine (near hj hk hx).2.2.trans ?_
    have := sub_nonneg.mpr hx.1
    have := hx.2
    gcongr
  have flat {j : ℕ} (hj : j ≤ 3) (hk : i+j ≤ k n) : ∀ x ∈ Icc (b n i) (b n (i+j)), |ext f x - f (b n i)| ≤ η*f (b n i) := fun x hx => by
    rw [exte hk hx]
    exact (near hj hk hx).2.1.trans (z2.trans (by gcongr))
  have lt := H.lt n i hi
  refine ⟨⟨lt, v0, q1, line 1 (by norm_num) hi, (w2 i hi).trans (by gcongr), ?_⟩, fun m m2 m3 hm => ?_, fun j hj hk => ?_, fun p hp => ?_⟩
  · refine (mass_near hg lt.le (flat (j := 1) (by norm_num) hi)).trans_eq (by ring)
  · -- the smallest block below the bin
    have wj (j : ℕ) (hj : j < m) : 48*f (b n i)*(1-3*η) ≤ n*slope f (b n i)^2*(b n (i+j+1) - b n (i+j))^3 := by
      have hk : i+j ≤ k n := by omega
      have o := near (j := j) (by omega) hk ⟨H.mono n (by omega) hk, le_rfl⟩
      have a1 := (abs_le.mp (w2 (i+j) (by omega))).1
      have a2 := (abs_le.mp o.2.1).1
      have a3 : slope f (b n (i+j))^2 ≤ (1+η)*slope f (b n i)^2 := by
        rw [← sq_abs (slope f (b n (i+j))), ← sq_abs (slope f (b n i))]
        have : |slope f (b n (i+j))| ≤ (1+η/7)*|slope f (b n i)| := by
          have := abs_sub_abs_le_abs_sub (slope f (b n (i+j))) (slope f (b n i))
          have : η*s₀/7 ≤ η/7*|slope f (b n i)| := by rw [mul_div_right_comm]; gcongr
          linarith [o.1]
        have h := pow_le_pow_left₀ (abs_nonneg _) this 2
        refine h.trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      have w := sub_pos.mpr (H.lt n (i+j) (by omega))
      have a4 : (n:ℝ)*slope f (b n (i+j))^2*(b n (i+j+1) - b n (i+j))^3 ≤ (1+η)*(n*slope f (b n i)^2*(b n (i+j+1) - b n (i+j))^3) := by
        calc _ ≤ (n:ℝ)*((1+η)*slope f (b n i)^2)*(b n (i+j+1) - b n (i+j))^3 := by gcongr
          _ = _ := by ring
      have a5 : 48*η*v₀ ≤ 48*η*f (b n i) := by gcongr
      have a6 : ζ ≤ η*f (b n i) := z2.trans (by gcongr)
      have a7 : 48*f (b n i)*(1-2*η) ≤ (1+η)*(n*slope f (b n i)^2*(b n (i+j+1) - b n (i+j))^3) := by linarith
      have a8 : (1+η)*(48*f (b n i)*(1-3*η)) ≤ 48*f (b n i)*(1-2*η) := by nlinarith [mul_pos hη v0, mul_pos (mul_pos hη hη) v0]
      exact le_of_mul_le_mul_left (a8.trans a7) (by linarith)
    obtain ⟨j₀, hj₀, hmin⟩ := (Finset.range m).exists_min_image (fun j => b n (i+j+1) - b n (i+j)) ⟨0, Finset.mem_range.mpr (by omega)⟩
    refine MiddleCut.wide m2 hg h1 hη hη1 (H.mono n (by omega) hm) v0 q1 (line m m3 hm) (x := b n (i+j₀+1) - b n (i+j₀))
      (sub_pos.mpr (H.lt n (i+j₀) (by have := Finset.mem_range.mp hj₀; omega))).le ?_ (wj j₀ (Finset.mem_range.mp hj₀))
    have := Finset.sum_range_sub (fun j => b n (i+j)) m
    rw [add_zero] at this
    rw [← this]
    calc (m:ℝ)*(b n (i+j₀+1) - b n (i+j₀)) = ∑ _j ∈ Finset.range m, (b n (i+j₀+1) - b n (i+j₀)) := by simp; ring
      _ ≤ _ := Finset.sum_le_sum hmin
  · have w := sub_pos.mpr (H.lt n (i+j) hk)
    have a1 := mass_near hg (H.lt n (i+j) hk).le (v := f (b n i)) (e := η*f (b n i)) fun x hx =>
      flat (j := j+1) (by omega) hk x ⟨(H.mono n (by omega) (by omega)).trans hx.1, hx.2⟩
    unfold height
    rw [div_le_iff₀ w]
    have a2 := (abs_le.mp a1).2
    have := mul_pos (mul_pos hη v0) w
    linarith
  · exact share_near hg lt v0 hη hη1 (flat (j := 1) (by norm_num) hi) hp

variable {n : ℕ} {X : Fin n → ℝ} {s₀ η δ : ℝ} {K : ℕ} {a : ℕ → ℝ}

/-- What block i has to pay. -/
def bill (f : ℝ → ℝ) (N : ℕ) (η : ℝ) (a : ℕ → ℝ) (i : ℕ) (X : Fin n → ℝ) : ℝ :=
  height (ext f) (a i) (a (i+1))/n*(dueOf N (fun p => (if slope f (a i) < 0 then 1 else -1)*path (ext f) X (a i) (a (i+1)) p) - 13*(20*η))

/-- **Every pruning pays all bills.** -/
theorem pays (hf : SmoothDensity f) (h₀ : 0 < s₀) (hη : 0 < η) (h1 : η ≤ 1/20) (hn : 0 < n)
    (ha : ∀ i j, i < j → j ≤ K → a i < a j) (H : ∀ i < K, Tidy f n s₀ η K a i)
    (hδ : ∀ i < K, δ*(a (i+1) - a i) ≤ (20*η)^2*(prim (ext f) (a (i+1)) - prim (ext f) (a i)))
    {c : ℕ → ℝ} (hc : ∀ i < K, NearBest δ X (a i) (a (i+1)) (c i)) (N : ℕ) {P : Bins} (hP : Pruned a c 0 K P) :
    ∑ i ∈ Finset.Ico 0 K, bill f N η a i X ≤ ∑ e ∈ P, binLossOf (ext f) X e.1 e.2 := by
  have hg := hf.h1.dens.cont
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have mass {i : ℕ} (hi : i < K) : 0 < prim (ext f) (a (i+1)) - prim (ext f) (a i) := by
    obtain ⟨hlr, hv, _, _, _, hm⟩ := (H i hi).short
    have := mul_pos (sub_pos.mpr hlr) hv
    nlinarith [(abs_le.mp hm).1]
  have hh {i : ℕ} (hi : i < K) : 0 < height (ext f) (a i) (a (i+1)) := div_pos (mass hi) (sub_pos.mpr (H i hi).short.lt)
  have sg (i : ℕ) : (if slope f (a i) < 0 then (1:ℝ) else -1) = 1 ∨ (if slope f (a i) < 0 then (1:ℝ) else -1) = -1 := by
    split_ifs <;> simp
  let C : ℕ → ℝ := fun i => height (ext f) (a i) (a (i+1))/n*(16-260*η)
  have hC {i : ℕ} (hi : i < K) : bill f N η a i X ≤ C i := by
    have := hh hi
    have h2 := (dueOf_mem N (fun p => (if slope f (a i) < 0 then (1:ℝ) else -1)*path (ext f) X (a i) (a (i+1)) p)).2
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hC' {i j : ℕ} (hj : j ≤ 2) (hi : i+j < K) : n*C (i+j) ≤ 16*f (a i)*(1-5*η) := by
    have h2 := (H i (by omega)).high j hj hi
    have v0 := (H i (by omega)).short.height
    have e : n*C (i+j) = height (ext f) (a (i+j)) (a (i+j+1))*(16-260*η) := by simp only [C]; field_simp
    rw [e]
    refine (mul_le_mul_of_nonneg_right h2 (by linarith)).trans ?_
    nlinarith [mul_pos hη v0, mul_pos (mul_pos hη hη) v0]
  have c2 : ∀ i, i+2 ≤ K → C i + C (i+1) ≤ SharpRisk.bias (ext f) (a i) (a (i+2)) := fun i hi => by
    have b := (H i (by omega)).wide 2 le_rfl (by norm_num) hi
    have x0 := hC' (i := i) (j := 0) (by norm_num) (by omega)
    have x1 := hC' (i := i) (j := 1) (by norm_num) (by omega)
    rw [add_zero] at x0
    refine le_of_mul_le_mul_left ?_ n0
    push_cast at b; linarith
  have c3 : ∀ i, i+3 ≤ K → C i + C (i+1) + C (i+2) ≤ SharpRisk.bias (ext f) (a i) (a (i+3)) := fun i hi => by
    have b := (H i (by omega)).wide 3 (by norm_num) le_rfl hi
    have x0 := hC' (i := i) (j := 0) (by norm_num) (by omega)
    have x1 := hC' (i := i) (j := 1) (by norm_num) (by omega)
    have x2 := hC' (i := i) (j := 2) (by norm_num) (by omega)
    rw [add_zero] at x0
    refine le_of_mul_le_mul_left ?_ n0
    push_cast at b; linarith
  refine hP.charge (K := binLossOf (ext f) X) (k := K) (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_) (fun i j hij hj => ?_) le_rfl
  · have w := sub_pos.mpr (H i hi).short.lt
    obtain ⟨⟨x1, x2⟩, _⟩ := hc i hi
    constructor <;> linarith
  · exact stop_pays hg hn (H i hi).short.lt (mass hi) ((H i hi).short.good hg h₀ hη (by linarith) hn) (sg i) (by linarith) N
  · exact cut_pays hg hn (H i hi).short.lt (mass hi) ((H i hi).short.good hg h₀ hη (by linarith) hn) (sg i) (by linarith) (hδ i hi) (hc i hi) N
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
    have e : i+2+m = i+(m+2) := by omega
    rw [e] at hj ⊢
    refine (Finset.sum_le_sum fun l hl => hC (by have := Finset.mem_Ico.mp hl; omega)).trans ((merges hg ha c2 c3 m i hj).trans ?_)
    have hlt := ha i (i+(m+2)) (by omega) hj
    rw [SharpRisk.binLossOf_bias hg X hlt]
    exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (sub_pos.mpr hlt).le)

end MiddleCut
