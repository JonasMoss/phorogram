module

public import Information.SharpLowBlock
import Mathlib.Tactic

@[expose] public section

/-! # The variance of a block

The variance of the noise of the good bins minus the average over shifted grids is a sum of squared
overlaps, `vq_le`. The average over the shifts of the squared overlaps of a bin with the windows is
close to 2/3 if the bin and the windows have nearly the same width, `ov_lower`. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal
noncomputable section
namespace OracleCount.Information
open OracleCount.CLT

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {n p κ : ℕ} {F M : ℝ}

/-- Covariance of the noise of two bins. -/
def cv (μ : Measure ℝ) (n : ℕ) (e g : ℝ × ℝ) : ℝ :=
  ∫ w, (nz μ n e w - dn μ e)*(nz μ n g w - dn μ g) ∂poissonSample μ n

theorem vq_eq (hn : 0 < n) {G : Finset (ℝ × ℝ)} {W : Fin p → Fin κ → ℝ × ℝ}
    (hG : ∀ e ∈ G, e.1 < e.2) (hW : ∀ φ k, (W φ k).1 < (W φ k).2) :
    vq μ n G W = ∑ e ∈ G, ∑ g ∈ G, cv μ n e g - 2/p*∑ e ∈ G, ∑ φ, ∑ k, cv μ n e (W φ k) +
      1/p^2*∑ φ, ∑ k, ∑ φ', ∑ k', cv μ n (W φ k) (W φ' k') := by
  set P := poissonSample μ (n:ℝ≥0)
  let x (e : ℝ × ℝ) (w : Batch) := nz μ n e w - dn μ e
  have L {e : ℝ × ℝ} (h : e.1 < e.2) : MemLp (x e) 2 P := (nz_L2 hn h).sub (memLp_const _)
  have ii {e g : ℝ × ℝ} (h : e.1 < e.2) (h' : g.1 < g.2) : Integrable (fun w => x e w*x g w) P :=
    (L h).integrable_mul (L h')
  have e0 (w : Batch) : ((qn μ n G w - ∑ e ∈ G, dn μ e) -
      (gn μ n W w - (∑ φ, ∑ k, dn μ (W φ k))/p))^2 =
      ∑ e ∈ G, ∑ g ∈ G, x e w*x g w - 2/p*∑ e ∈ G, ∑ φ, ∑ k, x e w*x (W φ k) w +
      1/p^2*∑ φ, ∑ k, ∑ φ', ∑ k', x (W φ k) w*x (W φ' k') w := by
    have a1 : qn μ n G w - ∑ e ∈ G, dn μ e = ∑ e ∈ G, x e w := by
      rw [qn, ← Finset.sum_sub_distrib]
    have a2 : gn μ n W w - (∑ φ, ∑ k, dn μ (W φ k))/p = (∑ φ, ∑ k, x (W φ k) w)/p := by
      rw [gn, ← sub_div]; simp only [x, Finset.sum_sub_distrib]
    rw [a1, a2]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  unfold vq
  simp only [e0]
  have i1 : Integrable (fun w => ∑ e ∈ G, ∑ g ∈ G, x e w*x g w) P :=
    integrable_finsetSum _ fun e he => integrable_finsetSum _ fun g hg => ii (hG e he) (hG g hg)
  have i2 : Integrable (fun w => 2/p*∑ e ∈ G, ∑ φ, ∑ k, x e w*x (W φ k) w) P :=
    (integrable_finsetSum _ fun e he => integrable_finsetSum _ fun φ _ =>
      integrable_finsetSum _ fun k _ => ii (hG e he) (hW φ k)).const_mul _
  have i3 : Integrable (fun w => 1/p^2*∑ φ, ∑ k, ∑ φ', ∑ k', x (W φ k) w*x (W φ' k') w) P :=
    (integrable_finsetSum _ fun φ _ => integrable_finsetSum _ fun k _ =>
      integrable_finsetSum _ fun φ' _ => integrable_finsetSum _ fun k' _ =>
        ii (hW φ k) (hW φ' k')).const_mul _
  have i12 : Integrable (fun w => ∑ e ∈ G, ∑ g ∈ G, x e w*x g w -
      2/p*∑ e ∈ G, ∑ φ, ∑ k, x e w*x (W φ k) w) P := i1.sub i2
  change ∫ w, _ ∂P = _
  rw [integral_add i12 i3, integral_sub i1 i2, integral_const_mul, integral_const_mul]
  congr 1
  · congr 1
    · rw [integral_finsetSum _ fun e he => integrable_finsetSum _ fun g hg => ii (hG e he) (hG g hg)]
      exact Finset.sum_congr rfl fun e he => integral_finsetSum _ fun g hg => ii (hG e he) (hG g hg)
    · congr 1
      rw [integral_finsetSum _ fun e he => integrable_finsetSum _ fun φ _ =>
        integrable_finsetSum _ fun k _ => ii (hG e he) (hW φ k)]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [integral_finsetSum _ fun φ _ => integrable_finsetSum _ fun k _ => ii (hG e he) (hW φ k)]
      exact Finset.sum_congr rfl fun φ _ => integral_finsetSum _ fun k _ => ii (hG e he) (hW φ k)
  · congr 1
    rw [integral_finsetSum _ fun φ _ => integrable_finsetSum _ fun k _ =>
      integrable_finsetSum _ fun φ' _ => integrable_finsetSum _ fun k' _ => ii (hW φ k) (hW φ' k')]
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [integral_finsetSum _ fun k _ =>
      integrable_finsetSum _ fun φ' _ => integrable_finsetSum _ fun k' _ => ii (hW φ k) (hW φ' k')]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun φ' _ => integrable_finsetSum _ fun k' _ => ii (hW φ k) (hW φ' k')]
    exact Finset.sum_congr rfl fun φ' _ => integral_finsetSum _ fun k' _ => ii (hW φ k) (hW φ' k')

/-- Length of the common part of two bins. -/
def ov (e g : ℝ × ℝ) : ℝ := max 0 (min e.2 g.2 - max e.1 g.1)

theorem ov_nonneg (e g : ℝ × ℝ) : 0 ≤ ov e g := le_max_left _ _

theorem ov_le_left {e : ℝ × ℝ} (g : ℝ × ℝ) (h : e.1 ≤ e.2) : ov e g ≤ e.2-e.1 :=
  max_le (sub_nonneg.mpr h) (sub_le_sub (min_le_left _ _) (le_max_left _ _))

/-- The density of μ on [A,B] is between f₁ and f₂. -/
structure Flat (μ : Measure ℝ) (A B f₁ f₂ : ℝ) : Prop where
  pos : 0 ≤ f₁
  bd : ∀ a b, A ≤ a → a ≤ b → b ≤ B →
    f₁*(b-a) ≤ μ.real (Ico a b) ∧ μ.real (Ico a b) ≤ f₂*(b-a)

omit [IsProbabilityMeasure μ] in
theorem Flat.ov {A B f₁ f₂ : ℝ} (h : Flat μ A B f₁ f₂) {e g : ℝ × ℝ} (h1 : A ≤ e.1) (h2 : e.2 ≤ B) :
    f₁*ov e g ≤ μ.real (Ico e.1 e.2 ∩ Ico g.1 g.2) ∧
      μ.real (Ico e.1 e.2 ∩ Ico g.1 g.2) ≤ f₂*ov e g := by
  rw [Ico_inter_Ico]
  change _ ≤ μ.real (Ico (max e.1 g.1) (min e.2 g.2)) ∧ μ.real (Ico (max e.1 g.1) (min e.2 g.2)) ≤ _
  unfold Information.ov
  rcases le_total (max e.1 g.1) (min e.2 g.2) with hl | hl
  · rw [max_eq_right (sub_nonneg.mpr hl)]
    exact h.bd _ _ (h1.trans (le_max_left _ _)) hl ((min_le_left _ _).trans h2)
  · rw [max_eq_left (sub_nonpos.mpr hl), Ico_eq_empty (not_lt.mpr hl)]; simp

theorem cv_lower (hn : 0 < n) {A B f₁ f₂ : ℝ} (h : Flat μ A B f₁ f₂) {e g : ℝ × ℝ} (h1 : A ≤ e.1)
    (h2 : e.2 ≤ B) (he : e.1 < e.2) (hg : g.1 < g.2) :
    2*f₁^2*(ov e g^2/((e.2-e.1)*(g.2-g.1))) ≤ cv μ n e g := by
  have hh := sub_pos.mpr he
  have hh' := sub_pos.mpr hg
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [cv, nz_cov hn he hg, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 := (h.ov (g := g) h1 h2).1
  have h4 : (f₁*ov e g)^2 ≤ μ.real (Ico e.1 e.2 ∩ Ico g.1 g.2)^2 :=
    pow_le_pow_left₀ (mul_nonneg h.pos (ov_nonneg _ _)) h3 2
  set q := μ.real (Ico e.1 e.2 ∩ Ico g.1 g.2)
  have hq : 0 ≤ q := measureReal_nonneg
  calc _ = 2*(f₁*ov e g)^2*(n^2*(e.2-e.1)*(g.2-g.1)) := by ring
    _ ≤ 2*q^2*(n^2*(e.2-e.1)*(g.2-g.1)) := by gcongr
    _ = 2*(n*q)^2*((e.2-e.1)*(g.2-g.1)) := by ring
    _ ≤ (2*(n*q)^2+n*q)*((e.2-e.1)*(g.2-g.1)) := by
      gcongr; linarith [mul_nonneg hn'.le hq]

theorem cv_upper (hn : 0 < n) {A B f₁ f₂ ζ : ℝ} (h : Flat μ A B f₁ f₂) (hf : 0 ≤ f₂) {e g : ℝ × ℝ}
    (h1 : A ≤ e.1) (h2 : e.2 ≤ B) (he : e.1 < e.2) (hg : g.1 < g.2) (hζ : f₂/(n*(g.2-g.1)) ≤ ζ) :
    cv μ n e g ≤ 2*f₂^2*(ov e g^2/((e.2-e.1)*(g.2-g.1))) + ζ := by
  have hh := sub_pos.mpr he
  have hh' := sub_pos.mpr hg
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h3 := (h.ov (g := g) h1 h2).2
  have h5 := ov_le_left g he.le
  set q := μ.real (Ico e.1 e.2 ∩ Ico g.1 g.2)
  have hq : 0 ≤ q := measureReal_nonneg
  have h4 : q^2 ≤ (f₂*ov e g)^2 := pow_le_pow_left₀ hq h3 2
  rw [cv, nz_cov hn he hg]
  have e1 : (2*(n*q)^2+n*q)/(n^2*(e.2-e.1)*(g.2-g.1)) =
      2*q^2/((e.2-e.1)*(g.2-g.1)) + q/(e.2-e.1)/(n*(g.2-g.1)) := by field_simp
  rw [e1]
  refine add_le_add ?_ (le_trans ?_ hζ)
  · rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    linarith [show (f₂*ov e g)^2 = f₂^2*ov e g^2 by ring]
  · refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ hh]
    exact h3.trans (mul_le_mul_of_nonneg_left h5 hf)

/-- The k-th window of width w in the grid shifted by φ/p of a width. -/
def gwin (A w : ℝ) (p : ℕ) (j : ℕ) : ℝ × ℝ := (A + j*(w/p), A + j*(w/p) + w)

theorem gwin_len (A w : ℝ) (p j : ℕ) : (gwin A w p j).2 - (gwin A w p j).1 = w := by simp [gwin]

/-- Average over the grids of the normalized squared overlaps. -/
def avov (e : ℝ × ℝ) (W : Fin p → Fin κ → ℝ × ℝ) : ℝ :=
  (∑ φ, ∑ k, ov e (W φ k)^2/((e.2-e.1)*((W φ k).2-(W φ k).1)))/p

theorem sum_far {φ : ℕ → ℝ} (h0 : ∀ i, 0 ≤ φ i) {p : ℕ} (hz : ∀ i, p ≤ i → φ i = 0) (N : ℕ) :
    ∑ i ∈ Finset.range N, φ i ≤ ∑ i ∈ Finset.range p, φ i := by
  rcases le_total N p with h | h
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun i _ _ => h0 i
  · refine (Finset.sum_subset (Finset.range_mono h) fun i _ hi => hz i ?_).ge
    simpa using hi

theorem sq_sum_le (p : ℕ) : ∑ i ∈ Finset.range p, ((p:ℝ)-(i+1))^2 ≤ (p:ℝ)^3/3 := by
  have h : ∀ q : ℕ, ∑ i ∈ Finset.range q, (i:ℝ)^2 ≤ (q:ℝ)^3/3 := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Finset.sum_range_succ]; push_cast
      have : (0:ℝ) ≤ q := Nat.cast_nonneg q
      nlinarith
  have e := Finset.sum_range_reflect (fun i : ℕ => ((i:ℝ))^2) p
  refine le_trans (le_of_eq ?_) (h p)
  refine (Finset.sum_congr rfl fun i hi => ?_).trans e
  have := Finset.mem_range.mp hi
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring

theorem sq_sum_ge (p : ℕ) : (p:ℝ)^3/3 ≤ ∑ i ∈ Finset.range p, ((p:ℝ)-i)^2 := by
  have h : ∀ q : ℕ, (q:ℝ)^3/3 ≤ ∑ i ∈ Finset.range q, ((i:ℝ)+1)^2 := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Finset.sum_range_succ]; push_cast
      have : (0:ℝ) ≤ q := Nat.cast_nonneg q
      nlinarith
  refine (h p).trans_eq ?_
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring

theorem sum_flat (a : ℕ → ℝ) (p κ : ℕ) :
    ∑ φ : Fin p, ∑ k : Fin κ, a (φ.val + p*k.val) = ∑ j ∈ Finset.range (κ*p), a j := by
  rw [Finset.sum_comm, Finset.sum_range, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  rfl

theorem gwin_ov (A : ℝ) {w : ℝ} (hw : 0 < w) (hp : 0 < p) (i j : ℕ) :
    ov (gwin A w p i) (gwin A w p j) = max 0 (w - |(i:ℝ)-j| * (w/p)) := by
  have h0 : 0 < w/p := by positivity
  unfold ov gwin
  congr 1
  rcases le_total (i:ℝ) j with h | h
  · have h1 := mul_le_mul_of_nonneg_right h h0.le
    rw [min_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonpos (by linarith)]; ring
  · have h1 := mul_le_mul_of_nonneg_right h h0.le
    rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonneg (by linarith)]; ring

/-- Overlaps of one window with all windows. -/
theorem gwin_sum (A : ℝ) {w : ℝ} (hw : 0 < w) (hp : 0 < p) (i N : ℕ) :
    ∑ j ∈ Finset.range N, ov (gwin A w p i) (gwin A w p j)^2 ≤ w^2*(2/3*p+1) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  let φ (d : ℕ) : ℝ := (max 0 (w - (d:ℝ)*(w/p)))^2
  have φ0 (d) : 0 ≤ φ d := sq_nonneg _
  have φz (d : ℕ) (hd : p ≤ d) : φ d = 0 := by
    have : w ≤ d*(w/p) := by
      have h1 : (p:ℝ) ≤ d := by exact_mod_cast hd
      calc w = p*(w/p) := by field_simp
        _ ≤ _ := by gcongr
    simp only [φ]; rw [max_eq_left (by linarith)]; norm_num
  have φe (d : ℕ) (hd : d ≤ p) : φ d = (w/p)^2*((p:ℝ)-d)^2 := by
    have h1 : (d:ℝ) ≤ p := by exact_mod_cast hd
    have h2 : w - d*(w/p) = (w/p)*(p-d) := by field_simp
    simp only [φ]
    rw [h2, max_eq_right (mul_nonneg (by positivity) (by linarith))]; ring
  have e (j : ℕ) : ov (gwin A w p i) (gwin A w p j)^2 = φ (if j < i then i-j else j-i) := by
    rw [gwin_ov A hw hp]
    simp only [φ]
    split_ifs with h
    · rw [Nat.cast_sub h.le, abs_of_nonneg]
      exact sub_nonneg.mpr (Nat.cast_le.mpr h.le)
    · push Not at h
      rw [Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h))]; ring_nf
  have s1 : ∑ d ∈ Finset.range p, φ (d+1) ≤ w^2*(p/3) := by
    have : ∑ d ∈ Finset.range p, φ (d+1) = (w/p)^2*∑ d ∈ Finset.range p, ((p:ℝ)-(d+1))^2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [φe _ (Finset.mem_range.mp hd)]; push_cast; ring
    rw [this]
    calc _ ≤ (w/p)^2*((p:ℝ)^3/3) := by gcongr; exact sq_sum_le p
      _ = _ := by field_simp
  have s2 (K : ℕ) : ∑ d ∈ Finset.range K, φ (d+1) ≤ w^2*(p/3) :=
    (sum_far (fun d => φ0 (d+1)) (fun d hd => φz _ (by omega)) K).trans s1
  have hφ0 : φ 0 = w^2 := by simp [φ, hw.le]
  calc _ ≤ ∑ j ∈ Finset.range (i + (N+1)), ov (gwin A w p i) (gwin A w p j)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => sq_nonneg _
    _ = ∑ j ∈ Finset.range i, φ (i-j) + ∑ j ∈ Finset.range (N+1), φ j := by
      rw [Finset.sum_range_add]
      congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [e, ite_eq_left (Finset.mem_range.mp hj)]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [e, ite_eq_right (by omega)]; congr 1; omega
    _ = ∑ d ∈ Finset.range i, φ (d+1) + (∑ d ∈ Finset.range N, φ (d+1) + w^2) := by
      congr 1
      · rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun j hj => ?_
        have := Finset.mem_range.mp hj
        congr 1; omega
      · rw [Finset.sum_range_succ', hφ0]
    _ ≤ w^2*(p/3) + (w^2*(p/3) + w^2) := by gcongr <;> exact s2 _
    _ = _ := by ring

/-- Overlaps of a bin of width s ≈ w that does not lie near the end of the windows. -/
theorem ov_lower {A w ε : ℝ} (hw : 0 < w) (hp : 0 < p) (hε : 0 ≤ ε) {e : ℝ × ℝ}
    (hs : (1-ε)*w ≤ e.2-e.1) {N : ℕ} (h1 : A + 2*w ≤ e.1) (h2 : e.1 + 2*w ≤ A + N*(w/p)) :
    w^2*p*(2/3-4*ε-8/p) ≤ ∑ j ∈ Finset.range N, ov e (gwin A w p j)^2 := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hδ : 0 < w/p := by positivity
  have hpw : p*(w/p) = w := by field_simp
  let i := ⌊(e.1-A)/(w/p)⌋₊
  have hq : 0 ≤ (e.1-A)/(w/p) := div_nonneg (by linarith) hδ.le
  have i1 : i*(w/p) ≤ e.1-A := (le_div_iff₀ hδ).mp (Nat.floor_le hq)
  have i2 : e.1-A < (i+1)*(w/p) := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)
  have hi1 : p ≤ i := by
    by_contra h
    push Not at h
    have : (i:ℝ)+1 ≤ p := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_right this hδ.le
    linarith
  have hi2 : i + p ≤ N := by
    by_contra h
    push Not at h
    have : (N:ℝ) ≤ i+p := by exact_mod_cast h.le
    have := mul_le_mul_of_nonneg_right this hδ.le
    linarith
  -- one overlap
  have key (j d : ℕ) (hd : d < p) (h : |e.1 - (A + j*(w/p))| ≤ (d+2)*(w/p)) :
      (w/p)^2*((p:ℝ)-d)^2 - 2*w^2*(ε+2/p) ≤ ov e (gwin A w p j)^2 := by
    have hd' : (d:ℝ) < p := by exact_mod_cast hd
    have a1 : (w/p)*(p-d) - w*(ε+2/p) ≤ ov e (gwin A w p j) := by
      refine le_trans ?_ (le_max_right _ _)
      have e1 : (w/p)*(p-d) - w*(ε+2/p) = (1-ε)*w - (d+2)*(w/p) := by field_simp; ring
      rw [e1]
      obtain ⟨b1,b2⟩ := abs_le.mp h
      simp only [gwin]
      have hw1 : (1-ε)*w ≤ w := by nlinarith
      rcases le_total e.2 (A + j*(w/p) + w) with c1 | c1 <;>
      rcases le_total e.1 (A + j*(w/p)) with c2 | c2 <;>
      simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, c1, c2] <;> nlinarith
    set a := (w/p)*(p-d)
    set c := w*(ε+2/p)
    have ha : 0 ≤ a := mul_nonneg hδ.le (by linarith)
    have haw : a ≤ w := by
      calc a ≤ (w/p)*p := by unfold a; gcongr; linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)]
        _ = w := by field_simp
    have hc : 0 ≤ c := by positivity
    have e2 : (w/p)^2*((p:ℝ)-d)^2 - 2*w^2*(ε+2/p) = a^2 - 2*w*c := by unfold a c; ring
    rw [e2]
    have h0 := ov_nonneg e (gwin A w p j)
    rcases le_total a c with hac | hac
    · nlinarith [mul_le_mul_of_nonneg_left hac ha, mul_le_mul_of_nonneg_right haw hc,
        sq_nonneg (ov e (gwin A w p j)), mul_nonneg hw.le hc]
    · have := pow_le_pow_left₀ (sub_nonneg.mpr hac) a1 2
      nlinarith [mul_le_mul_of_nonneg_right haw hc]
  have r1 : ∑ d ∈ Finset.range p, ((w/p)^2*((p:ℝ)-d)^2 - 2*w^2*(ε+2/p)) ≤
      ∑ d ∈ Finset.range p, ov e (gwin A w p (i+d))^2 := by
    refine Finset.sum_le_sum fun d hd => key _ d (Finset.mem_range.mp hd) ?_
    push_cast
    have : (0:ℝ) ≤ d*(w/p) := by positivity
    rw [abs_le]; constructor <;> nlinarith
  have r2 : ∑ d ∈ Finset.range p, ((w/p)^2*((p:ℝ)-d)^2 - 2*w^2*(ε+2/p)) ≤
      ∑ d ∈ Finset.range p, ov e (gwin A w p (i-1-d))^2 := by
    refine Finset.sum_le_sum fun d hd => key _ d (Finset.mem_range.mp hd) ?_
    have hd1 := Finset.mem_range.mp hd
    have : ((i-1-d : ℕ):ℝ) = i-1-d := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    rw [this]
    have : (0:ℝ) ≤ d*(w/p) := by positivity
    rw [abs_le]; constructor <;> nlinarith
  have r3 : ∑ d ∈ Finset.range p, ov e (gwin A w p (i-1-d))^2 ≤
      ∑ j ∈ Finset.range i, ov e (gwin A w p j)^2 := by
    rw [← Finset.sum_range_reflect (fun j => ov e (gwin A w p j)^2) i]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi1) fun _ _ _ => sq_nonneg _)
  have r4 : ∑ j ∈ Finset.range i, ov e (gwin A w p j)^2 + ∑ d ∈ Finset.range p, ov e (gwin A w p (i+d))^2 ≤
      ∑ j ∈ Finset.range N, ov e (gwin A w p j)^2 := by
    rw [← Finset.sum_range_add]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi2) fun _ _ _ => sq_nonneg _
  have r5 : w^2*p*(1/3-2*ε-4/p) ≤ ∑ d ∈ Finset.range p, ((w/p)^2*((p:ℝ)-d)^2 - 2*w^2*(ε+2/p)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have := mul_le_mul_of_nonneg_left (sq_sum_ge p) (sq_nonneg (w/p))
    have e1 : (w/p)^2*((p:ℝ)^3/3) = w^2*p*(1/3) := by field_simp
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [e1] at this
    have e2 : w^2*p*(1/3-2*ε-4/p) = w^2*p*(1/3) - p*(2*w^2*(ε+2/p)) := by ring
    linarith
  have e3 : w^2*p*(2/3-4*ε-8/p) = 2*(w^2*p*(1/3-2*ε-4/p)) := by ring
  linarith

/-- **Upper bound for the variance.** -/
theorem vq_le (hn : 0 < n) (hp : 0 < p) {A B f₁ f₂ ζ w : ℝ} (h : Flat μ A B f₁ f₂) (hf : 0 ≤ f₂)
    (hw : 0 < w) (hB : ∀ (φ : Fin p) (k : Fin κ), (gwin A w p (φ.val+p*k.val)).2 ≤ B)
    {G : Finset (ℝ × ℝ)} (hG : ∀ e ∈ G, A ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ B)
    (hGd : ∀ e ∈ G, ∀ g ∈ G, e ≠ g → Dsj e g) (hζ : f₂/(n*w) ≤ ζ)
    (hζ' : ∀ e ∈ G, f₂/(n*(e.2-e.1)) ≤ ζ) :
    vq μ n G (fun (φ : Fin p) (k : Fin κ) => gwin A w p (φ.val+p*k.val)) ≤
      (2*f₂^2+ζ)*G.card - 4*f₁^2*∑ e ∈ G, avov e (fun (φ : Fin p) (k : Fin κ) => gwin A w p (φ.val+p*k.val))
      + 2*f₂^2*(κ*(2/3+1/p)) + ζ*κ^2 := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have wl (j : ℕ) : (gwin A w p j).1 < (gwin A w p j).2 := by simp [gwin, hw]
  have wA (j : ℕ) : A ≤ (gwin A w p j).1 := by simp only [gwin]; exact le_add_of_nonneg_right (by positivity)
  rw [vq_eq hn (fun e he => (hG e he).2.1) (fun φ k => wl _)]
  have t1 : ∑ e ∈ G, ∑ g ∈ G, cv μ n e g ≤ (2*f₂^2+ζ)*G.card := by
    have : ∀ e ∈ G, ∑ g ∈ G, cv μ n e g ≤ 2*f₂^2+ζ := by
      intro e he
      obtain ⟨a1,a2,a3⟩ := hG e he
      rw [Finset.sum_eq_single_of_mem e he]
      · refine (cv_upper hn h hf a1 a3 a2 a2 (hζ' e he)).trans ?_
        have : ov e e^2/((e.2-e.1)*(e.2-e.1)) ≤ 1 := by
          have hh := sub_pos.mpr a2
          rw [div_le_one (by positivity), ← sq]
          exact pow_le_pow_left₀ (ov_nonneg _ _) (ov_le_left e a2.le) 2
        nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ 2*f₂^2 by positivity)]
      · intro g hg hne
        rw [cv, nz_cov hn a2 (hG g hg).2.1]
        have : Ico e.1 e.2 ∩ Ico g.1 g.2 = ∅ := (hGd e he g hg hne.symm).inter_eq
        rw [this]; simp
    refine (Finset.sum_le_sum this).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have t2 : 2*f₁^2*(p*∑ e ∈ G, avov e (fun (φ : Fin p) (k : Fin κ) => gwin A w p (φ.val+p*k.val))) ≤
      ∑ e ∈ G, ∑ φ : Fin p, ∑ k : Fin κ, cv μ n e (gwin A w p (φ.val+p*k.val)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    obtain ⟨a1,a2,a3⟩ := hG e he
    unfold avov
    rw [mul_div_cancel₀ _ hp'.ne', Finset.mul_sum]
    refine Finset.sum_le_sum fun φ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => cv_lower hn h a1 a3 a2 (wl _)
  have t3 : ∑ φ : Fin p, ∑ k : Fin κ, ∑ φ' : Fin p, ∑ k' : Fin κ,
      cv μ n (gwin A w p (φ.val+p*k.val)) (gwin A w p (φ'.val+p*k'.val)) ≤
      p^2*(2*f₂^2*(κ*(2/3+1/p)) + ζ*κ^2) := by
    have one (φ : Fin p) (k : Fin κ) : ∑ φ' : Fin p, ∑ k' : Fin κ,
        cv μ n (gwin A w p (φ.val+p*k.val)) (gwin A w p (φ'.val+p*k'.val)) ≤
        2*f₂^2*(2/3*p+1) + ζ*(p*κ) := by
      set i := φ.val+p*k.val
      have a (φ' : Fin p) (k' : Fin κ) := cv_upper hn h hf (wA i) (hB φ k) (wl i)
        (wl (φ'.val+p*k'.val)) (ζ := ζ) (by rwa [gwin_len])
      refine (Finset.sum_le_sum fun φ' _ => Finset.sum_le_sum fun k' _ => a φ' k').trans ?_
      simp only [gwin_len, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
      rw [sum_flat (fun j => ov (gwin A w p i) (gwin A w p j)^2) p κ]
      have := gwin_sum A hw hp i (κ*p)
      have h2 : (∑ j ∈ Finset.range (κ*p), ov (gwin A w p i) (gwin A w p j)^2)/(w*w) ≤ 2/3*p+1 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2*f₂^2 by positivity)
      linarith
    refine (Finset.sum_le_sum fun φ _ => Finset.sum_le_sum fun k _ => one φ k).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have t2' := mul_le_mul_of_nonneg_left t2 (show 0 ≤ 2/(p:ℝ) by positivity)
  have t3' := mul_le_mul_of_nonneg_left t3 (show 0 ≤ 1/(p:ℝ)^2 by positivity)
  have e2 : 2/(p:ℝ)*(2*f₁^2*(p*∑ e ∈ G, avov e (fun (φ : Fin p) (k : Fin κ) => gwin A w p (φ.val+p*k.val)))) =
      4*f₁^2*∑ e ∈ G, avov e (fun (φ : Fin p) (k : Fin κ) => gwin A w p (φ.val+p*k.val)) := by field_simp; ring
  have e3 : 1/(p:ℝ)^2*(p^2*(2*f₂^2*(κ*(2/3+1/p)) + ζ*κ^2)) = 2*f₂^2*(κ*(2/3+1/p)) + ζ*κ^2 := by field_simp
  rw [e2] at t2'
  rw [e3] at t3'
  linarith

end OracleCount.Information
