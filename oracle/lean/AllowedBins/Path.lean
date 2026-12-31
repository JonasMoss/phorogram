module
public import AllowedBins.Dyadic
public import AllowedBins.Recursion
public import Penalised.FastModulus
import Mathlib.Tactic

/-! On the good event of one sample, the noise of every set of bins is at most a constant times the
number of bins plus the log variation plus 1/τ plus u. -/
open Set MeasureTheory Real
noncomputable section
@[expose] public section
namespace OracleCount.AllowedBins
open PseudoRegular SharpRisk

variable {p : ℝ → ℝ → Prop} {n N d : ℕ} {f g : ℝ → ℝ} {X : Fin n → ℝ} {B C : Bins}
  {M K u s τ l h : ℝ}

theorem cells_sum {μ : Measure ℝ} {w : Batch} (hr : w ∉ Rough μ M n N d 0 1)
    (hz : Z μ M n N K d 0 1 w < exp u) :
    ∑ e ∈ build p d 0 1, cellNoise μ M n e.1 e.2 w ≤ 2*K*(build p d 0 1).card + 2*u := by
  have h1 := (prod_le (p := p) zero_lt_one w).trans_lt hz
  simp only [gain] at h1
  rw [← exp_sum, exp_lt_exp] at h1
  have h2 : ∑ e ∈ build p d 0 1, (min (cellNoise μ M n e.1 e.2 w) N/2-K) =
      (∑ e ∈ build p d 0 1, cellNoise μ M n e.1 e.2 w)/2 - K*(build p d 0 1).card := by
    rw [Finset.sum_div, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e he => by rw [min_eq_left (not_rough hr e he).le]
  rw [h2] at h1
  linarith

theorem build_width (hh : 0 < h) : ∀ e ∈ build p d l h, h/2^d ≤ e.2-e.1 := by
  induction d generalizing l h with
  | zero => intro e he; rw [build, Finset.mem_singleton] at he; subst he; simp
  | succ d ih =>
    have h1 : h/2^(d+1) = h/2/2^d := by rw [div_div, ← pow_succ']
    unfold build
    split_ifs
    · intro e he
      rw [h1]
      rcases Finset.mem_union.1 he with he | he
      · exact ih (half_pos hh) e he
      · exact ih (half_pos hh) e he
    · intro e he
      rw [Finset.mem_singleton] at he
      subst he
      simpa using div_le_self hh.le (one_le_pow₀ one_le_two)

/-- The empirical minus the true distribution function. -/
def err (f : ℝ → ℝ) (X : Fin n → ℝ) (t : ℝ) : ℝ := sampleMass X 0 t - prim f t

theorem massErr_eq (hl : 0 ≤ l) (hh : l ≤ h) : massErr f X l h = err f X h - err f X l := by
  have := sampleMass_split X hl hh
  unfold massErr err
  linarith

theorem residual_draw (hf : Dens f g) (hn : 0 < n) (X : Fin n → ℝ) (hl : 0 ≤ l) (hh : l ≤ h)
    (h1 : h ≤ 1) : PseudoRegular.residual (densLaw f) n (draw n X) l h = n*massErr f X l h := by
  rw [← Penalised.Extreme.centered_eq hf hn X hl hh h1]
  simp [PseudoRegular.residual, Penalised.Extreme.centered, Penalised.Extreme.count,
    Penalised.Extreme.mean, countIn, draw, indicator_apply]
  congr

/-- The bins of C lie in bins of B, and those that are not bins of B have width at least τ. -/
def Cut (τ : ℝ) (B C : Bins) : Prop :=
  ∀ c ∈ C, ∃ b ∈ B, (b.1 ≤ c.1 ∧ c.2 ≤ b.2) ∧ (c = b ∨ τ ≤ c.2-c.1)

/-- R bounds the count error of every prefix of every bin of C, divided by n. -/
def Controls (f : ℝ → ℝ) (X : Fin n → ℝ) (C : Bins) (R : ℝ × ℝ → ℝ) : Prop :=
  ∀ c ∈ C, ∀ t ∈ Icc c.1 c.2, |massErr f X c.1 t| ≤ R c

theorem path_noise (hf : Dens f g) (hμ : MassBound (densLaw f) M) (hM : 0 < M) (hn : 0 < n)
    (hK : 0 ≤ K) (hr : draw n X ∉ Rough (densLaw f) M n N d 0 1)
    (hz : Z (densLaw f) M n N K d 0 1 (draw n X) < exp u)
    (hB : FreePartition B) (hs : ∀ e ∈ B, s ≤ e.2-e.1) (hsτ : s ≤ τ) (hτ : 0 < τ)
    (hd : 1/2^d ≤ s) (hC : FreePartition C) (hcut : Cut τ B C)
    {q : ℝ} (hq : 0 ≤ q) (hNq : 16*M*N*2^d ≤ n*q^2) :
    ∃ R : ℝ × ℝ → ℝ, Controls f X C R ∧ (∀ c ∈ C, 0 ≤ R c ∧ R c ≤ 6*q*(c.2-c.1)) ∧
      n*∑ c ∈ C, R c^2/(c.2-c.1) ≤
        384*M*(2*K*(1+4*(1/τ+3*B.card+2*variation B))+2*u) := by
  have := hf.prob
  set W := build (TooLong B τ) d 0 1 with hWdef
  obtain ⟨hcard, hshort⟩ := dyadic hB hs hsτ hτ hd
  rw [← hWdef] at hcard hshort
  have hW : FreePartition W := build_free
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let S : ℝ × ℝ → ℝ := fun e => |swing (densLaw f) n e.1 e.2 (draw n X)|/n
  have hS (e) : 0 ≤ S e := by positivity
  have hG : ∀ e ∈ W, ∀ t ∈ Icc e.1 e.2, |err f X t - err f X e.1| ≤ S e := by
    intro e he t ht
    obtain ⟨h1, h2, h3⟩ := hW.proper e he
    rw [← massErr_eq h1 ht.1, le_div_iff₀ hn', mul_comm, ← abs_of_pos hn', ← abs_mul,
      ← residual_draw hf hn X h1 ht.1 (ht.2.trans h3)]
    exact (residual_le_swing (M := M) n _ (fun l r hl hlr hr =>
      hμ l r (h1.trans hl) hlr (hr.trans h3)) ht).trans (le_abs_self _)
  have hfin : Finer W C := by
    intro c hc e he
    obtain ⟨b, hb, ⟨h1, h2⟩, h3⟩ := hcut c hc
    obtain ⟨h4, h5, h6⟩ := Finset.mem_filter.1 he
    rcases h3 with rfl | h3
    · exact (hshort e h4).2 _ hb h5 h6
    · exact (hshort e h4).1.trans h3
  have hcell (e) (he : e ∈ W) : 0 < e.2-e.1 := sub_pos.2 (hW.proper e he).2.1
  have hS2 (e) (he : e ∈ W) : S e^2 =
      16*M*(e.2-e.1)/n*cellNoise (densLaw f) M n e.1 e.2 (draw n X) := by
    have := hcell e he
    simp only [S, cellNoise, div_pow, sq_abs]
    field_simp
  refine ⟨fun c => ∑ e ∈ meeting W c, 2*S e, ?_, ?_, ?_⟩
  · intro c hc t ht
    obtain ⟨h1, h2, h3⟩ := hC.proper c hc
    rw [massErr_eq h1 ht.1]
    refine (build_path (l := 0) (h := 1) hS zero_lt_one hG h1 ht.1 (by linarith [ht.2])).trans ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun e _ _ => mul_nonneg zero_le_two (hS e)
    rw [Finset.mem_filter] at he
    exact Finset.mem_filter.2 ⟨he.1, he.2.1.trans_le ht.2, he.2.2⟩
  · intro c hc
    refine ⟨Finset.sum_nonneg fun e _ => mul_nonneg zero_le_two (hS e), ?_⟩
    have h1 (e) (he : e ∈ meeting W c) : 2*S e ≤ 2*q*(e.2-e.1) := by
      have he' := (Finset.mem_filter.1 he).1
      have h2 := hcell e he'
      have h3 : S e ≤ q*(e.2-e.1) := by
        refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
        rw [hS2 e he']
        have h4 := (not_rough hr e he').le
        have h5 : 1 ≤ 2^d*(e.2-e.1) := by
          have := build_width zero_lt_one e he'
          rwa [div_le_iff₀' (by positivity)] at this
        have h6 : 16*M*N ≤ n*q^2*(e.2-e.1) := by
          calc _ ≤ 16*M*N*(2^d*(e.2-e.1)) := le_mul_of_one_le_right (by positivity) h5
            _ = 16*M*N*2^d*(e.2-e.1) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hNq h2.le
        calc _ ≤ 16*M*(e.2-e.1)/n*N := mul_le_mul_of_nonneg_left h4 (by positivity)
          _ = (16*M*N)*((e.2-e.1)/n) := by ring
          _ ≤ (n*q^2*(e.2-e.1))*((e.2-e.1)/n) := mul_le_mul_of_nonneg_right h6 (by positivity)
          _ = _ := by field_simp
      linarith
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    nlinarith [meeting_length hW hC hfin hc]
  · have h1 := cover_sum (S := S) hW hC hfin
    have h2 : ∑ e ∈ W, S e^2/(e.2-e.1) =
        16*M/n*∑ e ∈ W, cellNoise (densLaw f) M n e.1 e.2 (draw n X) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      have := hcell e he
      rw [hS2 e he]; field_simp
    have h3 := cells_sum (p := TooLong B τ) hr hz
    rw [← hWdef] at h3
    rw [h2] at h1
    calc _ ≤ n*(24*(16*M/n*∑ e ∈ W, cellNoise (densLaw f) M n e.1 e.2 (draw n X))) :=
          mul_le_mul_of_nonneg_left h1 hn'.le
      _ = 384*M*∑ e ∈ W, cellNoise (densLaw f) M n e.1 e.2 (draw n X) := by field_simp; ring
      _ ≤ 384*M*(2*K*W.card+2*u) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ _ := by gcongr

end OracleCount.AllowedBins
