module

public import Intrinsic.Dyadic

open Filter Finset MeasureTheory Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Intrinsic.Dyadic

abbrev Sample (n : ℕ) := Fin n → Fin (cells n)
abbrev Law (n : ℕ) := CellLaw (Fin (cells n))
variable {n : ℕ}

def Wins (s : Sample n → Scale n) : Prop :=
  ∀ x j, (layout (s x)).score x ≤ (layout j).score x

theorem winner_exists (n : ℕ) : ∃ s : Sample n → Scale n, Wins s := by
  have h (x : Sample n) := exists_min_image (univ : Finset (Scale n))
    (fun i => (layout i).score x) ⟨⟨0,level_pos n⟩,mem_univ _⟩
  choose s _ hs using h
  exact ⟨s,fun x j => hs x j (mem_univ j)⟩

def scaled (P : Law n) (f : ℝ → ℝ) (s : Sample n → Scale n) :=
  n / K n * P.expect (fun x => (layout (s x)).risk P f + 2*(layout (s x)).k/n)

theorem pair_total (hn : 2 ≤ n) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 < T) :
    n / K n * (1 / (K n / (T*n)) *
      ∑ i : Scale n, 2 * (M*(4*(layout i).k)) / ((n:ℝ)-1)^2) ≤ 32*M*T/K n := by
  have hN : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 0 < (n:ℝ)-1 := by linarith
  have hk := Kpos n
  rw [← sum_div, ← mul_sum, ← mul_sum, ← mul_sum]
  refine le_trans (b := n / K n * (1 / (K n / (T*n)) *
    (2 * (M*(4*K n)) / ((n:ℝ)-1)^2))) ?_ ?_
  · gcongr
    exact total n
  have h2 : (n:ℝ)^2 ≤ 4*((n:ℝ)-1)^2 := by nlinarith
  have hn' : (0:ℝ) < n := by linarith
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right h2 hM,h2]

theorem compare (hn : 2 ≤ n) {M T C : ℝ} (hM : 0 ≤ M) (hT : 0 < T) (hC : 0 ≤ C)
    {f : ℝ → ℝ} (hf : Continuous f) (P : Law n)
    (hp : ∀ a, P.p a ≤ M*(1/cells n)) (hm : ∀ i : Scale n, (layout i).Masses P f)
    (s : Sample n → Scale n) (hs : Wins s) (j : Scale n)
    (hj : ((layout j).k:ℝ) = K n/T)
    (hc : (layout j).risk P f ≤ (T/K n)^2 * (1/T^3) + C*(1/(cells n:ℝ))^2) :
    scaled P f s ≤ 13/T + 3*C*(K n/cells n)^2 +
      8*M*((level n:ℝ)/K n) + 128*M*T*(K n)⁻¹ := by
  have hk := Kpos n
  have hg := cells_pos n
  have hn' : (0:ℝ) < n := by positivity
  have h := Layout.selection P hn hf hM hp layout hm s j (fun x => hs x j)
    (show 0 < K n / (T*n) by positivity)
  rw [hj, show Fintype.card (Scale n) = level n from Fintype.card_fin _] at h
  have hb : n/K n * (layout j).risk P f ≤ 1/T + C*(K n/cells n)^2 := by
    refine (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (n:ℝ)/K n)).trans ?_
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (cube n) hk.le)
      (by positivity : 0 ≤ (T/K n)^2 * (1/T^3) + C*(1/(cells n:ℝ))^2)).trans ?_
    apply le_of_eq
    field_simp
  have hm' : n/K n * (level n * (M/n)) = M * ((level n:ℝ)/K n) := by field_simp
  have ht : n/K n * (K n / (T*n)) = 1/T := by field_simp
  have hj' : n/K n * (2*(K n/T)/n) = 2/T := by field_simp
  unfold scaled
  apply le_trans (mul_le_mul_of_nonneg_left h (by positivity))
  have hv := pair_total hn hM hT
  simp only [div_eq_mul_inv] at hb hm' ht hj' hv ⊢
  linarith only [hb,hm',ht,hj',hv]

structure Density (f g : ℝ → ℝ) : Prop where
  cont : Continuous f
  pos : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x
  mass : (∫ x in (0:ℝ)..1, f x) = 1
  deriv : MemLp g 2 (volume.restrict (Ioc 0 1))
  ftc : ∀ l x, 0 ≤ l → l ≤ x → x ≤ 1 → f x - f l = ∫ t in l..x, g t

variable {f g : ℝ → ℝ} (h : Density f g)

def Density.law (h : Density f g) (n : ℕ) : Law n :=
  Layout.law (cells_pos n) h.cont h.pos h.mass

theorem Density.masses (h : Density f g) (i : Scale n) : (layout i).Masses (h.law n) f := by
  unfold layout
  apply Layout.regular_masses

theorem scaled_nonneg (P : Law n) (s : Sample n → Scale n) : 0 ≤ scaled P f s := by
  have := Kpos n
  apply mul_nonneg (by positivity)
  rw [← P.expect_const (n := n) 0]
  exact P.expect_mono fun x => add_nonneg ((layout (s x)).risk_nonneg P f) (by positivity)

/-- Comparison at every fixed dyadic fraction of K. Both the resolution
penalty and the true squared bias are negligible at the oracle scale. -/
theorem resolution_limit (s : ∀ n, Sample n → Scale n) (hs : ∀ n, Wins (s n)) :
    Tendsto (fun n => scaled (h.law n) f (s n)) atTop (𝓝 0) := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0:ℝ) 1) h.cont.continuousOn
  have hM0 := (norm_nonneg _).trans (hM 0 (by simp))
  have hp (n : ℕ) := Layout.mass_bound (cells_pos n) h.cont h.pos h.mass
    (M := M) (fun x hx => (le_abs_self _).trans (by simpa using hM x hx))
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun n =>
    hb.trans_le (scaled_nonneg _ _), fun ε he => ?_⟩
  have hpow := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).inv_tendsto_atTop
  obtain ⟨d,hd,hsmall⟩ := ((eventually_ge_atTop (1:ℕ)).and
    ((hpow.const_mul 13).eventually (gt_mem_nhds (show 13*0 < ε by simpa)))).exists
  let T := (2:ℝ)^d
  have ht : 0 < T := by unfold T; positivity
  have hε : 13/T < ε := by rw [div_eq_mul_inv]; exact hsmall
  obtain ⟨δ,C,hδ,hC,hcomp⟩ := Layout.comparator h.cont h.deriv h.ftc
    (show 0 < 1/T^3 by positivity)
  have lim := (((tendsto_const_nhds (x := 13/T) (f := atTop)).add
    ((small_mesh.pow 2).const_mul (3*C))).add (small_card.const_mul (8*M))).add
      (K_top.inv_tendsto_atTop.const_mul (128*M*T))
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at lim
  filter_upwards [eventually_ge_atTop 2, level_top.eventually (eventually_ge_atTop d),
    (K_top.inv_tendsto_atTop.const_mul T).eventually
      (gt_mem_nhds (show T*0 < δ by simpa)), lim.eventually (gt_mem_nhds hε)] with n hn hm hw hr
  let j : Scale n := ⟨level n-d, by omega⟩
  have hj : ((layout j).k:ℝ) = K n/T := by
    rw [count, eq_div_iff ht.ne', show j.val = level n - d from rfl]
    unfold T K
    rw [← pow_add,Nat.sub_add_cancel hm]
  have width : (layout j).q * (1/(cells n:ℝ)) = T/K n := by
    have hsize := (layout j).size
    rw [hj] at hsize
    have := Kpos n
    have := cells_pos n
    field_simp at hsize ⊢
    linarith
  have H := hcomp (layout j) (h.law n) (h.masses j)
    (by rw [width,div_eq_mul_inv]; exact hw)
  rw [width] at H
  exact (compare hn hM0 ht hC h.cont (h.law n) (hp n) h.masses (s n) (hs n) j hj H).trans_lt hr

end OracleCount.Intrinsic.Dyadic
