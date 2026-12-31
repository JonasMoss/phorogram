import OneFraction.Mean
import Mathlib.Tactic

/-! # Below the critical price the best gain in a block has a large mean -/
open Real MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace OracleCount.OneFraction
open AllowedBins SharpRisk Penalised TwoNormal PricedTree

variable {f g : ℝ → ℝ} {n : ℕ} {F : ℝ → ℝ → ℝ} {η l r m M v κ x₁ x₂ : ℝ}

theorem trunc_close {ε : ℝ} (hε : 0 < ε) : ∃ δ K : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < K ∧
    ∫ z : ℝ, |z^2 - (1-δ)*min (z^2) K| ∂gaussianReal 0 1 ≤ ε := by
  have h : Tendsto (fun i : ℕ => ∫ z : ℝ, |z^2 - (1-1/((i:ℝ)+2))*min (z^2) ((i:ℝ)+2)| ∂gaussianReal 0 1) atTop
      (𝓝 (∫ _ : ℝ, (0:ℝ) ∂gaussianReal 0 1)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => z^2) (fun i => by fun_prop) sq_int
      (fun i => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
    · have a : 0 ≤ min (z^2) ((i:ℝ)+2) := le_min (sq_nonneg z) (by positivity)
      have b := min_le_left (z^2) ((i:ℝ)+2)
      have c : 0 < 1/((i:ℝ)+2) := by positivity
      have d : 1/((i:ℝ)+2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) i]
      rw [Real.norm_eq_abs, abs_abs, abs_le]
      constructor <;> nlinarith
    · have h1 : Tendsto (fun i : ℕ => 1/((i:ℝ)+2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h2 : Tendsto (fun i : ℕ => |z^2 - (1-1/((i:ℝ)+2))*z^2|) atTop (𝓝 |z^2 - (1-0)*z^2|) :=
        (tendsto_const_nhds.sub ((tendsto_const_nhds.sub h1).mul_const _)).abs
      rw [show |z^2 - (1-0)*z^2| = 0 by simp] at h2
      refine h2.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_ge (z^2)
      filter_upwards [eventually_ge_atTop N] with i hi
      have : (N:ℝ) ≤ i := by exact_mod_cast hi
      rw [min_eq_left (by linarith)]
  rw [integral_zero] at h
  obtain ⟨i, hi⟩ := (h.eventually_le_const hε).exists
  refine ⟨1/((i:ℝ)+2), (i:ℝ)+2, by positivity, ?_, by positivity, hi⟩
  rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) i]

/-- The payment in the lower bound: nothing outside [x₁,x₂] and nothing for a large deviation. -/
def payLow (f : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (κ x₁ x₂ l r : ℝ) (a b : ℕ) : ℝ :=
  if (x₁ ≤ l ∧ l < r ∧ r ≤ x₂) ∧ |(a:ℝ) - (a+b:ℕ)*share f F l r| ≤ κ*(a+b:ℕ) then st (share f F l r) (a+b) a^2 else 0

theorem half_count {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hn : 8 ≤ n*p) :
    1/2 ≤ binMean p n fun N => if (n:ℝ)*p/2 ≤ N then (1:ℝ) else 0 := by
  have hp : 0 < n*p := by linarith
  have h := binMean_mono h0 h1 n (f := fun N => 1 + (-(4/(n*p)^2)) • ((N:ℝ)-n*p)^2)
    (g := fun N => if (n:ℝ)*p/2 ≤ N then (1:ℝ) else 0) fun N _ => by
      rw [smul_eq_mul]
      split_ifs with h
      · have : 0 ≤ 4/(n*p)^2*((N:ℝ)-n*p)^2 := by positivity
        linarith
      · have h2 := not_le.1 h
        have : 1 ≤ 4/(n*p)^2*((N:ℝ)-n*p)^2 := by
          rw [div_mul_eq_mul_div, one_le_div (by positivity)]
          nlinarith [Nat.cast_nonneg (α := ℝ) N]
        linarith
  rw [binMean_add, binMean_const, binMean_smul, bin_var, smul_eq_mul] at h
  refine le_trans ?_ h
  have : 4/(n*p)^2*(n*p*(1-p)) ≤ 1/2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-- **A large mean gain below the critical price.** -/
theorem best_low (hη' : 0 < η) (hκ : 0 < κ) (hκ2 : κ ≤ η/2) (hv : ¬Bounded v) (hv0 : 0 ≤ v) (G : ℝ) :
    ∃ (J : ℕ) (C : ℝ), ∀ (f g : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (x₁ x₂ : ℝ), Dens f g → Proper F → 0 ≤ x₁ → x₂ ≤ 1 →
      (∀ l r, η ≤ share f F l r ∧ share f F l r ≤ 1-η) →
      (∀ l r, 0 ≤ l → l < r → r ≤ 1 → (densLaw f).real (Ico l (cut F l r)) = share f F l r*(densLaw f).real (Ico l r) ∧
        (densLaw f).real (Ico (cut F l r) r) = (1-share f F l r)*(densLaw f).real (Ico l r)) →
      ∀ (n : ℕ) (l r : ℝ), x₁ ≤ l → l < r → r ≤ x₂ → C ≤ n*(densLaw f).real (Ico l r) →
        G ≤ ∫ X, best F (payLow f F κ x₁ x₂) v J l r (seen F X J l r) ∂iidLaw (densLaw f) n := by
  set G' := max (2*G) 0
  obtain ⟨J, hJ⟩ : ∃ J, G'+1 < meanGain v J := by
    by_contra! h
    exact hv ⟨G'+1, by rintro _ ⟨j, rfl⟩; exact h j⟩
  obtain ⟨δ, K, hδ, hδ1, hK, hclose⟩ := trunc_close (show 0 < 1/(2:ℝ)^J by positivity)
  set y : ℝ → ℝ := fun z => (1-δ)*min (z^2) K
  have ym : Measurable y := by fun_prop
  have yi : Integrable y (gaussianReal 0 1) := (sq_int.inf (integrable_const K)).const_mul (1-δ)
  have yK (z : ℝ) : y z ≤ K := by
    have := min_le_right (z^2) K
    have : 0 ≤ min (z^2) K := le_min (sq_nonneg z) hK.le
    simp only [y]; nlinarith
  have hGY : G' ≤ ∫ Z, gainY y v J Z ∂noise := by
    have h1 := gainY_close (t := v) ym yi J
    have p : (1:ℝ) ≤ 2^J := one_le_pow₀ one_le_two
    have h2 : (2^J-1)*∫ z, |z^2 - y z| ∂gaussianReal 0 1 ≤ 1 := by
      calc _ ≤ (2^J-1)*(1/2^J) := mul_le_mul_of_nonneg_left hclose (by linarith)
        _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
    linarith
  set B := 2^J*K
  have hB : ∀ j < J, ∀ Z, gainY y v j Z ≤ B := fun j hj Z => (gainY_bound yK hK.le hv0 j Z).trans (by
    have : (2:ℝ)^j ≤ 2^J := pow_le_pow_right₀ one_le_two hj.le
    simp only [B]; nlinarith)
  obtain ⟨N₁, hN₁, hcut⟩ := cut_low (η := η) (δ := δ) (κ := κ) (K := K) (L := 2*B) hη' hδ hδ1 hκ hK (by positivity)
  set R := 2/η
  refine ⟨J, max 8 (2*(N₁*R^J)), fun f g F x₁ x₂ hf hF hx₁ hx₂ hq hmass n l r hl hlr hr hC => ?_⟩
  have := hf.prob
  have hq1 : ∀ l r, 0 ≤ share f F l r ∧ share f F l r ≤ 1 := fun l r => ⟨hη'.le.trans (hq l r).1, by linarith [(hq l r).2]⟩
  have R1 : 1 ≤ R := by
    have := (hq 0 0).1; have := (hq 0 0).2
    rw [le_div_iff₀ hη']; linarith
  let S : ℕ → ℝ → ℝ → Set ℕ := fun j l r => {N | (x₁ ≤ l ∧ l < r ∧ r ≤ x₂) ∧ N₁*R^j ≤ (N:ℝ)}
  have low := fun N (hN : N ∈ S J l r) => le_best (F := F) (q := share f F) (E := payLow f F κ x₁ x₂) (t := v) (y := y)
    hq1 ym yi hv0 hB S (fun j hj l r N hN ψ hψ => by
      obtain ⟨⟨a1, a2, a3⟩, hN2⟩ := hN
      obtain ⟨k1, k2⟩ := hF.mem a2
      set q := share f F l r
      have q0 := hq l r
      have R0 : 0 < R := by linarith
      have hj1 : (1:ℝ) ≤ R^(j+1) := one_le_pow₀ R1
      have N1 : (N₁:ℝ) ≤ N := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hj1) hN2
      refine ⟨fun a => if |(a:ℝ) - N*q| ≤ κ*N then st q N a^2 else -(2*B), fun a ha => ?_,
        hcut N (by exact_mod_cast N1) q q0.1 q0.2 ψ hψ⟩
      by_cases hg : |(a:ℝ) - N*q| ≤ κ*N
      · left
        have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg _
        have hN3 : N₁*R^j ≤ η/2*N := by
          have e : N₁*R^(j+1) = N₁*R^j*(2/η) := by rw [pow_succ]; ring
          rw [e, mul_div_assoc', div_le_iff₀ hη'] at hN2; linarith
        obtain ⟨g1, g2⟩ := abs_le.1 hg
        have m1 := mul_le_mul_of_nonneg_left q0.1 hN0
        have m2 := mul_le_mul_of_nonneg_left q0.2 hN0
        have m3 := mul_le_mul_of_nonneg_right hκ2 hN0
        refine ⟨⟨⟨a1, k1, k2.le.trans a3⟩, by linarith⟩, ⟨⟨a1.trans k1.le, k2, a3⟩, ?_⟩, ?_⟩
        · rw [Nat.cast_sub ha]; linarith
        · have e : a+(N-a) = N := Nat.add_sub_cancel' ha
          simp only [payLow, e]
          rw [ite_eq_left hg, ite_eq_left ⟨⟨a1, a2, a3⟩, hg⟩]
      · right; simp only [hg, ite_false]; exact le_rfl) le_rfl hN
      (⟨monotone_id, LipschitzWith.id, convexOn_id convex_univ⟩ : Grid.Convex fun u => u)
  rw [seen_mean hF J hlr (hx₁.trans hl) (hr.trans hx₂) hmass hq1 n]
  set p := (densLaw f).real (Ico l r)
  have p0 : 0 ≤ p := measureReal_nonneg
  have p1 : p ≤ 1 := measureReal_le_one
  have G0 : 0 ≤ G' := le_max_right _ _
  have h1 := mul_le_mul_of_nonneg_left (half_count p0 p1 ((le_max_left _ _).trans hC)) G0
  have h2 := binMean_smul p n G' fun N => if (n:ℝ)*p/2 ≤ N then (1:ℝ) else 0
  rw [smul_eq_mul] at h2
  rw [← h2] at h1
  refine (show G ≤ G'*(1/2) by linarith [le_max_left (2*G) 0]).trans (h1.trans (binMean_mono p0 p1 n fun N _ => ?_))
  rw [smul_eq_mul]
  have nn : 0 ≤ op F (share f F) J l r N fun x => best F (payLow f F κ x₁ x₂) v J l r x := by
    rw [← op_const (F := F) (q := share f F) J l r N 0]
    exact op_mono hq1 _ _ _ _ fun x _ => best_nonneg _ _ _ _
  split_ifs with h
  · rw [mul_one]
    refine hGY.trans (low N ⟨⟨hl, hlr, hr⟩, ?_⟩)
    linarith [(le_max_right _ _).trans hC]
  · rw [mul_zero]; exact nn

/-- The payments are at most of order n. -/
theorem best_crude {E : ℝ → ℝ → ℕ → ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hv : 0 ≤ v) (hE : ∀ l r a b, E l r a b ≤ c*(a+b:ℕ))
    (J : ℕ) (l r : ℝ) (x : CT J) : best F E v J l r x ≤ (2^J-1)*(c*tot J x) := by
  induction J generalizing l r with
  | zero => simp [best]
  | succ J ih =>
    obtain ⟨x, z⟩ := x
    have p : (1:ℝ) ≤ 2^(J+1) := one_le_pow₀ one_le_two
    have p' : (1:ℝ) ≤ 2^J := one_le_pow₀ one_le_two
    refine max_le (mul_nonneg (by linarith) (mul_nonneg hc (Nat.cast_nonneg _))) ?_
    have a := ih l (cut F l r) x
    have b := ih (cut F l r) r z
    have d := hE l r (tot J x) (tot J z)
    have t1 : 0 ≤ c*(tot J x:ℝ) := by positivity
    have t2 : 0 ≤ c*(tot J z:ℝ) := by positivity
    simp only [tot]
    push_cast at d ⊢
    rw [pow_succ]
    nlinarith
end OracleCount.OneFraction
