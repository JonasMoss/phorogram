import Greedy.BlockCut
import Greedy.Window32
import Greedy.AllWindows
import Greedy.FewWalk

/-!
# In a block the greedy tree follows repeated halving with high probability

The density is any density in H¹. The event does not depend on the line, so the line may be chosen from
the same sample (`block_cut`).
-/

open MeasureTheory ProbabilityTheory Set Filter OracleCount
open scoped Interval
noncomputable section
namespace GreedyBlock

open GreedyStuck

variable {f g : ℝ → ℝ} {n : ℕ}

/-- The error against another function is the count error plus the difference of the integrals. -/
theorem err_change {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {X : List ℝ} (c d : Cut X) :
    err g c d = err f c d + ∫ x in c.x..d.x, (f x - g x) := by
  rw [err, err, intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  ring

/-- Cauchy-Schwarz on a part of the block. -/
theorem drift_le {u : ℝ → ℝ} (hu : Continuous u) {P Q s t w S : ℝ} (hP : P ≤ s) (hst : s ≤ t) (hQ : t ≤ Q)
    (hw : t - s ≤ w) (hS : ∫ x in P..Q, u x^2 ≤ S) : (∫ x in s..t, u x)^2 ≤ w*S := by
  have hi : ∀ a b, IntervalIntegrable (fun x => u x^2) volume a b := fun a b => (hu.pow 2).intervalIntegrable _ _
  have h1 : ∫ x in s..t, u x^2 ≤ ∫ x in P..Q, u x^2 :=
    intervalIntegral.integral_mono_interval hP hst hQ (Eventually.of_forall fun x => sq_nonneg _) (hi _ _)
  have h0 : 0 ≤ ∫ x in s..t, u x^2 := intervalIntegral.integral_nonneg hst fun x _ => sq_nonneg _
  rcases hst.eq_or_lt with rfl | hlt
  · simp only [intervalIntegral.integral_same] at *
    have := mul_nonneg (le_trans (by linarith) hw) (h1.trans hS)
    simpa using this
  have hL : 0 < t - s := sub_pos.mpr hlt
  set I := ∫ x in s..t, u x
  have h2 : 0 ≤ ∫ x in s..t, (u x - I/(t-s))^2 := intervalIntegral.integral_nonneg hst fun x _ => sq_nonneg _
  have h3 : ∫ x in s..t, (u x - I/(t-s))^2 = (∫ x in s..t, u x^2) - I^2/(t-s) := by
    have e : ∀ x, (u x - I/(t-s))^2 = u x^2 - (2*(I/(t-s)))*u x + (I/(t-s))^2 := fun x => by ring
    simp_rw [e]
    rw [intervalIntegral.integral_add ((hi _ _).sub ((hu.const_mul _).intervalIntegrable _ _)) intervalIntegrable_const,
      intervalIntegral.integral_sub (hi _ _) ((hu.const_mul _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    change _ - 2*(I/(t-s))*I + _ = _
    field_simp; ring
  rw [h3, sub_nonneg, div_le_iff₀ hL] at h2
  calc I^2 ≤ (∫ x in s..t, u x^2)*(t-s) := h2
    _ ≤ S*w := mul_le_mul (h1.trans hS) hw hL.le ((h0.trans h1).trans hS)
    _ = w*S := by ring

/-- The constant in `quiet_prob`. -/
def quietConst (M : ℝ) : ℝ := M*5^16*160^32*(∑' k : ℕ, ((18/25:ℝ)^16)^k)

/-- **Quiet places.** Outside an event of small probability all lines with slope at least b that are
close to f on the block see small errors near y, at all distances. -/
theorem quiet_prob : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ n : ℕ, 2 ≤ n → ∀ P Q v b h ρ y : ℝ,
    0 ≤ P → P < Q → Q ≤ 1 → (∀ x ∈ Icc P Q, f x ≤ v) → 0 < b → 0 < h → 0 < ρ → 1 ≤ n*v*h →
    ∃ Bad : Set (Fin n → ℝ), (iidLaw (densLaw f) n).real Bad ≤ C*(v/(n*b^2*h*ρ^2))^16 ∧
      ∀ X ∉ Bad, ∀ a β : ℝ, 25600*(∫ x in P..Q, (f x - lineAt a β x)^2) ≤ b^2*h*ρ^2 →
        Quiet (lineAt a β) P Q h (b*h*ρ/40) y (List.ofFn X) := by
  obtain ⟨M, hM, HW⟩ := GreedyWindow.all_windows GreedyWindow.window_pairs32
  have hsum : Summable fun k : ℕ => ((18/25:ℝ)^16)^k := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hS1 : 1 ≤ ∑' k : ℕ, ((18/25:ℝ)^16)^k := by
    have := hsum.sum_le_tsum {0} fun k _ => by positivity
    simpa using this
  have hC1 : 160^32 ≤ quietConst M := by
    unfold quietConst
    calc (160:ℝ)^32 = 1*1*160^32*1 := by ring
      _ ≤ _ := by gcongr; norm_num
  refine ⟨quietConst M, le_trans (by positivity) hC1, fun f g hD n hn P Q v b h ρ y hP hPQ hQ hv hb hh hρ hnv => ?_⟩
  have := hD.prob
  have hn0 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hv0 : 0 < v := by
    by_contra hc
    have : (n:ℝ)*v*h ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hn'.le (not_lt.mp hc)) hh.le
    linarith
  set z := v/(n*b^2*h*ρ^2) with hz
  have hz0 : 0 < z := by positivity
  rcases le_or_gt 1 (quietConst M*z^16) with htriv | hsmall
  · exact ⟨univ, measureReal_le_one.trans htriv, fun X hX => (hX (mem_univ X)).elim⟩
  -- the noise level at the first scale is at least one observation
  have hz1 : z*160^2 < 1 := by
    by_contra hc
    have h1 : 1 ≤ (z*160^2)^16 := one_le_pow₀ (not_lt.mp hc)
    have h2 : 160^32*z^16 ≤ quietConst M*z^16 := mul_le_mul_of_nonneg_right hC1 (by positivity)
    have h3 : (z*160^2)^16 = 160^32*z^16 := by rw [mul_pow, ← pow_mul]; ring
    linarith
  set τ : ℕ → ℝ := fun k => n*b*h*ρ/160*(5/3)^k with hτ
  have hτ1 : ∀ k, 1 ≤ τ k := by
    intro k
    have h1 : 1 ≤ n*b*h*ρ/160 := by
      by_contra hc
      have h2 : (n*b*h*ρ/160)^2 < 1 := pow_lt_one₀ (by positivity) (not_le.mp hc) two_ne_zero
      have h3 : (n*b*h*ρ/160)^2*(z*160^2) = n*v*h := by rw [hz]; field_simp
      have h4 : (n*b*h*ρ/160)^2*(z*160^2) < 1 := by
        have : 0 ≤ z*160^2 := by positivity
        nlinarith [sq_nonneg (n*b*h*ρ/160)]
      linarith
    exact one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ (by norm_num))
  set p : ℕ → ℝ := fun k => min Q (max P (y-2^(k+1)*h)) with hp
  set q : ℕ → ℝ := fun k => max (p k) (min Q (y+2^(k+1)*h)) with hq
  have hpP : ∀ k, P ≤ p k := fun k => le_min hPQ.le (le_max_left _ _)
  have hpQ : ∀ k, p k ≤ Q := fun k => min_le_left _ _
  have hqQ : ∀ k, q k ≤ Q := fun k => max_le (hpQ k) (min_le_left _ _)
  have hlen : ∀ k, q k - p k ≤ 4*2^k*h := by
    intro k
    have h1 : (2:ℝ)^(k+1)*h = 2*(2^k*h) := by rw [pow_succ]; ring
    have h2 : 0 < (2:ℝ)^k*h := by positivity
    simp only [hq, hp, h1]
    rcases max_cases (min Q (max P (y-2*(2^k*h)))) (min Q (y+2*(2^k*h))) with h3 | h3 <;> rw [h3.1]
    · linarith
    · have h4 := min_le_left Q (y+2*(2^k*h))
      have h5 := min_le_right Q (y+2*(2^k*h))
      have h6 := le_max_right P (y-2*(2^k*h))
      rcases min_cases Q (max P (y-2*(2^k*h))) with h7 | h7 <;> rw [h7.1] <;> linarith
  choose K k1 k2 k3 k4 k5 using fun k => HW f g hD n hn (p k) (q k) (hP.trans (hpP k)) (le_max_left _ _)
    ((hqQ k).trans hQ)
  have hmass : ∀ k, n*(prim f (q k) - prim f (p k)) + 1 ≤ 5*2^k*(n*v*h) := by
    intro k
    have h1 : prim f (q k) - prim f (p k) ≤ v*(q k - p k) := by
      rw [prim_sub hD.cont]
      calc _ ≤ ∫ x in p k..q k, v := intervalIntegral.integral_mono_on (le_max_left _ _)
            (hD.cont.intervalIntegrable _ _) intervalIntegrable_const
            fun x hx => hv x ⟨(hpP k).trans hx.1, hx.2.trans (hqQ k)⟩
        _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have h2 : (n:ℝ)*(prim f (q k) - prim f (p k)) ≤ n*(v*(4*2^k*h)) :=
      mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left (hlen k) hv0.le)) hn'.le
    have h3 : 1 ≤ (2:ℝ)^k*(n*v*h) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hnv
    linarith
  set B : ℕ → Set (Fin n → ℝ) := fun k => {X | (τ k)^32 ≤ K k X} with hB
  have hBp : ∀ k, (iidLaw (densLaw f) n).real (B k) ≤ M*5^16*160^32*z^16*((18/25:ℝ)^16)^k := by
    intro k
    have h1 := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall (k2 k)) (k3 k) ((τ k)^32)
    have hm0 : 0 ≤ n*(prim f (q k) - prim f (p k)) + 1 := by
      have := mul_nonneg hn'.le (sub_nonneg.mpr (hD.mono (le_max_left _ _ : p k ≤ q k)))
      linarith
    have h2 : (n*(prim f (q k) - prim f (p k)) + 1)^16 ≤ (5*2^k*(n*v*h))^16 := pow_le_pow_left₀ hm0 (hmass k) 16
    have h3 := h1.trans ((k4 k).trans (mul_le_mul_of_nonneg_left h2 (zero_le_one.trans hM)))
    have ht : 0 < (τ k)^32 := by have := hτ1 k; positivity
    refine le_of_mul_le_mul_left (h3.trans_eq ?_) ht
    have e1 : (5*2^k*(n*v*h))^16 = 5^16*((n*v*h)^16*((2:ℝ)^k)^16) := by ring
    have e2 : (τ k)^32*160^32*z^16 = (n*v*h)^16*((25/9:ℝ)^k)^16 := by
      have : (25/9:ℝ)^k = ((5/3)^k)^2 := by rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
      rw [this, hz, hτ]; field_simp
    have e3 : (2:ℝ)^k = (25/9)^k*(18/25)^k := by rw [← mul_pow]; norm_num
    rw [e1, e3]
    calc _ = M*5^16*((n*v*h)^16*((25/9:ℝ)^k)^16)*((18/25:ℝ)^k)^16 := by ring
      _ = _ := by rw [← e2, ← pow_mul (18/25:ℝ) 16 k, mul_comm 16 k, pow_mul]; ring
  -- the null set
  have hnull : ∀ᵐ X ∂iidLaw (densLaw f) n, Function.Injective X ∧ ∀ k, ∀ l r, p k ≤ l → l ≤ r → r ≤ q k →
      (n*massErr f X l r)^32 ≤ K k X := by
    filter_upwards [hD.reg n, ae_all_iff.mpr k5] with X h1 h2
    exact ⟨fun i j hij => h1.inj (by change prim f (X i) = prim f (X j); rw [hij]), h2⟩
  set N : Set (Fin n → ℝ) := {X | ¬(Function.Injective X ∧ ∀ k, ∀ l r, p k ≤ l → l ≤ r → r ≤ q k →
      (n*massErr f X l r)^32 ≤ K k X)} with hN
  have hN0 : (iidLaw (densLaw f) n).real N = 0 := by
    rw [measureReal_def, show iidLaw (densLaw f) n N = 0 from hnull]; rfl
  refine ⟨N ∪ ⋃ k, B k, ?_, ?_⟩
  · refine (measureReal_union_le _ _).trans ?_
    rw [hN0, zero_add]
    refine (GreedyFew.iUnion_real (hsum.mul_left _) hBp).trans_eq ?_
    rw [tsum_mul_left]; unfold quietConst; ring
  intro X hX a β hdr k c d hc hcd hd hcy hdy
  simp only [mem_union, mem_iUnion, not_or, not_exists, hB, mem_ofPred_eq, hN, not_not, not_le] at hX
  obtain ⟨⟨hinj, hW⟩, hK⟩ := hX
  have h53 : (1:ℝ) ≤ (5/3)^k := one_le_pow₀ (by norm_num)
  have hpc : p k ≤ c.x := (min_le_right _ _).trans (max_le hc hcy)
  have hdq : d.x ≤ q k := (le_min hd hdy).trans (le_max_right _ _)
  have n1 : |n*massErr f X c.x d.x| ≤ τ k := by
    have h1 := (hW k _ _ hpc hcd hdq).trans (hK k).le
    rw [← Even.pow_abs (by decide)] at h1
    exact le_of_pow_le_pow_left₀ (by norm_num) (zero_le_one.trans (hτ1 k)) h1
  have n2 := err_massErr hD.cont hinj hn0 hcd
  have n3 : |n*err f c d| ≤ 2*τ k := by
    have := hτ1 k
    rw [abs_le] at *; constructor <;> linarith [n1.1, n1.2, n2.1, n2.2]
  rw [abs_mul, abs_of_pos hn'] at n3
  have n4 : |err f c d| ≤ b*h*ρ/80*(5/3)^k := by
    refine le_of_mul_le_mul_left (n3.trans_eq ?_) hn'
    simp only [hτ]; ring
  have n5 := drift_le (hD.cont.sub (lineAt_cont a β)) hc hcd hd ((sub_le_sub hdq hpc).trans (hlen k))
    ((le_div_iff₀' (by norm_num : (0:ℝ) < 25600)).mpr hdr)
  have n6 : |∫ x in c.x..d.x, (f x - lineAt a β x)| ≤ b*h*ρ/80*(5/3)^k := by
    refine abs_le_of_sq_le_sq (n5.trans ?_) (by positivity)
    have e : (b*h*ρ/80*(5/3:ℝ)^k)^2 = b^2*h^2*ρ^2/6400*((5/3)^k)^2 := by ring
    have e2 : ((5/3:ℝ)^k)^2 = (25/9)^k := by rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
    have e3 : (2:ℝ)^k ≤ (25/9)^k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
    rw [e, e2]
    calc 4*2^k*h*(b^2*h*ρ^2/25600) = b^2*h^2*ρ^2/6400*2^k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left e3 (by positivity)
  rw [err_change hD.cont (lineAt_cont a β)]
  refine (abs_add_le _ _).trans ((add_le_add n4 n6).trans_eq (by ring))

end GreedyBlock
