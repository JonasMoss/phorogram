module

public import RegularSecond.Variance.Efron

/-! # Variance of the capped least loss

A sample with unusually small loss at a very fine grid needs separate
treatment. Even on this event, the diagonal contribution to the loss
gives a deterministic lower bound on the bin width. -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Influence

variable {n : ℕ} {f : ℝ → ℝ} {F m h a : ℝ} {𝒢 : Set (ℝ × ℝ)}

theorem diagonal (hf : WeakDensity f) (hF : ∀ x, f x ≤ F) (hn : 0 < n)
    (hh : 0 < h) (X : Fin n → ℝ) : 1 / (n*h) ≤ loss f h a X + 2*F := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [loss_eq_sum hh hf.sq]
  have h1 : (n:ℝ) ≤ ∑ i, ∑ k, if bin h a (X k) = bin h a (X i) then (1:ℝ) else 0 := by
    simp only [← show ∑ _ : Fin n, (1:ℝ) = n by simp]
    refine Finset.sum_le_sum fun i _ => ?_
    exact (show (1:ℝ) ≤ if bin h a (X i) = bin h a (X i) then 1 else 0 by simp).trans
      (Finset.single_le_sum (f := fun k => if bin h a (X k) = bin h a (X i) then (1:ℝ) else 0)
        (fun k _ => by split <;> norm_num) (Finset.mem_univ i))
  have h2 : ∑ i, mass f h a (bin h a (X i)) ≤ n * (F*h) := by
    exact (Finset.sum_le_sum fun i _ => mass_bound hf hF hh (bin h a (X i))).trans_eq (by simp)
  have h3 := div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ (n:ℝ)^2*h)
  have h4 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 2))
    (by positivity : 0 ≤ (n:ℝ)*h)
  rw [show (n:ℝ)/(n^2*h) = 1/(n*h) by field_simp] at h3
  rw [show 2*((n:ℝ)*(F*h))/(n*h) = 2*F by field_simp] at h4
  linarith [integral_nonneg (μ := volume) (fun x => sq_nonneg (f x))]

private theorem scalar {L : ℝ} {A : Set (Fin n → ℝ)} {X : Fin n → ℝ} (hF0 : 0 ≤ F)
    (hn' : (0:ℝ) < n) (hn1 : (1:ℝ) ≤ n) (hm : 1 ≤ m) (hmn : m ≤ n)
    (hh : 0 < h) (hlu : L ≤ 2*m/n)
    (hd : 1/(n*h) ≤ L + 2*F) (hu : X ∉ A → 1/h ≤ 8*m) :
    32*F*L/n + 16/((n:ℝ)^3*h^2) + 4*n*(1/(n:ℝ)^2)^2 ≤
      (64*F + 1028) * m / n^2 + A.indicator (fun _ => 16*(2+2*F)^2 / n) X := by
  have hm0 : 0 < m := by linarith
  have hind : 0 ≤ A.indicator (fun _ => 16*(2+2*F)^2 / n) X :=
    indicator_nonneg (fun _ _ => by positivity) _
  have hmain : 32*F*L/n ≤ 64*F*m/n^2 :=
    (show 32*F*L/n ≤ 32*F*(2*m/n)/n by gcongr).trans_eq (by ring)
  have hε : 4*n*(1/(n:ℝ)^2)^2 ≤ 4*m/n^2 := by
    calc
      _ = 4/(n:ℝ)^3 := by field_simp
      _ ≤ _ := by gcongr <;> nlinarith
  have hdiag : 16 / ((n:ℝ)^3 * h^2) ≤
      1024*m/n^2 + A.indicator (fun _ => 16*(2+2*F)^2 / n) X := by
    by_cases hXA : X ∈ A
    · rw [indicator_of_mem hXA]
      apply le_add_of_nonneg_of_le (by positivity)
      have hu : 1 / (n*h) ≤ 2+2*F := hd.trans (add_le_add
          (hlu.trans ((div_le_iff₀ hn').mpr (by linarith))) le_rfl)
      calc
        _ = 16 * (1 / (n*h))^2 / n := by field_simp
        _ ≤ _ := by gcongr
    · apply le_add_of_le_of_nonneg _ hind
      have hu := hu hXA
      calc
        _ = 16 * (1/h)^2 / n^3 := by field_simp
        _ ≤ 16 * (8*m)^2 / n^3 := by gcongr
        _ = 1024*m/n^2 * (m/n) := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hn').mpr hmn)
  exact (add_le_add (add_le_add hmain hdiag) hε).trans_eq (by ring)

def capped (𝒢 : Set (ℝ × ℝ)) (f : ℝ → ℝ) (m : ℝ) (X : Fin n → ℝ) :=
  min (bestLoss 𝒢 f X) (m/n)

private theorem cost_bound (hf : WeakDensity f) (hF : ∀ x, f x ≤ F) (hF0 : 0 ≤ F)
    (hn : 0 < n) (hm : 1 ≤ m) (hmn : m ≤ n)
    (hne : 𝒢.Nonempty) (hp : ∀ G ∈ 𝒢, 0 < G.1)
    (A : Set (Fin n → ℝ))
    (ha : ∀ X ∉ A, ∀ h a, 0 < h → loss f h a X ≤ 2*m/n → 1/h ≤ 8*m)
    (X : Fin n → ℝ) :
    ∑ i, ∫ Y, cost (capped 𝒢 f m) i X Y ∂sampleLaw f n ≤
      (64*F + 1028) * m / n^2 + A.indicator (fun _ => 16*(2+2*F)^2 / n) X := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm0 : 0 < m := by linarith
  have hind : 0 ≤ A.indicator (fun _ => 16*(2+2*F)^2 / n) X :=
    indicator_nonneg (fun _ _ => by positivity) _
  by_cases hx : m/n ≤ bestLoss 𝒢 f X
  · have hzero (i : Fin n) (Y : Fin n → ℝ) : cost (capped 𝒢 f m) i X Y = 0 := by
      have hx' : capped 𝒢 f m X = m/n := min_eq_right hx
      have hc : capped 𝒢 f m (Function.update X i (Y i)) ≤ capped 𝒢 f m X :=
        (min_le_right _ _).trans_eq hx'.symm
      unfold cost
      rw [max_eq_right (sub_nonpos.mpr hc)]
      norm_num
    simp only [hzero,integral_zero,Finset.sum_const_zero]
    exact add_nonneg (by positivity) hind
  have hv : Nonempty 𝒢 := hne.to_subtype
  have he : 0 < 1/(n:ℝ)^2 := by positivity
  obtain ⟨G,hl⟩ := exists_lt_of_ciInf_lt
    (show (⨅ G : 𝒢, loss f G.1.1 G.1.2 X) < bestLoss 𝒢 f X + 1/(n:ℝ)^2 from
      lt_add_of_pos_right _ he)
  let h := G.1.1
  let a := G.1.2
  have hh : 0 < h := hp _ G.2
  have hl' : loss f h a X ≤ capped 𝒢 f m X + 1/(n:ℝ)^2 := by
    exact hl.le.trans_eq (congrArg (fun r : ℝ => r + 1/(n:ℝ)^2) (min_eq_left (le_of_not_ge hx)).symm)
  have hT (Y : Fin n → ℝ) : capped 𝒢 f m Y ≤ loss f h a Y :=
    (min_le_left _ _).trans (bestLoss_le f Y G.2)
  refine (total (X := X) (a := a) (T := capped 𝒢 f m) hf hF hF0 hn hh hT hl').trans ?_
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hlu : loss f h a X ≤ 2*m/n := by
    have hu : 1/(n:ℝ)^2 ≤ m/n := by gcongr; exact le_self_pow₀ hn1 (by norm_num)
    have ht : capped 𝒢 f m X ≤ m/n := min_le_right _ _
    exact hl'.trans ((add_le_add ht hu).trans_eq (by ring))
  exact scalar (A := A) (X := X) hF0 hn' hn1 hm hmn hh hlu (diagonal hf hF hn hh X)
    (fun hX => ha X hX _ _ hh hlu)

theorem capped_memLp (hf : WeakDensity f) (hm : 0 ≤ m)
    (hme : AEMeasurable (fun X : Fin n → ℝ => bestLoss 𝒢 f X) (sampleLaw f n)) :
    MemLp (capped 𝒢 f m) 2 (sampleLaw f n) := by
  have := hf.isProbability_sample n
  refine MemLp.of_bound (hme.min aemeasurable_const).aestronglyMeasurable
    (m/n) (ae_of_all _ fun X => ?_)
  rw [capped,Real.norm_of_nonneg (le_min (bestLoss_nonneg _ _ _) (by positivity : 0 ≤ m/n))]
  exact min_le_right _ _

theorem cap_var (hf : WeakDensity f) (hF : ∀ x, f x ≤ F) (hF0 : 0 ≤ F)
    (hn : 0 < n) (hm : 1 ≤ m) (hmn : m ≤ n)
    (hne : 𝒢.Nonempty) (hp : ∀ G ∈ 𝒢, 0 < G.1)
    (hme : AEMeasurable (fun X : Fin n → ℝ => bestLoss 𝒢 f X) (sampleLaw f n))
    {K : ℝ} (hK : 0 ≤ K) {A : Set (Fin n → ℝ)} (hA : MeasurableSet A)
    (hprob : (sampleLaw f n).real A ≤ K/n)
    (ha : ∀ X ∉ A, ∀ h a, 0 < h → loss f h a X ≤ 2*m/n → 1/h ≤ 8*m) :
    Var[capped 𝒢 f m; sampleLaw f n] ≤
      (64*F + 1028 + K*16*(2+2*F)^2) * m / n^2 := by
  have := hf.isProbability_sample n
  have hm0 : 0 ≤ m := by linarith
  have hi := (integrable_const (μ := sampleLaw f n) (16*(2+2*F)^2/n)).indicator hA
  refine (variance_le hf (capped_memLp hf hm0 hme) ((integrable_const _).add hi)
    (cost_bound hf hF hF0 hn hm hmn hne hp A ha)).trans ?_
  rw [integral_add' (integrable_const _) hi,integral_const,probReal_univ,one_smul,
    integral_indicator_const _ hA,smul_eq_mul]
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hprob (by positivity))) ?_
  conv_rhs => rw [add_mul,add_div]
  apply add_le_add le_rfl
  calc
    _ = K*16*(2+2*F)^2*1/n^2 := by ring
    _ ≤ _ := by gcongr

end OracleCount.RegularSecond.Influence
