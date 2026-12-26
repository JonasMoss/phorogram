module
public import Penalised.FastEndpointSum
public import Penalised.FastRawRate
import Mathlib.Tactic

/-! Expected absolute endpoint-count error. The closed-grid comparison
includes any bin crossing a piece boundary. Failures are paid once
using an integrable envelope, without any independence of the fit. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.EndpointMean
open Set Real Filter MeasureTheory Classical RawLattice EndpointGrid EndpointSum

variable {n : ℕ} {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ]
    {fit : (Fin n → ℝ) → Bins} {f v g : ℝ → ℝ}
    {h L p q B w α z C b T e g₀ ε M : ℝ}

def unitCost (b T : ℝ) := RawSparse.factor b 1 T + 2

def err (b T w h L e g₀ B C ε M : ℝ) :=
  ε * unitCost b T * (1+3*h) +
    (ε+M) * (h * RawRate.cost b 1 T w h L e g₀ (B+1) 1 C)

def error (fit : (Fin n → ℝ) → Bins) (h L p q : ℝ) (v g : ℝ → ℝ) (X : Fin n → ℝ) :=
  h*RawWeight.total false (h/L^6) v (fit X) - ∫ t in p..q, g t

theorem cost_pos (hb : 0 < b) (T : ℝ) : 0 < unitCost b T := by
  have hk : 0 < RawSparse.factor b 1 T :=
    ShapeAbsorb.K_pos (ShapeSparse.budget_ge hb zero_le_one T)
  exact add_pos hk (by norm_num)

/-- Extend a family of local probability estimates to the whole
piece, with probability one on the two boundary strips. -/
theorem failures (hh : 0 < h) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hg : ∀ k ∈ eligible h 1 0 p q B, ∃ E : Set (Fin n → ℝ), μ.real E ≤ C/L^6 ∧
      ∀ X ∉ E, ∀ D, NearMax w 1 (criterion α z X) D → ∀ a ∈ D,
      ∀ x ∈ Icc a.1 a.2, x ∈ Icc (RawClip.a h 1 0 p k) (RawClip.b h 1 0 q k) →
        Close D v g h L ε a) :
    ∃ F : ℤ → Set (Fin n → ℝ),
      (∑ k ∈ active h 1 p q, μ.real (F k)) ≤
        2*((B+1)/1+2) + (1/(h*1)+3)*(C/L^6) ∧
      ∀ k ∈ active h 1 p q, ∀ X ∉ F k, ∀ D, NearMax w 1 (criterion α z X) D → ∀ a ∈ D,
        ∀ x ∈ Icc a.1 a.2, x ∈ Icc (RawClip.a h 1 0 p k) (RawClip.b h 1 0 q k) →
          Close D v g h L ε a := by
  choose! E hE hgood using hg
  let J := eligible h 1 0 p q B
  let F := fun k => if k ∈ J then E k else Set.univ
  refine ⟨F,?_,?_⟩
  · rw [← Finset.sum_sdiff (eligible_subset hh zero_lt_one hB p q)]
    apply add_le_add
    · refine le_trans (Finset.sum_le_sum (g := fun _ => (1:ℝ))
        (fun _ _ => measureReal_le_one)) ?_
      rw [Finset.sum_const,nsmul_eq_mul,mul_one]
      exact (EndpointGrid.boundary_bound hh zero_lt_one hB p q).trans_eq (by ring)
    refine le_trans (Finset.sum_le_sum (g := fun _ => C/L^6) (fun k hk => ?_)) ?_
    · change μ.real (if k ∈ J then E k else Set.univ) ≤ _
      rw [ite_eq_left (show k ∈ J from hk)]
      exact hE k hk
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (eligible_card hh zero_lt_one 0 p q B) (by positivity)
  intro k _ X hn
  by_cases hj : k ∈ J
  · rw [show F k = E k by simp [F,hj]] at hn
    exact hgood k hj X hn
  simp [F,hj] at hn

theorem expected (rd : RawSparse.Ready ℤ μ f w h L α b 1 T e g₀)
    (hz : z ∈ Icc (98/100*L) (2*L)) (hf : EventMeas.Observable fit μ)
    (hfit : ∀ᵐ X ∂μ, NearMax w 1 (criterion α z X) (fit X))
    (hh : 0 < h) (hb : 0 < b) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hε : 0 ≤ ε) (hp : 0 ≤ p) (hq : q ≤ 1) (hpq : p ≤ q)
    (hlip : ∀ x ∈ Icc p q, ∀ y ∈ Icc p q, |f x-f y| ≤ T*|x-y|)
    (hv : RawTransfer.Weight p q M v) (hweight : RawTransfer.Weight p q M g)
    (hg : ∀ k ∈ eligible h 1 0 p q B, ∃ E : Set (Fin n → ℝ), μ.real E ≤ C/L^6 ∧
      ∀ X ∉ E, ∀ D, NearMax w 1 (criterion α z X) D → ∀ a ∈ D,
      ∀ x ∈ Icc a.1 a.2, x ∈ Icc (RawClip.a h 1 0 p k) (RawClip.b h 1 0 q k) →
        Close D v g h L ε a) :
    Integrable (error fit h L p q v g) μ ∧
      (∫ X, |error fit h L p q v g X| ∂μ) ≤ err b T w h L e g₀ B C ε M := by
  let S := active h 1 p q
  let l := RawClip.a h 1 0 p
  let u := RawClip.b h 1 0 q
  obtain ⟨F,hF,hgood⟩ := failures hh hB hC hg
  let J := RawSparse.failed S F
  have hsub (X) : J X ⊆ S := fun _ hi => (RawSparse.mem_failed.mp hi).1
  have tiles : ShapeSparse.Tiles f S l u h L 1 T := by
    simpa only [mul_one] using RawClip.tiles_on hh zero_lt_one hp hq
      (one_le_pow₀ (show 1 ≤ L by linarith only [rd.level]) (n := 3)) hT hlip 0 S
  obtain ⟨Z,hZ,hmean,hdom⟩ := rd.envelope (S := J) (F := F) tiles hz hfit
    (Eventually.of_forall fun X => ⟨hsub X,fun _ hi => (RawSparse.mem_failed.mp hi).2⟩)
    (show (0:ℝ) ≤ 2 by norm_num)
  obtain ⟨Y,hY,hsum,hall⟩ := rd.envelope (S := fun _ => S) (F := fun _ => Set.univ)
    tiles hz hfit (Eventually.of_forall fun _ => ⟨Finset.Subset.refl _,fun _ _ => trivial⟩)
    (show (0:ℝ) ≤ 2 by norm_num)
  let K := RawRate.cost b 1 T w h L e g₀ (B+1) 1 C
  have h₁ : (∫ X, Z X ∂μ) ≤ K := hmean.trans (RawRate.bound_le_cost hb zero_le_one hF)
  have h₂ : (∫ X, Y X ∂μ) ≤ unitCost b T * (1/h+3) + K := by
    simp only [probReal_univ,Finset.sum_const,nsmul_eq_mul,mul_one] at hsum
    have hcard : (S.card:ℝ) ≤ 1/h+3 := by simpa using active_card hh zero_lt_one p q
    have hh₁ := mul_le_mul_of_nonneg_left hcard (cost_pos hb T).le
    have hK := RawRate.bound_le_cost (w := w) (A := 1) (Q := T) (L := L) (e := e)
      (g := g₀) (m := 0) (h := h) (B := B+1) (τ := 1) (C := C) hb zero_le_one (by positivity)
    refine hsum.trans ?_
    simp only [RawSparse.bound,unitCost,K] at hh₁ hK ⊢
    linarith only [hh₁,hK]
  have hi : Integrable (error fit h L p q v g) μ :=
    ((RawWeight.total_int (RawMeas.single hf) (hfit.mono fun _ hx => hx.valid)
      rd.width hv.meas hv.bound false (h/L^6)).const_mul h).sub (integrable_const _)
  refine ⟨hi,?_⟩
  have hc : ∀ᵐ X ∂μ, |error fit h L p q v g X| ≤ ε*h*Y X + M*h*Z X := by
    filter_upwards [hfit,hdom,hall] with X hx hbad hy
    have hw (k) (_ : k ∈ S) : u k - l k ≤ h := by
      simpa only [mul_one] using RawClip.width h 1 0 p q k
    refine (EndpointSum.compare hx.valid.1 hh hM hε hp hq hpq hv hweight hw
      (fun _ ht => covers hh zero_lt_one hp hq ht) (hsub X) ?_).trans ?_
    · intro k hk hn
      exact hgood k hk X (fun h => hn (RawSparse.mem_failed.mpr ⟨hk,h⟩)) _ hx
    exact add_le_add (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (by positivity)).trans hy) (by positivity))
      (mul_le_mul_of_nonneg_left (le_trans
        (add_le_add le_rfl (by linarith only [Nat.cast_nonneg (α := ℝ) (J X).card]))
        hbad) (by positivity))
  have hsum' := integral_mono_ae hi.abs ((hY.const_mul (ε*h)).add (hZ.const_mul (M*h))) hc
  simp only [Pi.add_apply] at hsum'
  rw [integral_add (hY.const_mul (ε*h)) (hZ.const_mul (M*h)),integral_const_mul,
    integral_const_mul] at hsum'
  refine hsum'.trans ((add_le_add (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ ε*h))
    (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ M*h))).trans_eq ?_)
  unfold K err
  field_simp
  ring

end OracleCount.Penalised.Extreme.Fast.EndpointMean
