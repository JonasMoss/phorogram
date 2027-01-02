module
public import GridCounts.StableVisitCandidates
public import GridCounts.StableVisitFaultRare
public import GridCounts.StableVisitCleanError
import Mathlib.Tactic

/-! # Uniform bounds on all candidate sites in a block

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Choose the cutoffs for block counts, candidate sites and increments
before prescribing any required accuracy in units of one Gaussian
step. Only the price interval and mesh threshold then have to shrink.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def visitReady (u b : ℝ) (P r : ℕ) (W : ℝ → ℝ) (D K J H κ : ℝ)
    (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m i : ℕ) : Prop :=
  visitSeparate b P r W D K x j y m i ∧ visitControlled u b P r W D J H x j y m i ∧
    visitNearby b P r W D (κ*√u) x j y m i

private theorem visit_step_scale {C Q : ℝ} (hC : 0 < C) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), C*u+4*(Q/((1/u)^((1:ℝ)/5))^2)^2 ≤ 2*√u := by
  filter_upwards [self_mem_nhdsWithin,Ioo_mem_nhdsGT
    (show (0:ℝ) < (1/C)^2 by positivity), visit_strip_scale (Q:=Q) one_pos] with u hu hc hs
  change 0 < u at hu
  have hh := sqrt_le_sqrt hc.2.le
  rw [sqrt_sq (by positivity),le_div_iff₀' hC] at hh
  have ha := mul_le_mul_of_nonneg_right hh (sqrt_nonneg u)
  rw [mul_assoc,mul_self_sqrt hu.le,one_mul] at ha
  linarith only [ha,hs,sqrt_nonneg u]

theorem stable_visit_candidates {R Q ε q : ℝ} (hR : 1 ≤ R) (hQ : 0 < Q)
    (hε : 0 < ε) (hq : 0 < q) :
    ∃ K > (0:ℝ), ∃ J > (0:ℝ), ∃ H > (0:ℝ), ∀ κ > (0:ℝ),
    ∃ a > (0:ℝ), K*a ≤ Q^3 ∧
      ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k →
        1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let t := (1/u)^((1:ℝ)/5)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃β : ℝ⦄, |β| ≤ a → ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄,
            BridgeOpt k u 0 p x j → BridgeOpt k u β p y m →
            ∀ b > (0:ℝ), ∀ P : ℕ, P*b*t^2 ≤ Q → ∀ r < P, ∀ I : Finset ℕ,
              (∑ i ∈ I with ¬visitReady u b P r (linePath p) (Q/t^2) K J H κ x j y m i,
                |visitLoad b P r y m i - visitLoad b P r x j i|) ≤ ε*t := by
  obtain ⟨K,hK,htube⟩ := stable_visit_tubes hR hQ (half_pos hε) (half_pos hq)
  let η := ε/(16*K)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨C,hC,H,hH,N,hN,g,hg,hfault⟩ := stable_visit_fault_rare hR hQ hη (half_pos hq)
  refine ⟨K,hK,K*N,by positivity,H+2,by positivity,?_⟩
  intro κ hκ
  obtain ⟨a,ha,hKa,hm⟩ := htube κ hκ
  refine ⟨min a g,lt_min ha hg,
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hK.le).trans hKa,?_⟩
  filter_upwards [hm,hfault,visit_step_scale (Q:=Q) hC,self_mem_nhdsWithin,
    stable_large_scale.eventually_ge_atTop (16*K/ε)] with u hm hf hs hu ht' k hk hl hr t
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨E,hE,he⟩ := hm k hk hl hr
  obtain ⟨F,hF,hf⟩ := hf hu k hk hl hr
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq (add_halves q)),?_⟩

  intro p hp β hβ x y j m hx hy b hb P hP r hr I
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hβ
  obtain ⟨hel,hnear⟩ := he p (fun h => hp (.inl h)) h₁ hx hy b hb P hP r hr
  obtain ⟨mx,sx⟩ := hf p (fun h => hp (.inr h)) (β:=0) (by simpa using hg.le) hx
  obtain ⟨my,sy⟩ := hf p (fun h => hp (.inr h)) h₂ hy
  let A := visitFault hu (Q/t^2) (4*(Q/t^2)^2) (H*√u) N
  have hc (i : ℕ) (hi : visitClear b P r (linePath p) (Q/t^2) K A x j y m i) :
      visitReady u b P r (linePath p) (Q/t^2) K (K*N) (H+2) κ x j y m i := by
    have ox := bestPath_bridgeField.mp hx.2.2
    have oy := bestPath_bridgeField.mp hy.2.2
    have hd := (le_div_iff₀ (sq_pos_of_pos ht)).mpr hP
    have hv := visit_tube_price hu ht rfl hK (h₁.trans ((le_div_iff₀' hK).mpr hKa))
    have hz : K*|linePrice u 0| ≤ (Q/t^2)^3 := by simp [linePrice]; positivity
    exact ⟨hi.1,visit_controlled (ox.route hx.1 hx.2.1) (oy.route hy.1 hy.2.1)
      ox oy hb (Nat.zero_lt_of_lt hr) hd hz hv hi.1.1 hH hs hi.2.1 hi.2.2 sx sy,hnear i hi.1.1⟩
  refine le_trans ?_ ((visit_clean_error (b:=b) (P:=P) (r:=r) (W:=linePath p)
    (Q:=A) (D:=Q/t^2) (x:=x) (j:=j) (y:=y) (m:=m) hK I).trans ?_)
  · apply sum_le_sum_of_subset_of_nonneg
    · intro i hi
      obtain ⟨hm,hn⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hm,fun hh => hn (hc i hh)⟩
    exact fun _ _ _ => abs_nonneg _
  refine (add_le_add (hel I) (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left mx (by norm_num)))
      (mul_le_mul_of_nonneg_left my (by norm_num))) hK.le)).trans ?_
  have ht'' : 16*K ≤ t*ε := (div_le_iff₀ hε).mp ht'
  have heq : K*η = ε/16 := by unfold η; field_simp
  linarith only [ht'',congrArg (· * t) heq]

end OracleCount.GridCone
