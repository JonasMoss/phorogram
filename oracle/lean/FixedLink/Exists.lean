import FixedLink.CutPlace
import Mathlib.Tactic

/-! # Best partitions of a density exist

The loss of the best heights is a continuous function of the cuts, also where bins close, and the
set of cuts 0 = t 0 ≤ … ≤ t k = 1 is compact. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.FactorFour.FixedLink
open GeneralPilot
variable {k : ℕ} {f φ : ℝ → ℝ} {t : Fin (k+1) → ℝ}

theorem cuts_compact : IsCompact (Cuts k 0) := by
  refine (isCompact_univ_pi fun _ : Fin (k+1) => isCompact_Icc (a := (0:ℝ)) (b := 1)).of_isClosed_subset
    ?_ fun t ht j _ => mem01 le_rfl ht j
  have : Cuts k 0 = {t | t 0 = 0} ∩ ({t | t (Fin.last k) = 1} ∩
      ⋂ i : Fin k, {t | 0 ≤ t i.succ - t i.castSucc}) := by
    ext t; simp [Cuts]
  rw [this]
  exact (isClosed_eq (by fun_prop) (by fun_prop)).inter ((isClosed_eq (by fun_prop) (by fun_prop)).inter
    (isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)))

/-- The part of a bin is continuous in its two ends, also where the bin closes. -/
theorem cell_cont (hφ : ContinuousOn φ (Ici 0)) (h : H1Density f) :
    ContinuousOn (fun p : ℝ × ℝ => cell φ f p.1 p.2) {p | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1} := by
  have hc := h.dens.cont
  have hF : Continuous (prim (ext f)) := continuous_iff_continuousAt.2 fun x =>
    (prim_deriv hc x).continuousAt
  have hw : Continuous fun q : ℝ × ℝ => q.2 - q.1 := continuous_snd.sub continuous_fst
  intro p hp
  rcases hp.2.1.eq_or_lt with he | hlt
  · -- the averages are bounded, so the part is at most a constant times the width
    obtain ⟨S,hS⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
    obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := S)).exists_bound_of_continuousOn
      (hφ.mono Icc_subset_Ici_self)
    have hb : ∀ q ∈ {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ 1}, ‖cell φ f q.1 q.2‖ ≤ (q.2-q.1)*M := by
      intro q hq
      rcases hq.2.1.eq_or_lt with h1 | h1
      · rw [h1,cell_self]; simp
      have h2 := sub_pos.2 h1
      have h3 : avg f q.1 q.2 ∈ Icc 0 S := by
        refine ⟨avg_nonneg h h1.le,?_⟩
        rw [avg,div_le_iff₀ h2,prim_sub hc]
        have : ∫ x in q.1..q.2, ext f x ≤ ∫ _ in q.1..q.2, S :=
          intervalIntegral.integral_mono_on h1.le (hc.intervalIntegrable _ _) intervalIntegrable_const
            fun x hx => (le_abs_self _).trans (hS x ⟨hq.1.trans hx.1,hx.2.trans hq.2.2⟩)
        rwa [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at this
      change ‖(q.2-q.1) * φ (avg f q.1 q.2)‖ ≤ _
      rw [norm_mul,Real.norm_of_nonneg h2.le]
      exact mul_le_mul_of_nonneg_left (hM _ h3) h2.le
    have h0 : cell φ f p.1 p.2 = 0 := by rw [he,cell_self]
    change Tendsto _ _ (𝓝 (cell φ f p.1 p.2))
    rw [h0]
    refine squeeze_zero_norm' (eventually_mem_nhdsWithin.mono hb) ?_
    have : Continuous fun q : ℝ × ℝ => (q.2-q.1)*M := by fun_prop
    have h1 := (this.tendsto p).mono_left (nhdsWithin_le_nhds (s := {q | 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ 1}))
    rwa [he,sub_self,zero_mul] at h1
  · have h1 : ContinuousWithinAt (fun q : ℝ × ℝ => avg f q.1 q.2)
        {q | 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ 1} p := by
      have c1 : Continuous fun q : ℝ × ℝ => prim (ext f) q.2 - prim (ext f) q.1 :=
        (hF.comp continuous_snd).sub (hF.comp continuous_fst)
      exact (c1.continuousAt.div hw.continuousAt (sub_pos.2 hlt).ne').continuousWithinAt
    have h2 : ContinuousWithinAt φ (Ici 0) (avg f p.1 p.2) := hφ _ (avg_nonneg h hlt.le)
    exact hw.continuousWithinAt.mul (ContinuousWithinAt.comp (f := fun q : ℝ × ℝ => avg f q.1 q.2)
      (t := Ici 0) h2 h1 fun q hq => avg_nonneg h hq.2.1)

theorem exists_target (hφ : ContinuousOn φ (Ici 0)) (h : H1Density f) (hk : 0 < k) :
    ∃ t : Fin (k+1) → ℝ, Target φ f t := by
  have hne : (Cuts k 0).Nonempty := by
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    refine ⟨fun j => (j:ℕ)/(k:ℝ),by simp,by simp [hk'.ne'],fun i => ?_⟩
    simp only [Fin.val_succ,Fin.val_castSucc]
    rw [← sub_div]; push_cast
    simp
  have hs (i : Fin k) : ContinuousOn (fun t : Fin (k+1) → ℝ => cell φ f (t i.castSucc) (t i.succ))
      (Cuts k 0) := by
    have hp : Continuous fun t : Fin (k+1) → ℝ => (t i.castSucc,t i.succ) :=
      (continuous_apply _).prodMk (continuous_apply _)
    have hm : MapsTo (fun t : Fin (k+1) → ℝ => (t i.castSucc,t i.succ)) (Cuts k 0)
        {p | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1} := fun t ht =>
      ⟨(mem01 le_rfl ht _).1,mono le_rfl ht (Fin.castSucc_le_succ i),(mem01 le_rfl ht _).2⟩
    have h1 : ContinuousOn (fun p : ℝ × ℝ => cell φ f p.1 p.2)
        {p | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1} := cell_cont hφ h
    generalize cell φ f = c at h1 ⊢
    exact h1.comp hp.continuousOn hm
  have hc : ContinuousOn (gain φ f) (Cuts k 0) := by
    have h1 := continuousOn_finsetSum Finset.univ fun i _ => hs i
    refine h1.congr ?_
    intro t ht
    exact gain_cell h ht
  obtain ⟨t,ht,hm⟩ := cuts_compact.exists_isMaxOn hne hc
  exact ⟨t,ht,fun u hu => hm hu⟩

/-- A best choice of cuts exists for the squared error. -/
theorem exists_square (h : H1Density f) (hk : 0 < k) : ∃ t : Fin (k+1) → ℝ, SquareBest f t := by
  obtain ⟨t,ht⟩ := exists_target (φ := fun x => x^2) (by fun_prop) h hk
  exact ⟨t,(square_target h).2 ht⟩

/-- A best choice of cuts exists for the Kullback-Leibler loss. -/
theorem exists_log (h : H1Density f) (hk : 0 < k) : ∃ t : Fin (k+1) → ℝ, LogBest f t := by
  obtain ⟨t,ht⟩ := exists_target (φ := ent) Real.continuous_mul_log.continuousOn h hk
  exact ⟨t,(log_target h).2 ht⟩

end OracleCount.FactorFour.FixedLink
