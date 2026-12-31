module
public import GridCounts.MixFit
import Mathlib.Tactic

/-! # The sample comparison for the pilot and the oracle together

For oracle/notes/ratio-one-general.md, §§1–3, Corollary 3. Only
a fixed global bound and consistency on each fixed interior strip
are used. No independence from the observations is needed.
-/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open SharpRisk Asymptotics

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)]
  {g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}

/-- The global slope bound and interior slope convergence in §1. -/
def PilotSlopes (f : ℝ → ℝ) [IsProbabilityMeasure (densLaw f)]
    (g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ {s ε η : ℝ}, 0 < s → 0 < ε → 0 < η →
    ∀ᶠ n in atTop, ∃ bad : Set (Fin n → ℝ), MeasurableSet bad ∧
      (iidLaw (densLaw f) n).real bad ≤ η ∧ ∀ z ∉ bad,
        BoundedSlope 0 1 M (g n z) ∧
        ∀ t ∈ Ioo s (1-s), |deriv (g n z) t - deriv f t| ≤ ε

theorem PilotSlopes.long (h : PilotSlopes f g) (hf : ContDiffOn ℝ 1 f (Icc 0 1)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {ρ η : ℝ}, 0 < ρ → 0 < η →
      ∀ᶠ n in atTop, ∃ bad : Set (Fin n → ℝ), MeasurableSet bad ∧
        (iidLaw (densLaw f) n).real bad ≤ η ∧ ∀ z ∉ bad, LongPilot f (g n z) M ρ := by
  obtain ⟨M,hM,hs⟩ := h
  obtain ⟨D,hd⟩ := visit_density_slope hf
  refine ⟨M+D,add_nonneg hM hd.nonneg,?_⟩
  intro ρ η hρ hη
  filter_upwards [hs hρ hρ hη] with n hn
  obtain ⟨bad,hm,hp,hb⟩ := hn
  refine ⟨bad,hm,hp,?_⟩
  intro z hz
  obtain ⟨hq,he⟩ := hb z hz
  have hder (t) (ht : t ∈ Ioo (0:ℝ) 1) :
      deriv (g n z-f) t = deriv (g n z) t - deriv f t :=
    deriv_sub (hq.diff.differentiableAt (isOpen_Ioo.mem_nhds ht))
      (hd.diff.differentiableAt (isOpen_Ioo.mem_nhds ht))
  have hglob : BoundedSlope 0 1 (M+D) (g n z-f) := by
    refine ⟨add_nonneg hM hd.nonneg,hq.cont.sub hd.cont,hq.diff.sub hd.diff,?_⟩
    intro t ht
    rw [hder t ht]
    exact (abs_sub _ _).trans (add_le_add (hq.bound t ht) (hd.bound t ht))
  have hin := hglob.restrict hρ.le (sub_le_self 1 hρ.le)
  refine ⟨hglob,hρ.le,hin.cont,hin.diff,?_⟩
  intro t ht
  rw [hder t (Ioo_subset_Ioo hρ.le (sub_le_self 1 hρ.le) ht)]
  exact he t ht

/-- The desired simultaneous conclusion for all minimizing histogram partitions. -/
def GuardedCover.PilotComparison {n k m p G : ℕ} {T δ ζ R : ℝ}
    (v : GuardedCover n k m p T G 0 δ ζ R f) (q : (Fin n → ℝ) → ℝ → ℝ) (η E : ℝ) : Prop :=
  ∃ bad : Set (Fin n → ℝ), MeasurableSet bad ∧ (iidLaw (densLaw f) n).real bad ≤ η ∧
    ∃ err : (Fin n → ℝ) → ℝ, Integrable err (iidLaw (densLaw f) n) ∧
      (∫ z, |err z| ∂iidLaw (densLaw f) n) ≤ E ∧
      ∀ z ∉ bad, ∀ u ∈ ({f,q z} : Set (ℝ → ℝ)), ∀ B, GridFit u z G B →
        v.bracket z u (occupied z B) (err z)

theorem GuardedCover.Comparison.pilot {n k m p G : ℕ} {T δ ζ R M ρ η E : ℝ}
    {v : GuardedCover n k m p T G 0 δ ζ R f} {q : (Fin n → ℝ) → ℝ → ℝ}
    (h : v.Comparison M ρ (η/2) E) (hf : ContinuousOn f (Icc 0 1))
    (hg : 0 < G) (hM : 0 ≤ M) (hρ : 0 < ρ) {A : Set (Fin n → ℝ)}
    (ha : MeasurableSet A) (hp : (iidLaw (densLaw f) n).real A ≤ η/2)
    (hq : ∀ z ∉ A, LongPilot f (q z) M ρ) : v.PilotComparison q η E := by
  obtain ⟨bad,hm,hprob,err,hi,he,hw⟩ := h.grid hf hg
  refine ⟨bad ∪ A,hm.union ha,(measureReal_union_le _ _).trans
    ((add_le_add hprob hp).trans_eq (add_halves η)),err,hi,he,?_⟩
  intro z hz u hu B hb
  refine hw z (fun h => hz (.inl h)) u B ?_ hb
  rcases hu with rfl|hu
  · exact LongPilot.oracle _ hM hρ.le
  · rw [mem_singleton_iff.mp hu]
    exact hq z (fun h => hz (.inr h))

/-- Fixed-sample part of Corollary 3, on integer grids. -/
theorem sample_pilot_windows {T : ℕ → ℝ} {G : ℕ → ℕ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (h : SampleRegime T (fun n => G n))
    (hsmall : (fun n => (G n/T n)^((4:ℝ)/5)*log (G n/T n)) =o[atTop] T)
    (hg : PilotSlopes f g) :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      ∃ (N : ℕ) (K : ℝ), 0 < N ∧ 0 ≤ K ∧ ∀ {ζ R η : ℝ}, 0 < ζ → 0 < R → 0 < η →
        ∀ᶠ n in atTop, ∃ d : ℝ, 2*R/T n ≤ d ∧ d ≤ 2*R/T n+1/(G n:ℝ) ∧
          ∃ k m p, ∃ v : GuardedCover n k m p (T n) (G n) 0 δ ζ R f, v.Tiled N d ∧
            v.PilotComparison (g n) η
              ((K/R + K*ζ + F*δ^((8:ℝ)/15)) * (T n*(G n/T n)^((1:ℝ)/5))) := by
  obtain ⟨M,hM,hpilot⟩ := hg.long hf
  obtain ⟨F,hF,hw⟩ := sample_mixed_windows hf hp h hsmall hM
  refine ⟨F,hF,?_⟩
  intro δ hd hd'
  obtain ⟨N,K,hN,hK,hc⟩ := hw hd hd'
  refine ⟨N,K,hN,hK,?_⟩
  intro ζ R η hz hR hη
  obtain ⟨ρ,hρ,_,hb⟩ := hc hz
  filter_upwards [h.size,hb hR (half_pos hη),hpilot hρ (half_pos hη)] with n hn hv he
  obtain ⟨d,hl,hu,hv⟩ := hv
  obtain ⟨k,m,p,v,ht,hcomp⟩ := hv 0
  obtain ⟨A,ha,hprob,hq⟩ := he
  exact ⟨d,hl,hu,k,m,p,v,ht,hcomp.pilot hf.continuousOn (Nat.cast_pos.mp hn)
    hM hρ ha hprob hq⟩

end OracleCount.GridCone
