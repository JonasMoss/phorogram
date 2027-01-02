module
public import Penalised.FastPressureScore
import Mathlib.Tactic

/-! A finite Gaussian partition experiment. The winning count per length is a bounded Borel statistic, including on ties. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.PressureGrid
open Real MeasureTheory Set Filter Topology MarkedBase PressureGaussian PressureScore LongResponse
open scoped Classical

variable {m : ℕ}

/-- A fixed measurable tie rule, simultaneously for all noise levels. -/
structure Winner (menu : Finset Bins) (S : Vec m → Bins → ℝ) (w : Vec m → Bins) : Prop where
  mem : ∀ z, w z ∈ menu
  best : ∀ z, ∀ D ∈ menu, S z D ≤ S z (w z)
  obs : ∀ g : Vec m → Bins → ℝ, (∀ D, Measurable fun z => g z D) →
    Measurable fun z => g z (w z)

theorem finite_max (S : Vec m → Bins → ℝ) (h : ∀ D, Measurable fun z => S z D)
    (menu : Finset Bins) (h₀ : menu.Nonempty) : ∃ w, Winner menu S w := by
  induction menu using Finset.induction_on with
  | empty => simp at h₀
  | @insert D menu _ ih =>
    by_cases hn : menu.Nonempty
    · obtain ⟨w,hw⟩ := ih hn
      let f := fun z => if S z (w z) ≤ S z D then D else w z
      refine ⟨f,?_,?_,?_⟩
      · intro z
        unfold f
        split <;> simp [hw.mem]
      · intro z E hE
        unfold f
        rcases Finset.mem_insert.mp hE with rfl|hE
        · split
          · exact le_rfl
          exact le_of_not_ge (by assumption)
        split
        · exact (hw.best z E hE).trans (by assumption)
        exact hw.best z E hE
      intro g hg
      simp only [f,apply_ite (g _)]
      exact Measurable.ite (measurableSet_le (hw.obs S h) (h D)) (hg D) (hw.obs g hg)
    rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    exact ⟨fun _ => D,fun _ => by simp,by simp,fun g hg => hg D⟩

/-- Resolve all ties by minimising the count. This also works on data
obtained by an adaptive refresh, without any exceptional tie set. -/
theorem finite_least (S : Vec m → Bins → ℝ) (h : ∀ D, Measurable fun z => S z D)
    (menu : Finset Bins) (h₀ : menu.Nonempty) :
    ∃ w, Winner menu S w ∧ ∀ z, ∀ D ∈ menu, S z D = S z (w z) → (w z).card ≤ D.card := by
  obtain ⟨u,hu⟩ := finite_max S h menu h₀
  let key := fun (z : Vec m) (D : Bins) =>
    if S z D = S z (u z) then 1/((D.card:ℝ)+1) else 0
  have hk (D : Bins) : Measurable fun z => key z D :=
    Measurable.ite (measurableSet_eq_fun (h D) (hu.obs S h)) measurable_const measurable_const
  obtain ⟨w,hw⟩ := finite_max key hk menu h₀
  have he (z) : S z (w z) = S z (u z) := by
    by_contra hn
    have hi := hw.best z _ (hu.mem z)
    simp only [key,ite_true,hn] at hi
    exact (not_lt.mpr hi) (by positivity)
  refine ⟨w,⟨hw.mem,fun z D hd => (hu.best z D hd).trans_eq (he z).symm,hw.obs⟩,?_⟩
  intro z D hd hh
  have hi := hw.best z D hd
  simp only [key,he z,hh.trans (he z)] at hi
  by_contra! hn
  exact hi.not_gt (one_div_lt_one_div_of_lt (by positivity) (by gcongr))

structure Grid (m : ℕ) where
  step : ℝ
  pos : 0 < step
  size : 0 < m
  menu : Finset Bins
  nonempty : menu.Nonempty

variable (A : Grid m)

def path (z : Vec m) (x : ℝ) :=
  √6*x^2/2 + √A.step * ∑ i, if ((i.val:ℝ)+1)*A.step ≤ x then z i else 0

def gain (z : Vec m) (D : Bins) :=
  ∑ e ∈ D, Interlace.edge (path A z) e.1 e.2

theorem measurable_gain (D : Bins) : Measurable fun z => gain A z D := by
  have hp (x : ℝ) : Measurable fun z => path A z x := by
    unfold path
    refine measurable_const.add (measurable_const.mul (Finset.measurable_fun_sum _ fun i _ => ?_))
    split <;> fun_prop
  unfold gain Interlace.edge
  refine Finset.measurable_fun_sum _ fun e _ => ?_
  exact ((((hp _).sub (hp _)).pow_const 2).div_const _).sub_const _

def select := (finite_least (gain A) (measurable_gain A) A.menu A.nonempty).choose

theorem winner : Winner A.menu (gain A) (select A) :=
  (finite_least (gain A) (measurable_gain A) A.menu A.nonempty).choose_spec.1

theorem least (z) (D) (hd : D ∈ A.menu) (h : gain A z D = gain A z (select A z)) :
    (select A z).card ≤ D.card :=
  (finite_least (gain A) (measurable_gain A) A.menu A.nonempty).choose_spec.2 z D hd h

def rate (z : Vec m) := ((select A z).card:ℝ) / (m*A.step)

theorem statistic : Statistic (rate A) := by
  refine ⟨(winner A).obs (fun _ D => (D.card:ℝ)/(m*A.step)) (fun _ => measurable_const),?_⟩
  obtain ⟨D,_,hD⟩ := A.menu.exists_max_image (fun D => |(D.card:ℝ)/(m*A.step)|) A.nonempty
  exact ⟨_,fun z => hD _ ((winner A).mem z)⟩

open PressureTuple PressureScale PressureSlope

theorem of_grid {d : ℝ → ℕ} (G : ∀ p, Grid (d p)) {R : Pool}
    (he : Endpoints R (fun p => PressureGaussian.mean (rate (G p))))
    (hc : ∀ ε > (0:ℝ), ∀ᶠ p in atTop, ∀ t ∈ Icc (pos (p+2)) (pos (p-1)),
      |corr (rate (G p)) t| ≤ ε) :
    Shape (F R) (j R) :=
  of_score (Eventually.of_forall fun p => statistic (G p)) he hc

end OracleCount.Penalised.Extreme.Fast.PressureGrid
