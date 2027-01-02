import Greedy.SafeStart
import SharpCount.BorelCompleted

/-! # No chain of cuts beats the best partition

In `finalLoss` an observation at a cut may go to either side. In `oracleLoss` all bins are [a,b).
Without ties the first convention gains nothing: move each cut that sends its observation to the
left by a small amount to the right. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace GreedySafe
open GreedyStuck
open OracleCount OracleCount.GeneralPilot

variable {n : ℕ} {f : ℝ → ℝ} {X : Fin n → ℝ}

/-- The place of the cut c, moved by ε if the observation at c has gone to the left. -/
def place (ε : ℝ) (c : Cut (List.ofFn X)) : ℝ := if c.k = (cutAt X c.x).k then c.x else c.x + ε

theorem place_tendsto (c : Cut (List.ofFn X)) :
    Tendsto (fun ε => place ε c) (𝓝[>] 0) (𝓝 c.x) := by
  unfold place
  split_ifs
  · exact tendsto_const_nhds
  · have : Tendsto (fun ε : ℝ => c.x + ε) (𝓝 0) (𝓝 c.x) :=
      (by fun_prop : Continuous fun ε : ℝ => c.x + ε).tendsto' 0 _ (add_zero _)
    exact this.mono_left nhdsWithin_le_nhds

/-- For small ε the moved cut has the same number of observations on its left. -/
theorem place_count (hX : Function.Injective X) (c : Cut (List.ofFn X)) :
    ∀ᶠ ε in 𝓝[>] 0, (cutAt X (place ε c)).k = c.k := by
  by_cases h : c.k = (cutAt X c.x).k
  · exact Eventually.of_forall fun ε => by simp only [place, h, ite_true]
  have h0 : c.k = (List.ofFn X).countP (fun y => y ≤ c.x) := by
    have h1 : (((List.ofFn X).countP (fun y => y ≤ c.x) : ℕ) : ℝ) ≤
        ((List.ofFn X).countP (fun y => y < c.x) : ℕ) + 1 := by
      rw [countP_ofFn, countP_ofFn, ← sub_le_iff_le_add', ← Finset.sum_sub_distrib]
      have h2 : ∀ i, ((if X i ≤ c.x then (1:ℝ) else 0) - if X i < c.x then (1:ℝ) else 0) =
          if X i = c.x then 1 else 0 := by
        intro i
        rcases lt_trichotomy (X i) c.x with e | e | e
        · simp [e, e.le, e.ne]
        · simp [e]
        · simp [e.not_ge, e.not_gt, e.ne']
      rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_boole]
      have h3 : (Finset.univ.filter fun i => X i = c.x).card ≤ 1 :=
        Finset.card_le_one.mpr fun i hi j hj => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
          exact hX (hi.trans hj.symm)
      exact_mod_cast h3
    have h2 := c.below
    have h3 := c.above
    have h4 : (List.ofFn X).countP (fun y => y ≤ c.x) ≤
      (List.ofFn X).countP (fun y => y < c.x) + 1 := by exact_mod_cast h1
    have h5 : c.k ≠ (List.ofFn X).countP (fun y => y < c.x) := h
    omega
  have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, X i < c.x + ε ↔ X i ≤ c.x := by
    refine eventually_all.mpr fun i => ?_
    rcases le_or_gt (X i) c.x with e | e
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have : (0:ℝ) < ε := hε
      exact iff_of_true (by linarith) e
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr e))] with ε hε
      have : ε < X i - c.x := hε
      exact iff_of_false (by linarith) e.not_ge
  filter_upwards [h1] with ε hε
  rw [h0, show place ε c = c.x + ε from ite_eq_right h]
  simp only [cutAt]
  refine List.countP_congr fun y hy => ?_
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hy
  simpa using hε i

/-- The loss is continuous when cuts move and keep their counts. -/
theorem loss_tendsto (hf : Continuous f) (hX : Function.Injective X)
    {r : Cut (List.ofFn X)} (cs : List (Cut (List.ofFn X))) : ∀ a, Cuts a cs r →
    (∀ᶠ ε in 𝓝[>] 0, Increasing id (place ε a) (cs.map (place ε)) (place ε r)) ∧
    Tendsto (fun ε => loss f (cutAt X (place ε a)) ((cs.map (place ε)).map (cutAt X))
      (cutAt X (place ε r))) (𝓝[>] 0) (𝓝 (loss f a cs r)) := by
  have i1 (u v : ℝ) : IntervalIntegrable f volume u v := hf.intervalIntegrable _ _
  have i2 (u v : ℝ) : IntervalIntegrable (fun x => f x ^ 2) volume u v :=
    (hf.pow 2).intervalIntegrable _ _
  have one {a c : Cut (List.ofFn X)} (hac : a.x < c.x) :
      Tendsto (fun ε => loss f (cutAt X (place ε a)) [] (cutAt X (place ε c))) (𝓝[>] 0)
        (𝓝 (loss f a [] c)) := by
    let K : ℝ := ((c.k:ℝ) - a.k) / (List.ofFn X).length
    have e {b d : Cut (List.ofFn X)} (hb : b.k = a.k) (hd : d.k = c.k) : loss f b [] d =
        (∫ x in b.x..d.x, f x ^ 2) + (K / (d.x - b.x))^2 * (d.x - b.x) -
          2 * (K / (d.x - b.x)) * ∫ x in b.x..d.x, f x := by
      simp only [loss, hist, height, hb, hd]
      exact bin_eq (i1 _ _) (i2 _ _) _
    rw [e rfl rfl]
    have hp {g : ℝ → ℝ} (hg : Continuous g) : Tendsto (fun ε => ∫ x in place ε a..place ε c, g x)
        (𝓝[>] 0) (𝓝 (∫ x in a.x..c.x, g x)) := by
      have hs (u v : ℝ) : ∫ x in u..v, g x = (∫ x in (0:ℝ)..v, g x) - ∫ x in (0:ℝ)..u, g x :=
        (intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable _ _)
          (hg.intervalIntegrable _ _)).symm
      have hc : Continuous fun u => ∫ x in (0:ℝ)..u, g x :=
        intervalIntegral.continuous_primitive (fun _ _ => hg.intervalIntegrable _ _) 0
      simp only [hs (place _ a), hs a.x]
      exact ((hc.tendsto _).comp (place_tendsto c)).sub ((hc.tendsto _).comp (place_tendsto a))
    have hw := (place_tendsto c).sub (place_tendsto a)
    have hh := (tendsto_const_nhds (x := K)).div hw (sub_pos.mpr hac).ne'
    refine ((((hp (hf.pow 2)).add ((hh.pow 2).mul hw)).sub
      ((hh.const_mul 2).mul (hp hf)))).congr' ?_
    filter_upwards [place_count hX a, place_count hX c] with ε h1 h2
    exact (e h1 h2).symm
  have lt {a c : Cut (List.ofFn X)} (hac : a.x < c.x) : ∀ᶠ ε in 𝓝[>] 0, place ε a < place ε c :=
    (place_tendsto a).eventually_lt (place_tendsto c) hac
  induction cs with
  | nil =>
    intro a h
    have h := increasing_nil.mp h
    exact ⟨(lt h).mono fun ε hε => (increasing_nil (t := id)).mpr hε, one h⟩
  | cons c cs ih =>
    intro a h
    obtain ⟨h1, h2⟩ := increasing_cons.mp h
    obtain ⟨h3, h4⟩ := ih c h2
    have h5 := ((lt h1).and h3).mono fun ε hε => (increasing_cons (t := id)).mpr hε
    refine ⟨h5, ?_⟩
    rw [(loss_cons h (i1 _ _) (i2 _ _)).2 _ _ rfl]
    refine ((one h1).add h4).congr' ?_
    filter_upwards [h5] with ε hε
    exact ((loss_cons (cuts_cutAt X hε) (i1 _ _) (i2 _ _)).2 _ _ rfl).symm

/-- Every chain of cuts from 0 to 1 has at least the loss of the best partition. -/
theorem oracle_le (h : H1Density f) (hX : Function.Injective X) {cs : List (Cut (List.ofFn X))}
    (hcs : Cuts (cutAt X 0) cs (cutAt X 1)) :
    oracleLoss f X ≤ loss f (cutAt X 0) cs (cutAt X 1) := by
  have e (ds : List (Cut (List.ofFn X))) : loss f (cutAt X 0) ds (cutAt X 1) =
      loss (ext f) (cutAt X 0) ds (cutAt X 1) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    have hx : x ∈ uIcc (0:ℝ) 1 := hx
    rw [uIcc_of_le zero_le_one] at hx
    simp only [ext_eq hx]
  obtain ⟨h1, h2⟩ := loss_tendsto h.dens.cont hX cs _ hcs
  have p (ε x : ℝ) : place ε (cutAt X x) = x := by simp [place, cutAt]
  simp only [p] at h1 h2
  rw [e]
  refine ge_of_tendsto h2 ?_
  filter_upwards [h1] with ε hε
  rw [← e, loss_cutAt h X hε]
  exact oracleLoss_le f X (chain_free hε)

end GreedySafe
