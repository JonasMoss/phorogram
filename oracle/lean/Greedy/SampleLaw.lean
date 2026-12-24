import Greedy.Empirical
import Greedy.Window32
import Greedy.AllWindows

/-! # Sample-law bounds for fixed windows of an H¹ density -/

open MeasureTheory Filter OracleCount OracleCount.GeneralPilot GreedyLimits GreedyRisk
  GreedyCoverage GreedyDisplacement GreedySufficiency
open scoped Topology
noncomputable section
namespace GreedyEmpirical

variable {f : ℝ → ℝ} {n : ℕ}

/-- The 32nd moment is uniform even for windows of arbitrary population mass. -/
theorem raw_bound (hf : H1Density f) : ∃ M : ℝ, 0 ≤ M ∧ Raw f M := by
  obtain ⟨M,hM,h⟩ := GreedyWindow.all_windows GreedyWindow.window_pairs32
  have h' := h _ _ hf.dens
  rw [hf.law_ext] at h'
  exact ⟨M,zero_le_one.trans hM,h'⟩

theorem fixed_windows (hf : H1Density f) (A : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ Bound f A M := by
  obtain ⟨M,hM,h⟩ := raw_bound hf
  refine ⟨_,?_,rescale hf hM h A⟩
  positivity

/-- A deterministic count interpretation of the path. The bound on
each sample need not be measurable. The fixed-window envelope constructed
below is integrable. -/
structure CountPath (f : ℝ → ℝ) (n : ℕ) (F : Forest (Fin n → ℝ)) (A D : ℝ) : Prop where
  bounded : ∀ X, X ∉ F.bad → ∃ B : ℝ, 0 ≤ B ∧ ∀ l r, Osc (F.rule X) l r B
  localize : ∀ x u : ℝ, 512 ≤ u → ∃ p q, Window f n A u p q ∧
    ∀ᵐ X ∂sampleLaw f n, X ∉ F.bad → ∀ R : ℝ, 0 ≤ R → Counts f X p q R →
      Osc (F.rule X) (x-u) (x+2*u) (D*R)

theorem CountPath.moments {F : Forest (Fin n → ℝ)} {A D M : ℝ}
    (h : CountPath f n F A D) (hn : 2 ≤ n) (hd : 0 ≤ D) (hb : Bound f A M) :
    WindowMoments (sampleLaw f n) F.rule F.bad 8 (D^32*M) 512 := by
  classical
  unfold WindowMoments
  simp only [show (4:ℕ)*8 = 32 by decide, show (2:ℕ)*8 = 16 by decide]
  intro x u hu
  obtain ⟨p,q,hw,hq⟩ := h.localize x u hu
  have ht : 1 ≤ scale n := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  obtain ⟨R,hr,hi,hm,ha⟩ := hb n hn u p q (by linarith)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht) (by linarith)) hw
  let ok := fun X => X ∉ F.bad → Osc (F.rule X) (x-u) (x+2*u) (D*R X)
  have good : ∀ᵐ X ∂sampleLaw f n, ok X := by
    filter_upwards [hq,ha] with X hX ha'
    exact fun hx => hX hx _ (hr X) ha'
  have fallback (X) : ∃ B : ℝ, 0 ≤ B ∧ (X ∉ F.bad → Osc (F.rule X) (x-u) (x+2*u) B) := by
    by_cases hx : X ∈ F.bad
    · exact ⟨0,le_rfl,fun h' => (h' hx).elim⟩
    obtain ⟨B,hB,ho⟩ := h.bounded X hx
    exact ⟨B,hB,fun _ => ho _ _⟩
  choose B hB h' using fallback
  let O := fun X => if ok X then D*R X else B X
  have ho : (fun X => O X ^ 32) =ᵐ[sampleLaw f n] (fun X => D^32 * R X^32) := by
    filter_upwards [good] with X hx
    simp only [O,ite_eq_left hx,mul_pow]
  refine ⟨O,?_,?_,(hi.const_mul (D^32)).congr ho.symm,?_⟩
  · intro X
    unfold O
    split
    · exact mul_nonneg hd (hr X)
    · exact hB X
  · intro X hx
    unfold O
    split
    · next hX => exact hX hx
    · exact h' X hx
  · rw [integral_congr_ae ho,integral_const_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left hm (by positivity)

theorem tree_windows {js : ℕ → List ℕ} {F : ∀ n, Forest (Fin n → ℝ)}
    {A D B : ℝ} (hf : H1Density f) (hd : 0 ≤ D) (hb : 0 ≤ B)
    (hg : ∀ᶠ n in atTop, Grows n (js n) (F n))
    (hp : ∀ᶠ n in atTop, CountPath f n (F n) A D ∧
      (sampleLaw f n).real (F n).bad ≤ B/(scale n)^8) :
    TreeWindows (sampleLaw f) js F := by
  obtain ⟨M,hM,hm⟩ := fixed_windows hf A
  refine ⟨hg,D^32*M,B,by positivity,hb,?_⟩
  filter_upwards [eventually_ge_atTop 2,hp] with n hn h
  exact ⟨h.1.moments hn hd hm,h.2⟩

end GreedyEmpirical
