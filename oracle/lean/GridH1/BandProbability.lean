module

public import GridH1.BandRuns
public import GridH1.UniformCells

/-! Simultaneous band counts with a local charge for reversals. -/
open Set Real MeasureTheory Filter OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridFine GridMiddle

variable {n G K N : ℕ} {X : Fin n → ℝ} {P : Bins} {f g : ℝ → ℝ}
  {w H A B lo hi lam η : ℝ}

def extraRuns (f g : ℝ → ℝ) (P : Bins) (N : ℕ) (A B η : ℝ) : ℝ :=
  ∑ z ∈ patchCells P N A B, (⌊reversal f g (left N z) (right N z) / η⌋₊ : ℝ)

theorem extraRuns_zero (hf : Dens f g) (hη : 0 < η)
    (sign : (∀ᵐ x ∂volume, x ∈ Icc (A-width N) (B+width N) → 0 ≤ g x) ∨
      (∀ᵐ x ∂volume, x ∈ Icc (A-width N) (B+width N) → g x ≤ 0)) :
    extraRuns f g P N A B η = 0 := by
  apply Finset.sum_eq_zero
  intro z hz
  have h := (Finset.mem_filter.mp hz).2
  have lr : left N z ≤ right N z := sub_nonneg.mp ((right_sub_left N z).symm ▸ (width_pos N).le)
  have sub : uIoc (left N z) (right N z) ⊆ Icc (A-width N) (B+width N) := by
    rw [uIoc_of_le lr]
    apply Ioc_subset_Icc_self.trans
    exact Icc_subset_Icc h.1 h.2
  suffices reversal f g (left N z) (right N z) ≤ 0 by
    rw [Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg this hη.le),Nat.cast_zero]
  unfold reversal
  rw [hf.ftc]
  apply sub_nonpos.mpr
  rcases sign with pos|neg
  · rw [intervalIntegral.integral_congr_ae (g := g) (by
      filter_upwards [pos] with x hx hmem
      exact abs_of_nonneg (hx (sub hmem)))]
    exact le_abs_self _
  · rw [intervalIntegral.integral_congr_ae (g := fun x => -g x) (by
      filter_upwards [neg] with x hx hmem
      exact abs_of_nonpos (hx (sub hmem))),intervalIntegral.integral_neg]
    exact neg_le_abs _

structure BandVisits (f g : ℝ → ℝ) (A B : ℝ) (O : Set ℝ) (X : Fin n → ℝ)
    (G Q k K N : ℕ) (w H M : ℝ) : Prop where
  runs : RunVisits f g A B O X G Q k K w H
  cells : ∀ P, GridFit f X G P → ((patchCells P N A B).card:ℝ) ≤ M
  sites : ∀ P, GridFit f X G P → ∀ m s, GridSeq P G m s → ∀ a C R v η : ℝ,
    BandGeometry n G N a C R v η w H → OracleCount.Calm g a A B O →
    ∀ S : Finset ℕ, (∀ x ∈ S, ∃ i, BandSite X P G m s A B C R v w H O i x) →
    (S.card:ℝ) ≤ (2*M + extraRuns f g P N A B η) *
      (2*(K:ℝ)+2*Q*k) + 2*Q*(n*lossOf f X P)

theorem band_visits_probability (hf : PosDens f g lam) (spot : Spot f lo hi A B)
    (hA : 0 < A) (hB : B < 1) :
    ∃ q D C L : ℝ, 0 < q ∧ q ≤ 1 ∧ 1 ≤ D ∧ 0 < C ∧ 0 < L ∧ ∀ ε > 0,
    ∀ᶠ n : ℕ in atTop, ∀ (T : ℝ) (G N Q : ℕ), 2 ≤ T → (n:ℝ) = T^3 →
    2*T ≤ (G:ℝ) → G ≤ n^2 → 2 ≤ n*(lam*width N) → 0 < Q →
    ∀ w H : ℝ, 0 < w → 2*(Q:ℝ)/G ≤ w → D ≤ H → H^2 = (n:ℝ)/G*Q → ∀ O : Set ℝ,
    (iidLaw (densLaw f) n).real {X | ¬ BandVisits f g A B O X G Q (trialBudget q n)
      (edgeBudget C n G ⌈2*(2*w)*G⌉₊ (logBudget n) (2*H)) N w H (L/ε*√(T/width N))} ≤ ε := by
  have := hf.toDens.prob
  obtain ⟨q,D,C,hq,hq',hD,hC,ev⟩ := run_visits_probability hf.toDens spot hA hB
  obtain ⟨J,hJ,vis⟩ := visited_uniform hf
  refine ⟨q,D,C,2*(J+1),hq,hq',hD,hC,by positivity,fun ε hε => ?_⟩
  filter_upwards [ev (ε/2) (by positivity), eventually_gt_atTop 0]
    with n hn hn0 T G N Q ht he hg up hw hQ w H hw' span hh eq O
  obtain ⟨V,int,nn,mean,all⟩ := vis n T ht he G hg N hw
  have hg0 : 0 < G := by exact_mod_cast (show (0:ℝ) < G by linarith)
  have ht0 : 0 < T := by linarith
  have hw0 := width_pos N
  let M := 2*(J+1)/ε*√(T/width N)
  have hm : 0 < M := by unfold M; positivity
  have bad : (iidLaw (densLaw f) n).real {X | M ≤ V X} ≤ ε/2 := by
    apply le_of_mul_le_mul_left _ hm
    refine (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ nn) int M).trans (mean.trans ?_)
    unfold M
    rw [show 2*(J+1)/ε*√(T/width N)*(ε/2) = (J+1)*√(T/width N) by field_simp]
    gcongr
    linarith
  refine le_trans ?_ ((measureReal_union_le _ _).trans
    ((add_le_add (hn G Q hg0 up hQ w H hw' span hh eq O) bad).trans_eq (by ring)))
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [all] with X cnt h
  by_contra hnot
  obtain ⟨h1,h2⟩ := not_or.mp hnot
  apply h
  have bound (P) (fit : GridFit f X G P) : ((patchCells P N A B).card:ℝ) ≤ M :=
    (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans ((cnt P fit).trans (not_le.mp h2).le)
  refine ⟨not_not.mp h1,bound,?_⟩
  intro P fit m s seq a U R v η geom calm S sites
  refine ((not_not.mp h1).band_sites geom seq fit hf.toDens calm hn0 hg0 hA S sites).trans
    (add_le_add (mul_le_mul_of_nonneg_right ?_ (by positivity)) le_rfl)
  simp only [cellSlots,Nat.cast_add,Nat.cast_ofNat,Finset.sum_add_distrib,
    Finset.sum_const,nsmul_eq_mul,extraRuns]
  exact add_le_add (by linarith only [bound P fit]) le_rfl

end OracleCount.GridH1
