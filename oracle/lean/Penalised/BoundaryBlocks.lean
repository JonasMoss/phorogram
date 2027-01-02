module
public import Penalised.BoundaryLimit
import Mathlib.Tactic

/-! Equation (13) in comparison form. The cut locations are deterministic,
whereas the input near-maximiser may depend arbitrarily on the sample. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

def BlockCuts (w : ℝ) (J : ℕ) (Z : Finset ℝ) : Prop :=
  (∀ z ∈ Z, w ≤ z ∧ z ≤ 1-w) ∧
  ∀ z ∈ Z, ∀ y ∈ Z, z ≠ y → J*w ≤ |z-y|

theorem BlockCuts.sparse {w : ℝ} {J : ℕ} {Z : Finset ℝ}
    (h : BlockCuts w J Z) (hw : 0 < w) (hj : 6 ≤ J) :
    SeparatedCuts w Z ∧ w*Z.card ≤ w + 1/(J:ℝ) := by
  have hj' : (6:ℝ) ≤ J := by exact_mod_cast hj
  refine ⟨⟨h.1,fun z hz y hy hne => (mul_le_mul_of_nonneg_right hj' hw.le).trans
    (h.2 z hz y hy hne)⟩,?_⟩
  have hpack : ∀ r : ℝ, 0 ≤ r → (∀ z ∈ Z, z ≤ r) →
      (Z.card:ℝ)*(J*w) ≤ r + J*w := by
    induction Z using Finset.induction_on_max with
    | empty => intro r hr _; simp; positivity
    | insert z Z hmax ih =>
      intro r hr hur
      have hz : z ∉ Z := fun h' => (hmax z h').false
      have hzr := hur z (Finset.mem_insert_self _ _)
      rw [Finset.card_insert_of_notMem hz,Nat.cast_add,Nat.cast_one]
      rcases Z.eq_empty_or_nonempty with h0|hne
      · rw [h0,Finset.card_empty,Nat.cast_zero]; linarith
      have sub := Finset.subset_insert z Z
      have hsep (y) (hy : y ∈ Z) : y ≤ z-J*w := by
        have hlt := hmax y hy
        have hy' := h.2 z (Finset.mem_insert_self ..) y (sub hy) hlt.ne'
        rw [abs_of_pos (sub_pos.mpr hlt)] at hy'
        linarith
      obtain ⟨y,hy⟩ := hne
      have hz' := hw.le.trans ((h.1 y (sub hy)).1.trans (hsep y hy))
      have ht := ih ⟨fun u hu => h.1 u (sub hu),
        fun u hu v hv => h.2 u (sub hu) v (sub hv)⟩ _ hz' hsep
      linarith
  rw [← sub_le_iff_le_add',le_div_iff₀ (by linarith : (0:ℝ) < J)]
  linarith [hpack 1 zero_le_one (fun z hz => (h.1 z hz).2.trans (sub_le_self _ hw.le))]

def RepairOK {n : ℕ} (X : Fin n → ℝ) (w p δ : ℝ) (Z : Finset ℝ) (ε : ℝ) : Prop :=
  ∀ B, NearMax w δ (lsScore X p) B → ∃ D, Valid w D ∧ HasCuts Z D ∧
    ∀ A, Valid w A → w*(lsScore X p A - lsScore X p D) + n*w*fitDistSq X D B ≤ ε

theorem boundary_insertion_limit {f : ℝ → ℝ} {c p ε η : ℝ} {w δ : ℕ → ℝ}
    (hf : H1Density f) (hc : 0 < c) (hp : 0 ≤ p)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c))
    (hd : Tendsto (fun n => w n * δ n) atTop (𝓝 0))
    (he : 0 < ε) (hη : 0 < η) :
    ∀ᶠ J : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ Z : Finset ℝ, BlockCuts (w n) J Z →
      (iidLaw (densLaw f) n).real {X | ¬RepairOK X (w n) p (δ n) Z ε} ≤ η := by
  obtain ⟨ρ,hρ,hs⟩ := sparse_insertion hf hc hp hw (by positivity : 0 < ε/4) hη
  have ht : Tendsto (fun J : ℕ => 1/(J:ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop 1
  filter_upwards [eventually_ge_atTop 6,ht.eventually_lt_const (half_pos hρ)] with J hJ hJ'
  filter_upwards [width_window hc (half_pos hρ) hw,hs,hd.eventually_lt_const
    (by positivity : 0 < ε/4)] with n hn h hd' Z hz
  have hw' := hn.2.1
  obtain ⟨hsep,hcard⟩ := hz.sparse hw' hJ
  have hbad := h Z hsep (by linarith [hn.2.2.1])
  have := hf.prob
  have : IsProbabilityMeasure (iidLaw (densLaw f) n) := by unfold iidLaw; infer_instance
  refine le_trans (measureReal_mono ?_) hbad
  intro X hX hgood
  apply hX
  intro B hB
  obtain ⟨D,hD,hcut,hdef⟩ := InsertOK.near hgood hw' hB
  exact ⟨D,hD,hcut,fun A hA => by linarith only [hdef A hA,hdef D hD,hd']⟩

end OracleCount.Penalised
