module

public import GridH1.OccupationMoment
public import GridH1.VisitCells

/-! Simultaneous tube occupation on arbitrary selected dyadic leaves. -/
open MeasureTheory ProbabilityTheory Set Real OracleCount.Dyadic
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1

theorem occupation_tree : ∃ C D : ℝ, 1 ≤ C ∧ 0 < D ∧ ∀ n N : ℕ, 0 < n →
    ∀ H : ℝ, 1 ≤ H → ∀ {f g : ℝ → ℝ}, Dens f g →
    ∃ Z : (Fin n → ℝ) → ℝ, Integrable Z (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ Z X) ∧
      (∫ X, Z X ∂iidLaw (densLaw f) n) ≤ D*(1+log n) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ A : Finset ℕ, (∀ l ∈ A, l < 2^N) →
        ∀ v : ℕ → ℝ → ℝ, (∀ l ∈ A, HasEnergyOn (v l) (left N l) (right N l) 1) →
        ∑ l ∈ A, tubeTime n (times f X) (v l) H (left N l) (width N) ≤
          (Z X + 2*(nodes N A:ℝ)) * (C*tubeScale n H (width N)) := by
  obtain ⟨C,hc,loc⟩ := local_occupation_exp
  obtain ⟨D,hd,marks⟩ := marked_leaves
  refine ⟨C,D,hc,hd,?_⟩
  intro n N hn H hh f g hf
  have eq (l) : left N l + width N = right N l := by linarith [right_sub_left N l]
  have leaf (l : ℕ) : ∃ Y : Batch → ℝ, Measurable[regionField (treeCell N 0 l)] Y ∧
      (∫⁻ w, ENNReal.ofReal (exp (Y w)) ∂poissonSample uniformTime n) ≤ 3 ∧
      ∀ᵐ w ∂poissonSample uniformTime n, l < 2^N → Function.Injective w.2 → w.1 = n →
        ∀ v, HasEnergyOn v (left N l) (right N l) 1 →
          tubeTime n w v H (left N l) (width N) ≤ Y w * (C*tubeScale n H (width N)) := by
    by_cases h : l < 2^N
    · obtain ⟨Y,m,_,e,t⟩ := loc n hn (left N l) (width N) H (left_nonneg _ _)
        (width_pos _) ((eq l).trans_le (right_le h)) hh
      refine ⟨Y,?_,e,?_⟩
      · have he : Ioc (left N l) (left N l + width N) = treeCell N 0 l := by
          rw [eq]
          unfold treeCell right left width
          push_cast
          rw [pow_zero,mul_one,mul_one]
        rwa [he] at m
      filter_upwards [t] with w hw _ inj sz v hv
      exact hw inj sz v (by rwa [eq])
    refine ⟨fun _ => 0,measurable_const,?_,ae_of_all _ fun _ hl => (h hl).elim⟩
    simp
  choose Y m e t using leaf
  obtain ⟨Z,i,p,b,good⟩ := marks n N hn Y m e hf
  refine ⟨Z,i,p,b,?_⟩
  have law := hf.recode_law n
  have aux := ae_sampleTimes hn (ae_all_iff.mpr t)
  filter_upwards [good,law.quasiMeasurePreserving.ae aux,hf.reg n] with X tree hw reg A valid v hv
  rw [recode_times reg] at hw
  have cp : 0 < C := by linarith
  have hp : 0 < H := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (tree A valid) (by unfold tubeScale; positivity))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun l hl => hw l (valid l hl) reg.inj rfl (v l) (hv l hl)

/-- Near knots of a bounded-energy curve, only the bottom r levels need
a charge per selected leaf. The other levels have a common random bound. -/
theorem occupation_near_knots {A₀ : ℝ} (hA₀ : 0 ≤ A₀) :
    ∃ C B A : ℝ, 1 ≤ C ∧ 0 < B ∧ 0 ≤ A ∧
    ∀ (n : ℕ) (T : ℝ) (d J N r c : ℕ) (H : ℝ), 0 < n → 1 ≤ T → T ≤ 2^d →
    Scales n T d J → N ≤ d+J → 1 ≤ H →
    ∀ {f g : ℝ → ℝ} {lam : ℝ}, PosDens f g lam →
    ∀ D : (Fin n → ℝ) → ℝ, Measurable D → (∀ X, 0 ≤ D X) → Integrable D (iidLaw (densLaw f) n) →
    ∫ X, D X ∂iidLaw (densLaw f) n ≤ A₀*T →
    ∃ Z : (Fin n → ℝ) → ℝ, Integrable Z (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ Z X) ∧
      (∫ X, Z X ∂iidLaw (densLaw f) n) ≤ B*(1+log n) +
        2*(2*(c:ℝ)+1)*(A*√T*(3*√((2:ℝ)^(N+1-r)))) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ u, HasEnergyOn u 0 1 (2*D X) →
        ∀ P, Knots f X u P → ∀ W : Finset ℕ, (∀ l ∈ W, l < 2^N) →
        (∀ l ∈ W, ∃ y ∈ P, l ≤ cellOf N y+c ∧ cellOf N y ≤ l+c) →
        ∀ v : ℕ → ℝ → ℝ, (∀ l ∈ W, HasEnergyOn (v l) (left N l) (right N l) 1) →
        ∑ l ∈ W, tubeTime n (times f X) (v l) H (left N l) (width N) ≤
          (Z X + 2*r*(W.card:ℝ)) * (C*tubeScale n H (width N)) := by
  obtain ⟨C,B,hc,hb,tree⟩ := occupation_tree
  obtain ⟨A,ha,cells⟩ := curve_cells_all hA₀
  refine ⟨C,B,A,hc,hb,ha,?_⟩
  intro n T d J N r c H hn ht htd hs hN hh f g lam hf D md pd id bd
  obtain ⟨Z,iz,pz,bz,t⟩ := tree n N hn H hh hf.toDens
  obtain ⟨V,hv,k⟩ := cells n T d J ht htd hs hf D md pd id bd
  have level (i) (hi : i ∈ Finset.range (N+1-r)) : i ≤ d+J := by
    have := Finset.mem_range.mp hi
    omega
  have iv : Integrable (fun X => ∑ i ∈ Finset.range (N+1-r), V i X) (iidLaw (densLaw f) n) :=
    integrable_finsetSum _ fun i hi => (hv i (level i hi)).1
  let M := 2*(2*(c:ℝ)+1)
  have mp : 0 < M := by unfold M; positivity
  refine ⟨fun X => Z X + M * ∑ i ∈ Finset.range (N+1-r), V i X,
    iz.add (iv.const_mul M),fun X => add_nonneg (pz X) (mul_nonneg mp.le
      (Finset.sum_nonneg fun i hi => (hv i (level i hi)).2.1 X)),?_,?_⟩
  · rw [integral_add iz (iv.const_mul M),integral_const_mul,
      integral_finsetSum _ fun i hi => (hv i (level i hi)).1]
    refine add_le_add bz (mul_le_mul_of_nonneg_left ?_ mp.le)
    refine (Finset.sum_le_sum fun i hi => (hv i (level i hi)).2.2).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (geometric_sqrt (N+1-r))
      (mul_nonneg ha (sqrt_nonneg T)))
    rw [Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl fun _ _ => by ring)
  filter_upwards [t,k] with X tx kx u hu P hp W valid near v ev
  have h := nodes_near_le (fun y hy => (hp y hy).1.1) near (H := fun i => V i X)
    (fun i hi => (hv i (hi.trans hN)).2.1 X) (fun i hi => kx u hu P hp i (hi.trans hN)) r
  have cp : 0 < C := by linarith
  have hr : 0 < H := by linarith
  refine (tx W valid v ev).trans (mul_le_mul_of_nonneg_right ?_ (by unfold tubeScale; positivity))
  unfold M
  linarith only [h]

end OracleCount.GridH1
