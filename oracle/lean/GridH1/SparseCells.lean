module

public import GridH1.SparseTree
public import GridH1.NearNodes

/-! A small number of occupied probability cells suffices. The ancestors
above the bottom levels are paid for by the common near-hit estimate. -/
open Set MeasureTheory Filter Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk

variable {f g : ℝ → ℝ} {lam M : ℝ}

theorem nodes_to_parent {N j : ℕ} (hj : j ≤ N) (W : Finset ℕ) :
    nodes N W ≤ j*W.card + nodes (N-j) (W.image fun i => i/2^j) := by
  unfold nodes
  rw [show N+1 = j+(N-j+1) by omega,Finset.sum_range_add]
  refine Nat.add_le_add ?_ (le_of_eq ?_)
  · refine (Finset.sum_le_sum (g := fun _ => W.card) (fun i _ => Finset.card_image_le)).trans ?_
    simp
  exact Finset.sum_congr rfl fun i _ => by
    simp only [Finset.image_image,Function.comp_def,Nat.div_div_eq_div_mul,pow_add]

private theorem coarse_scale {N j : ℕ} (hj : 2*j ≤ N) {T : ℝ} (ht : 0 < T) :
    √(T/width (N-2*j)) = √(T/width N)/(2:ℝ)^j := by
  have hw : width (N-2*j) = width N*((2:ℝ)^j)^2 := by
    rw [← pow_mul,mul_comm j 2]
    have e : width N = width (N-2*j)*width (2*j) := by
      unfold width; rw [←pow_add,Nat.sub_add_cancel hj]
    rw [e,mul_assoc,show width (2*j)*(2:ℝ)^(2*j) = 1 by
      unfold width; rw [← mul_pow]; norm_num,mul_one]
  rw [hw,show T/(width N*((2:ℝ)^j)^2) = T/width N/((2:ℝ)^j)^2 by ring, sqrt_div (by have := width_pos N; positivity),
    sqrt_sq (by positivity)]

def SparseCells (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (G N : ℕ) (H b m : ℝ) : Prop :=
  ∀ P, GridFit f X G P → ∀ S : Finset ℕ, (∀ i ∈ S, 0 < i ∧ i < G) →
    (∀ i ∈ S, |drift X P ((i:ℝ)/G)| ≤ H) →
    ((S.image fun i => cellOf N (gridTime f G i)).card:ℝ) ≤ b → (S.card:ℝ) ≤ m

private theorem parent_cells {G N j : ℕ} {S : Finset ℕ} (hf : PosDens f g lam)
    (hg : 0 < G) (hj : j ≤ N) (valid : ∀ i ∈ S, 0 < i ∧ i < G) :
    let W := S.image fun i => cellOf N (gridTime f G i)
    let Y := S.image fun i : ℕ => (i:ℝ)/G
    W.image (fun i => i/2^j) ⊆ Y.image (fun x => cellOf (N-j) (prim f x)) := by
  intro W Y l hl
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hl
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
  have ip := (valid i hi).1
  have yi : 0 < gridTime f G i :=
    prim_zero.symm.le.trans_lt (hf.strict (show 0 < (i:ℝ)/G by positivity))
  exact Finset.mem_image.mpr ⟨_, Finset.mem_image_of_mem _ hi,(cellOf_div hj yi).symm⟩

theorem grid_sparse_cells (hf : PosDens f g lam) (bound : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M)
    {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∃ η K : ℝ, ∃ j : ℕ, 0 < η ∧ 0 < K ∧ ∀ (n G N : ℕ) (T H : ℝ), 2 ≤ T → (n:ℝ) = T^3 →
      T ≤ G → G ≤ n^2 → 2 ≤ H → 16*M*((n:ℝ)/G) ≤ H → lam/G ≤ width N →
      H^2 ≤ n*width N → j ≤ N →
      T ≤ 2*√(T/width N) → 1/(n:ℝ) ≤ ε/6 → 1+log n ≤ η*√(T/width N) →
      K*T + countDiscard n H ≤ δ/2*(H*G/T) →
      (iidLaw (densLaw f) n).real
        {X | ¬ SparseCells f X G N H (η*√(T/width N)) (δ*(H*G/T))} ≤ ε := by
  have := hf.prob
  obtain ⟨a,K,ap,kp,tree⟩ := grid_sparse_tree hf bound hd (half_pos he)
  obtain ⟨A,ha,near⟩ := grid_near_nodes hf
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (4*A/(a*ε)) (by norm_num : (1:ℝ) < 2)
  let η := a/(2*((2*j:ℕ)+1:ℝ))
  have ep : 0 < η := by unfold η; positivity
  have ea : η ≤ a := div_le_self ap.le (by have := Nat.cast_nonneg (α := ℝ) (2*j); linarith)
  refine ⟨η,K,2*j,ep,kp,?_⟩
  intro n G N T H ht hn hg up hh sz sp rad depth tu tiny lg disc
  have tp : 0 < T := by linarith
  have gp : 0 < G := by exact_mod_cast tp.trans_le hg
  let U := √(T/width N)
  have hw := width_pos N
  have pu : 0 < U := by unfold U; positivity
  have inc := mul_le_mul_of_nonneg_left (width_anti.antitone (Nat.sub_le N (2*j))) (Nat.cast_nonneg (α := ℝ) n)
  obtain ⟨Z,iz,pz,bz,event⟩ := near n T ht hn G (N-2*j) hg (by nlinarith)
  have tail : (iidLaw (densLaw f) n).real {X | a/2*U ≤ Z X} ≤ ε/2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < a/2*U)
    refine (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ pz) iz _).trans (bz.trans ?_)
    rw [coarse_scale depth tp,← mul_div_assoc,div_le_iff₀ (by positivity)]
    unfold U
    linarith only [mul_le_mul_of_nonneg_right
      ((div_lt_iff₀ (by positivity : 0 < a*ε)).mp hj).le pu.le]
  have b := tree n G N T H (by linarith) hn hg up (by linarith) sz sp tu
    (by linarith) (lg.trans (mul_le_mul_of_nonneg_right ea pu.le)) disc
  refine le_trans ?_ ((measureReal_union_le _ _).trans ((add_le_add b tail).trans_eq (add_halves ε)))
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [event] with X nx
  intro fail
  by_contra out
  obtain ⟨o₁,o₂⟩ := not_or.mp out
  have st : SparseTree f X G N H (a*U) (δ*(H*G/T)) := not_not.mp o₁
  have zx : Z X ≤ a/2*U := (not_le.mp o₂).le
  apply fail
  intro P fit S valid hit card
  let Y := S.image fun i : ℕ => (i:ℝ)/G
  have hY : ∀ x ∈ Y, x ∈ Ioc (0:ℝ) 1 ∧ |drift X P x| ≤ √((n:ℝ)*width (N-2*j)) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    have ip := (valid i hi).1
    exact ⟨⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast (valid i hi).2.le)⟩,
     (hit i hi).trans (le_sqrt_of_sq_le (rad.trans inc))⟩
  let W := S.image fun i => cellOf N (gridTime f G i)
  have coarse := (nx P fit Y hY).2
  have bottom : ((2*j:ℕ):ℝ)*W.card ≤ a/2*U := by
    have coeff : ((2*j:ℕ):ℝ)*η ≤ a/2 := by
      unfold η
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    refine (mul_le_mul_of_nonneg_left card (by positivity : (0:ℝ) ≤ ((2*j:ℕ):ℝ))).trans ?_
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right coeff pu.le
  have total := (nodes_to_parent depth W).trans (Nat.add_le_add le_rfl
     (nodes_mono _ (parent_cells hf gp depth valid)))
  have tot := Nat.cast_le (α:=ℝ) |>.mpr total
  rw [Nat.cast_add,Nat.cast_mul] at tot
  apply st P fit S valid hit
  exact tot.trans ((add_le_add bottom (coarse.trans zx)).trans_eq (by ring))
end OracleCount.GridH1
