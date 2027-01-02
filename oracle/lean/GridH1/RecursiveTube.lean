module

public import GridH1.GridTube

/-! Tube occupation without a unit energy restriction on the selected cells.
Subdivide failures only. Each subdivision retains the ancestor tree and
adds two nodes per failed cell. The tube scale contracts at each step. -/
open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1

variable {n N : ℕ} {w : Batch} {v : ℝ → ℝ} {H E : ℝ} {U W : Finset ℕ}

theorem nodes_mono (N : ℕ) (sub : U ⊆ W) : nodes N U ≤ nodes N W :=
  Finset.sum_le_sum fun _ _ => Finset.card_le_card (Finset.image_subset_image sub)

theorem card_le_nodes (N : ℕ) (W : Finset ℕ) : W.card ≤ nodes N W := by
  unfold nodes
  rw [Finset.sum_range_succ']
  simp

private def kids (U : Finset ℕ) :=
  U.image (fun i => 2*i) ∪ U.image (fun i => 2*i+1)

private theorem kids_valid (vd : ∀ l ∈ U, l < 2^N) :
    ∀ l ∈ kids U, l < 2^(N+1) := by
  intro l hl
  rw [pow_succ]
  rcases Finset.mem_union.mp hl with h|h <;>
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h <;> specialize vd i hi <;> omega

private theorem kids_nodes (N : ℕ) (U : Finset ℕ) :
    nodes (N+1) (kids U) ≤ 2*U.card + nodes N U := by
  unfold nodes
  rw [Finset.sum_range_succ',add_comm]
  refine Nat.add_le_add ?_ (Finset.sum_le_sum fun j _ => Finset.card_le_card ?_)
  · simp only [pow_zero,Nat.div_one,Finset.image_id']
    rw [two_mul]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  intro l hl
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hl
  rw [pow_succ',← Nat.div_div_eq_div_mul]
  refine Finset.mem_image_of_mem _ ?_
  rcases Finset.mem_union.mp hi with h|h <;>
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
  · simpa using ha
  · rwa [show (2*a+1)/2 = a by omega]

private theorem tube_kids (U : Finset ℕ) :
    ∑ i ∈ U, tubeTime n w v H (left N i) (width N) ≤
      ∑ i ∈ kids U, tubeTime n w v H (left (N+1) i) (width (N+1)) := by
  have dis : Disjoint (U.image fun i => 2*i) (U.image fun i => 2*i+1) := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hj
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨y,_,he⟩ := Finset.mem_image.mp hj
    omega
  rw [kids, Finset.sum_union dis,Finset.sum_image (by intro i _ j _ h; dsimp at h; omega),
    Finset.sum_image (by intro i _ j _ h; dsimp at h; omega),← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => tubeTime_split.trans (le_of_eq ?_)
  have e : width N/2 = width (N+1) := by linarith [width_succ N]
  have a : left (N+1) (2*i) = left N i := by
    unfold left
    push_cast
    rw [width_succ N]
    ring
  have b : left (N+1) (2*i+1) = left N i + width (N+1) := by
    unfold left
    push_cast
    rw [width_succ N]
    ring
  rw [a,b,e]

private theorem scale_step (hn : 0 < n) (hh : 1 ≤ H) (N : ℕ) :
    tubeScale n H (width (N+1)) ≤ 3/4*tubeScale n H (width N) := by
  have h : √(width (N+1)) ≤ 3/4 * √(width N) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt (width_pos _).le, sq_sqrt (width_pos _).le]
    linarith [width_succ N,width_pos (N+1)]
  unfold tubeScale
  rw [mul_left_comm (3/4:ℝ)]
  exact mul_le_mul_of_nonneg_left h (div_nonneg (by linarith) (by positivity))

private theorem terminal_scale (hn : 0 < n) (hh : 1 ≤ H) (deep : n ≤ 2^N) :
    width N ≤ tubeScale n H (width N) := by
  have hw := width_pos N
  have h : (n:ℝ)*width N ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr deep) hw.le).trans_eq (width_mul N)
  have e : √(width N) ≤ H/√(n:ℝ) := by
    rw [le_div_iff₀ (by positivity),mul_comm,← sqrt_mul (by positivity)]
    exact (sqrt_le_one.mpr h).trans hh
  exact (mul_self_sqrt hw.le).symm.le.trans (mul_le_mul_of_nonneg_right e (by positivity))

private theorem tree_budget {B F D Z Z' : ℝ} (r : ℕ)
    (bp : 0 ≤ B) (bf : F ≤ B) (df : F ≤ D) :
    Z + 2*B + (Z' + 8*4^(r-1)*(2*F+B) + 48*(3/4)^(r-1)*D)*(3/4) ≤
    Z + 3/4*Z' + 8*4^r*B + 48*(3/4)^r*D := by
  cases r with
  | zero => norm_num; linarith
  | succ r =>
    rw [Nat.succ_sub_one,pow_succ,pow_succ (3/4:ℝ)]
    have lower := one_le_pow₀ (n := r) (by norm_num : (1:ℝ) ≤ 4)
    linarith only [mul_le_mul_of_nonneg_left bf (by positivity : 0 ≤ (4:ℝ)^r),
      le_mul_of_one_le_left bp lower,bp]

private def Occupies (n N : ℕ) (H C Z : ℝ) (w : Batch) : Prop :=
  ∀ (v : ℝ → ℝ) (E : ℝ), HasEnergyOn v 0 1 E → ∀ W : Finset ℕ, (∀ l ∈ W, l < 2^N) →
    ∀ r : ℕ, ∑ i ∈ W, tubeTime n w v H (left N i) (width N) ≤
      (Z + 8*4^r*(nodes N W:ℝ) + 48*(3/4)^r*E)*(C*tubeScale n H (width N))

private theorem terminal_occupies (hn : 0 < n) (hh : 1 ≤ H) (deep : n ≤ 2^N)
    {C : ℝ} (hc : 1 ≤ C) : Occupies n N H C 0 w := by
  intro v E hv W _ r
  have h := terminal_scale hn hh deep
  refine (Finset.sum_le_card_nsmul _ _ (width N) (fun _ _ => tubeTime_le (width_pos N).le)).trans ?_
  rw [nsmul_eq_mul]
  have he : 0 ≤ E := hv.nonneg
  refine mul_le_mul ?_ (h.trans (le_mul_of_one_le_left ((width_pos N).le.trans h) hc))
    (width_pos N).le (by positivity)
  have l := one_le_pow₀ (n := r) (by norm_num : (1:ℝ) ≤ 4)
  exact (Nat.cast_le.mpr (card_le_nodes N W)).trans
    ((le_mul_of_one_le_left (by positivity) (by linarith : 1 ≤ 8*(4:ℝ)^r)).trans
      (by rw [zero_add]; exact le_add_of_nonneg_right (by positivity)))

private theorem step_occupies (hn : 0 < n) (hh : 1 ≤ H)
    {C Z Z' : ℝ} (hc : 1 ≤ C) (zp : 0 ≤ Z')
    (tree : ∀ A : Finset ℕ, (∀ l ∈ A, l < 2^N) →
      ∀ v : ℕ → ℝ → ℝ, (∀ l ∈ A, HasEnergyOn (v l) (left N l) (right N l) 1) →
      ∑ l ∈ A, tubeTime n w (v l) H (left N l) (width N) ≤
        (Z + 2*(nodes N A:ℝ))*(C*tubeScale n H (width N)))
    (ih : Occupies n (N+1) H C Z' w) :
    Occupies n N H C (Z+3/4*Z') w := by
  intro v E hv W vd r
  let p l := HasEnergyOn v (left N l) (right N l) 1
  let A := W.filter p
  let F := W.filter fun i => ¬p i
  have av : ∀ i ∈ A, i < 2^N := fun i hi => vd i (Finset.mem_filter.mp hi).1
  have fv : ∀ i ∈ F, i < 2^N := fun i hi => vd i (Finset.mem_filter.mp hi).1
  have ef := hv.failing_card (level_intervals F fv) (fun i => (Finset.mem_filter.mp i.prop).2)
  rw [Fintype.card_coe] at ef
  have fc : (F.card:ℝ) ≤ nodes N W :=
    Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans (card_le_nodes N W))
  have cn : (nodes (N+1) (kids F):ℝ) ≤ 2*(F.card:ℝ)+nodes N W := by
    exact_mod_cast (kids_nodes N F).trans
      (Nat.add_le_add_left (nodes_mono N (show F ⊆ W from Finset.filter_subset _ _)) _)
  have an : (nodes N A:ℝ) ≤ nodes N W := Nat.cast_le.mpr (nodes_mono N (Finset.filter_subset _ _))
  have cp : 0 < C := by linarith
  have hp : 0 < H := by linarith
  have ep := hv.nonneg
  let s := C*tubeScale n H (width N)
  have sp : 0 ≤ s := by unfold s tubeScale; positivity
  have con : C*tubeScale n H (width (N+1)) ≤ 3/4*s := by
    unfold s
    rw [mul_left_comm (3/4:ℝ)]
    exact mul_le_mul_of_nonneg_left (scale_step hn hh N) cp.le
  have aa := tree A av (fun _ => v) (fun _ hi => (Finset.mem_filter.mp hi).2)
  have bb := (tube_kids F).trans (ih v E hv (kids F) (kids_valid fv) (r-1))
  have good := aa.trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left an (by norm_num : (0:ℝ) ≤ 2))) sp)
  have bad := bb.trans (mul_le_mul (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left cn (by positivity : (0:ℝ) ≤ 8*4^(r-1)))) le_rfl) con
    (by unfold tubeScale; positivity) (by positivity))
  rw [← Finset.sum_filter_add_sum_filter_not W p]
  refine (add_le_add good bad).trans ?_
  unfold s
  rw [← mul_assoc _ (3/4:ℝ),← add_mul]
  exact mul_le_mul_of_nonneg_right (tree_budget r (by positivity) fc ef) sp

/-- Occupation for any global curve of energy E, simultaneously on every
selection. Increasing r trades a larger price per tree node for an
arbitrarily small coefficient of E. Only one logarithmic overhead occurs. -/
theorem occupation_recursive : ∃ C B : ℝ, 1 ≤ C ∧ 0 < B ∧ ∀ n N : ℕ, 0 < n →
    ∀ H : ℝ, 1 ≤ H → ∀ {f g : ℝ → ℝ}, Dens f g →
    ∃ Z : (Fin n → ℝ) → ℝ, Integrable Z (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ Z X) ∧
      (∫ X, Z X ∂iidLaw (densLaw f) n) ≤ B*(1+log n) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ (v : ℝ → ℝ) (E : ℝ), HasEnergyOn v 0 1 E →
        ∀ W : Finset ℕ, (∀ l ∈ W, l < 2^N) → ∀ r : ℕ,
        ∑ i ∈ W, tubeTime n (times f X) v H (left N i) (width N) ≤
          (Z X + 8*4^r*(nodes N W:ℝ) + 48*(3/4)^r*E)*(C*tubeScale n H (width N)) := by
  obtain ⟨C,B,hc,hb,tree⟩ := occupation_tree
  refine ⟨C,4*B,hc,by positivity,?_⟩
  intro n N hn H hh f g hf
  have aux (k N : ℕ) (deep : n ≤ 2^(N+k)) :
      ∃ Z : (Fin n → ℝ) → ℝ, Integrable Z (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ Z X) ∧
        (∫ X, Z X ∂iidLaw (densLaw f) n) ≤ 4*B*(1+log n) ∧
        ∀ᵐ X ∂iidLaw (densLaw f) n, Occupies n N H C (Z X) (times f X) := by
    induction k generalizing N with
    | zero =>
      refine ⟨fun _ => 0,integrable_zero _ _ _,fun _ => le_rfl,?_,
        ae_of_all _ fun _ => terminal_occupies hn hh deep hc⟩
      rw [integral_zero]
      have := log_natCast_nonneg n
      positivity
    | succ k ih =>
      obtain ⟨Z,i,p,e,a⟩ := tree n N hn H hh hf
      obtain ⟨Y,j,q,d,b⟩ := ih (N+1) (by rwa [show N+1+k = N+k.succ by omega])
      refine ⟨fun X => Z X+3/4*Y X, i.add (j.const_mul _),
        fun X => add_nonneg (p X) (mul_nonneg (by norm_num) (q X)),?_,?_⟩
      · rw [integral_add i (j.const_mul _),integral_const_mul]
        linarith only [e,d]
      filter_upwards [a,b] with X ha hb'
      exact step_occupies hn hh hc (q X) ha hb'
  exact aux n N (le_trans (by omega : n ≤ N+n) (Nat.lt_two_pow_self).le)

end OracleCount.GridH1
