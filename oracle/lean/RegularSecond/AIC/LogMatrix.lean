module
public import RegularSecond.AIC.LogRatio

/-! # Matrix of the white-noise likelihood quadratic
See oracle/notes/regular-ranking.md sections 13.3 and 15.6. -/
open MeasureTheory Real Finset Filter
open OracleCount.RegularSecond.Noise
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC.LogScore

variable {f f' : ℝ → ℝ} {m n M : ℕ} {c d : ℝ}

variable {k i j : ℕ}

def entry (f : ℝ → ℝ) (n M m i j : ℕ) :=
  hit M m i j * √(pr f M i) * √(pr f M j) / (2*n*pr f m (block M m i))

def mat (f : ℝ → ℝ) (n M m : ℕ) : Matrix (Fin M) (Fin M) ℝ :=
  fun i j => entry f n M m i j

theorem entry_symm : entry f n M m i j = entry f n M m j i := by
  unfold entry hit
  by_cases e : block M m i = block M m j
  · rw [e]; simp; ring
  simp [e,Ne.symm e]

theorem mat_symm : (mat f n M m).IsSymm := Matrix.ext fun _ _ => entry_symm

theorem matrix_cov (hf : UnitH1 f f') (hm : 0 < m) (hk : 0 < k) (hM : 0 < M)
    (hn : 0 < n) :
    gCov (mat f n M m) 0 (mat f n M k) 0 = k/(2*(n:ℝ)^2)*overlap f M m k := by
  simp only [gCov,Pi.zero_apply,zero_mul,sum_const_zero,add_zero,overlap,mat]
  rw [Fin.sum_univ_eq_sum_range (fun i =>
    ∑ j : Fin M, entry f n M m i j * entry f n M k i j),← mul_assoc,mul_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun j =>
    entry f n M m i j * entry f n M k i j),mul_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [entry_symm (m := k)]
  have e : hit M k j i = hit M k i j := by simp [hit,eq_comm]
  unfold entry weight ratio
  rw [e]
  have a := sq_sqrt (hf.pr_nonneg M i)
  have b := sq_sqrt (hf.pr_nonneg M j)
  field_simp
  ring_nf
  rw [a,b]
  ring

private theorem block_inc (hm : 0 < m) (hM : 0 < M) (hd : m ∣ M)
    (w : Fin M → ℝ) (l : ℕ) :
    inc (white f n M w) (M/m) l =
      ∑ i : Fin M, if block M m i = l then √n * √(pr f M i) * w i else 0 := by
  have r := Nat.div_pos (Nat.le_of_dvd hM hd) hm
  rw [inc,white,white,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have a := Nat.div_lt_iff_lt_mul (x := i.val) (y := l+1) r
  have b := Nat.div_lt_iff_lt_mul (x := i.val) (y := l) r
  unfold block
  simp only [← a,← b]
  split_ifs <;> first | omega | ring

theorem matrix_trace (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (hm : 0 < m) (hM : 0 < M)
    (hd : m ∣ M) :
    ∑ i, mat f n M m i i = m/(2*n:ℝ) := by
  obtain ⟨r,rfl⟩ := hd
  have hr := Nat.pos_of_mul_pos_left hM
  let a := fun l => 1/(2*n*pr f m l)
  unfold mat
  rw [Fin.sum_univ_eq_sum_range (fun i => entry f n (m*r) m i i)]
  have e (i) : entry f n (m*r) m i i = a (i/r) * pr f (m*r) i := by
    simp only [entry,hit,block,Nat.mul_div_cancel_left _ hm,ite_true,one_mul,
      ← sq,sq_sqrt (hf.pr_nonneg _ _),a]
    ring
  simp_rw [e]
  rw [← regroup a (pr f (m*r)) m]
  have t (l) (hl : l ∈ range m) :
      a l * (∑ i ∈ Ico (l*r) ((l+1)*r), pr f (m*r) i) = 1/(2*n:ℝ) := by
    have := lt_of_lt_of_le (by positivity : 0 < c/m) (pr_lower hf hb hm hl)
    rw [pr_block hf hm hr (mem_range.mp hl)]
    unfold a
    rw [← div_div,div_mul_cancel₀ _ this.ne']
  rw [sum_congr rfl t,sum_const,card_range,nsmul_eq_mul]
  ring

theorem matrix_form (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (hm : 0 < m) (hM : 0 < M)
    (hd : m ∣ M) (hn : 0 < n) (w : Fin M → ℝ) :
    gForm (mat f n M m) 0 w = bridgeZ f n M m (white f n M w) - m/(2*n:ℝ) := by
  simp only [gForm,Pi.zero_apply,zero_mul,sum_const_zero,add_zero,
    matrix_trace hf hc hb hm hM hd,bridgeZ]
  congr 1
  let z := fun l (i : Fin M) => if block M m i = l then √n * √(pr f M i) * w i else 0
  have cell (l : ℕ) :
      pearson (pr f m l) (grid f n M m (white f n M w) l) =
        ∑ i, ∑ j, z l i * z l j / (n:ℝ)^2 / (2*pr f m l) := by
    rw [pearson,grid,add_sub_cancel_left,block_inc hm hM hd,div_pow,sq]
    simp only [sum_mul,mul_sum,sum_div,z]
    rw [sum_comm]
  simp_rw [cell]
  rw [sum_comm (s := range m)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := range m)]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single_of_mem (block M m i) (mem_range.mpr (block_lt hm hM hd i.isLt))]
  · simp only [z,ite_true,mat,entry,hit]
    by_cases h : block M m i = block M m j
    · rw [ite_eq_left h,ite_eq_left h.symm]
      field_simp
      ring_nf
      rw [sq_sqrt (Nat.cast_nonneg n)]
      ring
    · simp [h,Ne.symm h]
  · intro b _ h
    simp [z,Ne.symm h]

theorem row_mass (hf : UnitH1 f f') (hm : 0 < m) (hM : 0 < M) (hd : m ∣ M)
    (i : Fin M) :
    ∑ j : Fin M, hit M m i j * pr f M j = pr f m (block M m i) := by
  obtain ⟨r,rfl⟩ := hd
  have hr := Nat.pos_of_mul_pos_left hM
  have hi := block_lt hm hM (dvd_mul_right m r) i.isLt
  rw [Fin.sum_univ_eq_sum_range (fun j => hit (m*r) m i j * pr f (m*r) j)]
  let l := block (m*r) m i
  have e (j) : hit (m*r) m i j = if l = j/r then 1 else 0 := by
    simp [l,hit,block,Nat.mul_div_cancel_left _ hm]
  simp_rw [e]
  rw [← regroup (r := r) (fun j => if l = j then 1 else 0) (pr f (m*r)) m]
  simp only [ite_mul,one_mul,zero_mul,sum_ite_eq,mem_range,ite_eq_left (show l < m from hi)]
  exact pr_block hf hm hr hi

theorem matrix_var (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (hm : 0 < m) (hM : 0 < M)
    (hd : m ∣ M) (n : ℕ) :
    gVar (mat f n M m) 0 = m/(2*(n:ℝ)^2) := by
  have row (i : Fin M) :
      ∑ j, mat f n M m i j * mat f n M m i j = mat f n M m i i / (2*n:ℝ) := by
    have p := lt_of_lt_of_le (by positivity : 0 < c/m)
      (pr_lower hf hb hm (mem_range.mpr (block_lt hm hM hd i.isLt)))
    calc
      _ = ∑ j : Fin M, (mat f n M m i i / (2*n:ℝ) / pr f m (block M m i)) *
          (hit M m i j * pr f M j) := by
        refine sum_congr rfl fun j _ => ?_
        simp only [mat,entry,hit,ite_true,one_mul]
        split_ifs
        · ring_nf
          rw [sq_sqrt (hf.pr_nonneg M i),sq_sqrt (hf.pr_nonneg M j)]
          ring
        · ring
      _ = _ := by rw [← mul_sum,row_mass hf hm hM hd,div_mul_cancel₀ _ p.ne']
  simp only [gVar,gCov,row,Pi.zero_apply,zero_mul,sum_const_zero,add_zero,← sum_div,
    matrix_trace hf hc hb hm hM hd]
  ring

end OracleCount.RegularSecond.AIC.LogScore
