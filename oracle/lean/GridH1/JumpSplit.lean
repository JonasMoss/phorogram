module

public import GridH1.ShortJumps

/-! Split the excursion count between sparse coarse cells and short pairs. -/
open Set MeasureTheory OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridFine GridMiddle

variable {n G m N M z : ℕ} {X : Fin n → ℝ} {P : Bins} {s : ℕ → ℕ}
  {f g : ℝ → ℝ} {A B C R v w H η a D : ℝ} {O : Set ℝ} {S : Finset ℕ}

def energyCells (g : ℝ → ℝ) (N : ℕ) (D : ℝ) :=
  (Finset.range (2^N)).filter fun z => D < cellEnergy g N z

def jumpCells (g : ℝ → ℝ) (N M : ℕ) (A B w D : ℝ) (O : Set ℝ) :=
  holeCandidates N A B w (1/width M) O ∪ energyCells g N D

theorem jumpCells_card (hf : Dens f g) (hd : 0 < D) :
    ((jumpCells g N M A B w D O).card:ℝ) ≤
      (holeCandidates N A B w (1/width M) O).card + (∫ t in (0:ℝ)..1, g t ^ 2)/D := by
  refine (Nat.cast_le.mpr (Finset.card_union_le _ _)).trans ?_
  rw [Nat.cast_add]
  refine add_le_add le_rfl ((le_div_iff₀ hd).mpr ?_)
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine (Finset.sum_le_sum (g := cellEnergy g N) (fun z hz => (Finset.mem_filter.mp hz).2.le)).trans ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun z _ _ => intervalIntegral.integral_nonneg_of_forall (left_lt_right N z).le
      (fun _ => sq_nonneg _))).trans_eq ?_
  have e := intervalIntegral.sum_integral_adjacent_intervals (n := 2^N) (a := left N)
    (f := fun x => g x ^ 2) (μ := volume) fun i _ => hf.sq _ _
  rw [show left N 0 = 0 by simp [left],show left N (2^N) = 1 from width_mul N] at e
  exact e

def rankCap (N : ℕ) (a w η : ℝ) : ℝ :=
  ⌊2*(|a| *(width N+(width N+w)/8))/η⌋₊

theorem fittedCharge_split (geom : BandGeometry n G N a C R v η w H)
    (seq : GridSeq P G m s) (fit : GridFit f X G P)
    (hf : Dens f g) (calm : OracleCount.Calm g a A B O)
    (hn : 0 < n) (hg : 0 < G) (hA : 0 < A) (nm : N ≤ M) (hd : 0 < D) :
    fittedCharge X P G m N s A B C R v w H η O S ≤ rankCap N a w η *
      ((((posKnots P).image (cellOf N) ∩ jumpCells g N M A B w D O).card:ℝ) +
        48*D*width M/η^2*((posKnots P).image (cellOf M)).card) := by
  let J := jumpCells g N M A B w D O
  let Z := patchCells P N A B
  let F := (posKnots P).image (cellOf M)
  let Q := 48*D*width M/η^2
  have he := geom.budget
  have hw := width_pos M
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have cap : 0 ≤ rankCap N a w η := by unfold rankCap; positivity
  calc
    _ ≤ ∑ z ∈ Z, rankCap N a w η *
        ((if z ∈ J then 1 else 0) + Q*(fineKnots P N M z).card) := by
      apply Finset.sum_le_sum
      intro z hz
      let E := FittedExcursion X P G m N s A B C R v w H η O S z
      have bound : (packRank E m:ℝ) ≤ rankCap N a w η :=
        Nat.cast_le.mpr (cell_excursion_bound geom seq fit hf calm hA)
      by_cases h : z ∈ J
      · rw [ite_eq_left h]
        exact bound.trans (le_mul_of_one_le_right cap (le_add_of_nonneg_right (by positivity)))
      rw [ite_eq_right h,zero_add]
      have valid := image_cell_lt (fun _ hx => posKnots_mem fit.1 hx) N (Finset.mem_filter.mp hz).1
      obtain ⟨no,low⟩ := not_or.mp (mt Finset.mem_union.mpr h)
      have free : ¬ HoleCell N z A B w (1/width M) O :=
        fun cell => no (Finset.mem_filter.mpr ⟨valid,cell⟩)
      have energy : cellEnergy g N z ≤ D :=
        le_of_not_gt fun big => low (Finset.mem_filter.mpr ⟨valid,big⟩)
      by_cases ex : ∃ i j, i < j ∧ E i j
      · obtain ⟨i,j,lt,e⟩ := ex
        have cost := FittedExcursion.short_cost e lt geom seq fit hf calm hn hg hA nm free
          (by positivity : 0 < 4*D/η)
        refine bound.trans (le_mul_of_one_le_right cap ?_)
        unfold Q
        have price : 4*D/η*(η/2) = 2*D := by field_simp; ring
        have eq : (4*D/η)^2*((fineKnots P N M z).card*(3*width M)) =
            D*(48*D*width M/η^2*(fineKnots P N M z).card) := by ring
        rw [price,eq] at cost
        exact le_of_mul_le_mul_left (by linarith) hd
      · have zero : packRank E m ≤ 0 := packRank_le (fun _ => 0)
          (fun i j lt e => (ex ⟨i,j,lt,e⟩).elim) (fun i j _ _ lt e => (ex ⟨i,j,lt,e⟩).elim)
        exact (show (packRank E m:ℝ) ≤ 0 by exact_mod_cast zero).trans (by positivity)
    _ ≤ _ := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_boole,← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (add_le_add (Nat.cast_le.mpr (Finset.card_le_card ?_))
        (mul_le_mul_of_nonneg_left ?_ hQ)) cap
      · intro z hz
        obtain ⟨mem,h⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp mem).1,h⟩
      · rw [← Nat.cast_sum]
        apply Nat.cast_le.mpr
        unfold fineKnots
        rw [Finset.sum_card_fiberwise_eq_card_filter F Z (fun q => q/2^(M-N))]
        exact Finset.card_filter_le _ _

end OracleCount.GridH1
