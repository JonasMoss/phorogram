module
public import GridH1.CertifiedSupply
public import GridH1.ThreeBands

/-! A single bound on the resonant union suffices because every retained
grid index belongs to the half-open cell range of exactly one bin. -/
open Set
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open GridMiddle GridFine SharpRisk

theorem certified_split_of_cover {R₁ R₂ R₃ v₁ v₂ v₃ w₁ w₂ w₃ : ℝ} {n G m Q : ℕ} {X : Fin n → ℝ} {P : Bins} {s : ℕ → ℕ}
    {f g : ℝ → ℝ} {A B a M h H z₁ z₂ z₃ : ℝ} {O : Set ℝ}
    (hn : 0 < n) (hg : 0 < G) (fit : GridFit f X G P) (seq : GridSeq P G m s)
    (hf : Continuous f) (bound : ∀ t ∈ Icc (0:ℝ) 1, f t ≤ M)
    (w31 : w₃ ≤ w₁) (w32 : w₃ ≤ w₂)
    (cover : ∀ u : ℝ, u/((n:ℝ)/G) ≤ M+1 → BadHeight h Q u →
      band ((n:ℝ)/G) R₁ v₁ u ∨ band ((n:ℝ)/G) R₂ v₂ u ∨
        band ((n:ℝ)/G) R₃ v₃ u)
    (b₁ : BandBound f A B O X G (M+1) R₁ v₁ w₁ H z₁)
    (b₂ : BandBound f A B O X G (M+1) R₂ v₂ w₂ H z₂)
    (b₃ : BandBound f A B O X G (M+1) R₃ v₃ w₃ H z₃) :
    certifiedCount X P f g A B a O G m s Q H w₃ ≤
      (∑ i ∈ (fullIndices X G m s).filter (fun i =>
        ¬ BadHeight h Q (binRate X G (s i) (s (i+1)))),
        ((slopeSites X P g A B a G (s i) (s (i+1)) Q H).card:ℝ)) + (z₁+z₂+z₃) := by
  let bad i := BadHeight h Q (binRate X G (s i) (s (i+1)))
  let F i := certifiedSites X P f g A B a O G (s i) (s (i+1)) Q H w₃
  let I := (fullIndices X G m s).filter bad
  have idx (i) (hi : i ∈ I) := Finset.mem_range.mp (Finset.mem_filter.mp
    (Finset.mem_filter.mp hi).1).1
  have mem (i k) (hi : k ∈ F i) : k ∈ Finset.Ico (s i) (s (i+1)) :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
      (Finset.mem_filter.mp hi).1).1).1).1
  have dis : (↑I : Set ℕ).PairwiseDisjoint F := by
    intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro k ki kj
    obtain ⟨li,ri⟩ := Finset.mem_Ico.mp (mem i k ki)
    obtain ⟨lj,rj⟩ := Finset.mem_Ico.mp (mem j k kj)
    rcases lt_or_gt_of_ne ne with l|l
    · exact ri.not_ge ((seq.le_of_le l (idx j hj).le).trans lj)
    exact rj.not_ge ((seq.le_of_le l (idx i hi).le).trans li)
  unfold certifiedCount
  rw [← Finset.sum_filter_add_sum_filter_not _ bad,add_comm]
  refine add_le_add (Finset.sum_le_sum fun i _ => Nat.cast_le.mpr
    (Finset.card_le_card fun j hj => (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1)) ?_
  change ∑ i ∈ I, ((F i).card:ℝ) ≤ _
  rw [← Nat.cast_sum,← Finset.card_biUnion dis]
  refine three_band_sites_of_cover hn hg fit seq w31 w32 cover b₁ b₂ b₃ ?_
  intro k ks
  obtain ⟨i,hi,ki⟩ := Finset.mem_biUnion.mp ks
  obtain ⟨site,near⟩ := Finset.mem_filter.mp ki
  obtain ⟨strip,_,_,l,r,_⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp site).1
  obtain ⟨left,right⟩ := Finset.mem_Ico.mp (mem i k ki)
  exact ⟨i,idx i hi,l,r,certified_height fit.1 hf hg bound (seq.mem i (idx i hi)) ki,
    (Finset.mem_filter.mp hi).2,⟨grid_le G left,grid_le G right.le⟩,
    (Finset.mem_filter.mp strip).2,near⟩

theorem certified_split {n G m Q : ℕ} {X : Fin n → ℝ} {P : Bins} {s : ℕ → ℕ}
    {f g : ℝ → ℝ} {A B a M h x K H z₁ z₂ z₃ : ℝ} {O : Set ℝ}
    (hn : 0 < n) (hg : 0 < G) (fit : GridFit f X G P) (seq : GridSeq P G m s)
    (hf : Continuous f) (bound : ∀ t ∈ Icc (0:ℝ) 1, f t ≤ M)
    (hk : 1 ≤ K) (big : 256*K^6 ≤ x)
    (low : 1/(K*x^80) ≤ (n:ℝ)/G) (high : (n:ℝ)/G ≤ K/x^80)
    (cut : 4/h ≤ K*x^112) (depth : x^32/K ≤ h*Q) (ceiling : M+1 ≤ K)
    (b₁ : BandBound f A B O X G (M+1) (x^92) (1/x^111) (1/x^110) H z₁)
    (b₂ : BandBound f A B O X G (M+1) (x^102) (1/x^131) (1/x^130) H z₂)
    (b₃ : BandBound f A B O X G (M+1) (K*x^112) (1/x^151) (1/x^150) H z₃) :
    certifiedCount X P f g A B a O G m s Q H (1/x^150) ≤
      (∑ i ∈ (fullIndices X G m s).filter (fun i =>
        ¬ BadHeight h Q (binRate X G (s i) (s (i+1)))),
        ((slopeSites X P g A B a G (s i) (s (i+1)) Q H).card:ℝ)) + (z₁+z₂+z₃) := by
  have xo : 1 ≤ x := by linarith [one_le_pow₀ (n := 6) hk]
  exact certified_split_of_cover hn hg fit seq hf bound (by gcongr; norm_num : 1/x^150 ≤ 1/x^110)
    (by gcongr; norm_num : 1/x^150 ≤ 1/x^130)
    (fun _ cap bad => three_bands hk big low high cut depth (cap.trans ceiling) bad)
    b₁ b₂ b₃

end OracleCount.GridH1
