module
public import GridH1.CertifiedSplit
public import GridH1.CappedSites

/-! Certified counts with the capped small-denominator exception
in addition to the three rational bands. -/
open Set
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open GridMiddle GridFine SharpRisk

/-- At a certified site the rate of the assigned bin determines the
histogram at the site. The excluded right endpoint matters here. -/
theorem bin_rate_at_site {n G m i k : ℕ} {X : Fin n → ℝ} {P : Bins} {s : ℕ → ℕ}
    (hn : 0 < n) (hg : 0 < G) (part : PartitionOn (OnGrid G) P)
    (seq : GridSeq P G m s) (hi : i < m) (loc : k ∈ Finset.Ico (s i) (s (i+1))) :
    binRate X G (s i) (s (i+1))/((n:ℝ)/G) = histogram X P ((k:ℝ)/G) := by
  obtain ⟨l,r⟩ := Finset.mem_Ico.mp loc
  have h : (k:ℝ)/G < (s (i+1):ℝ)/G :=
    (div_lt_div_iff_of_pos_right (by positivity : (0:ℝ) < G)).mpr (by exact_mod_cast r)
  rw [part.histogram_eq X (seq.mem i hi) ⟨grid_le G l,h⟩]
  exact bin_density hn hg seq X i hi

set_option maxHeartbeats 800000 in
/-- Charge each resonant certified index to one of the three band
bounds or the capped-site estimate. The four covers may overlap. -/
theorem certified_split_of_capped_cover {R₁ R₂ R₃ v₁ v₂ v₃ w₁ w₂ w₃ : ℝ} {n G m Q : ℕ} {X : Fin n → ℝ} {P : Bins} {s : ℕ → ℕ}
    {f g : ℝ → ℝ} {A B a M h H c K T δ z₁ z₂ z₃ : ℝ} {O : Set ℝ}
    (hn : 0 < n) (hg : 0 < G) (fit : GridFit f X G P) (seq : GridSeq P G m s)
    (hf : Continuous f) (bound : ∀ t ∈ Icc (0:ℝ) 1, f t ≤ M)
    (w31 : w₃ ≤ w₁) (w32 : w₃ ≤ w₂) (wc : w₃ ≤ c/T)
    (cover : ∀ u : ℝ, u/((n:ℝ)/G) ≤ M+1 → BadHeight h Q u →
      band ((n:ℝ)/G) R₁ v₁ u ∨ band ((n:ℝ)/G) R₂ v₂ u ∨
        band ((n:ℝ)/G) R₃ v₃ u ∨
          ∃ r p : ℕ, 1 ≤ r ∧ 1 ≤ p ∧ ((n:ℝ)/G)*(r:ℝ)^2 ≤ K*T/H ∧
            |u*r-p| ≤ 32/(r*H))
    (b₁ : BandBound f A B O X G (M+1) R₁ v₁ w₁ H z₁)
    (b₂ : BandBound f A B O X G (M+1) R₂ v₂ w₂ H z₂)
    (b₃ : BandBound f A B O X G (M+1) R₃ v₃ w₃ H z₃)
    (capped : CappedSites f A B O c K X G T H δ) :
    certifiedCount X P f g A B a O G m s Q H w₃ ≤
      (∑ i ∈ (fullIndices X G m s).filter (fun i =>
        ¬ BadHeight h Q (binRate X G (s i) (s (i+1)))),
        ((slopeSites X P g A B a G (s i) (s (i+1)) Q H).card:ℝ)) + (z₁+z₂+z₃+δ*(H*G/T)) := by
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
  let S := I.biUnion F
  let U (R v w : ℝ) := S.filter fun k =>
    ∃ i, BandSite X P G m s A B (M+1) R v w H O i k
  let U₁ := U R₁ v₁ w₁
  let U₂ := U R₂ v₂ w₂
  let U₃ := U R₃ v₃ w₃
  let E := S.filter fun k : ℕ =>
    CappedSite X P G A B O c T ((n:ℝ)/G) K H k ∧ |drift X P ((k:ℝ)/G)| ≤ H
  have sub : S ⊆ U₁ ∪ U₂ ∪ U₃ ∪ E := by
    intro k ks
    obtain ⟨i,hi,ki⟩ := Finset.mem_biUnion.mp ks
    obtain ⟨site,y,ym,out,near⟩ := Finset.mem_filter.mp ki
    obtain ⟨strip,_,_,l,r,_⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp site).1
    obtain ⟨left,right⟩ := Finset.mem_Ico.mp (mem i k ki)
    have loc : (k:ℝ)/G ∈ Icc ((s i:ℝ)/G) ((s (i+1):ℝ)/G) :=
      ⟨grid_le G left,grid_le G right.le⟩
    have d := (Finset.mem_filter.mp strip).2
    have im := idx i hi
    have hgt := certified_height fit.1 hf hg bound (seq.mem i im) ki
    have height : binHeight X G s i/((n:ℝ)/G) ≤ M+1 :=
      (bin_density hn hg seq X i im).trans_le hgt
    rcases cover _ height (Finset.mem_filter.mp hi).2 with b|b|b|small
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨ks,i,im,l,r,hgt,b,loc,d,y,ym,out,near.trans w31⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨ks,i,im,l,r,hgt,b,loc,d,y,ym,out,near.trans w32⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨ks,i,im,l,r,hgt,b,loc,d,y,ym,out,near⟩))
    obtain ⟨q,p,hq,hp,cut,close⟩ := small
    have eq := bin_rate_at_site (X := X) hn hg fit.1 seq im (mem i k ki)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ks,
      ⟨⟨l.trans loc.1,loc.2.trans r⟩,⟨y,ym,out,near.trans wc⟩,
        _,q,p,eq,hq,hp,cut,close⟩,d⟩)
  have cnt := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_union_le _ _) le_rfl)) le_rfl))
  have cast := Nat.cast_le (α := ℝ) |>.mpr cnt
  push_cast at cast
  exact cast.trans (add_le_add (add_le_add (add_le_add
    (b₁ P fit m s seq U₁ fun _ h => (Finset.mem_filter.mp h).2)
    (b₂ P fit m s seq U₂ fun _ h => (Finset.mem_filter.mp h).2))
    (b₃ P fit m s seq U₃ fun _ h => (Finset.mem_filter.mp h).2))
    (capped P fit E (fun _ h => (Finset.mem_filter.mp h).2.1)
      (fun _ h => (Finset.mem_filter.mp h).2.2)))

end OracleCount.GridH1
