module

public import GridH1.ReversalCells

/-! Cover a denominator band by runs indexed by visited dyadic cells.
The local slope certificate gives the variation bound for each group. -/
open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridFine GridMiddle

structure BandGeometry (n G N : ℕ) (a C R v η w H : ℝ) : Prop where
  slope : a ≠ 0
  thick : 0 ≤ v
  budget : 0 < η
  spacing : 2*(|a| *(width N+(width N+w)/8))+v < 1/(((n:ℝ)/G)*R^2)/4
  flat : v+η ≤ |a| *w/2048
  chord : n*(v+η)*width N ≤ H
  mesh : (C+(v+η))*((n:ℝ)/G) ≤ n*(|a| *w^2/32)
  depth : n*(|a| *w^2/32) ≤ H

/-- Data needed only on the selected bin and site. -/
structure BandSite {n : ℕ} (X : Fin n → ℝ) (P : Bins) (G m : ℕ) (s : ℕ → ℕ)
    (A B C R v w H : ℝ) (O : Set ℝ) (i k : ℕ) : Prop where
  idx : i < m
  left : A ≤ (s i:ℝ)/G
  right : (s (i+1):ℝ)/G ≤ B
  height : seqHeight X G s i ≤ C
  resonant : band ((n:ℝ)/G) R v (binHeight X G s i)
  loc : (k:ℝ)/G ∈ Icc ((s i:ℝ)/G) ((s (i+1):ℝ)/G)
  small : |drift X P ((k:ℝ)/G)| ≤ H
  good : ∃ y ∈ Icc A B, y ∉ O ∧ |y-(k:ℝ)/G| ≤ w

variable {f g : ℝ → ℝ} {n G m N i j k t : ℕ} {X : Fin n → ℝ} {P : Bins}
  {s : ℕ → ℕ} {u : ℕ → ℝ} {A B a C R v w H η : ℝ} {O : Set ℝ}

theorem BandGeometry.span (geom : BandGeometry n G N a C R v η w H)
    (p : RunPoints f G m s u) (seq : GridSeq P G m s) (fit : GridFit f X G P)
    (hf : Dens f g) (calm : OracleCount.Calm g a A B O)
    (hn : 0 < n) (hg : 0 < G) (hA : 0 < A)
    (bi : BandSite X P G m s A B C R v w H O i k)
    (bj : BandSite X P G m s A B C R v w H O j t)
    (hij : i ≤ j) (same : runLabel f g G N s u η i = runLabel f g G N s u η j) :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ v+η ∧ n*δ*((s (j+1):ℝ)/G-(s i:ℝ)/G) ≤ H ∧
      ∀ y ∈ Ico ((s i:ℝ)/G) ((s (j+1):ℝ)/G), ∀ z ∈ Ico ((s i:ℝ)/G) ((s (j+1):ℝ)/G),
        |histogram X P y - histogram X P z| ≤ δ := by
  have hv := geom.thick
  have he := geom.budget
  have hH : 0 ≤ H := (abs_nonneg _).trans bi.small
  rcases hij.eq_or_lt with rfl|hij
  · refine ⟨0,le_rfl,by positivity,by simpa,?_⟩
    intro y hy z hz
    rw [fit.1.histogram_eq X (seq.mem _ bi.idx) hy,fit.1.histogram_eq X (seq.mem _ bi.idx) hz,
      sub_self,abs_zero]
  obtain ⟨len,rev⟩ := label_span p seq hf he hij bj.idx (hA.trans_le bi.left)
    (hA.trans_le bj.left) same
  have ij := p.ordered seq hij.le bj.idx
  have li := (p i bi.idx).1.1.le
  have jr := (p j bj.idx).1.2.le
  obtain ⟨y,hy,ho,close⟩ := bi.good
  have loc : (k:ℝ)/G ∈ Icc ((s i:ℝ)/G) ((s (j+1):ℝ)/G) :=
    ⟨bi.loc.1,bi.loc.2.trans (grid_le G (seq.le_of_le (Nat.succ_le_succ hij.le) bj.idx))⟩
  have bound := calm_variation hf calm bi.left (li.trans (ij.trans jr)) bj.right loc hy ho close
  have variation := intervalIntegral.integral_mono_interval li ij jr
    (Filter.Eventually.of_forall fun _ => abs_nonneg _) (hf.int _ _).abs
  have gap : 2*(∫ z in u i..u j, |g z|)+v < 1/(((n:ℝ)/G)*R^2)/4 := by
    linarith only [geom.spacing,variation,bound,mul_le_mul_of_nonneg_left len (abs_nonneg a)]
  refine ⟨v+η,by positivity,le_rfl,(mul_le_mul_of_nonneg_left len (by positivity)).trans geom.chord,?_⟩
  intro y hy z hz
  exact (p.band_oscillation seq fit hf hn hg hij.le bj.idx bi.resonant bj.resonant gap y hy z hz).trans
    (add_le_add le_rfl rev.le)

theorem BandGeometry.group_of_span (geom : BandGeometry n G N a C R v η w H)
    (seq : GridSeq P G m s) (fit : GridFit f X G P)
    (calm : OracleCount.Calm g a A B O) (hg : 0 < G)
    (S : Finset ℕ) (bin : ℕ → ℕ)
    (sites : ∀ x ∈ S, BandSite X P G m s A B C R v w H O (bin x) x)
    (span : ∀ x ∈ S, ∀ y ∈ S, bin x ≤ bin y →
      ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ v+η ∧ n*δ*((s (bin y+1):ℝ)/G-(s (bin x):ℝ)/G) ≤ H ∧
      ∀ z ∈ Ico ((s (bin x):ℝ)/G) ((s (bin y+1):ℝ)/G),
      ∀ t ∈ Ico ((s (bin x):ℝ)/G) ((s (bin y+1):ℝ)/G),
        |histogram X P z - histogram X P t| ≤ δ) :
    RunSelection g A B O X P G w H 0 S := by
  rcases S.eq_empty_or_nonempty with h|h
  · exact Or.inl h
  obtain ⟨x,hx,first⟩ := Finset.exists_min_image S bin h
  obtain ⟨y,hy,last⟩ := Finset.exists_max_image S bin h
  have bi := sites x hx
  have bj := sites y hy
  obtain ⟨δ,hd,hd',cost,osc⟩ := span x hx y hy (first y hy)
  have left := seq.mem _ bi.idx
  have right := seq.mem _ bj.idx
  have hlt : (s (bin x):ℝ)/G < (s (bin y+1):ℝ)/G :=
    div_lt_div_of_pos_right (by exact_mod_cast
      (seq.le_of_le (first y hy) bj.idx.le).trans_lt (seq.lt _ bj.idx)) (by positivity)
  have h1 := (seq.le_of_le bi.idx.le le_rfl).trans_eq seq.last
  have h2 := (seq.le_of_le (show bin y+1 ≤ m from bj.idx) le_rfl).trans_eq seq.last
  refine Or.inr ⟨_,h1,_,h2,a,C+(v+η),δ,geom.slope,calm,bi.left,bj.right,hlt,
    seq_knot seq fit.1 hg bi.idx.le,seq_knot seq fit.1 hg bj.idx,?_,geom.mesh,geom.depth,hd,
    hd'.trans geom.flat,cost,osc,?_⟩
  · intro t ht
    have he : histogram X P ((s (bin x):ℝ)/G) = seqHeight X G s (bin x) :=
      fit.1.histogram_eq X left ⟨le_rfl,(fit.1.proper _ left).2.1⟩
    have diff := (abs_le.mp (osc t ht _ ⟨le_rfl,hlt⟩)).2
    linarith only [diff,he,bi.height,hd']
  · intro t ht
    have bt := sites t ht
    have hl := (grid_le G (seq.le_of_le (first t ht) bt.idx.le)).trans bt.loc.1
    have hr := bt.loc.2.trans (grid_le G (seq.le_of_le (Nat.succ_le_succ (last t ht)) bj.idx))
    exact ⟨le_min (sub_nonneg.mpr hl) (sub_nonneg.mpr hr),bt.small,bt.good⟩

theorem BandGeometry.group (geom : BandGeometry n G N a C R v η w H)
    (p : RunPoints f G m s u) (seq : GridSeq P G m s) (fit : GridFit f X G P)
    (hf : Dens f g) (calm : OracleCount.Calm g a A B O)
    (hn : 0 < n) (hg : 0 < G) (hA : 0 < A)
    (S : Finset ℕ) (bin : ℕ → ℕ)
    (sites : ∀ x ∈ S, BandSite X P G m s A B C R v w H O (bin x) x)
    (common : ∀ x ∈ S, ∀ y ∈ S,
      runLabel f g G N s u η (bin x) = runLabel f g G N s u η (bin y)) :
    RunSelection g A B O X P G w H 0 S := by
  exact geom.group_of_span seq fit calm hg S bin sites fun x hx y hy hxy =>
    geom.span p seq fit hf calm hn hg hA (sites x hx) (sites y hy) hxy (common x hx y hy)

/-- No restriction on the number of intervening bins or the signs of g.
All selected sites in a given label use the same two outer knots. -/
theorem band_run_cover (geom : BandGeometry n G N a C R v η w H)
    (seq : GridSeq P G m s) (fit : GridFit f X G P)
    (hf : Dens f g) (calm : OracleCount.Calm g a A B O)
    (hn : 0 < n) (hg : 0 < G) (hA : 0 < A)
    (S : Finset ℕ) (sites : ∀ x ∈ S, ∃ i, BandSite X P G m s A B C R v w H O i x) :
    ∃ T : ℕ → Finset ℕ, let I := runSlots f g P N η A B
      S = I.biUnion T ∧ ∀ j ∈ I, RunSelection g A B O X P G w H 0 (T j) := by
  obtain ⟨u,p⟩ := run_points fit hf.cont seq
  choose! bin good using sites
  let key (x : ℕ) := runLabel f g G N s u η (bin x)
  let T (j : ℕ) := S.filter fun x => key x = j
  refine ⟨T,?_⟩
  intro I
  constructor
  · apply Finset.Subset.antisymm
    · intro x hx
      have b := good x hx
      exact Finset.mem_biUnion.mpr ⟨key x,runLabel_mem p seq hf geom.budget b.idx
        (hA.trans_le b.left) ⟨b.left,b.loc.1.trans (b.loc.2.trans b.right)⟩,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩
    · intro x hx
      obtain ⟨_,_,ht⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_filter.mp ht).1
  · intro j _
    exact geom.group p seq fit hf calm hn hg hA (T j) bin
      (fun x hx => good x (Finset.mem_filter.mp hx).1)
      (fun _ hx _ hy => (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)

theorem RunVisits.band_sites {Q K : ℕ} (event : RunVisits f g A B O X G Q k K w H)
    (geom : BandGeometry n G N a C R v η w H)
    (seq : GridSeq P G m s) (fit : GridFit f X G P)
    (hf : Dens f g) (calm : OracleCount.Calm g a A B O)
    (hn : 0 < n) (hg : 0 < G) (hA : 0 < A)
    (S : Finset ℕ) (sites : ∀ x ∈ S, ∃ i, BandSite X P G m s A B C R v w H O i x) :
    (S.card:ℝ) ≤ (∑ z ∈ patchCells P N A B, (cellSlots f g N η z:ℝ)) *
      (2*(K:ℝ)+2*Q*k) + 2*Q*(n*lossOf f X P) := by
  obtain ⟨T,eq,sel⟩ := band_run_cover geom seq fit hf calm hn hg hA S sites
  rw [eq]
  refine (event P fit _ T sel).trans (add_le_add (mul_le_mul_of_nonneg_right ?_
    (by positivity)) le_rfl)
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr runSlots_card

end OracleCount.GridH1
