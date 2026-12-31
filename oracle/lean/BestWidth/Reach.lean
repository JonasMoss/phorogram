module
public import BestWidth.GoodBlock
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! Tilings between two sharp peaks: the event that one of them costs at most q is measurable. -/
open MeasureTheory Set Topology
noncomputable section
@[expose] public section
namespace OracleCount.BestWidth
open Penalised Penalised.Local

theorem tiles_nil {a b : ℝ} (h : Tiles a b []) : a = b := by cases h; rfl

theorem tiles_cons {a b : ℝ} {e : Bin} {l : List Bin} (h : Tiles a b (e::l)) : e.1 = a ∧ a+1 ≤ e.2 ∧ Tiles e.2 b l := by
  cases h with | cons hab ht => exact ⟨rfl,hab,ht⟩

abbrev Time := Icc (0:ℝ) 36

/-- The function of path and bin is jointly continuous where bins have width at least one. -/
def Steady (F : Path → Bin → ℝ) : Prop := ContinuousOn (fun z : Path × Bin => F z.1 z.2) {z | z.2.1+1 ≤ z.2.2}

def reachAt (F : Path → Bin → ℝ) (k : ℕ) : Set (Path × Time × Time × ℝ) :=
  {z | ∃ l, Tiles (z.2.1:ℝ) z.2.2.1 l ∧ l.length = k ∧ total (F z.1) l ≤ z.2.2.2}

theorem reachAt_closed {F : Path → Bin → ℝ} (hF : Steady F) (k : ℕ) : IsClosed (reachAt F k) := by
  induction k with
  | zero =>
    have e : reachAt F 0 = {z | (z.2.1:ℝ) = z.2.2.1} ∩ {z | 0 ≤ z.2.2.2} := by
      ext ⟨W,a,b,q⟩
      constructor
      · rintro ⟨l,hl,h0,h⟩
        obtain rfl := List.length_eq_zero_iff.mp h0
        exact ⟨tiles_nil hl,by simpa [total] using h⟩
      · rintro ⟨h1,h2⟩
        change (a:ℝ) = b at h1
        change 0 ≤ q at h2
        exact ⟨[],by simp only [← h1]; exact .nil _,rfl,by simpa [total] using h2⟩
    rw [e]
    exact (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))
  | succ k ih =>
    let S : Set ((Path × Time × Time × ℝ) × Time) := {z | (z.1.2.1:ℝ)+1 ≤ z.2}
    let g : (Path × Time × Time × ℝ) × Time → Path × Time × Time × ℝ :=
      fun z => (z.1.1,z.2,z.1.2.2.1,z.1.2.2.2-F z.1.1 (z.1.2.1,z.2))
    have hS : IsClosed S := isClosed_le (by fun_prop) (by fun_prop)
    have hg : ContinuousOn g S := by
      have h1 : ContinuousOn (fun z : (Path × Time × Time × ℝ) × Time => F z.1.1 ((z.1.2.1:ℝ),(z.2:ℝ))) S :=
        ContinuousOn.comp (g := fun z : Path × Bin => F z.1 z.2)
          (f := fun z : (Path × Time × Time × ℝ) × Time => (z.1.1,((z.1.2.1:ℝ),(z.2:ℝ)))) hF
          (by fun_prop) fun z hz => hz
      exact ContinuousOn.prodMk (by fun_prop) (ContinuousOn.prodMk (by fun_prop) (ContinuousOn.prodMk (by fun_prop)
        (ContinuousOn.sub (by fun_prop) h1)))
    have e : reachAt F (k+1) = Prod.fst '' (S ∩ g ⁻¹' reachAt F k) := by
      ext ⟨W,a,b,q⟩
      constructor
      · rintro ⟨l,hl,h1,h2⟩
        rcases l with _|⟨⟨a',c⟩,l⟩
        · simp at h1
        obtain ⟨h0,hab,ht⟩ := tiles_cons hl
        simp only at h0 hab ht h2
        subst h0
        simp only [total,List.map_cons,List.sum_cons] at h2
        have h3 := ht.ordered
        have := a.2.1; have := b.2.2
        exact ⟨((W,a,b,q),⟨c,by constructor <;> linarith⟩),⟨hab,l,ht,by simpa using h1,by
          change total (F W) l ≤ q-F W ((a:ℝ),c); unfold total; linarith⟩,rfl⟩
      · rintro ⟨⟨_,c⟩,⟨h1,l,h2,h3,h4⟩,rfl⟩
        change total (F W) l ≤ q-F W ((a:ℝ),(c:ℝ)) at h4
        refine ⟨((a:ℝ),(c:ℝ))::l,.cons h1 h2,by rw [List.length_cons,h3],?_⟩
        simp only [total,List.map_cons,List.sum_cons] at h4 ⊢
        linarith
    rw [e]
    exact isClosedMap_fst_of_compactSpace _ (hg.preimage_isClosed_of_isClosed hS ih)

theorem cost_steady (θ p q : ℝ) : Steady (fun W => cost W θ p q) := by
  have hi : Continuous (fun z : Path × Bin => ∫ x in z.2.1..z.2.2, z.1 x) := by
    have h (f : Path × Bin → ℝ) (hf : Continuous f) : Continuous (fun z : Path × Bin => ∫ x in (0:ℝ)..f z, z.1 x) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (f := fun z x => z.1 x) (by fun_prop) hf
    refine ((h (fun z => z.2.2) (by fun_prop)).sub (h (fun z => z.2.1) (by fun_prop))).congr fun z => ?_
    exact intervalIntegral.integral_interval_sub_left (z.1.continuous.intervalIntegrable _ _) (z.1.continuous.intervalIntegrable _ _)
  have hn : ContinuousOn (fun z : Path × Bin => (z.1 z.2.2-z.1 z.2.1)^2/(z.2.2-z.2.1)) {z | z.2.1+1 ≤ z.2.2} := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => ?_
    have : z.2.1+1 ≤ z.2.2 := hz
    exact ne_of_gt (by linarith)
  unfold Steady cost bias noise cross
  fun_prop

/-- The first and the third block of length 12 have sharp peaks at x and y. -/
def Flank (M ε : ℝ) (W : Path) (x y : Clock) : Prop := Peak M ε (1/16) (block 0 W) x ∧ Peak M ε (1/16) (block 2 W) y

/-- Some tiling between the peaks costs at most q. -/
def reach (F : Path → Bin → ℝ) (M ε q : ℝ) : Set Path :=
  {W | ∃ x y l, Flank M ε W x y ∧ Tiles (x:ℝ) (24+y) l ∧ total (F W) l ≤ q}

theorem reach_measurable {F : Path → Bin → ℝ} (hF : Steady F) (M ε q : ℝ) : MeasurableSet (reach F M ε q) := by
  let K : Set (Block × Clock) := {z | Peak M ε (1/16) z.1 z.2}
  have hK : IsClosed K := by
    unfold K Peak
    simp only [ofPred_and,ofPred_forall]
    refine (isClosed_le (by fun_prop) continuous_const).inter (IsClosed.inter
      (isClosed_iInter fun x => isClosed_le (by fun_prop) continuous_const)
      (isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)))
  have hb (i : ℕ) : Continuous (block i) := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    simp only [block,shift,Function.uncurry_def,ContinuousMap.coe_mk]
    fun_prop
  let g : Path × Clock × Clock → Path × Time × Time × ℝ := fun z =>
    (z.1,⟨z.2.1,z.2.1.2.1,z.2.1.2.2.trans (by norm_num)⟩,⟨24+z.2.2,by linarith [z.2.2.2.1],by linarith [z.2.2.2.2]⟩,q)
  have hg : Continuous g := by unfold g; fun_prop
  have e : reach F M ε q = ⋃ k, Prod.fst '' ((fun z : Path × Clock × Clock => (block 0 z.1,z.2.1)) ⁻¹' K ∩
      (fun z : Path × Clock × Clock => (block 2 z.1,z.2.2)) ⁻¹' K ∩ g ⁻¹' reachAt F k) := by
    ext W
    simp only [mem_iUnion]
    constructor
    · rintro ⟨x,y,l,⟨h1,h2⟩,h3,h4⟩
      exact ⟨l.length,(W,x,y),⟨⟨h1,h2⟩,l,h3,rfl,h4⟩,rfl⟩
    · rintro ⟨k,⟨_,x,y⟩,⟨⟨h1,h2⟩,l,h3,_,h4⟩,rfl⟩
      exact ⟨x,y,l,⟨h1,h2⟩,h3,h4⟩
  rw [e]
  refine MeasurableSet.iUnion fun k => (isClosedMap_fst_of_compactSpace _ ?_).measurableSet
  have h0 := hb 0
  have h2 := hb 2
  exact ((hK.preimage (by fun_prop)).inter (hK.preimage (by fun_prop))).inter ((reachAt_closed hF k).preimage hg)

theorem Peak.unique {M ε r : ℝ} {b : Block} {x y : Clock} (h : Peak M ε r b x) (h' : Peak M ε r b y) : x = y := by
  have h1 := h.2.2 y h'.1
  have h2 := h'.2.2 x h.1
  rw [abs_sub_comm] at h2
  have : |(x:ℝ)-y| ≤ 0 := by linarith
  exact Subtype.ext (sub_eq_zero.mp (abs_nonpos_iff.mp this))

/-- Between the peaks no tiling is within g of the best for F and at the same time for G. -/
def gapEvent (F G : Path → Bin → ℝ) (M ε g : ℝ) : Set Path :=
  {W | (∃ x y, Flank M ε W x y) ∧ ∀ q : ℚ, W ∈ reach (fun W e => F W e+G W e) M ε q →
    ∃ a b : ℚ, (a:ℝ)+b+g ≤ q ∧ W ∈ reach F M ε a ∧ W ∈ reach G M ε b}

theorem gap_measurable {F G : Path → Bin → ℝ} (hF : Steady F) (hG : Steady G) (M ε g : ℝ) :
    MeasurableSet (gapEvent F G M ε g) := by
  have h0 : MeasurableSet {W | ∃ x y, Flank M ε W x y} := by
    have e : {W | ∃ x y, Flank M ε W x y} = block 0 ⁻¹' peakEvent M ε (1/16) ∩ block 2 ⁻¹' peakEvent M ε (1/16) := by
      ext W
      exact ⟨fun ⟨x,y,h1,h2⟩ => ⟨⟨x,h1⟩,⟨y,h2⟩⟩,fun ⟨⟨x,h1⟩,⟨y,h2⟩⟩ => ⟨x,y,h1,h2⟩⟩
    rw [e]
    exact (block_measurable _ (peak_closed _ _ _).measurableSet).inter (block_measurable _ (peak_closed _ _ _).measurableSet)
  have e : gapEvent F G M ε g = {W | ∃ x y, Flank M ε W x y} ∩ ⋂ q : ℚ, ((reach (fun W e => F W e+G W e) M ε q)ᶜ ∪
      ⋃ (a : ℚ) (b : ℚ) (_ : (a:ℝ)+b+g ≤ q), reach F M ε a ∩ reach G M ε b) := by
    ext W
    simp only [gapEvent,mem_ofPred_eq,mem_inter_iff,mem_iInter,mem_union,mem_compl_iff,mem_iUnion,exists_prop,
      imp_iff_not_or]
  rw [e]
  refine h0.inter (MeasurableSet.iInter fun q => ((reach_measurable (F := fun W e => F W e+G W e) (hF.add hG) M ε q).compl).union ?_)
  exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun _ =>
    (reach_measurable hF M ε a).inter (reach_measurable hG M ε b)

/-- On the gap event a best tiling for F loses at least g for G, up to any ι > 0. -/
theorem gap_use {F G : Path → Bin → ℝ} {M ε g ι : ℝ} {W : Path} {x y : Clock} {l : List Bin}
    (h : W ∈ gapEvent F G M ε g) (hxy : Flank M ε W x y) (hl : Tiles (x:ℝ) (24+y) l)
    (hbest : ∀ k, Tiles (x:ℝ) (24+y) k → total (F W) l ≤ total (F W) k) (hι : 0 < ι) :
    ∃ m, Tiles (x:ℝ) (24+y) m ∧ total (G W) m ≤ total (G W) l-(g-ι) := by
  have e : total (fun e => F W e+G W e) l = total (F W) l+total (G W) l := by
    induction l with
    | nil => simp [total]
    | cons e l _ => simp only [total,List.sum_map_add]
  obtain ⟨q,h1,h2⟩ := exists_rat_btwn (show total (F W) l+total (G W) l < total (F W) l+total (G W) l+ι by linarith)
  obtain ⟨a,b,h3,⟨x1,y1,k,f1,k1,k2⟩,⟨x2,y2,m,f2,m1,m2⟩⟩ := h.2 q ⟨x,y,l,hxy,hl,by rw [e]; exact h1.le⟩
  obtain rfl := Peak.unique hxy.1 f1.1
  obtain rfl := Peak.unique hxy.2 f1.2
  obtain rfl := Peak.unique hxy.1 f2.1
  obtain rfl := Peak.unique hxy.2 f2.2
  have := hbest k k1
  exact ⟨m,m1,by linarith⟩

/-- A pathwise criterion for the gap event. -/
theorem gap_intro {F G : Path → Bin → ℝ} {M ε g : ℝ} {W : Path} {x y : Clock} (hg : 0 < g) (hxy : Flank M ε W x y)
    (h : ∀ l, Tiles (x:ℝ) (24+y) l → ∃ k m, Tiles (x:ℝ) (24+y) k ∧ Tiles (x:ℝ) (24+y) m ∧
      total (F W) k+total (G W) m+2*g ≤ total (F W) l+total (G W) l) : W ∈ gapEvent F G M ε g := by
  refine ⟨⟨x,y,hxy⟩,fun q ⟨x1,y1,l,f1,hl,hq⟩ => ?_⟩
  obtain rfl := Peak.unique hxy.1 f1.1
  obtain rfl := Peak.unique hxy.2 f1.2
  obtain ⟨k,m,h1,h2,h3⟩ := h l hl
  have e : total (fun e => F W e+G W e) l = total (F W) l+total (G W) l := by
    simp only [total,List.sum_map_add]
  rw [e] at hq
  obtain ⟨a,a1,a2⟩ := exists_rat_btwn (show total (F W) k < total (F W) k+g/2 by linarith)
  obtain ⟨b,b1,b2⟩ := exists_rat_btwn (show total (G W) m < total (G W) m+g/2 by linarith)
  exact ⟨a,b,by linarith,⟨x,y,k,hxy,h1,a1.le⟩,⟨x,y,m,hxy,h2,b1.le⟩⟩

end OracleCount.BestWidth
