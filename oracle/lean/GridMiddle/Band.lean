module

public import GridMiddle.RunBound
public import GridMiddle.Spacing
public import GridMiddle.Transfer
public import GridFine.BlockHeights
public import GridCounts.Levels

/-! Group sites by the block of the left knot of their bin. Split off
the unique bin crossing the right edge. Among complete bins in a block
the denominator determinant forces a single rational center. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridMiddle
open GridFine

/-- A band in density units. The argument v is still in counts per cell. -/
def band (ν R v₀ v : ℝ) : Prop :=
  ∃ r p : ℕ, 0 < r ∧ R ≤ r ∧ (r:ℝ) < 2*R ∧ |v/ν - p/(ν*r)| ≤ v₀/2

structure BandScale (n G Q J D : ℕ) (R A H tol v : ℝ) : Prop where
  block : 0 < J
  pos : 0 < A
  mesh : 2*((n:ℝ)/G) ≤ A^2/(16*n)
  depth : A^2/(16*n) ≤ H
  ends : 2*A*G/n ≤ D
  cut : tol ≤ 1/2
  costBin : n*(3*tol)*(Q/(G:ℝ)) ≤ H
  nonneg : 0 ≤ v
  small : v ≤ A/n/128
  cost : n*(v+tol+J/(G:ℝ))*(Q/(G:ℝ)) ≤ H
  flat : n*v*(J/(G:ℝ)) ≤ H
  gap : 2*(J/(G:ℝ))+v < (n:ℝ)/(((n:ℝ)/G)*R^2)/(4*n)

variable {n G Q m J D k p : ℕ} {X : Fin n → ℝ} {B : Bins} {g : ℕ → ℕ}
  {R A H tol v C : ℝ}

theorem bin_density (hn : 0 < n) (hg : 0 < G) (s : GridSeq B G m g)
    (X : Fin n → ℝ) (a : ℕ) (ha : a < m) :
    binHeight X G g a / ((n:ℝ)/G) = seqHeight X G g a := by
  rw [seqHeight_eq X hn hg s ha,binHeight,Nat.cast_sub (gridCum_mono X G (s.lt a ha).le),
    Nat.cast_sub (s.lt a ha).le]
  field_simp

private theorem band_pair (hn : 0 < n) (hg : 0 < G) (s : GridSeq B G m g)
    (w : BandScale n G Q J D R A H tol v) {i j : ℕ} (hi : i < m) (hj : j < m)
    (bi : band ((n:ℝ)/G) R v (binHeight X G g i))
    (bj : band ((n:ℝ)/G) R v (binHeight X G g j))
    (h : |seqHeight X G g j - seqHeight X G g i| ≤ 2*(J/(G:ℝ))) :
    seqHeight X G g j - seqHeight X G g i ≤ v := by
  let ν := (n:ℝ)/G
  have hv : 0 < ν := by unfold ν; positivity
  have he := bin_density hn hg s X
  obtain ⟨r,a,hr,_,hr',ha⟩ := bi
  obtain ⟨t,b,ht,_,ht',hb⟩ := bj
  rw [he i hi] at ha
  rw [he j hj] at hb
  have eq : (a:ℝ)/(ν*r) = (b:ℝ)/(ν*t) := by
    by_cases hh : a*t = b*r
    · rw [div_eq_div_iff (by positivity) (by positivity)]
      have h' : (a:ℝ)*t = b*r := by exact_mod_cast hh
      linarith only [congrArg (fun x : ℝ => ν*x) h']
    have hgap := w.gap.trans_le (center_gap hv (by positivity) hr ht hr' ht' hh)
    exfalso
    apply hgap.not_ge
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hb).1,
      (abs_le.mp hb).2,(abs_le.mp h).1,(abs_le.mp h).2]
  unfold ν at eq
  linarith only [eq,(abs_le.mp hb).2,(abs_le.mp ha).1]

private theorem between (fit : GridMinimizer X G B) (s : GridSeq B G m g)
    {i j : ℕ} (hi : i < m) (hj : j < m) {x : ℝ}
    (hx : x ∈ Ico ((g i:ℝ)/G) ((g (j+1):ℝ)/G)) :
    histogram X B x ∈ Icc (seqHeight X G g i) (seqHeight X G g j) := by
  have hr : (g (j+1):ℝ)/G ≤ 1 := (fit.valid.proper _ (s.mem j hj)).2.2
  obtain ⟨e,he,hxe⟩ := fit.valid.covers x ⟨le_trans (by positivity) hx.1,hx.2.trans_le hr⟩
  obtain ⟨a,ha,rfl⟩ := s.all e he
  have hia : i ≤ a := by
    by_contra! h
    have h1 := s.le_of_le (show a+1 ≤ i from h) hi.le
    exact hxe.2.not_ge ((div_le_div_of_nonneg_right (by exact_mod_cast h1)
      (Nat.cast_nonneg (α := ℝ) G)).trans hx.1)
  have haj : a ≤ j := by
    by_contra! h
    have h1 := s.le_of_le (show j+1 ≤ a from h) ha.le
    exact hx.2.not_ge ((div_le_div_of_nonneg_right (by exact_mod_cast h1)
      (Nat.cast_nonneg (α := ℝ) G)).trans hxe.1)
  have hb (a b : ℕ) (hab : a ≤ b) (hb : b < m) : seqHeight X G g a ≤ seqHeight X G g b :=
    sub_nonneg.mp (block_variation fit (u := fun i => (g i:ℝ)/G) hab
      (fun k _ hk => s.mem k (hk.trans_lt hb))).1
  rw [fit.valid.histogram_eq X he hxe]
  exact ⟨hb i a hia ha,hb a j haj hj⟩

private theorem piece (fit : GridMinimizer X G B) (hn : 0 < n) (hg : 0 < G)
    (hx : ∀ t, X t ∈ Ioo (0:ℝ) 1) (hh : 1 ≤ H) (force : ForcesSwing X G Q k H)
    (lines : LinesBounded X G p (4*H) C) (s : GridSeq B G m g)
    (w : BandScale n G Q J D R A H tol v)
    (z : ℕ) (complete : Prop) (S : Finset ℕ)
    (sites : ∀ t ∈ S, |drift X B ((t:ℝ)/G)| ≤ H ∧
      |histogram X B ((t:ℝ)/G)-density ((t:ℝ)/G)| ≤ tol)
    (idx : ∀ t ∈ S, ∃ i < m, g i ≤ t ∧ t < g (i+1) ∧
      band ((n:ℝ)/G) R v (binHeight X G g i) ∧ g i/J = z ∧ (g (i+1)/J = z ↔ complete)) :
    S.card ≤ runBudget C n G Q D k p H := by
  rcases S.eq_empty_or_nonempty with rfl|hne
  · simp
  have hlo := S.min'_mem hne
  have hhi := S.max'_mem hne
  obtain ⟨i,hi,li,ri,bi,zi,ci⟩ := idx _ hlo
  obtain ⟨j,hj,lj,rj,bj,zj,cj⟩ := idx _ hhi
  have hij : i ≤ j := by
    by_contra! h
    have := s.le_of_le (show j+1 ≤ i from h) hi.le
    have := S.min'_le _ hhi
    omega
  have loc {a b t : ℕ} (l : a ≤ t) (r : t < b) :
      (t:ℝ)/G ∈ Ico ((a:ℝ)/G) ((b:ℝ)/G) :=
    ⟨div_le_div_of_nonneg_right (by exact_mod_cast l) (by positivity),
      (div_lt_div_iff_of_pos_right (by positivity : (0:ℝ)<G)).mpr (by exact_mod_cast r)⟩
  have allLoc (t) (ht : t ∈ S) := loc (li.trans (S.min'_le _ ht)) ((S.le_max' _ ht).trans_lt rj)
  rcases hij.eq_or_lt with rfl|hij'
  · exact bin_visits fit hn hg hx hh force lines (s.mem i hi) w.pos w.mesh w.depth
      w.ends w.cut w.costBin S (fun t ht => ⟨allLoc t ht,sites t ht⟩)
  have endEq := cj.mpr (ci.mp (le_antisymm
    ((Nat.div_le_div_right (s.le_of_le (show i+1 ≤ j from hij') hj.le)).trans zj.le)
    (zi.ge.trans (Nat.div_le_div_right (s.lt i hi).le))))
  have width : (g (j+1):ℝ)/G - g i/G ≤ J/(G:ℝ) := by
    rw [← sub_div,div_le_div_iff_of_pos_right (by positivity),sub_le_iff_le_add]
    have h1 := Nat.mod_add_div (g i) J
    have h2 := Nat.mod_add_div (g (j+1)) J
    rw [zi] at h1
    rw [endEq] at h2
    have := Nat.mod_lt (g (j+1)) w.block
    exact_mod_cast (show g (j+1) ≤ J + g i by omega)
  have hv := block_variation fit (u := fun i => (g i:ℝ)/G) hij
    (fun k _ hk => s.mem k (hk.trans_lt hj))
  have delta := band_pair hn hg s w hi hj bi bj
    ((abs_of_nonneg hv.1).le.trans (hv.2.trans (mul_le_mul_of_nonneg_left width (by norm_num))))
  have bound (a t : ℕ) (ha : a < m) (ht : t ∈ S) (l : g a ≤ t) (r : t < g (a+1)) :
      seqHeight X G g a ∈ Icc (0:ℝ) 2 := by
    have h := (sites t ht).2
    rw [fit.valid.histogram_eq X (s.mem a ha) (loc l r)] at h
    change |seqHeight X G g a - (1/2+(t:ℝ)/G)| ≤ tol at h
    have h1 : (t:ℝ)/G < 1 := (loc l r).2.trans_le (fit.valid.proper _ (s.mem a ha)).2.2
    constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2,w.cut,
      show 0 ≤ (t:ℝ)/G by positivity]
  have hb {x : ℝ} := between fit s hi hj (x := x)
  refine run_visits fit hn hg hx hh force lines (fit.valid.proper _ (s.mem i hi)).1
    (fit.valid.proper _ (s.mem j hj)).2.2 ?_ ?_ (fit.valid.knots _ (s.mem j hj)).2
    w.pos w.mesh w.depth w.ends ?_ w.nonneg w.small ?_ w.cost w.flat S ?_
    (fun t ht => ⟨allLoc t ht,sites t ht⟩)
  · intro e hm he
    have hs := fit.valid.sep _ hm _ (s.mem i hi)
    simp only at hs
    rcases hs with rfl|hs|hs
    · exact (lt_irrefl _ he).elim
    · exact hs
    · have h := (fit.valid.proper _ (s.mem i hi)).2.1
      simp only at h
      linarith
  · intro e hm he
    have hs := fit.valid.sep _ hm _ (s.mem j hj)
    simp only at hs
    rcases hs with rfl|hs|hs
    · exact le_rfl
    · exact hs.trans (fit.valid.proper _ (s.mem j hj)).2.1.le
    · exact (he.not_ge hs).elim
  · exact fun _ ht => ⟨(bound i _ hi hlo li ri).1.trans (hb ht).1,
      (hb ht).2.trans (bound j _ hj hhi lj rj).2⟩
  · intro x h1 y h2
    apply abs_le.mpr
    constructor <;> linarith [(hb h1).1,(hb h1).2,(hb h2).1,(hb h2).2]
  · intro a ha b hb'
    exact (sub_le_sub (allLoc b hb').2.le (allLoc a ha).1).trans width

theorem near_mem {ok : ℝ → Prop} {t : ℕ} :
    t ∈ nearSites X B G m g ok H tol ↔
    (t ∈ Finset.range G ∧ |drift X B ((t:ℝ)/G)| ≤ H ∧
      ∃ i < m, g i ≤ t ∧ t < g (i+1) ∧ ok (binHeight X G g i)) ∧
    |histogram X B ((t:ℝ)/G)-density ((t:ℝ)/G)| ≤ tol := by
  unfold nearSites okActive
  rw [Finset.mem_filter,Finset.mem_filter]

theorem band_visits (fit : GridMinimizer X G B) (hn : 0 < n) (hg : 0 < G)
    (hx : ∀ t, X t ∈ Ioo (0:ℝ) 1) (hh : 1 ≤ H) (force : ForcesSwing X G Q k H)
    (lines : LinesBounded X G p (4*H) C) (s : GridSeq B G m g)
    (w : BandScale n G Q J D R A H tol v) :
    (nearSites X B G m g (band ((n:ℝ)/G) R v) H tol).card ≤
      visited g m J * (2*runBudget C n G Q D k p H) := by
  let S := nearSites X B G m g (band ((n:ℝ)/G) R v) H tol
  let Z := (Finset.range (m+1)).image fun i => g i/J
  let U (z : ℕ) (c : Prop) := S.filter fun t => ∃ i < m, g i ≤ t ∧ t < g (i+1) ∧
    band ((n:ℝ)/G) R v (binHeight X G g i) ∧ g i/J = z ∧ (g (i+1)/J = z ↔ c)
  have hu (z : ℕ) (c : Prop) : (U z c).card ≤ runBudget C n G Q D k p H := by
    apply piece fit hn hg hx hh force lines s w z c
    · intro t ht
      have h := near_mem.mp (show t ∈ S from (Finset.mem_filter.mp ht).1)
      exact ⟨h.1.2.1,h.2⟩
    · exact fun _ ht => (Finset.mem_filter.mp ht).2
  have sub : S ⊆ Z.biUnion (fun z => U z True ∪ U z False) := by
    intro t ht
    obtain ⟨i,hi,l,r,b⟩ := (near_mem.mp ht).1.2.2
    refine Finset.mem_biUnion.mpr ⟨g i/J,Finset.mem_image.mpr
      ⟨i,Finset.mem_range.mpr (by omega),rfl⟩,Finset.mem_union.mpr ?_⟩
    have mem (c : Prop) (hc : g (i+1)/J = g i/J ↔ c) : t ∈ U (g i/J) c :=
      Finset.mem_filter.mpr ⟨ht,i,hi,l,r,b,rfl,hc⟩
    by_cases h : g (i+1)/J = g i/J
    · exact .inl (mem True (iff_true_intro h))
    · exact .inr (mem False (iff_false_intro h))
  refine (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans ?_)
  change _ ≤ Z.card * _
  rw [← smul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro z _
  rw [two_mul]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hu z True) (hu z False))

open Filter

theorem band_high_prob : ∃ C q : ℝ, 1 ≤ C ∧ 0 < q ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ G Q : ℕ, 0 < G → G ≤ n^2 → 0 < Q →
    ∀ H : ℝ, 128 ≤ H → H^2 = (n:ℝ)/G*Q →
    ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧ (iidLaw linearLaw n).real Eᶜ ≤ ε ∧
      ∀ X ∈ E, ∀ B, GridMinimizer X G B → ∀ m g, GridSeq B G m g →
      ∀ J D R A tol v, BandScale n G Q J D R A H tol v →
        (nearSites X B G m g (band ((n:ℝ)/G) R v) H tol).card ≤
          visited g m J * (2*runBudget C n G Q D (trialBudget q n) (logBudget n) H) := by
  obtain ⟨C,hC,hL⟩ := affine_high_prob
  obtain ⟨q,hq,_,hS⟩ := swing_high_prob
  refine ⟨C,q,hC,hq,?_⟩
  intro ε hε
  filter_upwards [eventually_ge_atTop 1,hL (ε/2) (by positivity),
    hS (ε/2) (by positivity)] with n hn hl hs G Q hg hg' hQ H hh he
  obtain ⟨E,hem,hep,e⟩ := hl G hg hg' (4*H) (by linarith)
  obtain ⟨F,hfm,hfp,f⟩ := hs G Q hg hg' hQ H hh he
  obtain ⟨Z,hZ,hZm,hZ0⟩ := exists_measurable_superset_of_null (ae_iff.mp (linearLaw_pi_interior n))
  change (iidLaw linearLaw n) Z = 0 at hZ0
  refine ⟨(Eᶜ ∪ Fᶜ ∪ Z)ᶜ,((hem.compl.union hfm.compl).union hZm).compl,?_,?_⟩
  · rw [compl_compl]
    refine (measureReal_union_le _ _).trans ?_
    rw [show (iidLaw linearLaw n).real Z = 0 by simp [measureReal_def,hZ0],add_zero]
    exact (measureReal_union_le _ _).trans (by linarith)
  intro X hx B fit m g s J D R A tol v w
  have he' : X ∈ E := by by_contra hh; exact hx (.inl (.inl hh))
  have hf' : X ∈ F := by by_contra hh; exact hx (.inl (.inr hh))
  have hi := not_not.mp (fun hh => hx (.inr (hZ (show X ∈ _ from hh))))
  exact band_visits fit hn hg hi (by linarith) (f X hf' hi) (e X he' hi) s w

end OracleCount.GridMiddle
