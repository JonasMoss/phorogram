module
public import Penalised.FastScanExternal
public import Penalised.FastScanProxy
import Mathlib.Tactic

/-! Deterministic comparisons at one selected interface, with the
exterior and the two anchors held fixed. A marked cut inserts a short
interval starting at the cut. An empty cut leaves the two longs adjacent.
No independence or measurability of the selected cut is used here. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanTest
open Real Set ScanBlocks ScanExtend ScanArgmin ScanCell ScanOutside
open OracleCount.Penalised.Local

abbrev Time (T : ℝ) := Icc (0:ℝ) T

def square (o : ℝ) (U : Path) {T : ℝ} (t : Time T) (d : ℝ) :=
  (U (o+t.val+d)-U (o+t.val))^2/d

/-- Scores in the local reference units. Each score includes the same
fixed exterior. The proxy is for an empty cut. -/
structure Scores (T : ℝ) where
  proxy : Time T → ℝ
  empty : Time T → ℝ
  marked : Time T → ℝ → ℝ

variable {T L o x c cLo cHi B ε σ η : ℝ} {W : Segment T} {U : Path}
  {S : Scores T} {t v : Time T} {d : ℝ}

/-- A simultaneous error bound on the empirical scores. The price
inclusive of any local surcharge is L + (5/3) log L + x. -/
structure Approx (S : Scores T) (L x o ε : ℝ) (U : Path) : Prop where
  empty : ∀ t, |S.empty t - S.proxy t| ≤ ε
  marked : ∀ t, ∀ d ∈ Icc (width L) (1/L^6),
    |S.marked t d - (S.proxy t + square o U t d - threshold L x 0)| ≤ ε

/-- The proxy variation estimate with the selected start as reference.
The coefficient c belongs to this particular pair of anchors. -/
def Compared (P : Time T → ℝ) (W : Segment T) (L c ε : ℝ) (t : Time T) : Prop :=
  ∀ v, |P v - P t + c * (√L * (W v - W t))| ≤ ε

/-- Outside the local improvement event neither an empty replacement
nor a feasible marked replacement can gain more than σ. -/
structure Near (S : Scores T) (L σ value : ℝ) : Prop where
  empty : ∀ v, S.empty v ≤ value + σ
  marked : ∀ v, ∀ d ∈ Icc (width L) (1/L^6), S.marked v d ≤ value + σ

theorem level_le (W : Segment T) (t : Time T) : level W ≤ W t :=
  csInf_le (isCompact_univ.image W.continuous).bddBelow ⟨t,mem_univ _,rfl⟩

theorem relative (h : Approx S L x o ε U)
    (hd : d ∈ Icc (width L) (1/L^6))
    (hv : |S.proxy v - S.proxy t + c * (√L * (W v - W t))| ≤ ε) :
    |(S.marked v d - S.empty t) - (square o U v d -
      threshold L x (c * (√L * (W v - W t))))| ≤ 3*ε := by
  have he := abs_le.mp (h.empty t)
  have hm := abs_le.mp (h.marked v d hd)
  have hp := abs_le.mp hv
  unfold threshold at hm ⊢
  rw [abs_le]
  constructor <;> linarith

/-- Compare the chosen short with the empty cut at the minimum. A
strict margin on the errors gives the open exceedance event directly. -/
theorem selected_mark (ht : 0 < T) (h : Approx S L x o ε U)
    (hp : Compared S.proxy W L c ε t) (hn : Near S L σ (S.marked t d))
    (hd : d ∈ Icc (width L) (1/L^6)) (htrim : L*t.val ∈ Icc B (L*T-B))
    (hc : cLo ≤ c) (hη : σ + 3*ε < η) :
    (mark ht W,W,U) ∈ event T L (x-η) o cLo B := by
  obtain ⟨_,z,hz,_⟩ := times_nonempty ht W
  change W z = level W at hz
  have hrev : |S.proxy t - S.proxy z + c * (√L * (W t - W z))| ≤ ε := by
    rw [show S.proxy t - S.proxy z + c * (√L * (W t - W z)) =
        -(S.proxy z - S.proxy t + c * (√L * (W z - W t))) by ring,abs_neg]
    exact hp z
  have hr := (abs_le.mp (relative h hd hrev)).2
  rw [hz] at hr
  have hh := mul_le_mul_of_nonneg_right hc
    (mul_nonneg (sqrt_nonneg L) (sub_nonneg.mpr (level_le W t)))
  refine ⟨t,htrim,d,hd,?_⟩
  change threshold L (x-η) (cLo * (√L * (W t - level W))) < square o U t d
  unfold threshold at hr ⊢
  linarith [hn.empty z]

/-- Compare the chosen empty cut with every marked alternative in the
core. The selected empty cut may be anywhere in that core. -/
theorem selected_empty (ht : 0 < T) (h : Approx S L x o ε U)
    (hp : Compared S.proxy W L c ε t) (hn : Near S L σ (S.empty t))
    (hc : 0 ≤ c) (hc' : c ≤ cHi) (hη : σ + 3*ε ≤ η) :
    (mark ht W,W,U) ∉ event T L (x+η) o cHi 0 := by
  rintro ⟨v,_,d,hd,hit⟩
  change threshold L (x+η) (cHi * (√L * (W v - level W))) < square o U v d at hit
  have hr := (abs_le.mp (relative h hd (hp v))).1
  have hh : c * (√L * (W v - W t)) ≤ cHi * (√L * (W v - level W)) := by
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sub_le_sub_left (level_le W t) _) (sqrt_nonneg L)) hc).trans
      (mul_le_mul_of_nonneg_right hc'
        (mul_nonneg (sqrt_nonneg L) (sub_nonneg.mpr (level_le W v))))
  unfold threshold at hr hit
  linarith [hn.marked v d hd]


/-- The local noise observation includes the known additive level m
and the linear bridge correction of slope s. -/
def noise (W : Segment T) (o m s : ℝ) (t : Time T) :=
  W t + m + s*(o+t.val)

/-- A fixed exterior score D and two anchors in physical coordinates. -/
def anchored (W : Segment T) (o m s D A B a L u w : ℝ) (t : Time T) :=
  D + ScanProxy.score A B (a * √L) u w (o+t.val) (noise W o m s t)

/-- R bounds the midpoint imbalance at the selected start and M the
oscillation from that start. H bounds the anchor noise differences. -/
def budget (T L r A B a s H R M : ℝ) :=
  (a*√L)^2/4 * (B-A) * T * (R+T) +
  |a*√L| * T * (2*H+(B-A) * |s|) +
  (4*H*(M+|s| * T)/r + 2*H^2*T/r^2)

theorem anchored_compared {A a m s D u w H R M r : ℝ}
    (hr : 0 < r) (hA : r ≤ o-A) (hB : r ≤ B-(o+T))
    (hu : ∀ v, |noise W o m s v - u| ≤ H)
    (hw : ∀ v, |w - noise W o m s v| ≤ H)
    (hi : |2*(o+t.val)-A-B| ≤ R) (hm : ∀ v, |W v - W t| ≤ M)
    (he : budget T L r A B a s H R M ≤ ε) :
    Compared (anchored W o m s D A B a L u w) W L (a*(B-A)) ε t := by
  have hT : 0 ≤ T := t.property.1.trans t.property.2
  have hH : 0 ≤ H := (abs_nonneg _).trans (hu t)
  have hR : 0 ≤ R := (abs_nonneg _).trans hi
  have hM : 0 ≤ M := (abs_nonneg _).trans (hm t)
  have hAB : 0 ≤ B-A := by linarith
  have h₁ (y : Time T) : r ≤ o + y.val - A := by linarith [y.property.1]
  have h₂ (y : Time T) : r ≤ B - (o + y.val) := by linarith [y.property.2]
  intro v
  have hdist : |o+v.val-(o+t.val)| ≤ T := by
    rw [abs_le]
    constructor <;> linarith [t.property.1,t.property.2,v.property.1,v.property.2]
  have hmid : |o+v.val+(o+t.val)-A-B| ≤ R+T := by
    rw [show o+v.val+(o+t.val)-A-B = (2*(o+t.val)-A-B) + (o+v.val-(o+t.val)) by ring]
    exact (abs_add_le ..).trans (add_le_add hi hdist)
  have hab : |w-u-(B-A)*s| ≤ 2*H+(B-A) * |s| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hAB]
    refine add_le_add_left ?_ _
    linarith [abs_sub_le w (noise W o m s t) u,hu t,hw t]
  have hn : |noise W o m s v - noise W o m s t| ≤ M+|s| * T := by
    rw [show noise W o m s v - noise W o m s t =
      (W v-W t) + s*(o+v.val-(o+t.val)) by unfold noise;ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul]
    exact add_le_add (hm v) (mul_le_mul_of_nonneg_left hdist (abs_nonneg _))
  have hb := ScanProxy.comparison hr (h₁ t) (h₂ t) (h₁ v) (h₂ v)
    (hu t) (hw t) (hu v) (hw v) (a * √L) s
  rw [show noise W o m s v - noise W o m s t - s*(o+v.val-(o+t.val)) =
      W v-W t by unfold noise; ring,
    show a*√L*(B-A)*(W v-W t) = a*(B-A)*(√L*(W v-W t)) by ring] at hb
  unfold anchored
  rw [add_sub_add_left_eq_sub]
  refine hb.trans (le_trans ?_ he)
  unfold budget
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hAB,abs_of_nonneg (by positivity :
      0 ≤ (a*√L)^2/4),abs_mul,abs_mul]
  gcongr


open ScanExternal ScanReveal

variable {Ξ Ω ι : Type*} {E : ι → Set (Ξ × View)} {O : ι → ℝ}
    {f : Ω → Ξ × Path × Path} {M F : Set Ω}

/-- Upper inclusion for `ScanSelected.upper`. Good marked outcomes
provide one cell and one pair of anchors. The exceptional set F can be
charged once for the whole tile. -/
theorem cover_mark (ht : 0 < T) (hη : σ + 3*ε < η)
    (h : ∀ ω ∈ M, ω ∉ F → ∃ i t d c, ∃ S : Scores T,
      ((f ω).1,(f ω).2.1) ∈ base ht (O i) (E i) ∧
      Approx S L x (O i) ε (f ω).2.2 ∧
      Compared S.proxy (core (O i) T (f ω).2.1) L c ε t ∧
      Near S L σ (S.marked t d) ∧
      d ∈ Icc (width L) (1/L^6) ∧ L*t.val ∈ Icc B (L*T-B) ∧ cLo ≤ c) :
    M ⊆ (⋃ i, f ⁻¹' hits ht L (x-η) (O i) cLo B (E i)) ∪ F := by
  intro ω hω
  by_cases hF : ω ∈ F
  · exact Or.inr hF
  obtain ⟨i,t,d,c,S,he,ha,hp,hn,hd,htrim,hc⟩ := h ω hω hF
  exact Or.inl (mem_iUnion.mpr ⟨i,he,selected_mark ht ha hp hn hd htrim hc hη⟩)

/-- Lower inclusion for `ScanSelected.lower`. On a revealed cell,
a good outcome without any selected mark must have an empty cut
offering the indicated replacements. -/
theorem force_mark (ht : 0 < T) (hη : σ + 3*ε ≤ η)
    (h : ∀ i ω, ((f ω).1,(f ω).2.1) ∈ base ht (O i) (E i) →
      ω ∉ M → ω ∉ F → ∃ t c, ∃ S : Scores T,
      Approx S L x (O i) ε (f ω).2.2 ∧
      Compared S.proxy (core (O i) T (f ω).2.1) L c ε t ∧
      Near S L σ (S.empty t) ∧ 0 ≤ c ∧ c ≤ cHi) :
    (⋃ i, f ⁻¹' hits ht L (x+η) (O i) cHi 0 (E i)) ⊆ M ∪ F := by
  intro ω hω
  by_contra hMF
  obtain ⟨i,hi⟩ := mem_iUnion.mp hω
  obtain ⟨t,c,S,ha,hp,hn,hc,hc'⟩ := h i ω hi.1
    (fun hM => hMF (Or.inl hM)) (fun hF => hMF (Or.inr hF))
  exact selected_empty ht ha hp hn hc hc' hη hi.2

end OracleCount.Penalised.Extreme.Fast.ScanTest
