module

public import Intrinsic.MeshBudget
public import Intrinsic.Menu
public import SharpRisk.MassVar
import Mathlib.Tactic

/-! Inserting mandatory boundaries into empirical histograms.
All fragment charges use the actual iid sample law. -/

open MeasureTheory Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Intrinsic.Cuts
open GeneralPilot Budget SharpRisk SharpCount AlmostSure

variable {f g : ℝ → ℝ} {n : ℕ} {l x r t : ℝ} {D B : Bins} {C : Finset ℝ}

/-- A deterministic pool closed under splitting at the potential pins.
F lists the possible new fragments at each pin, including later splits. -/
structure Plan (D : Bins) (C : Finset ℝ) (F : ℝ → Bins) : Prop where
  inside : ∀ x ∈ C, ∀ e ∈ F x, 0 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ 1
  split : ∀ x ∈ C, ∀ l r, (l,r) ∈ D → l < x → x < r →
    (l,x) ∈ D ∧ (x,r) ∈ D ∧ (l,x) ∈ F x ∧ (x,r) ∈ F x

def Pinned (C : Finset ℝ) (B : Bins) : Prop :=
  ∀ x ∈ C, ∀ e ∈ B, ¬ (e.1 < x ∧ x < e.2)

def noise (f : ℝ → ℝ) (X : Fin n → ℝ) (e : ℝ × ℝ) :=
  n * massErr f X e.1 e.2 ^ 2 / (e.2-e.1)

def bound (g : ℝ → ℝ) := 2 + ∫ x in (0:ℝ)..1, g x^2

theorem noise_mean (h : Dens f g) (hn : 0 < n) (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) :
    Integrable (fun X => noise f X (l,r)) (iidLaw (densLaw f) n) ∧
    (∫ X, noise f X (l,r) ∂iidLaw (densLaw f) n) ≤ bound g := by
  have := h.prob
  constructor
  · apply Reads.integrable (D := {(l,r)})
    intro X Y he
    have hm : sampleMass X l r = sampleMass Y l r := congrFun he ⟨(l,r),by simp⟩
    simp only [noise,massErr,hm]
  · simp only [noise,integral_div,integral_const_mul,mass_var_eq h hn hl hlr.le hr]
    rw [mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0), div_le_iff₀ (sub_pos.mpr hlr)]
    unfold bound
    nlinarith only [dens_mass_le h hl hlr.le hr, sq_nonneg (prim f r - prim f l)]

theorem cost_split (hf : Continuous f) (hn : 0 < n) (X : Fin n → ℝ)
    (hx : l < x) (hy : x < r) :
    binCost f n (draw n X) (l,x) + binCost f n (draw n X) (x,r) ≤
      binCost f n (draw n X) (l,r) + noise f X (l,x) + noise f X (x,r) := by
  let a := (prim f r - prim f l) / (r-l)
  have hi (u v) : IntervalIntegrable (fun z => (f z - a)^2) volume u v :=
    ((hf.sub continuous_const).pow 2).intervalIntegrable _ _
  have hb : freeCost f n l x + freeCost f n x r ≤ freeCost f n l r := by
    refine (add_le_add (freeCost_le_const hf n le_rfl hx.le le_rfl a)
      (freeCost_le_const hf n le_rfl hy.le le_rfl a)).trans ?_
    rw [← mul_add,intervalIntegral.integral_add_adjacent_intervals (hi l x) (hi x r)]
    exact le_rfl
  have eq (u v : ℝ) (hu : u < v) :
      binCost f n (draw n X) (u,v) = freeCost f n u v + noise f X (u,v) := by
    rw [binCost_eq hf hn _ hu,cnt_draw]
    unfold noise massErr
    dsimp
    field_simp
  rw [eq _ _ hx,eq _ _ hy]
  linarith only [hb,freeCost_le_bin hf n (draw n X) le_rfl (hx.trans hy).le le_rfl]

variable {F : ℝ → Bins}

def fee (f : ℝ → ℝ) (t : ℝ) (F : ℝ → Bins) (X : Fin n → ℝ) (x : ℝ) :=
  t + ∑ e ∈ F x, noise f X e

theorem Plan.fee_nonneg (p : Plan D C F) (ht : 0 ≤ t) (X : Fin n → ℝ)
    (hx : x ∈ C) : 0 ≤ fee f t F X x :=
  add_nonneg ht (Finset.sum_nonneg fun e he => div_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (sub_nonneg.mpr (p.inside x hx e he).2.1.le))

theorem Plan.fee_split (p : Plan D C F) (X : Fin n → ℝ)
    (hx : x ∈ C) (hl : (l,x) ∈ F x) (hr : (x,r) ∈ F x) (hlx : l < x) :
    t + (noise f X (l,x) + noise f X (x,r)) ≤ fee f t F X x := by
  classical
  have he : (l,x) ≠ (x,r) := fun h => hlx.ne (congrArg Prod.fst h)
  have hs : ({(l,x),(x,r)} : Bins) ⊆ F x := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> assumption
  have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := noise f X) hs fun e h _ =>
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      (sub_nonneg.mpr (p.inside x hx e h).2.1.le)
  simpa [fee,he] using add_le_add (le_refl t) hh

/-- All cuts at once, including pins already present. The estimate is
simultaneous over the starting paths and counts empty bins in the price. -/
theorem Plan.insert_all (p : Plan D C F) (hf : Continuous f) (hn : 0 < n)
    (ht : 0 ≤ t) (X : Fin n → ℝ) (hb : FreePartition B) (hd : B ⊆ D) :
    ∃ P, FreePartition P ∧ P ⊆ D ∧ Pinned C P ∧
      n * histLoss f X P + t * P.card ≤
        n * histLoss f X B + t * B.card + ∑ x ∈ C, fee f t F X x := by
  classical
  let φ := fun e => binCost f n (draw n X) e + t
  have eq (P : Bins) (hp : FreePartition P) :
      ∑ e ∈ P, φ e = n * histLoss f X P + t * P.card := by
    simp only [φ,Finset.sum_add_distrib,cost_eq hf hn X hp,Finset.sum_const,nsmul_eq_mul]
    ring
  suffices aux : ∀ S : Finset ℝ, S ⊆ C → ∃ P, PartOn 0 1 P ∧ P ⊆ D ∧ Pinned S P ∧
      ∑ e ∈ P, φ e ≤ (∑ e ∈ B, φ e) + ∑ x ∈ S, fee f t F X x by
    obtain ⟨P,hP,hD,hS,h⟩ := aux C (Finset.Subset.refl _)
    rw [eq _ (PartOn.free.mp hP),eq _ hb] at h
    exact ⟨P,PartOn.free.mp hP,hD,hS,h⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun _ => ⟨B,PartOn.free.mpr hb,hd,by simp [Pinned],by simp⟩
  | @insert x S hx ih =>
    intro hs
    have hxc := hs (Finset.mem_insert_self x S)
    obtain ⟨P,hP,hD,hS,hcost⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) hs)
    rw [Finset.sum_insert hx]
    by_cases h : ∃ e ∈ P, e.1 < x ∧ x < e.2
    · obtain ⟨⟨l,r⟩,he,hl,hr⟩ := h
      change l < x at hl
      change x < r at hr
      obtain ⟨h1,h2,h3,h4⟩ := p.split x hxc l r (hD he) hl hr
      refine ⟨splitBin P l x r,hP.split he hl hr,?_,?_,?_⟩
      · intro e hem
        simp only [splitBin,Finset.mem_insert,Finset.mem_erase] at hem
        rcases hem with rfl | rfl | ⟨_,hm⟩
        · exact h1
        · exact h2
        · exact hD hm
      · intro y hy e hm hu
        simp only [splitBin,Finset.mem_insert,Finset.mem_erase] at hm
        rcases Finset.mem_insert.mp hy with rfl | hy
        · rcases hm with rfl | rfl | ⟨hne,hm⟩
          · exact lt_irrefl _ hu.2
          · exact lt_irrefl _ hu.1
          rcases hP.sep _ hm _ he with h | h | h
          · exact hne h
          · exact (not_lt.mpr h) (hl.trans hu.2)
          · exact (not_lt.mpr h) (hu.1.trans hr)
        · rcases hm with rfl | rfl | ⟨_,hm⟩
          · exact hS y hy _ he ⟨hu.1,hu.2.trans hr⟩
          · exact hS y hy _ he ⟨hl.trans hu.1,hu.2⟩
          · exact hS y hy _ hm hu
      · have hsum := hP.split_sum he hl hr φ
        have hstep : φ (l,x) + φ (x,r) ≤ φ (l,r) + fee f t F X x := by
          unfold φ
          linarith only [cost_split hf hn X hl hr,p.fee_split (f := f) (t := t) X hxc h3 h4 hl]
        linarith only [hsum,hstep,hcost]
    · refine ⟨P,hP,hD,?_,?_⟩
      · intro y hy e he
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact fun h' => h ⟨e,he,h'⟩
        · exact hS y hy e he
      · linarith only [hcost,p.fee_nonneg (f := f) ht X hxc]

def charge (f : ℝ → ℝ) (t : ℝ) (C : Finset ℝ) (F : ℝ → Bins) (X : Fin n → ℝ) :=
  ∑ x ∈ C, fee f t F X x

theorem bound_pos (g : ℝ → ℝ) : 0 < bound g := by
  have h : 0 ≤ ∫ x in (0:ℝ)..1, g x^2 :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  unfold bound
  positivity

theorem Plan.mean (p : Plan D C F) (h : Dens f g) (hn : 0 < n)
    (t : ℝ) {m : ℕ} (hm : ∀ x ∈ C, (F x).card ≤ m) :
    Integrable (charge f t C F) (iidLaw (densLaw f) n) ∧
    (∫ X, charge f t C F X ∂iidLaw (densLaw f) n) ≤ C.card * (t + m * bound g) := by
  have := h.prob
  let μ := iidLaw (densLaw f) n
  have hi (x) (hx : x ∈ C) (e) (he : e ∈ F x) :
      Integrable (fun X => noise f X e) μ ∧ (∫ X, noise f X e ∂μ) ≤ bound g := by
    obtain ⟨hl,hlr,hr⟩ := p.inside x hx e he
    exact noise_mean h hn hl hlr hr
  have hf (x) (hx : x ∈ C) : Integrable (fun X => fee f t F X x) μ :=
    (integrable_const t).add (integrable_finsetSum _ fun e he => (hi x hx e he).1)
  refine ⟨integrable_finsetSum _ hf,?_⟩
  unfold charge
  rw [integral_finsetSum _ hf]
  calc
    _ ≤ ∑ _x ∈ C, (t + m * bound g) := by
      refine Finset.sum_le_sum fun x hx => ?_
      have hi' := fun e he => (hi x hx e he).1
      unfold fee
      rw [integral_add (integrable_const _) (integrable_finsetSum _ hi'),
        integral_const,probReal_univ,one_smul,integral_finsetSum _ hi']
      refine add_le_add le_rfl ((Finset.sum_le_sum fun e he => (hi x hx e he).2).trans ?_)
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm x hx) (bound_pos g).le
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

/-- Candidate endpoints around each pin. Only bins that straddle the
pin can generate a fragment. -/
def crossing (D : Bins) (x : ℝ) := D.filter (fun e => e.1 < x ∧ x < e.2)
def fragments (D : Bins) (x : ℝ) : Bins :=
  (crossing D x).biUnion fun e => {(e.1,x),(x,e.2)}
def enlarged (D : Bins) (C : Finset ℝ) : Bins := D ∪ C.biUnion (fragments D)

theorem fragments_card (D : Bins) (x : ℝ) :
    (fragments D x).card ≤ (crossing D x).card * 2 := by
  unfold fragments
  refine Finset.card_biUnion_le.trans ?_
  simpa using Finset.sum_le_sum (s := crossing D x) (fun e _ =>
    show ({(e.1,x),(x,e.2)} : Bins).card ≤ 2 from
      (Finset.card_insert_le _ _).trans (by simp))

/-- No original candidate bin straddles two distinct pins. -/
def Sparse (D : Bins) (C : Finset ℝ) : Prop :=
  ∀ e ∈ D, ∀ x ∈ C, ∀ y ∈ C, e.1 < x → x < e.2 → e.1 < y → y < e.2 → x = y

theorem sparse_plan (hd : ∀ e ∈ D, 0 ≤ e.1 ∧ e.2 ≤ 1) (hs : Sparse D C) :
    Plan (enlarged D C) C (fragments D) := by
  classical
  constructor
  · intro x _ e he
    obtain ⟨b,hb,he⟩ := Finset.mem_biUnion.mp he
    obtain ⟨hb,hl,hr⟩ := Finset.mem_filter.mp hb
    obtain ⟨h1,h2⟩ := hd b hb
    rcases Finset.mem_insert.mp he with rfl | h
    · exact ⟨h1,hl,hr.le.trans h2⟩
    · rw [Finset.mem_singleton.mp h]
      exact ⟨h1.trans hl.le,hr,h2⟩
  · intro x hx l r h hl hr
    have ho : (l,r) ∈ D := by
      rcases Finset.mem_union.mp h with ho | h
      · exact ho
      obtain ⟨y,hy,hf⟩ := Finset.mem_biUnion.mp h
      obtain ⟨b,hb,he⟩ := Finset.mem_biUnion.mp hf
      obtain ⟨hbD,h1,h2⟩ := Finset.mem_filter.mp hb
      simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at he
      rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact (hr.ne (hs b hbD x hx _ hy hl (hr.trans h2) h1 h2)).elim
      · exact (hl.ne (hs b hbD _ hy x hx h1 h2 (h1.trans hl) hr)).elim
    have hb : (l,r) ∈ crossing D x := Finset.mem_filter.mpr ⟨ho,hl,hr⟩
    have h1 : (l,x) ∈ fragments D x := Finset.mem_biUnion.mpr ⟨_,hb,by simp⟩
    have h2 : (x,r) ∈ fragments D x := Finset.mem_biUnion.mpr ⟨_,hb,by simp⟩
    exact ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x,hx,h1⟩),
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x,hx,h2⟩),h1,h2⟩

end OracleCount.Intrinsic.Cuts
