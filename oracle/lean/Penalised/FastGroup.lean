module
public import Penalised.FastTouch
public import Penalised.FastLong
public import Penalised.FastPrice
public import Penalised.Basic
public import Count.Replacement
import Mathlib.Tactic

/-! Pair consecutive bins of the whole partition. A mixed pair pays for
its sole short member using the same price as a short-short pair. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme
open MeasureTheory Set Real Filter
open scoped Classical

private theorem peel {l : ℝ} {B : Bins} (h : Patch (fun _ => True) l 1 B)
    (hne : B.Nonempty) :
    ∃ t, (l,t) ∈ B ∧ l < t ∧ Patch (fun _ => True) t 1 (B.erase (l,t)) := by
  obtain ⟨e,he⟩ := hne
  obtain ⟨a,b,c⟩ := h.proper e he
  obtain ⟨⟨u,t⟩,ht,hl⟩ := h.covers l ⟨le_rfl,by linarith⟩
  have hu : u = l := le_antisymm hl.1 (h.proper _ ht).1
  subst u
  refine ⟨t,ht,hl.2,?_,fun _ _ => ⟨trivial,trivial⟩,?_,?_⟩
  · intro f hf
    obtain ⟨hne,hf'⟩ := Finset.mem_erase.mp hf
    obtain ⟨a,b,c⟩ := h.proper f hf'
    refine ⟨?_,b,c⟩
    rcases (h.sep f hf' _ ht).resolve_left hne with h'|h'
    · exact False.elim ((a.trans_lt b).not_ge h')
    exact h'
  · exact fun e he f hf => h.sep e (Finset.mem_of_mem_erase he) f (Finset.mem_of_mem_erase hf)
  intro x hx
  obtain ⟨f,hf,hx'⟩ := h.covers x ⟨(show l < t from hl.2).le.trans hx.1,hx.2⟩
  refine ⟨f,Finset.mem_erase.mpr ⟨?_,hf⟩,hx'⟩
  rintro rfl
  exact hx'.2.not_ge hx.1

/-- An endpoint allowance A is needed at most once. The length charges
telescope, and the witness consists of disjoint adjacent pairs. -/
private theorem group_patch {D : Bins} {F : ℝ × ℝ → ℝ} {E : Cuts → ℝ}
    {A K : ℝ} (ha : 0 ≤ A) (hk : 0 ≤ K)
    (hs : ∀ e ∈ D, F e ≤ A)
    (hp : ∀ l t r, (l,t) ∈ D → (t,r) ∈ D →
      F (l,t) + F (t,r) ≤ K*(r-l) + E (l,t,r))
    {l : ℝ} {B : Bins} (hb : B ⊆ D) (hl : l ≤ 1) (h : Patch (fun _ => True) l 1 B) :
    ∃ P : Finset Cuts, separated P ∧ (∀ e ∈ P, l ≤ e.1 ∧ e.1 < e.2.2) ∧
      ∑ e ∈ B, F e ≤ A + K*(1-l) + ∑ e ∈ P, E e := by
  induction B using Finset.strongInductionOn generalizing l with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with rfl|hne
    · refine ⟨∅,by simp [separated],by simp,?_⟩
      simp only [Finset.sum_empty,add_zero]
      exact add_nonneg ha (mul_nonneg hk (sub_nonneg.mpr hl))
    obtain ⟨t,ht,hlt,h1⟩ := peel h hne
    rw [← Finset.add_sum_erase _ F ht]
    rcases (B.erase (l,t)).eq_empty_or_nonempty with he|hne'
    · refine ⟨∅,by simp [separated],by simp,?_⟩
      rw [he,Finset.sum_empty,Finset.sum_empty,add_zero,add_zero]
      exact (hs _ (hb ht)).trans (le_add_of_nonneg_right (mul_nonneg hk (sub_nonneg.mpr hl)))
    obtain ⟨r,hr,htr,h2⟩ := peel h1 hne'
    have hr1 : r ≤ 1 := (h1.proper _ hr).2.2
    have hsub := (Finset.erase_ssubset hr).trans (Finset.erase_ssubset ht)
    obtain ⟨P,hdis,hm,hu⟩ := ih _ hsub (hsub.subset.trans hb) hr1 h2
    have hnew : (l,t,r) ∉ P := fun hmem =>
      (hlt.trans htr).not_ge (hm _ hmem).1
    have hsep (e) (he : e ∈ P) : Disjoint (Ico l r) (Ico e.1 e.2.2) :=
      Set.disjoint_left.mpr fun _ hx hy => hx.2.not_ge ((hm _ he).1.trans hy.1)
    refine ⟨insert (l,t,r) P,?_,?_,?_⟩
    · intro e he f hf hne
      simp only [Finset.mem_coe,Finset.mem_insert] at he hf
      rcases he with rfl|he <;> rcases hf with rfl|hf
      · exact (hne rfl).elim
      · exact hsep f hf
      · exact (hsep e he).symm
      · exact hdis he hf hne
    · intro e he
      rcases Finset.mem_insert.mp he with rfl|he
      · exact ⟨le_rfl,hlt.trans htr⟩
      exact ⟨(hlt.trans htr).le.trans (hm e he).1,(hm e he).2⟩
    rw [← Finset.add_sum_erase _ F hr,Finset.sum_insert hnew]
    linarith only [hu,hp l t r (hb ht) (hb (Finset.mem_of_mem_erase hr))]

private theorem two_weights {a b M y z T E : ℝ} (he : 0 ≤ E)
    (ha : 0 ≤ a ∧ a ≤ M) (hb : 0 ≤ b ∧ b ≤ M)
    (hy : y ≤ T) (hz : z ≤ T) (hs : y+z ≤ T+E) :
    (a*y-T/2*a) + (b*z-T/2*b) ≤ T/2*|a-b| + M*E := by
  rcases le_total a b with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [mul_le_mul_of_nonneg_left hs ha.1,
      mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr h),mul_le_mul_of_nonneg_right ha.2 he]
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  linarith only [mul_le_mul_of_nonneg_left hs hb.1,
    mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr h),mul_le_mul_of_nonneg_right hb.2 he]

def limited (Q : Measure ℝ) {n : ℕ} (X : Fin n → ℝ) (u T : ℝ) (e : ℝ × ℝ) :=
  if e.2-e.1 ≤ u then min T (score Q (Ico e.1 e.2) X ^ 2) else 0

def AdjacentBound (D : Bins) (a : ℝ × ℝ → ℝ) (K : ℝ) :=
  ∀ l t r, (l,t) ∈ D → (t,r) ∈ D → |a (l,t)-a (t,r)| ≤ K*(r-l)

variable {Q : Measure ℝ} {n : ℕ} {X : Fin n → ℝ} {D : Bins}
  {w u T M K R : ℝ} {a : ℝ × ℝ → ℝ}

/-- Clipping the short scores at the joint threshold lets mixed pairs
pay at most one price. The odd final bin costs at most M T / 2. -/
theorem grouped_cap (hd : Valid w D) (ht : 0 ≤ T) (hm : 0 ≤ M) (hk : 0 ≤ K)
    (ha : ∀ e ∈ D, 0 ≤ a e ∧ a e ≤ M) (had : AdjacentBound D a K)
    (hp : ∀ P : Finset Cuts, (∀ e ∈ P, short w u e) → separated P →
      ∑ e ∈ P, pairExcess Q T e X ≤ R) :
    ∑ e ∈ D, a e * limited Q X u T e ≤ T/2*((∑ e ∈ D, a e)+M+K) + M*R := by
  let y := limited Q X u T
  let F := fun e => a e * y e - T/2*a e
  let E := fun e => if short w u e then M*pairExcess Q T e X else 0
  have hy (e) : y e ≤ T := by unfold y limited; split; exact min_le_left _ _; exact ht
  have hE (e) : 0 ≤ E e := by
    unfold E
    split
    · exact mul_nonneg hm (le_max_right _ _)
    exact le_rfl
  have hs (e) (he : e ∈ D) : F e ≤ T/2*M := by
    unfold F
    linarith only [mul_le_mul_of_nonneg_left (hy e) (ha e he).1,
      mul_le_mul_of_nonneg_left (ha e he).2 ht]
  have hpair (l t r : ℝ) (hl : (l,t) ∈ D) (hr : (t,r) ∈ D) :
      F (l,t)+F (t,r) ≤ T/2*K*(r-l)+E (l,t,r) := by
    let v := if short w u (l,t,r) then pairExcess Q T (l,t,r) X else 0
    have hv : 0 ≤ v := by unfold v; split; exact le_max_right _ _; exact le_rfl
    have hsum : y (l,t) + y (t,r) ≤ T+v := by
      by_cases h1 : t-l ≤ u
      · by_cases h2 : r-t ≤ u
        · have h3 : short w u (l,t,r) :=
            ⟨(hd.1.proper _ hl).1,(hd.1.proper _ hr).2.2,hd.2 _ hl,h1,hd.2 _ hr,h2⟩
          have h4 : pairScore Q (l,t,r) X - T ≤ pairExcess Q T (l,t,r) X := le_max_left _ _
          unfold v
          rw [ite_eq_left h3]
          simp only [y,limited,h1,h2,ite_true]
          exact (add_le_add (min_le_right _ _) (min_le_right _ _)).trans
            (sub_le_iff_le_add'.mp h4)
        have hz : y (t,r) = 0 := ite_eq_right h2
        rw [hz,add_zero]
        exact (hy _).trans (le_add_of_nonneg_right hv)
      have hz : y (l,t) = 0 := ite_eq_right h1
      rw [hz,zero_add]
      exact (hy _).trans (le_add_of_nonneg_right hv)
    have he : E (l,t,r) = M*v := by unfold E v; split <;> simp
    rw [he,mul_assoc]
    exact (two_weights hv (ha _ hl) (ha _ hr) (hy _) (hy _) hsum).trans
      (add_le_add (mul_le_mul_of_nonneg_left (had l t r hl hr) (by positivity)) le_rfl)
  have hpatch : Patch (fun _ => True) 0 1 D :=
    ⟨hd.1.proper,hd.1.knots,hd.1.sep,hd.1.covers⟩
  obtain ⟨P,hdis,_,hu⟩ := group_patch (by positivity) (by positivity) hs hpair
    (Finset.Subset.refl D) zero_le_one hpatch
  have hsub : P.filter (short w u) ⊆ P := Finset.filter_subset _ _
  have hsep : separated (P.filter (short w u)) :=
    fun _ he _ hf hne => hdis (hsub he) (hsub hf) hne
  have hcost := hp _ (fun _ he => (Finset.mem_filter.mp he).2) hsep
  have he : ∑ e ∈ P, E e ≤ M*R := by
    unfold E
    rw [← Finset.sum_filter,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hcost hm
  unfold F y at hu
  rw [Finset.sum_sub_distrib,← Finset.mul_sum] at hu
  linarith only [hu,he]

def shorts (D : Bins) (u : ℝ) := D.filter fun e => e.2-e.1 ≤ u
def longs (D : Bins) (u : ℝ) := D.filter fun e => ¬ e.2-e.1 ≤ u
def total (D : Bins) (a : ℝ × ℝ → ℝ) := ∑ e ∈ D, a e
def noise (Q : Measure ℝ) (X : Fin n → ℝ) (D : Bins) (a : ℝ × ℝ → ℝ) :=
  ∑ e ∈ D, a e * score Q (Ico e.1 e.2) X ^ 2

theorem split_total (D : Bins) (u : ℝ) (a : ℝ × ℝ → ℝ) :
    total (shorts D u) a + total (longs D u) a = total D a :=
  Finset.sum_filter_add_sum_filter_not D (fun e => e.2-e.1 ≤ u) a

/-- Deterministic combination of the three uniform estimates. The long
bins can be priced separately from the short and touching-pair bounds. -/
theorem grouped_noise {b H Rs Rp Rl : ℝ}
    (hd : Valid w D) (ht : b^2 ≤ T) (hm : 0 ≤ M) (hk : 0 ≤ K)
    (ha : ∀ e ∈ D, 0 ≤ a e ∧ a e ≤ M) (had : AdjacentBound D a K)
    (hs : ∑ e ∈ shorts D u, excess Q b (Ico e.1 e.2) X ≤ Rs)
    (hp : ∀ P : Finset Cuts, (∀ e ∈ P, short w u e) → separated P →
      ∑ e ∈ P, pairExcess Q T e X ≤ Rp)
    (hl : noise Q X (longs D u) a ≤ total (longs D u) a * H + M*Rl) :
    noise Q X D a ≤ T * min (total (shorts D u) a) (total D a / 2)
      + T/2*(M+K) + H*total (longs D u) a + M*(Rs+Rp+Rl) := by
  have ht' := (sq_nonneg b).trans ht
  have hrp : 0 ≤ Rp := by
    simpa using hp ∅ (by simp) (by simp [separated])
  have hcap := grouped_cap hd ht' hm hk ha had hp
  have hsingle := weighted_short hs a hm
    (fun e he => ha e (Finset.mem_filter.mp he).1)
  have hsa : 0 ≤ total (shorts D u) a :=
    Finset.sum_nonneg fun e he => (ha e (Finset.mem_filter.mp he).1).1
  have hlim : noise Q X (shorts D u) a ≤
      (∑ e ∈ D, a e * limited Q X u T e) + M*Rs := by
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs hm))
    have heq : (∑ e ∈ D, a e * limited Q X u T e) =
        ∑ e ∈ shorts D u, a e * min T (score Q (Ico e.1 e.2) X ^ 2) := by
      simp [limited,shorts,Finset.sum_filter,mul_ite]
    rw [heq,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e he => ?_
    obtain ⟨ha0,ha1⟩ := ha e (Finset.mem_filter.mp he).1
    have hu : score Q (Ico e.1 e.2) X ^ 2 ≤
        min T (score Q (Ico e.1 e.2) X ^ 2) + excess Q b (Ico e.1 e.2) X := by
      rw [← sub_le_iff_le_add,le_min_iff]
      unfold excess
      constructor <;> linarith [le_max_left (score Q (Ico e.1 e.2) X ^ 2-b^2) 0,
        le_max_right (score Q (Ico e.1 e.2) X ^ 2-b^2) 0]
    refine (mul_le_mul_of_nonneg_left hu ha0).trans ?_
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ha1 (le_max_right _ _))
  have he : noise Q X (shorts D u) a + noise Q X (longs D u) a = noise Q X D a :=
    split_total D u (fun e => a e * score Q (Ico e.1 e.2) X ^ 2)
  change noise Q X (shorts D u) a ≤ total (shorts D u) a * b^2 + M*Rs at hsingle
  change _ ≤ T/2*(total D a+M+K) + M*Rp at hcap
  rcases le_total (total (shorts D u) a) (total D a / 2) with h|h
  · rw [min_eq_left h]
    linarith only [he,hl,hsingle,mul_le_mul_of_nonneg_left ht hsa,
      mul_nonneg hm hrp,mul_nonneg ht' (add_nonneg hm hk)]
  rw [min_eq_right h]
  linarith only [he,hl,hlim,hcap]


set_option maxHeartbeats 900000 in
/-- All three empirical bounds on a common sample. The constant depends
only on the lower and upper density bounds. -/
theorem simultaneous_noise {α β : ℝ} (ha : 0 < α) (hb : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f g : ℝ → ℝ} {n K N : ℕ} {w L H d c : ℝ},
    Dens f g → 2 ≤ n → Slopes f α β → 0 < w → w ≤ 1 → 4 ≤ K →
    2 ≤ L → 1 ≤ H → 0 < d → 0 ≤ c → c < 1 →
    let u := 1/(d*L^6)
    let v := n*α*w/2
    let x := 14*log L
    let b := cutoff L H c
    let δ := shift v (2*β/(K*α)) (level L H)
    let T := (b+2*δ)^2
    u ≤ 1 → u < 2^N*w → 3*β*u ≤ 1/2 →
    12*(K:ℝ)^2/w ≤ d*exp (L/2)*H →
    (8*(N:ℝ)^2*K^3/w)*b^2 ≤ d*exp (L/2)*H →
    1 ≤ v → b / √v ≤ c → δ ≤ b → 1 ≤ x → x ≤ n*α*u/2 →
    ∃ R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ R X) ∧ Integrable R (law (densLaw f) n) ∧
      (∫ X, R X ∂law (densLaw f) n) ≤ C*d/L ∧
      (∀ ε : ℝ, 0 < ε → (law (densLaw f) n).real {X | ε*d ≤ R X} ≤ C/(ε*L)) ∧
      ∀ᵐ X ∂law (densLaw f) n, ∀ D, Valid w D →
        ∀ (a : ℝ × ℝ → ℝ) (M J : ℝ), 0 ≤ M → 0 ≤ J →
        (∀ e ∈ D, 0 ≤ a e ∧ a e ≤ M) → AdjacentBound D a J →
        noise (densLaw f) X D a ≤ T * min (total (shorts D u) a) (total D a / 2)
          + T/2*(M+J) + longPrice α β x * total (longs D u) a + M*R X := by
  obtain ⟨Bs,hs,hs'⟩ := calibrated_short
  obtain ⟨Bp,hp,hp'⟩ := touching_pairs
  obtain ⟨Bl,hl,hl'⟩ := calibrated_long
  let C := (8+Bs*(4*β/α+1)) + (32*exp 4+2*Bp*(4*β/α+1)) + 192*Bl*(4*β/α+1)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro f g n K N w L H d c hd hn hf hw hw1 hk hL hH hd' hc hc' u v x b δ T
    hu hu' hu'' hcs hcp hv ht hδ hx hx'
  have := hd.prob
  have hL' : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  obtain ⟨S,s0,si,se,_,sall⟩ :=
    hs' hd hn hf ha hb hw hu hk hu'' hL1 hH hd' hc hc' hcs hv ht hδ
  obtain ⟨P,p0,pi,pe,_,pall⟩ :=
    hp' hd hn hf ha hb hw hw1 hk hu' hu'' hL hH hd' hc hc' hcp hv ht hδ
  obtain ⟨Y,y0,yi,ye,_,yall⟩ :=
    hl' hd hn hf ha hb hd' hL' hx hx'
  let R := fun X => S X + P X + Y X
  have r0 (X) : 0 ≤ R X := add_nonneg (add_nonneg (s0 X) (p0 X)) (y0 X)
  have sp : Integrable (fun X => S X + P X) (law (densLaw f) n) := si.add pi
  have ri : Integrable R (law (densLaw f) n) := sp.add yi
  have re : (∫ X, R X ∂law (densLaw f) n) ≤ C*d/L := by
    unfold R C
    rw [integral_add sp yi,integral_add si pi]
    exact (add_le_add (add_le_add se pe) ye).trans_eq (by ring)
  refine ⟨R,r0,ri,re,?_,?_⟩
  · intro ε hε
    apply le_of_mul_le_mul_left _ (show 0 < ε*d by positivity)
    have hpos : 0 ≤ᵐ[law (densLaw f) n] R := Eventually.of_forall r0
    refine (mul_meas_ge_le_integral_of_nonneg hpos ri _).trans (re.trans ?_)
    apply le_of_eq
    field_simp
  have hlev : 0 < level L H := by unfold level; linarith [log_nonneg hL1,log_nonneg hH]
  have hδ' : 0 ≤ δ := by unfold δ shift; positivity
  have hb' : 0 ≤ b := by unfold b cutoff; positivity
  have hT : (b+δ)^2 ≤ T := by unfold T; gcongr; linarith
  filter_upwards [sall,pall,yall] with X hS hP hY D hD a M J hM hJ ha' had
  have hsub : shorts D u ⊆ D := Finset.filter_subset _ _
  have hlsub : longs D u ⊆ D := Finset.filter_subset _ _
  refine grouped_noise (Rs := S X) (Rp := P X) (Rl := Y X) hD hT hM hJ ha' had ?_ hP ?_
  · refine hS _ ?_ (fun _ he _ hf hne => hD.1.disjoint (hsub he) (hsub hf) hne)
    intro e he
    obtain ⟨h1,_,h2⟩ := hD.1.proper e (hsub he)
    exact ⟨h1,h2,hD.2 e (hsub he),(Finset.mem_filter.mp he).2⟩
  refine hY (longs D u) ?_ (fun _ he _ hf hne => hD.1.disjoint (hlsub he) (hlsub hf) hne)
    a M hM (fun e he => ha' e (hlsub he))
  intro e he
  obtain ⟨h1,_,h2⟩ := hD.1.proper e (hlsub he)
  exact ⟨h1,h2,(lt_of_not_ge (Finset.mem_filter.mp he).2).le⟩


def powerWeight (f : ℝ → ℝ) (γ : ℝ) (e : ℝ × ℝ) :=
  ((prim f e.2 - prim f e.1)/(e.2-e.1)) ^ γ

/-- Apply the mean value theorem to each average separately. Only the
power of the density needs to satisfy the displayed regularity bounds. -/
theorem power_weights {f : ℝ → ℝ} {γ : ℝ} (hf : Continuous f)
    (hd : FreePartition D) (hk : 0 ≤ K)
    (hM : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ f t ^ γ ∧ f t ^ γ ≤ M)
    (hK : ∀ l r : ℝ, 0 ≤ l → l ≤ r → r ≤ 1 → |f l ^ γ - f r ^ γ| ≤ K*(r-l)) :
    (∀ e ∈ D, 0 ≤ powerWeight f γ e ∧ powerWeight f γ e ≤ M) ∧
      AdjacentBound D (powerWeight f γ) K := by
  have h (e) (he : e ∈ D) :
      ∃ t ∈ Ioo e.1 e.2, powerWeight f γ e = f t ^ γ := by
    obtain ⟨t,ht,heq⟩ := exists_hasDerivAt_eq_slope (prim f) f (hd.proper e he).2.1
      (prim_cont hf).continuousOn fun z _ => prim_deriv hf z
    exact ⟨t,ht,by rw [powerWeight,heq]⟩
  constructor
  · intro e he
    obtain ⟨t,ht,heq⟩ := h e he
    obtain ⟨hl,_,hr⟩ := hd.proper e he
    rw [heq]
    exact hM t ⟨hl.trans ht.1.le,ht.2.le.trans hr⟩
  intro l t r hl hr
  obtain ⟨x,hx,he⟩ := h _ hl
  obtain ⟨y,hy,hg⟩ := h _ hr
  rw [he,hg]
  exact (hK x y ((hd.proper _ hl).1.trans hx.1.le) (hx.2.le.trans hy.1.le)
    (hy.2.le.trans (hd.proper _ hr).2.2)).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub hy.2.le hx.1.le) hk)

/-- Convert the total-score estimate to the noise field used by NearFit.
The price p can be on either side of the transition. -/
theorem scaled_noise {d L N S U E : ℝ} (p : ℝ) (hd : 0 < d) (hl : 0 < L)
    (ht : L ≤ T) (h : N ≤ T * min S ((U+S)/2) + E) :
    N/(d*L) ≤ Price.noiseCap p (U/d) (S/d) + (T-L)/L*(S/d) + E/(d*L) := by
  have hcap : min S ((U+S)/2) ≤ d * Price.noiseCap p (U/d) (S/d) := by
    unfold Price.noiseCap
    split
    · rw [mul_div_cancel₀ _ hd.ne']
      exact min_le_left _ _
    rw [mul_min_of_nonneg _ _ hd.le,mul_div_cancel₀ _ hd.ne',
      ← add_div,← mul_div_assoc,mul_div_cancel₀ _ hd.ne']
  rw [div_le_iff₀ (by positivity : 0 < d*L)]
  have heq : (Price.noiseCap p (U/d) (S/d) + (T-L)/L*(S/d) + E/(d*L)) * (d*L) =
      L*(d*Price.noiseCap p (U/d) (S/d)) + (T-L)*S + E := by
    field_simp
  rw [heq]
  linarith only [h,mul_le_mul_of_nonneg_left hcap hl.le,
    mul_le_mul_of_nonneg_left (min_le_left S ((U+S)/2)) (sub_nonneg.mpr ht)]

end OracleCount.Penalised.Extreme
