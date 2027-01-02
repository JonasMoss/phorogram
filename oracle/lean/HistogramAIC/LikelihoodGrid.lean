module
public import HistogramAIC.LikelihoodMove
import Mathlib.Tactic

/-! Exact population grids in oracle/notes/likelihood-count.md,
"A lower bound on perfect optimism". -/
open Set
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Grid

variable {l t r x y : ℝ}

def avg (l r : ℝ) := 1/2 + (l+r)/2
def trial (l r g : ℝ) := (r-l)*(avg l r * Real.log g - g)
def best (l r : ℝ) := trial l r (avg l r)

theorem pos (hl : 0 ≤ l) (hr : l ≤ r) : 0 < avg l r := by unfold avg; linarith

theorem improves (hl : 0 ≤ l) (hr : l ≤ r) (hx : 0 < x) :
    trial l r x ≤ best l r := by
  have hp := pos hl hr
  have h := Real.log_le_sub_one_of_pos (div_pos hx hp)
  rw [Real.log_div hx.ne' hp.ne'] at h
  have he := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_sub _ (x / _) 1,mul_div_cancel₀ _ hp.ne'] at he
  exact mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hr)

/-- Arithmetic and harmonic bounds for the logarithmic mean. -/
theorem log_bounds (hx : 0 < x) (h : x ≤ y) :
    2*(y-x) ≤ (y+x)*(Real.log y-Real.log x) ∧
    2*x*y*(Real.log y-Real.log x) ≤ (y+x)*(y-x) := by
  let f := fun z => (z+x)*(Real.log z-Real.log x)-2*(z-x)
  let g := fun z => (z+x)*(z-x)-2*x*z*(Real.log z-Real.log x)
  have hf (z : ℝ) (hz : x ≤ z) : HasDerivAt f
      (Real.log z-Real.log x+(z+x)*z⁻¹-2) z := by
    have hi := hasDerivAt_id' z
    have hd := (Real.hasDerivAt_log (hx.trans_le hz).ne').sub_const (Real.log x)
    convert (((hi.add_const x).mul hd).sub ((hi.sub_const x).const_mul 2)) using 1
    ring
  have hg (z : ℝ) (hz : x ≤ z) : HasDerivAt g
      (2*z-2*x*(Real.log z-Real.log x)-2*x) z := by
    have hi := hasDerivAt_id' z
    have hd := (Real.hasDerivAt_log (hx.trans_le hz).ne').sub_const (Real.log x)
    convert (((hi.add_const x).mul (hi.sub_const x)).sub ((hi.const_mul (2*x)).mul hd)) using 1
    have := hx.trans_le hz
    field_simp
    ring
  have mf : MonotoneOn f (Ici x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun z hz => (hf z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hf z (interior_subset hz)).differentiableAt.differentiableWithinAt) ?_
    intro z hz
    have hz' : x ≤ z := interior_subset hz
    rw [(hf z hz').deriv]
    have hp := hx.trans_le hz'
    have hu := Real.log_le_sub_one_of_pos (div_pos hx hp)
    rw [Real.log_div hx.ne' hp.ne',div_eq_mul_inv] at hu
    linarith [mul_inv_cancel₀ hp.ne']
  have mg : MonotoneOn g (Ici x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun z hz => (hg z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hg z (interior_subset hz)).differentiableAt.differentiableWithinAt) ?_
    intro z hz
    have hz' : x ≤ z := interior_subset hz
    rw [(hg z hz').deriv]
    have hu := Real.log_le_sub_one_of_pos (div_pos (hx.trans_le hz') hx)
    rw [Real.log_div (hx.trans_le hz').ne' hx.ne'] at hu
    have hh := mul_le_mul_of_nonneg_left hu hx.le
    rw [mul_sub _ (z/_) 1,mul_div_cancel₀ _ hx.ne'] at hh
    linarith
  have a := mf (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h
  have b := mg (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h
  unfold f at a
  unfold g at b
  constructor <;> linarith

theorem move_sign {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (h : ∀ z : ℝ, 0 < z → z ≤ b → z*(c-a*z/2) ≤ 0) : c ≤ 0 := by
  by_contra! hc
  let z := min b (c/(a+1))
  have hz : 0 < z := by unfold z; positivity
  have hs := (le_div_iff₀ (by positivity : 0 < a+1)).mp (min_le_right b (c/(a+1)))
  exact (h z hz (min_le_left _ _)).not_gt (mul_pos hz (by unfold z; linarith))

theorem neighbouring (hl : 0 ≤ l) (ht : l ≤ t) (hr : t ≤ r)
    (h : ∀ z ∈ Icc l r, best l z + best z r ≤ best l t + best t r) :
    t-l ≤ r-t ∧ (r-t)*avg l t ≤ (t-l)*avg t r := by
  let a := avg l t
  let b := avg t r
  let γ := Real.log b-Real.log a
  have ha : 0 < a := pos hl ht
  have hb : 0 < b := pos (hl.trans ht) hr
  have hab : a ≤ b := by unfold a b avg; linarith
  have hg : 0 ≤ γ := sub_nonneg.mpr (Real.log_le_log ha hab)
  have hu (z) (hz : z ∈ Icc l r) : trial l z a + trial z r b ≤ trial l t a + trial t r b :=
    (add_le_add (improves hl hz.1 ha) (improves (hl.trans hz.1) hz.2 hb)).trans (h z hz)
  have h1 : b-a-γ*(1/2+t) ≤ 0 := by
    rcases hr.eq_or_lt with he|he
    · have hh := Real.log_le_sub_one_of_pos (div_pos ha hb)
      rw [Real.log_div ha.ne' hb.ne'] at hh
      have hh' := mul_le_mul_of_nonneg_left hh hb.le
      rw [mul_sub _ (a/_) 1,mul_div_cancel₀ _ hb.ne'] at hh'
      rw [show 1/2+t = b by unfold b avg; linarith]
      unfold γ; linarith
    apply move_sign hg (sub_pos.mpr he)
    intro z hz hz'
    have H := hu (t+z) ⟨by linarith,by linarith⟩
    unfold trial avg at H
    unfold γ
    linarith
  have h2 : γ*(1/2+t)-(b-a) ≤ 0 := by
    rcases ht.eq_or_lt with he|he
    · have hh := Real.log_le_sub_one_of_pos (div_pos hb ha)
      rw [Real.log_div hb.ne' ha.ne'] at hh
      have hh' := mul_le_mul_of_nonneg_left hh ha.le
      rw [mul_sub _ (b/_) 1,mul_div_cancel₀ _ ha.ne'] at hh'
      rw [show 1/2+t = a by unfold a avg; linarith]
      unfold γ; linarith
    apply move_sign hg (sub_pos.mpr he)
    intro z hz hz'
    have H := hu (t-z) ⟨by linarith,by linarith⟩
    unfold trial avg at H
    unfold γ
    linarith
  rcases hab.eq_or_lt with he|he
  · unfold a b avg at *
    constructor <;> nlinarith
  have hγ : 0 < γ := sub_pos.mpr (Real.log_lt_log ha he)
  obtain ⟨hm,hn⟩ := log_bounds ha hab
  change 2*(b-a) ≤ (b+a)*γ at hm
  change 2*a*b*γ ≤ (b+a)*(b-a) at hn
  have ht1 : 2*(1/2+t) ≤ b+a := by apply le_of_mul_le_mul_right _ hγ; linarith
  have ht2 : 2*a*b ≤ (b+a)*(1/2+t) := by
    apply le_of_mul_le_mul_right _ hγ
    linarith [mul_le_mul_of_nonneg_left h1 (add_nonneg hb.le ha.le)]
  unfold a b avg at ht1 ht2
  unfold avg
  constructor <;> linarith


variable {j : ℕ} {L R : Fin (j+1) → ℝ}

structure Ok (L R : Fin (j+1) → ℝ) : Prop where
  first : L 0 = 0
  last : R (Fin.last j) = 1
  adj : Trade.Adj L R
  lo : ∀ i, 0 ≤ L i
  ord : ∀ i, L i ≤ R i
  hi : ∀ i, R i ≤ 1

def score (L R : Fin (j+1) → ℝ) := ∑ i, best (L i) (R i)

structure Optimal (L R : Fin (j+1) → ℝ)  : Prop extends Ok L R where
  max : ∀ {U V : Fin (j+1) → ℝ}, Ok U V → score U V ≤ score L R

theorem Ok.tel (h : Ok L R) (F : ℝ → ℝ) :
    ∑ i, (F (R i)-F (L i)) = F 1-F 0 := by
  rw [Finset.sum_sub_distrib,Fin.sum_univ_castSucc,Fin.sum_univ_succ (fun i => F (L i))]
  have ha : ∀ i : Fin j, L i.succ = R i.castSucc := h.adj
  simp_rw [h.first,h.last,ha]
  ring

theorem Ok.widths (h : Ok L R) : ∑ i, (R i-L i) = 1 := by
  simpa using h.tel id

theorem uniform (j : ℕ) :
    Ok (fun i : Fin (j+1) => (i.val:ℝ)/(j+1)) (fun i => (i.val+1:ℝ)/(j+1)) := by
  constructor
  · simp
  · simp [div_self (show (j:ℝ)+1 ≠ 0 by positivity)]
  · intro i; simp
  · intro i; positivity
  · intro i; gcongr; linarith
  · intro i
    apply div_le_one_of_le₀ _ (by positivity)
    exact_mod_cast i.isLt

theorem exists_optimal (j : ℕ) : ∃ L R : Fin (j+1) → ℝ, Optimal L R := by
  let S := {p : (Fin (j+1) → ℝ) × (Fin (j+1) → ℝ) | Ok p.1 p.2}
  have hS : IsClosed S := by
    have he : S = {p | p.1 0 = 0} ∩ {p | p.2 (Fin.last j) = 1} ∩
        (⋂ i : Fin j, {p | p.1 i.succ = p.2 i.castSucc}) ∩
        (⋂ i, {p | 0 ≤ p.1 i}) ∩ (⋂ i, {p | p.1 i ≤ p.2 i}) ∩
        (⋂ i, {p | p.2 i ≤ 1}) := by
      ext p
      simp only [S,mem_ofPred_eq,mem_inter_iff,mem_iInter]
      exact ⟨fun h => ⟨⟨⟨⟨⟨h.first,h.last⟩,h.adj⟩,h.lo⟩,h.ord⟩,h.hi⟩,
        fun ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ => ⟨a,b,c,d,e,f⟩⟩
    rw [he]
    repeat' first | apply IsClosed.inter | apply isClosed_iInter; intro i
    all_goals first | exact isClosed_eq (by fun_prop) (by fun_prop)
                    | exact isClosed_le (by fun_prop) (by fun_prop)
  have hc : IsCompact S := by
    refine (isCompact_Icc (a:=0) (b:=1)).of_isClosed_subset hS ?_
    intro p hp
    change Ok p.1 p.2 at hp
    exact ⟨⟨hp.lo,fun i => (hp.lo i).trans (hp.ord i)⟩,
      hp.hi |> fun h => ⟨fun i => (hp.ord i).trans (h i),h⟩⟩
  have hn : S.Nonempty := ⟨(_,_),uniform j⟩
  have hf : ContinuousOn (fun p => score p.1 p.2) S := by
    unfold score
    apply continuousOn_finsetSum
    intro i _
    have hg : Continuous (fun p : (Fin (j+1) → ℝ) × (Fin (j+1) → ℝ) =>
        avg (p.1 i) (p.2 i)) := by unfold avg; fun_prop
    have hu := hg.continuousOn.log (s:=S) (fun p hp =>
      (pos ((show Ok p.1 p.2 from hp).lo i) ((show Ok p.1 p.2 from hp).ord i)).ne')
    unfold best trial
    exact ContinuousOn.mul (by fun_prop) ((hg.continuousOn.mul hu).sub hg.continuousOn)
  obtain ⟨p,hp,hm⟩ := hc.exists_isMaxOn hn hf
  exact ⟨p.1,p.2,hp,fun {U V} h => hm (a:=(U,V)) h⟩

theorem Optimal.pair (h : Optimal L R) (i : Fin j) {z : ℝ}
    (hz : z ∈ Icc (L i.castSucc) (R i.succ)) :
    best (L i.castSucc) z + best z (R i.succ) ≤
      best (L i.castSucc) (R i.castSucc) + best (R i.castSucc) (R i.succ) := by
  let U := Function.update L i.succ z
  let V := Function.update R i.castSucc z
  have hz0 := (h.lo _).trans hz.1
  have hz1 := hz.2.trans (h.hi _)
  have hij : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  have hu : Ok U V := by
    constructor
    · unfold U; rw [Function.update_of_ne (Ne.symm (Fin.succ_ne_zero i)),h.first]
    · simpa [V,Ne.symm (Fin.castSucc_lt_last i).ne] using h.last
    · intro a
      by_cases e : a = i
      · subst a; simp [U,V]
      simp [U,V,Function.update_of_ne (show a.succ ≠ i.succ by simpa using e),
        Function.update_of_ne (show a.castSucc ≠ i.castSucc by simpa using e),h.adj a]
    · intro a; by_cases e : a = i.succ
      · simp [U,e,hz0]
      simpa [U,e] using h.lo a
    · intro a; by_cases e : a = i.succ
      · simpa [U,V,e,hij.symm] using hz.2
      by_cases f : a = i.castSucc
      · simpa [U,V,f,hij] using hz.1
      simpa [U,V,e,f] using h.ord a
    intro a; by_cases e : a = i.castSucc
    · simp [V,e,hz1]
    simpa [V,e] using h.hi a
  have hh := h.max hu
  unfold score at hh
  have hi : i.succ ∈ Finset.univ.erase i.castSucc := by simp [hij.symm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i.castSucc),← Finset.add_sum_erase _ _ hi,
    ← Finset.add_sum_erase _ (fun j => best (L j) (R j)) (Finset.mem_univ i.castSucc),
    ← Finset.add_sum_erase _ (fun j => best (L j) (R j)) hi] at hh
  have he : ∑ a ∈ (Finset.univ.erase i.castSucc).erase i.succ, best (U a) (V a) =
      ∑ a ∈ (Finset.univ.erase i.castSucc).erase i.succ, best (L a) (R a) := by
    apply Finset.sum_congr rfl
    intro a ha
    simp only [Finset.mem_erase] at ha
    simp [U,V,ha.1,ha.2.1]
  rw [he] at hh
  simp only [U,V,Function.update_self,Function.update_of_ne hij,Function.update_of_ne hij.symm,
    h.adj i] at hh
  linarith


def height (L R : Fin (j+1) → ℝ) (i : Fin (j+1)) := avg (L i) (R i)
def jump (L R : Fin (j+1) → ℝ) (i : Fin j) := height L R i.succ - height L R i.castSucc
def gamma (L R : Fin (j+1) → ℝ) (i : Fin j) :=
  Real.log (height L R i.succ) - Real.log (height L R i.castSucc)

theorem Ok.level (h : Ok L R) (i) :
    1/2 ≤ height L R i ∧ height L R i ≤ 3/2 := by
  unfold height avg
  constructor <;> linarith [h.lo i,h.ord i,h.hi i]

theorem Ok.increasing (h : Ok L R) (i : Fin j) : 0 ≤ gamma L R i := by
  unfold gamma
  apply sub_nonneg.mpr
  apply Real.log_le_log (pos (h.lo _) (h.ord _))
  unfold height avg
  linarith [h.adj i,h.ord i.castSucc,h.ord i.succ]

theorem Optimal.ratio (h : Optimal L R) (i u : Fin (j+1)) :
    R i-L i ≤ 3*(R u-L u) := by
  have hp (a) : 0 < height L R a := pos (h.lo a) (h.ord a)
  have step (a : Fin j) :
      R a.castSucc-L a.castSucc ≤ R a.succ-L a.succ ∧
      (R a.succ-L a.succ)*height L R a.castSucc ≤
        (R a.castSucc-L a.castSucc)*height L R a.succ := by
    unfold height
    rw [h.adj a]
    exact neighbouring (h.lo _) (h.ord _) ((h.adj a) ▸ h.ord a.succ) (fun _ hz => h.pair a hz)
  have hm : Monotone (fun a => R a-L a) :=
    Fin.monotone_iff_le_succ.mpr fun a => (step a).1
  have ha : Monotone (fun a => -((R a-L a)/height L R a)) :=
    Fin.monotone_iff_le_succ.mpr fun a => neg_le_neg
      ((div_le_div_iff₀ (hp _) (hp _)).mpr (step a).2)
  rcases le_total i u with hi|hi
  · have : R i-L i ≤ R u-L u := hm hi
    linarith [h.ord u]
  have hb := (div_le_div_iff₀ (hp i) (hp u)).mp (neg_le_neg_iff.mp (ha hi))
  linarith [mul_le_mul_of_nonneg_left (h.level u).1 (sub_nonneg.mpr (h.ord i)),
    mul_le_mul_of_nonneg_left (h.level i).2 (sub_nonneg.mpr (h.ord u))]

theorem Optimal.bounds (h : Optimal L R) (i : Fin (j+1)) :
    1/(3*((j+1:ℕ):ℝ)) ≤ R i-L i ∧ R i-L i ≤ 3/((j+1:ℕ):ℝ) := by
  have hl := Finset.sum_le_sum (s:=Finset.univ) (fun u _ => h.ratio u i)
  have hu := Finset.sum_le_sum (s:=Finset.univ) (fun u _ => h.ratio i u)
  rw [h.widths,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hl
  rw [← Finset.mul_sum,h.widths,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hu
  rw [div_le_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  constructor <;> linarith

theorem Optimal.total_gamma (h : Optimal L R) (hj : 6 ≤ j+1) :
    1/3 ≤ ∑ i, gamma L R i := by
  let F := fun i => Real.log (height L R i)
  have he := Fin.sum_univ_succ F
  rw [Fin.sum_univ_castSucc] at he
  have eq : ∑ i, gamma L R i = F (Fin.last j)-F 0 := by
    change (∑ i : Fin j, (F i.succ - F i.castSucc)) = _
    rw [Finset.sum_sub_distrib]
    linarith
  rw [eq]
  have hw (i) : R i-L i ≤ 1/2 := by
    refine (h.bounds i).2.trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith [show (6:ℝ) ≤ (j+1:ℕ) by exact_mod_cast hj]
  have ha : height L R 0 ≤ 3/4 := by unfold height avg; linarith [h.first,hw 0]
  have hb : 5/4 ≤ height L R (Fin.last j) := by
    unfold height avg; linarith [h.last,hw (Fin.last j)]
  have hp : 0 < height L R 0 := pos (h.lo _) (h.ord _)
  have hq : 0 < height L R (Fin.last j) := by linarith
  have hh := Real.log_le_sub_one_of_pos (div_pos hp hq)
  rw [Real.log_div hp.ne' hq.ne'] at hh
  have hd : height L R 0 / height L R (Fin.last j) ≤ 2/3 := by
    rw [div_le_iff₀ hq]; linarith
  unfold F
  linarith

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Grid
