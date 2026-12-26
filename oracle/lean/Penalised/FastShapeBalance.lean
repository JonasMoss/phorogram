module
public import Penalised.FastShapeBlock
import Mathlib.Tactic

/-! Two equal replacement bins locate a selected interface with or
without an intervening short bin. Only the four long-bin estimates and
the possible short-bin upper bound enter the comparison. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ShapeBalance

open Real Set ShapeReplace

variable {n : ℕ} {X : Fin n → ℝ} {D : Bins}
  {α z v a a₀ L h w d y R J M A B t u s r e : ℝ}

/-- The coefficient is uniform over the tile. The two positive lower
bounds are for the local slope parameter and for the long widths. -/
def coeff (a₀ d J M : ℝ) :=
  √(2*((72*J/a₀^2 + 3*M^2/4)/(3*d/2) + 1))

theorem coeff_nonneg (a₀ d J M : ℝ) : 0 ≤ coeff a₀ d J M := sqrt_nonneg _

private theorem tiny (hL : 1 ≤ L) (hl : 1 ≤ log L)
    (he : e ∈ Icc (0:ℝ) (1/L^6)) :
    e ≤ √(log L/L) ∧ e^2 ≤ √(log L/L) := by
  have hp := zero_lt_one.trans_le hL
  have hh : e ≤ 1/L := he.2.trans (one_div_le_one_div_of_le hp
    (by simpa only [pow_one] using pow_le_pow_right₀ hL (by decide : 1 ≤ 6)))
  have he1 : e ≤ 1 := hh.trans (div_le_self zero_le_one hL)
  have hs : e^2 ≤ e := by nlinarith [he.1]
  have hx : e ≤ √(log L/L) := by
    rw [le_sqrt he.1 (by positivity)]
    exact hs.trans (hh.trans (div_le_div_of_nonneg_right hl hp.le))
  exact ⟨hx,hs.trans hx⟩

theorem cubic_gap (hd : 0 < d) (hs : d ≤ s) (hr : d ≤ r)
    (he : 0 ≤ e) (hM : s+r+e ≤ M) :
    3*d/2*(s-r)^2 ≤ s^3+r^3-(s+r+e)^3/4 + 3*M^2*e/4 := by
  have hp : 0 ≤ s+r := by linarith
  have hh := ShapeUnequal.cube_bound hp (le_add_of_nonneg_right he) hM
    (show s+r+e-(s+r) ≤ e by linarith)
  have hx := mul_le_mul_of_nonneg_right (show 2*d ≤ s+r by linarith) (sq_nonneg (s-r))
  linarith only [hh,hx]

theorem quarter (hL : 1 ≤ L) (hl : 1 ≤ log L) (hd : 0 < d)
    (hs : d ≤ s) (hr : d ≤ r) (he : e ∈ Icc (0:ℝ) (1/L^6))
    (hM : s+r+e ≤ M) (ha : 0 < a₀) (ha' : a₀ ≤ a)
    (hJ : 0 ≤ J) (hc : a^2*L*(s^3+r^3-(s+r+e)^3/4) ≤ 72*J*√(L*log L)) :
    |s-r-e| ≤ coeff a₀ d J M * (log L/L)^(1/4:ℝ) := by
  have h₀ := zero_lt_one.trans_le hL
  have h₁ := zero_lt_one.trans_le hl
  have ha₁ := ha.trans_le ha'
  have hu : s^3+r^3-(s+r+e)^3/4 ≤ 72*J/a₀^2 * √(log L/L) := by
    apply le_of_mul_le_mul_left _ (show 0 < a^2*L by positivity)
    refine hc.trans ?_
    calc
      _ = a₀^2*L*(72*J/a₀^2*√(log L/L)) := by
        rw [show log L/L = L*log L/L^2 by field_simp,
          sqrt_div' _ (sq_nonneg L),sqrt_sq h₀.le]
        field_simp
      _ ≤ _ := by gcongr
  obtain ⟨he₁,he₂⟩ := tiny hL hl he
  have ht : (s-r)^2 ≤ (72*J/a₀^2+3*M^2/4)/(3*d/2)*√(log L/L) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [hu,cubic_gap hd hs hr he.1 hM,
      mul_le_mul_of_nonneg_left he₁ (sq_nonneg M)]
  apply le_of_sq_le_sq _ (by unfold coeff; positivity)
  rw [sq_abs,mul_pow,coeff,sq_sqrt (by positivity),
    ← rpow_mul_natCast (by positivity : 0 ≤ log L/L),
    show (1:ℝ)/4*↑(2:ℕ) = 1/2 by norm_num,← sqrt_eq_rpow]
  linarith only [ht,he₂,sq_nonneg (s-r+e)]


def Accurate (X : Fin n → ℝ) (α z v a L y h R l r : ℝ) :=
  |ShapeMerge.cost α z v X l r -
    a^2*L*ShapeLinear.profile ((l-y)/h) ((r-y)/h)| ≤ R

private theorem pair_card (hA : A < t) (htu : t ≤ u) :
    ( { (A,t), (u,B) } : Bins).card = 2 := by
  have hne : (A,t) ≠ (u,B) := fun h =>
    (hA.trans_le htu).ne (congrArg Prod.fst h)
  simp [hne]

private theorem original (hA : A < t) (hB : u < B) (htu : t ≤ u)
    (h₁ : (A,t) ∈ D) (h₂ : (u,B) ∈ D)
    (hmid : u = t ∨ ((t,u) ∈ D ∧ ShapeMerge.cost α z v X t u ≤ z+R)) :
    ∃ E : Bins, E ⊆ D ∧ Piece A B E ∧ {(A,t),(u,B)} ⊆ E ∧ E.card ≤ 3 ∧
      ∀ f ∈ E \ {(A,t),(u,B)}, ShapeMerge.cost α z v X f.1 f.2 ≤ z+R := by
  have hleft : Piece A t {(A,t)} := Patch.singleton hA trivial trivial
  have hright : Piece u B {(u,B)} := Patch.singleton hB trivial trivial
  rcases htu.eq_or_lt with rfl|hlt
  · refine ⟨{(A,t),(t,B)},Finset.insert_subset h₁ (Finset.singleton_subset_iff.mpr h₂),?_,
      Finset.Subset.rfl,?_,?_⟩
    · simpa only [Finset.singleton_union] using hleft.append hright hA.le hB.le
    · rw [pair_card hA le_rfl]; decide
    · simp
  obtain ⟨h₃,hcost⟩ := hmid.resolve_left hlt.ne'
  have hm : Piece t u {(t,u)} := Patch.singleton hlt trivial trivial
  have h := hleft.append (hm.append hright hlt.le hB.le) hA.le (hlt.trans hB).le
  simp only [Finset.singleton_union] at h
  refine ⟨_,Finset.insert_subset h₁ (Finset.insert_subset h₃
    (Finset.singleton_subset_iff.mpr h₂)),h,?_,?_,?_⟩
  · exact Finset.insert_subset (by simp) (Finset.singleton_subset_iff.mpr (by simp))
  · exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ
      (by rw [pair_card hlt le_rfl]))
  intro f hf
  have hh := (Finset.mem_sdiff.mp hf).2
  rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp hf).1 with rfl|hf
  · exact (hh (by simp)).elim
  rcases Finset.mem_insert.mp hf with rfl|hf
  · exact hcost
  exact (hh (Finset.mem_insert_of_mem hf)).elim

private theorem midpoint (hAB : A < B) (hw : w ≤ (B-A)/2)
    (hc : Accurate X α z v a L y h R A ((A+B)/2))
    (hd : Accurate X α z v a L y h R ((A+B)/2) B) :
    ∃ F : Bins, Feasible w A B F ∧ F.card = 2 ∧
      a^2*L*(((B-y)/h)^3/3-((A-y)/h)^3/3-((B-A)/h)^3/(12*2^2)) - 2*R ≤
        ∑ e ∈ F, ShapeMerge.cost α z v X e.1 e.2 := by
  let m := (A+B)/2
  have h₁ : A < m := by unfold m; linarith
  have h₂ : m < B := by unfold m; linarith
  have hp : Piece A m {(A,m)} := Patch.singleton h₁ trivial trivial
  have hq : Piece m B {(m,B)} := Patch.singleton h₂ trivial trivial
  let F : Bins := {(A,m),(m,B)}
  have hF : Piece A B F := by
    simpa only [Finset.singleton_union] using hp.append hq h₁.le h₂.le
  have hk : F.card = 2 := pair_card h₁ le_rfl
  have he : ∀ e ∈ F, e.2-e.1 = (B-A)/(↑(2:ℕ):ℝ) := by
    intro e he
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl <;> norm_num [m] <;> ring
  have ha : ∀ e ∈ F, Accurate X α z v a L y h R e.1 e.2 := by
    intro e he'
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at he'
    rcases he' with rfl|rfl
    exacts [hc,hd]
  refine ⟨F,⟨hF,fun e h' => ?_⟩,hk,?_⟩
  · rw [he e h']; norm_cast
  · simpa only [Nat.cast_ofNat] using ShapeEqual.sum_lower (by decide : 1 ≤ 2)
      hAB hF hk he ha


/-- The candidate uses exactly the midpoint, avoiding an assumption on
every possible interval with half of the total width. -/
theorem competition (hfit : NearMax w 1 (criterion α z X) D) (hv : 0 < v)
    (hh : 0 < h) (hL : 0 < L) (hw : w ≤ (B-A)/2)
    (h₁ : (A,t) ∈ D) (h₂ : (u,B) ∈ D) (htu : t ≤ u)
    (hmid : u = t ∨ ((t,u) ∈ D ∧ ShapeMerge.cost α z v X t u ≤ z+R))
    (hleft : Accurate X α z v a L y h R A t)
    (hright : Accurate X α z v a L y h R u B)
    (hc : Accurate X α z v a L y h R A ((A+B)/2))
    (hd : Accurate X α z v a L y h R ((A+B)/2) B) :
    a^2*L*(((t-A)/h)^3+((B-u)/h)^3-((B-A)/h)^3/4) ≤ 12*(5*R+1/v^α) := by
  have hA : A < t := (hfit.valid.1.proper _ h₁).2.1
  have hB : u < B := (hfit.valid.1.proper _ h₂).2.1
  have hAB := (hA.trans_le htu).trans hB
  obtain ⟨E,hsub,hE,hS,hs,htiny⟩ := original hA hB htu h₁ h₂ hmid
  obtain ⟨F,hF,hcard,hcand⟩ := midpoint hAB hw hc hd
  have hpatch := ShapePatch.replacement hfit hsub hE hF hv
  have hlong : ∀ e ∈ ({(A,t),(u,B)} : Bins), Accurate X α z v a L y h R e.1 e.2 := by
    intro e he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl
    exacts [hleft,hright]
  have hold := ShapeUnequal.upper hE hAB hS hh hL hlong htiny
  have hne : (A,t) ≠ (u,B) :=
    fun he => (hA.trans_le htu).ne (congrArg Prod.fst he)
  rw [pair_card hA htu,Finset.sum_insert (by simp [hne]),Finset.sum_singleton] at hold
  rw [hcard] at hpatch
  push_cast at hpatch hold
  have hR : 0 ≤ R := (abs_nonneg _).trans hleft
  have hk : (E.card:ℝ) ≤ 3 := by exact_mod_cast hs
  linarith only [hpatch,hold,hcand,mul_le_mul_of_nonneg_right hk hR]

/-- In local length units the marked or empty cut is within a fourth
root of the ratio log L/L of the midpoint, uniformly over its anchors. -/
theorem balance (hfit : NearMax w 1 (criterion α z X) D) (hv : 0 < v)
    (hh : 0 < h) (hL : 1 ≤ L) (hl : 1 ≤ log L)
    (ha : 0 < a₀) (ha' : a₀ ≤ a) (hd : 0 < d) (hw : w ≤ d*h)
    (h₁ : (A,t) ∈ D) (h₂ : (u,B) ∈ D)
    (hs : d ≤ (t-A)/h) (hr : d ≤ (B-u)/h) (he : (u-t)/h ∈ Icc 0 (1/L^6))
    (hM : (B-A)/h ≤ M) (hJ : 1/v^α ≤ J) (hR : R ≤ J*√(L*log L))
    (hmid : u = t ∨ ((t,u) ∈ D ∧ ShapeMerge.cost α z v X t u ≤ z+R))
    (hleft : Accurate X α z v a L y h R A t)
    (hright : Accurate X α z v a L y h R u B)
    (hc : Accurate X α z v a L y h R A ((A+B)/2))
    (hc' : Accurate X α z v a L y h R ((A+B)/2) B) :
    |(2*t-A-B)/h| ≤ coeff a₀ d J M * (log L/L)^(1/4:ℝ) := by
  have htu : t ≤ u := sub_nonneg.mp (by simpa using (le_div_iff₀ hh).mp he.1)
  have hw' : w ≤ (B-A)/2 := by
    linarith only [hw,htu,(le_div_iff₀ hh).mp hs,(le_div_iff₀ hh).mp hr]
  have hit := competition hfit hv hh (zero_lt_one.trans_le hL) hw' h₁ h₂ htu hmid
    hleft hright hc hc'
  have ht : (t-A)/h + (B-u)/h + (u-t)/h = (B-A)/h := by ring
  have hj := (one_div_pos.mpr (rpow_pos_of_pos hv α)).le.trans hJ
  have hu := mul_le_mul_of_nonneg_left (one_le_sqrt.mpr
    (one_le_mul_of_one_le_of_one_le hL hl)) hj
  rw [show (2*t-A-B)/h = (t-A)/h - (B-u)/h - (u-t)/h by ring]
  refine quarter hL hl hd hs hr he (ht.trans_le hM) ha ha' hj ?_
  rw [ht]
  linarith only [hu,hJ,hR,hit]


/-- Apply the window estimates directly. The width floor d also ensures
that both half-span replacements meet the long-bin cutoff. -/
theorem of_estimates {p q : ℝ} (est : ShapeBlock.Estimates X α z v p q y a h w L R)
    (hfit : NearMax w 1 (criterion α z X) D) (hv : 0 < v)
    (hh : 0 < h) (hL : 1 ≤ L) (hl : 1 ≤ log L)
    (ha : 0 < a₀) (ha' : a₀ ≤ a) (hd : 0 < d) (hw : w ≤ d*h) (hcut : h/L^6 ≤ d*h)
    (hA : p ≤ A) (hB : B ≤ q) (h₁ : (A,t) ∈ D) (h₂ : (u,B) ∈ D)
    (hs : d*h ≤ t-A) (hr : d*h ≤ B-u)
    (hmid : u = t ∨ ((t,u) ∈ D ∧ u-t ≤ h/L^6))
    (hM : (B-A)/h ≤ M) (hJ : 1/v^α ≤ J) (hR : R ≤ J*√(L*log L)) :
    |(2*t-A-B)/h| ≤ coeff a₀ d J M * (log L/L)^(1/4:ℝ) := by
  have ht : A < t := (hfit.valid.1.proper _ h₁).2.1
  have hu : u < B := (hfit.valid.1.proper _ h₂).2.1
  have htu : t ≤ u := hmid.elim (fun h => h.ge)
    (fun h => (hfit.valid.1.proper _ h.1).2.1.le)
  have h₃ : p ≤ t := hA.trans ht.le
  have h₄ : u ≤ q := hu.le.trans hB
  have he : u-t ≤ h/L^6 := hmid.elim (fun h => by rw [h,sub_self]; positivity) And.right
  have hsmall : (u-t)/h ∈ Icc 0 (1/L^6) := by
    refine ⟨div_nonneg (sub_nonneg.mpr htu) hh.le,(div_le_iff₀ hh).mpr ?_⟩
    exact he.trans_eq (by ring)
  have hx : d*h ≤ (A+B)/2-A := by linarith only [hs,hr,htu]
  have hy : d*h ≤ B-(A+B)/2 := by linarith only [hs,hr,htu]
  refine balance (y := y) hfit hv hh hL hl ha ha' hd hw h₁ h₂
    ((le_div_iff₀ hh).mpr hs) ((le_div_iff₀ hh).mpr hr)
    hsmall hM hJ hR ?_ ?_ ?_ ?_ ?_
  · exact hmid.imp_right fun h => ⟨h.1,est.tiny _ _ h₃ h₄ (hfit.valid.2 _ h.1) h.2⟩
  · exact est.long _ _ hA (htu.trans h₄) (hw.trans hs) (hcut.trans hs)
  · exact est.long _ _ (h₃.trans htu) hB (hw.trans hr) (hcut.trans hr)
  · exact est.long _ _ hA (by linarith) (hw.trans hx) (hcut.trans hx)
  · exact est.long _ _ (by linarith) hB (hw.trans hy) (hcut.trans hy)

end OracleCount.Penalised.Extreme.Fast.ShapeBalance
