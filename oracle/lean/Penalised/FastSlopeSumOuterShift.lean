module
public import Penalised.FastSlopeSumRunKeep
public import Penalised.FastShapeCore
import Mathlib.Tactic

/-! Fixed-anchor scan tests for tilted trials. The short surcharge is paid
exactly once in a marked move. Only the changes in the two long rewards
enter the tolerance. See oracle/notes/response-profile.md, Count tests and
the all-long comparison, and oracle/notes/rare-exterior.md, Test for marks
after accounting for the exterior. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumOuterShift
open Real Set ScanTest ShapeReplace SlopeSumTrial SlopeSumMarked SlopeSumOffer
open OracleCount.Penalised.Local (Path)

variable {n : ℕ} {Y : Fin n → ℝ} {D : Bins} {f : ℝ → ℝ} {H : ℝ × ℝ → ℝ}
  {w x r α γ p q v θ h L K A B t u t' u' δ ε η o y T a σ s C τ ρ U b d : ℝ}
  {S : Scores T} {i : Time T} {W : Path}

/-- Keep the proxy and all empty scores unchanged. -/
def shift (S : Scores T) (b : ℝ) : Scores T where
  proxy := S.proxy
  empty := S.empty
  marked j d := S.marked j d - b

theorem approx (ha : Approx S L x o ε W) (b : ℝ) :
    Approx (shift S b) L (x+b) o ε W := by
  refine ⟨ha.empty,fun j d hd => ?_⟩
  simp only [shift,ScanBlocks.threshold]
  convert ha.marked j d hd using 2
  unfold ScanBlocks.threshold
  ring

/-- Freeze the shifted level at any nearby deterministic value. This
allows one level for every reference height in the physical tile. -/
theorem approx_at (ha : Approx S L x o ε W) (hb : |x+b-a| ≤ η) :
    Approx (shift S b) L a o (ε+η) W := by
  have hs := approx ha b
  refine ⟨fun j => (hs.empty j).trans (le_add_of_nonneg_right ((abs_nonneg _).trans hb)),?_⟩
  intro j d hd
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hs.marked j d hd)
  unfold ScanBlocks.threshold at h₁ h₂ ⊢
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,(abs_le.mp hb).1,(abs_le.mp hb).2]

/-- Lowering the charge can only favour a selected mark. -/
theorem marked_le (hn : Near (shift S b) L ε ((shift S b).marked i d)) (ha : a ≤ b) :
    Near (shift S a) L ε ((shift S a).marked i d) := by
  constructor
  · intro j
    have := hn.empty j
    simp only [shift] at this ⊢
    linarith only [this,ha]
  intro j d' hd
  have := hn.marked j d' hd
  simp only [shift] at this ⊢
  linarith only [this]

/-- Raising the charge can only favour a selected empty cut. -/
theorem empty_le (hn : Near (shift S b) L ε ((shift S b).empty i)) (ha : b ≤ a) :
    Near (shift S a) L ε ((shift S a).empty i) := by
  refine ⟨hn.empty,fun j d hd => ?_⟩
  have := hn.marked j d hd
  simp only [shift] at this ⊢
  linarith only [this,ha]

private theorem sum (hw : 0 < w) (hc : ShapeSwap.Fits w A B t u)
    (hs : u ≠ t → H (t,u) = -q) (α p : ℝ) (Y : Fin n → ℝ) :
    ∑ e ∈ ShapeSwap.bins A B t u, marked α p Y H e =
      criterion α p Y (ShapeSwap.bins A B t u) + (H (A,t)+H (u,B)) -
        (if u = t then 0 else q) := by
  simp only [marked,Finset.sum_add_distrib,← criterion_sum,ShapeCore.same_bins,
    ShapeInterface.cells]
  have ha := sub_pos.mp (hw.trans_le hc.left)
  by_cases hu : u = t
  · subst u
    simp [ha.ne]
  have ht := sub_pos.mp (hw.trans_le (hc.middle.resolve_left hu))
  simp [ha.ne,(ha.trans ht).ne,ht.ne,hu,hs hu]
  ring

/-- Swap a physical cut, including the possible middle short, with both
old and new long rewards evaluated on the actual sample. -/
theorem swap (ht : Trial w x r δ (marked α p Y H) D)
    (hc : ShapeInterface.Cut D (h/L^6) A t u B) (hw : 0 < w) (hv : 0 < v)
    (hs : ∀ e : ℝ × ℝ, e.2-e.1 ≤ h/L^6 → H e = -q)
    (hnew : ShapeSwap.Fits w A B t' u') (hgap : u'-t' ≤ h/L^6)
    (hchange : H (A,t)+H (u,B) - (H (A,t')+H (u',B)) ≤ ε) :
    ShapeSwap.value α p v Y A B t' u' - (if u' = t' then 0 else q/v^α) ≤
      ShapeSwap.value α p v Y A B t u - (if u = t then 0 else q/v^α) + (δ+ε)/v^α := by
  have hfit : ShapeSwap.Fits w A B t u :=
    ⟨ht.feasible.2 _ hc.1,hc.2.2.2.2.imp_right (fun h => ht.feasible.2 _ h.1),
      ht.feasible.2 _ hc.2.1⟩
  have hsub : ShapeSwap.bins A B t u ⊆ D := ShapeCore.same_bins A t u B ▸ hc.subset
  have hswap := ht.patch hsub (hfit.feasible hw).1 (hnew.feasible hw)
    (ht.feasible.1.proper _ hc.1).1 (ht.feasible.1.proper _ hc.2.1).2.2
  rw [sum hw hnew (fun _ => hs _ hgap),sum hw hfit (fun hh => hs _ (hc.short hh).2)] at hswap
  have hu : criterion α p Y (ShapeSwap.bins A B t' u') - (if u' = t' then 0 else q) ≤
      criterion α p Y (ShapeSwap.bins A B t u) - (if u = t then 0 else q) + (δ+ε) := by
    linarith only [hswap,hchange]
  have hd := div_le_div_of_nonneg_right hu (rpow_pos_of_pos hv α).le
  rwa [add_div,sub_div,sub_div,hnew.rescale hw,hfit.rescale hw,ite_div,ite_div,zero_div] at hd

/-- The core enlarged on the right by the maximal short width. -/
def moves (y h o T L : ℝ) := Icc (y+h*o) (y+h*(o+T+1/L^6))

/-- One-sided change in the sum of the long rewards. -/
def Change (H : ℝ × ℝ → ℝ) (A t u B y h o T L ε : ℝ) :=
  ∀ l ∈ moves y h o T L, ∀ r ∈ moves y h o T L,
    H (A,t)+H (u,B) - (H (A,l)+H (r,B)) ≤ ε

theorem Change.of_bounds (hl : ∀ l ∈ moves y h o T L, |H (A,t)-H (A,l)| ≤ ε)
    (hr : ∀ r ∈ moves y h o T L, |H (u,B)-H (r,B)| ≤ ε) :
    Change H A t u B y h o T L (2*ε) := by
  intro l hl' r hr'
  linarith only [(abs_le.mp (hl l hl')).2,(abs_le.mp (hr r hr')).2]

theorem near (ht : Trial w x r δ (marked α p Y H) D)
    (hc : ShapeInterface.Cut D (h/L^6) A t u B) (hw : 0 < w) (hv : 0 < v)
    (hs : ∀ e : ℝ × ℝ, e.2-e.1 ≤ h/L^6 → H e = -q)
    (room : ShapeSwap.Room w A B y h o T L) (hch : Change H A t u B y h o T L ε)
    (C : ℝ) (P Q : Time T → ℝ) :
    Near (shift (ScanPower.scores α p v C A B Y (fun j => y+h*(o+j.val))
      (fun j d => y+h*(o+j.val+d)) P Q) (q/v^α)) L ((δ+ε)/v^α)
      (C + ShapeSwap.value α p v Y A B t u - (if u = t then 0 else q/v^α)) := by
  have hh := room.pos
  have hsmall : (0:ℝ) ≤ 1/L^6 := by positivity
  have hmem (j : Time T) : y+h*(o+j.val) ∈ moves y h o T L := by
    refine ⟨?_,?_⟩
    · linarith only [mul_nonneg hh.le j.property.1]
    linarith only [mul_le_mul_of_nonneg_left j.property.2 hh.le,mul_nonneg hh.le hsmall]
  have hleft (j : Time T) : w ≤ y+h*(o+j.val)-A :=
    room.left.trans (sub_le_sub (hmem j).1 le_rfl)
  constructor
  · intro j
    have hr : w ≤ B-(y+h*(o+j.val)) := room.right.trans (sub_le_sub le_rfl (hmem j).2)
    have hf : ShapeSwap.Fits w A B (y+h*(o+j.val)) (y+h*(o+j.val)) :=
      ⟨hleft j,.inl rfl,hr⟩
    have hi := swap ht hc hw hv hs hf (by rw [sub_self]; positivity)
      (hch _ (hmem j) _ (hmem j))
    rw [ite_eq_left rfl,sub_zero] at hi
    simp only [shift,← ShapeSwap.empty_eq]
    linarith only [hi]
  intro j d hd
  obtain ⟨hm,hr⟩ := room.middle j hd
  have hne := (sub_pos.mp (hw.trans_le hm)).ne'
  have hf : ShapeSwap.Fits w A B (y+h*(o+j.val)) (y+h*(o+j.val+d)) :=
    ⟨hleft j,.inr hm,hr⟩
  have hmem' : y+h*(o+j.val+d) ∈ moves y h o T L := by
    refine ⟨(hmem j).1.trans (le_of_lt (sub_pos.mp (hw.trans_le hm))),?_⟩
    linarith only [mul_le_mul_of_nonneg_left j.property.2 hh.le,
      mul_le_mul_of_nonneg_left hd.2 hh.le]
  have hgap : y+h*(o+j.val+d)-(y+h*(o+j.val)) ≤ h/L^6 :=
    (show y+h*(o+j.val+d)-(y+h*(o+j.val)) = h*d by ring).trans_le
      ((mul_le_mul_of_nonneg_left hd.2 hh.le).trans_eq (by ring))
  have hi := swap ht hc hw hv hs hf hgap (hch _ (hmem j) _ hmem')
  rw [ite_eq_right hne] at hi
  simp only [shift]
  rw [← ShapeSwap.marked_eq j d hne]
  linarith only [hi]

/-- The unshifted observed table at the two physical anchors. -/
def table (Y : Fin n → ℝ) (W : Path) (T α p v σ y h A B o a s L C : ℝ) :=
  ScanObserved.table Y W T α p v σ y h ((A-y)/h) ((B-y)/h) o a s L C

theorem core_near (ht : Trial w x r δ (marked α p Y H) D)
    (hc : ShapeInterface.Cut D (h/L^6) A t u B) (hw : 0 < w) (hv : 0 < v)
    (hs : ∀ e : ℝ × ℝ, e.2-e.1 ≤ h/L^6 → H e = -q)
    (room : ShapeSwap.Room w A B y h o T L) (hch : Change H A t u B y h o T L ε)
    (hpos : t = y+h*(o+i.val)) (hw' : w = h*ScanBlocks.width L)
    (W : Path) (σ a s C : ℝ) :
    let S := shift (table Y W T α p v σ y h A B o a s L C) (q/v^α)
    (u = t → Near S L ((δ+ε)/v^α) (S.empty i)) ∧
    (u ≠ t → (u-t)/h ∈ Icc (ScanBlocks.width L) (1/L^6) ∧
      Near S L ((δ+ε)/v^α) (S.marked i ((u-t)/h))) := by
  have hh := room.pos
  have hnear : Near (shift (table Y W T α p v σ y h A B o a s L C) (q/v^α)) L ((δ+ε)/v^α)
      (C + ShapeSwap.value α p v Y A B t u - (if u = t then 0 else q/v^α)) := by
    unfold table ScanObserved.table
    dsimp only
    rw [mul_div_cancel₀ _ hh.ne',mul_div_cancel₀ _ hh.ne',add_sub_cancel,add_sub_cancel]
    exact near ht hc hw hv hs room hch C _ _
  intro S
  constructor
  · intro he
    subst u
    have heq : S.empty i = C + ShapeSwap.value α p v Y A B t t := by
      simp only [S,shift,table,ScanObserved.table,ScanPower.scores,ShapeSwap.value,ite_true,
        hpos.symm,mul_div_cancel₀ _ hh.ne',add_sub_cancel,add_zero,add_assoc]
    rw [heq]
    simpa only [ite_true,sub_zero] using hnear
  intro hne
  have hmid := ht.feasible.2 _ (hc.short hne).1
  refine ⟨⟨(le_div_iff₀ hh).mpr (by linarith only [hw',hmid]),
    (div_le_iff₀ hh).mpr ((hc.short hne).2.trans_eq (by ring))⟩,?_⟩
  have hend : y+h*(o+(i.val+(u-t)/h)) = u := by
    rw [← add_assoc o,mul_add,mul_div_cancel₀ _ hh.ne']
    linarith only [hpos]
  have heq : S.marked i ((u-t)/h) = C + ShapeSwap.value α p v Y A B t u - q/v^α := by
    simp only [S,shift,table,ScanObserved.table,ScanPower.scores,ShapeSwap.value,
      ite_eq_right hne,hend,hpos.symm,mul_div_cancel₀ _ hh.ne',add_sub_cancel,add_assoc]
  rw [heq]
  simpa only [ite_eq_right hne] using hnear

/-- Scaled regularity gives room for every proposed mark and keeps both
anchors strictly above the short cutoff, including at the core edges. -/
theorem room (hg : ShapeAnchor.Regular ((A-y)/h) ((B-y)/h) τ ρ η)
    (hh : 0 < h) (hw' : w ≤ h*ScanBlocks.width L) (hmin : ScanBlocks.width L ≤ ρ/2)
    (ho : 0 ≤ o) (ht : o+T+1/L^6 ≤ τ) (hcut : 1/L^6 < ρ/2) :
    ShapeSwap.Room w A B y h o T L ∧
    ∀ l ∈ moves y h o T L, h/L^6 < l-A ∧ h/L^6 < B-l := by
  obtain ⟨_,_,ha,hb,hl,hr⟩ := hg.scaled hh (le_refl (ρ/2)) ho ht
  have hrm := ShapeSwap.Room.of_scaled hh hw' hmin hl hr y
  rw [ha,hb] at hrm
  refine ⟨hrm,fun l hx => ?_⟩
  have h₁ := mul_le_mul_of_nonneg_left hl hh.le
  have h₂ := mul_le_mul_of_nonneg_left hr hh.le
  rw [mul_add,mul_div_cancel₀ _ hh.ne'] at h₁
  rw [mul_div_cancel₀ _ hh.ne'] at h₂
  have h₃ : h/L^6 < h*(ρ/2) := by
    simpa only [mul_one_div] using mul_lt_mul_of_pos_left hcut hh
  constructor <;> linarith only [h₁,h₂,h₃,hx.1,hx.2]

/-- Fine comparison for either selected state. Each long reward may
change by ε, measured before rescaling by the reference height. -/
theorem fine
    (ht : Trial w x r δ (marked α p Y (reward γ f h L K θ q Y)) D)
    (hc : ShapeInterface.Cut D (h/L^6) A t u B) (hw : 0 < w) (hv : 0 < v)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hrm : ShapeSwap.Room w A B y h o T L)
    (hl : ∀ l ∈ moves y h o T L,
      |reward γ f h L K θ q Y (A,t) - reward γ f h L K θ q Y (A,l)| ≤ ε)
    (hr : ∀ l ∈ moves y h o T L,
      |reward γ f h L K θ q Y (u,B) - reward γ f h L K θ q Y (l,B)| ≤ ε)
    (hpos : t = y+h*(o+i.val)) (hw' : w = h*ScanBlocks.width L)
    (W : Path) (σ a s C : ℝ) :
    let S := shift (table Y W T α p v σ y h A B o a s L C) (q/v^α)
    (u = t → Near S L ((δ+2*ε)/v^α) (S.empty i)) ∧
    (u ≠ t → (u-t)/h ∈ Icc (ScanBlocks.width L) (1/L^6) ∧
      Near S L ((δ+2*ε)/v^α) (S.marked i ((u-t)/h))) :=
  core_near ht hc hw hv (fun _ h => (SlopeSumOffer.short hK hL γ f θ q Y h).1)
    hrm (Change.of_bounds hl hr) hpos hw' W σ a s C

/-- For a selected mark and a nonnegative surcharge use the smaller
shift at the height ceiling. This needs only the global cap on long
rewards. It works uniformly over the full surcharge window. -/
theorem upper
    (ht : Trial w x r δ (marked α p Y (reward γ f h L K θ q Y)) D)
    (hc : ShapeInterface.Cut D (h/L^6) A t u B) (hne : u ≠ t)
    (hw : 0 < w) (hv : 0 < v) (hu : v ≤ U) (ha : 0 ≤ α)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hθ : |θ| ≤ 1) (hq : 0 ≤ q)
    (hrm : ShapeSwap.Room w A B y h o T L)
    (hlong : ∀ l ∈ moves y h o T L, h/L^6 < l-A ∧ h/L^6 < B-l)
    (hpos : t = y+h*(o+i.val)) (hw' : w = h*ScanBlocks.width L)
    (W : Path) (σ a s C : ℝ) :
    let S := shift (table Y W T α p v σ y h A B o a s L C) (q/U^α)
    (u-t)/h ∈ Icc (ScanBlocks.width L) (1/L^6) ∧
      Near S L ((δ+4*K)/v^α) (S.marked i ((u-t)/h)) := by
  have hb (e : ℝ × ℝ) (he : h/L^6 < e.2-e.1) := SlopeSumOffer.long hK hθ γ f q Y he
  have hch : Change (reward γ f h L K θ q Y) A t u B y h o T L (4*K) := by
    intro l hl r hr
    linarith only [(abs_le.mp (hb (A,t) hc.2.2.1)).2,(abs_le.mp (hb (u,B) hc.2.2.2.1)).2,
      (abs_le.mp (hb (A,l) (hlong _ hl).1)).1,(abs_le.mp (hb (r,B) (hlong _ hr).2)).1]
  obtain ⟨hd,hn⟩ := (core_near ht hc hw hv
    (fun _ h => (SlopeSumOffer.short hK hL γ f θ q Y h).1)
    hrm hch hpos hw' W σ a s C).2 hne
  exact ⟨hd,marked_le hn (div_le_div_of_nonneg_left hq (rpow_pos_of_pos hv _)
    (rpow_le_rpow hv.le hu ha))⟩

end OracleCount.Penalised.Extreme.Fast.SlopeSumOuterShift
