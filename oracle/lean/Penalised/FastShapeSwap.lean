module
public import Penalised.FastShapePatch
import Mathlib.Tactic

/-! Replacing one empirical interface between two fixed outer endpoints.
Both the original and the proposed interface may have a short middle bin.
A local bound on the criterion improvement gives a scan comparison in the
rescaled units, with any fixed common exterior score. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ShapeSwap
open Set Real ShapeReplace ScanBlocks ScanTest ScanPower

variable {n : ℕ} {X : Fin n → ℝ} {D : Bins} {w α z δ v A B t u t' u' : ℝ}

/-- The physical patch for one interface. Coincident knots represent
an empty cut and contribute no middle bin. -/
def bins (A B t u : ℝ) : Bins :=
  if u = t then {(A,t)} ∪ {(u,B)} else {(A,t)} ∪ {(t,u)} ∪ {(u,B)}

def value (α z v : ℝ) (X : Fin n → ℝ) (A B t u : ℝ) :=
  actual α z v X A t + (if u = t then 0 else actual α z v X t u) + actual α z v X u B

structure Fits (w A B t u : ℝ) : Prop where
  left : w ≤ t-A
  middle : u = t ∨ w ≤ u-t
  right : w ≤ B-u

theorem selected (hd : Valid w D) (hl : (A,t) ∈ D) (hm : u = t ∨ (t,u) ∈ D)
    (hr : (u,B) ∈ D) : bins A B t u ⊆ D ∧ Fits w A B t u := by
  refine ⟨?_,hd.2 _ hl,hm.imp_right (hd.2 _),hd.2 _ hr⟩
  unfold bins
  split
  · exact Finset.union_subset (Finset.singleton_subset_iff.mpr hl)
      (Finset.singleton_subset_iff.mpr hr)
  rename_i hne
  exact Finset.union_subset (Finset.union_subset (Finset.singleton_subset_iff.mpr hl)
    (Finset.singleton_subset_iff.mpr (hm.resolve_left hne))) (Finset.singleton_subset_iff.mpr hr)

theorem Fits.feasible (h : Fits w A B t u) (hw : 0 < w) :
    Feasible w A B (bins A B t u) := by
  obtain ⟨hl,hm,hr⟩ := h
  have pl := Feasible.singleton hw hl
  have pr := Feasible.singleton hw hr
  unfold bins
  split
  · subst u
    exact pl.append pr (by linarith) (by linarith)
  rename_i hne
  have hd := hm.resolve_left hne
  have pm := Feasible.singleton hw hd
  exact (pl.append pm (by linarith) (by linarith)).append pr (by linarith) (by linarith)

theorem Fits.rescale (h : Fits w A B t u) (hw : 0 < w) (α z v : ℝ) (X : Fin n → ℝ) :
    criterion α z X (bins A B t u) / v^α = value α z v X A B t u := by
  obtain ⟨hl,hm,hr⟩ := h
  have pl := Feasible.singleton hw hl
  have pr := Feasible.singleton hw hr
  unfold bins value
  by_cases he : u = t
  · subst u
    rw [ite_eq_left rfl,ite_eq_left rfl,criterion_append pl.1 pr.1,add_div,add_zero]
    simp only [← sum_actual,Finset.sum_singleton]
  have hd := hm.resolve_left he
  have pm := Feasible.singleton hw hd
  have pq := pl.append pm (by linarith) (by linarith)
  rw [ite_eq_right he,ite_eq_right he,criterion_append pq.1 pr.1,criterion_append pl.1 pm.1,add_div,add_div]
  simp only [← sum_actual,Finset.sum_singleton]

/-- Local tolerance in the original criterion units. It need not coincide
with the tolerance of the fit on the whole sample. -/
structure Optimal (w δ α z : ℝ) (X : Fin n → ℝ) (A B t u : ℝ) : Prop where
  fits : Fits w A B t u
  bound : ∀ F : Bins, Feasible w A B F →
    criterion α z X F ≤ criterion α z X (bins A B t u) + δ

theorem of_fit (hfit : NearMax w δ (criterion α z X) D) (hw : 0 < w)
    (hl : (A,t) ∈ D) (hm : u = t ∨ (t,u) ∈ D) (hr : (u,B) ∈ D) :
    Optimal w δ α z X A B t u := by
  obtain ⟨hsub,h⟩ := selected hfit.valid hl hm hr
  exact ⟨h, fun _ hF => local_bound hfit hsub (h.feasible hw).1 hF⟩

theorem Optimal.swap (h : Optimal w δ α z X A B t u) (hw : 0 < w) (hv : 0 < v)
    (hc : Fits w A B t' u') :
    value α z v X A B t' u' ≤ value α z v X A B t u + δ/v^α := by
  have hb := div_le_div_of_nonneg_right (h.bound _ (hc.feasible hw)) (rpow_pos_of_pos hv α).le
  rwa [add_div,hc.rescale hw,h.fits.rescale hw] at hb

theorem swap (hfit : NearMax w δ (criterion α z X) D) (hw : 0 < w) (hv : 0 < v)
    (hl : (A,t) ∈ D) (hm : u = t ∨ (t,u) ∈ D) (hr : (u,B) ∈ D)
    (hl' : w ≤ t'-A) (hm' : u' = t' ∨ w ≤ u'-t') (hr' : w ≤ B-u') :
    value α z v X A B t' u' ≤ value α z v X A B t u + δ/v^α :=
  (of_fit hfit hw hl hm hr).swap hw hv ⟨hl',hm',hr'⟩

variable {T L y h o C : ℝ} {s P Q : Time T → ℝ} {e : Time T → ℝ → ℝ}

theorem empty_eq (j : Time T) :
    C + value α z v X A B (s j) (s j) = (scores α z v C A B X s e P Q).empty j := by
  simp [value,scores,add_assoc]

theorem marked_eq (j : Time T) (d : ℝ) (hne : e j d ≠ s j) :
    C + value α z v X A B (s j) (e j d) = (scores α z v C A B X s e P Q).marked j d := by
  simp only [value,ite_eq_right hne,scores,add_assoc]

/-- Arbitrary physical candidate maps, scores of the exterior, and
proxy increments. No assumptions on the proxy's accuracy enter here. -/
theorem Optimal.near (H : Optimal w δ α z X A B t u) (hw : 0 < w) (hv : 0 < v)
    (hl : ∀ j, w ≤ s j-A) (hr : ∀ j, w ≤ B-s j)
    (hm : ∀ j, ∀ d ∈ Icc (width L) (1/L^6), w ≤ e j d-s j ∧ w ≤ B-e j d)
    (C : ℝ) (P Q : Time T → ℝ) :
    Near (scores α z v C A B X s e P Q) L (δ/v^α) (C + value α z v X A B t u) := by
  constructor
  · intro j
    have ha := H.swap hw hv (show Fits w A B (s j) (s j) from ⟨hl j,.inl rfl,hr j⟩)
    rw [← empty_eq,add_assoc]
    exact add_le_add_right ha C
  intro j d hd
  obtain ⟨hmid,hend⟩ := hm j d hd
  have ha := H.swap hw hv
    (show Fits w A B (s j) (e j d) from ⟨hl j,.inr hmid,hend⟩)
  rw [← marked_eq j d (sub_pos.mp (hw.trans_le hmid)).ne',add_assoc]
  exact add_le_add_right ha C

/-- Space at both ends of the core for every tested replacement,
including a maximal short starting at the last possible time. -/
structure Room (w A B y h o T L : ℝ) : Prop where
  pos : 0 < h
  min : w ≤ h*width L
  left : w ≤ y+h*o-A
  right : w ≤ B-(y+h*(o+T+1/L^6))

theorem Room.of_scaled {r : ℝ} (hh : 0 < h) (hw : w ≤ h*width L)
    (hq : width L ≤ r) (hA : A+r ≤ o) (hB : o+T+1/L^6+r ≤ B) (y : ℝ) :
    Room w (y+h*A) (y+h*B) y h o T L := by
  have ht := hw.trans (mul_le_mul_of_nonneg_left hq hh.le)
  refine ⟨hh,hw,?_,?_⟩
  · linarith only [ht,mul_le_mul_of_nonneg_left hA hh.le]
  linarith only [ht,mul_le_mul_of_nonneg_left hB hh.le]

theorem Room.middle (H : Room w A B y h o T L) (j : Time T)
    {d : ℝ} (hd : d ∈ Icc (width L) (1/L^6)) :
    w ≤ y+h*(o+j.val+d)-(y+h*(o+j.val)) ∧ w ≤ B-(y+h*(o+j.val+d)) := by
  constructor
  · exact (H.min.trans (mul_le_mul_of_nonneg_left hd.1 H.pos.le)).trans_eq (by ring)
  have hk : o+j.val+d ≤ o+T+1/L^6 := by linarith only [hd.2,j.property.2]
  linarith only [H.right,mul_le_mul_of_nonneg_left hk H.pos.le]

/-- The physical coordinates and endpoint maps agree definitionally
with the ones in the observed power-score table. -/
theorem Optimal.interface (H : Optimal w δ α z X A B t u) (hw : 0 < w) (hv : 0 < v)
    (room : Room w A B y h o T L) (C : ℝ) (P Q : Time T → ℝ) :
    Near (scores α z v C A B X (fun j => y+h*(o+j.val))
      (fun j d => y+h*(o+j.val+d)) P Q) L (δ/v^α) (C + value α z v X A B t u) := by
  refine H.near hw hv ?_ ?_ (fun j _ hd => room.middle j hd) C P Q
  · intro j
    linarith only [room.left,mul_nonneg room.pos.le j.property.1]
  intro j
  have hk : o+j.val ≤ o+T+1/L^6 := by
    linarith only [j.property.2,show (0:ℝ) ≤ 1/L^6 by positivity]
  linarith only [room.right,mul_le_mul_of_nonneg_left hk room.pos.le]

theorem interface (hfit : NearMax w δ (criterion α z X) D) (hw : 0 < w) (hv : 0 < v)
    (hl : (A,t) ∈ D) (hm : u = t ∨ (t,u) ∈ D) (hr : (u,B) ∈ D)
    (room : Room w A B y h o T L) (C : ℝ) (P Q : Time T → ℝ) :
    Near (scores α z v C A B X (fun j => y+h*(o+j.val))
      (fun j d => y+h*(o+j.val+d)) P Q) L (δ/v^α) (C + value α z v X A B t u) :=
  (of_fit hfit hw hl hm hr).interface hw hv room C P Q

/-- Direct input for the empty-cut scan test. -/
theorem interface_empty (j : Time T)
    (H : Optimal w δ α z X A B (y+h*(o+j.val)) (y+h*(o+j.val)))
    (hw : 0 < w) (hv : 0 < v) (room : Room w A B y h o T L)
    (C : ℝ) (P Q : Time T → ℝ) :
    let S := scores α z v C A B X (fun i => y+h*(o+i.val))
      (fun i d => y+h*(o+i.val+d)) P Q
    Near S L (δ/v^α) (S.empty j) := by
  dsimp only
  rw [← empty_eq]
  exact H.interface hw hv room C P Q

/-- Direct input for the marked-cut scan test. -/
theorem interface_marked (j : Time T) {d : ℝ} (hd : d ∈ Icc (width L) (1/L^6))
    (H : Optimal w δ α z X A B (y+h*(o+j.val)) (y+h*(o+j.val+d)))
    (hw : 0 < w) (hv : 0 < v) (room : Room w A B y h o T L)
    (C : ℝ) (P Q : Time T → ℝ) :
    let S := scores α z v C A B X (fun i => y+h*(o+i.val))
      (fun i d => y+h*(o+i.val+d)) P Q
    Near S L (δ/v^α) (S.marked j d) := by
  dsimp only
  have hne := (sub_pos.mp (hw.trans_le (room.middle j hd).1)).ne'
  rw [← marked_eq j d hne]
  exact H.interface hw hv room C P Q

/-- Failure of the scan comparison at a tighter local tolerance gives
a profitable replacement in the units of the global criterion. The
witness has the form needed for counting improvements on disjoint patches. -/
theorem improvement (H : Fits w A B t u) (hw : 0 < w) (hv : 0 < v)
    (room : Room w A B y h o T L)
    (bad : ¬ Near (scores α z v C A B X (fun j => y+h*(o+j.val))
      (fun j d => y+h*(o+j.val+d)) P Q) L (δ/v^α) (C + value α z v X A B t u)) :
    ∃ F : Bins, Feasible w A B F ∧
      criterion α z X (bins A B t u) + δ < criterion α z X F := by
  by_contra! hn
  exact bad ((Optimal.mk H hn).interface hw hv room C P Q)

end OracleCount.Penalised.Extreme.Fast.ShapeSwap
