module

public import GridH1.EdgeOccupation
public import GridH1.CrossPack

/-! Charging successive robust crossings to auxiliary sites near the fitted line. -/
open Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open GridMiddle SharpRisk
variable {n G H K : ℕ} {X : Fin n → ℝ} {P : Bins} {f g : ℝ → ℝ}
  {l r u v m M a w A B lo hi η β R : ℝ} {O : Set ℝ}

def edgeHitsRadius (X : Fin n → ℝ) (H : ℕ) (l r w h : ℝ) :=
  (Finset.range (H+1)).filter fun i : ℕ =>
    let t := (i:ℝ)/H
    t ∈ Icc l r ∧ (|t-l| ≤ w ∨ |t-r| ≤ w) ∧
      |(n:ℝ)*(fittedCDF X l r t - leftCDF X t)| ≤ h

theorem edgeHitsRadius_card {h : ℝ} (hA : 0 < A) (hl : A ≤ l) (hr : r ≤ B)
    (hlr : l < r) (h₁ : OnGrid G l) (h₂ : OnGrid G r)
    (hn : 0 < n) (hg : 0 < G) (hx : Reg f X) (hc : Counted f H X)
    (bound : ∀ a ≤ G, ∀ b ≤ G, ∀ p ≤ n, ∀ q ≤ n,
        hitTotal (window G H a w) (clockProbe (spotClock f A B H) h
          (edgeLine G H a b p q)) (times f X) ≤ K) :
    (edgeHitsRadius X H l r w h).card ≤ 2*K := by
  obtain ⟨a,ha,rfl⟩ := h₁
  obtain ⟨b,hb,rfl⟩ := h₂
  have hab : a ≤ b := by
    by_contra! h
    exact hlr.not_ge (div_le_div_of_nonneg_right (by exact_mod_cast h.le) (by positivity))
  let S (x y : ℕ) := (window G H x w).filter fun i => times f X ∈
    clockProbe (spotClock f A B H) h (edgeLine G H x y (gridCum X G x) (gridCum X G y)) i
  have hs (x y : ℕ) (h₁ : x ≤ G) (h₂ : y ≤ G) : (S x y).card ≤ K :=
    bound x h₁ y h₂ _ (gridCum_le _ _ _) _ (gridCum_le _ _ _)
  refine (Finset.card_le_card (t := S a b ∪ S b a) ?_).trans
    ((Finset.card_union_le _ _).trans (by rw [two_mul]; exact Nat.add_le_add (hs a b ha hb) (hs b a hb ha)))
  intro i hi
  obtain ⟨hi,hmem,he,hz⟩ := Finset.mem_filter.mp hi
  have eq : countIn (dirCell (spotClock f A B H) true 0 0 i) (times f X) = gridCum X H i := by
    have e := hc 0 i (Nat.zero_le _)
    rw [gridCum_zero hx.mem,zero_add] at e
    have e0 : spotClock f A B H 0 = gridTime f H 0 := by
      simp [spotClock,gridTime,spotTime,hA.le,prim_zero]
    simpa only [dirCell,ite_true,zero_add,e0,spotClock_eq hA
      (show (i:ℝ)/H ∈ Icc A B from ⟨hl.trans hmem.1,hmem.2.trans hr⟩)] using e
  have line : (n:ℝ)*fittedCDF X ((a:ℝ)/G) ((b:ℝ)/G) ((i:ℝ)/H) =
      edgeLine G H a b (gridCum X G a) (gridCum X G b) i := by
    rw [fittedCDF,sampleHeight,leftCDF_gridCum,grid_mass X hab,edgeLine]
    have := sub_pos.mpr hlr
    field_simp
  rw [mul_sub,line,leftCDF_gridCum,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),abs_sub_comm] at hz
  have rev : edgeLine G H b a (gridCum X G b) (gridCum X G a) i =
      edgeLine G H a b (gridCum X G a) (gridCum X G b) i := by
    unfold edgeLine
    rw [← neg_sub ((gridCum X G b:ℝ)) _,← neg_sub ((b:ℝ)/G) ((a:ℝ)/G),neg_div_neg_eq]
    linear_combination (norm := ring) -mul_div_cancel₀ ((gridCum X G b:ℝ)-gridCum X G a) (sub_pos.mpr hlr).ne'
  apply Finset.mem_union.mpr
  rcases he with h|h
  · left; apply Finset.mem_filter.mpr; refine ⟨Finset.mem_filter.mpr ⟨hi,h⟩,?_⟩
    simp only [clockProbe,mem_ofPred_eq,eq]; exact hz
  · right; apply Finset.mem_filter.mpr; refine ⟨Finset.mem_filter.mpr ⟨hi,h⟩,?_⟩
    simp only [clockProbe,mem_ofPred_eq,eq,rev]; exact hz

def edgeHits (X : Fin n → ℝ) (H : ℕ) (l r w : ℝ) :=
  edgeHitsRadius X H l r w 1

theorem edgeHits_card (hA : 0 < A) (hl : A ≤ l) (hr : r ≤ B)
    (hlr : l < r) (h₁ : OnGrid G l) (h₂ : OnGrid G r)
    (hn : 0 < n) (hg : 0 < G) (hx : Reg f X) (hc : Counted f H X)
    (bound : ∀ a ≤ G, ∀ b ≤ G, ∀ p ≤ n, ∀ q ≤ n,
        hitTotal (window G H a w) (clockProbe (spotClock f A B H) 1
          (edgeLine G H a b p q)) (times f X) ≤ K) :
    (edgeHits X H l r w).card ≤ 2*K :=
  edgeHitsRadius_card hA hl hr hlr h₁ h₂ hn hg hx hc bound

def edgeRank (X : Fin n → ℝ) (H : ℕ) (l r w x : ℝ) :=
  ((edgeHits X H l r w).filter fun i : ℕ => (i:ℝ)/H < x).card +
    (if x-l < w then 0 else 1) + (if r-x < w then 1 else 0)

theorem rank_lt (hH : 0 < H) (hM : 0 < M) (mesh : 8*M*(3/H) ≤ m)
    (small : (n:ℝ)*(2*M*(3/H)) ≤ 1) (hh : sampleHeight X l r ≤ M)
    (h0 : 0 ≤ l) (h1 : r ≤ 1) (hu : l ≤ u) (hv : v ≤ r) (huv : u < v)
    (cu : RobustCrossing X l r m u) (cv : RobustCrossing X l r m v)
    (edge : u-l < w ∨ r-v < w) :
    edgeRank X H l r w u < edgeRank X H l r w v := by
  let T (x : ℝ) := (edgeHits X H l r w).filter fun i : ℕ => (i:ℝ)/H < x
  have sub : T u ⊆ T v := fun i hi => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2.trans huv⟩
  have strict (both : v-l < w ∨ r-u < w) : (T u).card < (T v).card := by
    let z := fun t => fittedCDF X l r t - leftCDF X t
    have inc (s t : ℝ) (hst : s ≤ t) :
        fittedCDF X l r t - fittedCDF X l r s ≤ M*(t-s) := by
      unfold fittedCDF
      linarith [mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hst)]
    obtain ⟨t,⟨i,hi,rfl⟩,hut,htv,-,-,hz,hz'⟩ := exists_grid_crossing
      (z := fun x => z x/M) (m := m/M) hH (h0.trans hu) huv (hv.trans h1)
      le_rfl ((le_div_iff₀ hM).mpr (by linarith [show 0 < M*(3/H) by positivity]))
      (fun x hx => by
        rw [← neg_div, div_le_iff₀ hM, add_mul, div_mul_cancel₀ _ hM.ne']
        unfold z
        linarith [inc _ _ hx.le, rightCDF_le_leftCDF X hx, cu.2,mul_pos hM (sub_pos.mpr hx)])
      ((div_le_div_iff_of_pos_right hM).mpr cv.1)
      (fun x y hxy => by
        rw [← sub_div, div_le_iff₀ hM]
        unfold z
        linarith [inc _ _ hxy,leftCDF_mono X hxy,mul_nonneg hM.le (sub_nonneg.mpr hxy)])
    rw [le_div_iff₀ hM] at hz
    rw [div_le_iff₀ hM] at hz'
    have hz0 : 0 ≤ z ((i:ℝ)/H) := le_trans (by positivity) hz
    apply Finset.card_lt_card
    refine ⟨sub,fun bad => ?_⟩
    have hit : i ∈ T v := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        ⟨hu.trans hut.le,htv.le.trans hv⟩,?_,?_⟩,htv⟩
      · rcases both with h|h
        · left; rw [abs_of_nonneg (by linarith)]; linarith
        · right; rw [abs_of_nonpos (by linarith)]; linarith
      · change |(n:ℝ)*z _| ≤ 1
        rw [abs_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_left (by linarith : z ((i:ℝ)/H) ≤ 2*M*(3/H))
          (Nat.cast_nonneg n)).trans small
    exact hut.not_ge (Finset.mem_filter.mp (bad hit)).2.le
  have hle := Finset.card_le_card sub
  unfold edgeRank
  change (T u).card + _ + _ < (T v).card + _ + _
  grind

/-- Restrict the charge to any selected bins, keeping the original assignment
of crossings to bins. This permits a second width on the complement. -/
theorem edge_pack_on {U : Finset ℝ} {k : ℝ → ℝ × ℝ} (S : Bins)
    (hU : ∀ x ∈ U, MarkedCross f X P G A B lo η β O x)
    (hk : ∀ x ∈ U, k x ∈ P ∧ A ≤ (k x).1 ∧ (k x).2 ≤ B ∧
      (n:ℝ)*binLossOf f X (k x).1 (k x).2 ≤ lo*η^2 ∧
      x ∈ Ico (k x).1 (k x).2 ∧ RobustCrossing X (k x).1 (k x).2 (β/n) x)
    (fit : GridFit f X G P) (hf : Dens f g) (s : Spot f lo hi A B)
    (hc : Calm g a A B O) (ha : a ≠ 0) (hn : 0 < n) (hg : 0 < G)
    (hb : 0 < β) (hM : 2*hi + 4*(lo*η^2)/β ≤ M) (hw : 0 < w)
    (mesh : 8*M*(3/G) ≤ β/n) (size : ∀ e ∈ S, A ≤ e.1 → e.2 ≤ B → 2*w < e.2-e.1 →
      2*M*(3/G) ≤ |a| * max (w^2) (w*(e.2-e.1)/2)/4)
    (hH : 0 < H) (aux : 8*M*(3/H) ≤ β/n) (small : (n:ℝ)*(2*M*(3/H)) ≤ 1)
    (hA : 0 < A) (hx : Reg f X) (hcount : Counted f H X)
    (bound : ∀ a ≤ G, ∀ b ≤ G, ∀ p ≤ n, ∀ q ≤ n,
        hitTotal (window G H a w) (clockProbe (spotClock f A B H) 1
          (edgeLine G H a b p q)) (times f X) ≤ K) :
    (U.filter fun x => k x ∈ S).card ≤ S.card * (2*K+3) := by
  have hlo := s.pos
  have hhi := s.hi_pos
  have hm : 0 < M := lt_of_lt_of_le (by positivity) hM
  rw [← Finset.card_range (2*K+3),← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun t => (k t,edgeRank X H (k t).1 (k t).2 w t))
  · intro t ht
    obtain ⟨ht,htS⟩ := Finset.mem_filter.mp ht
    obtain ⟨he,hl,hrr,_⟩ := hk t ht
    refine Finset.mem_product.mpr ⟨htS,
      Finset.mem_range.mpr ?_⟩
    have hc := edgeHits_card hA hl hrr (fit.1.proper _ he).2.1 (fit.1.knots _ he).1
      (fit.1.knots _ he).2 hn hg hx hcount bound
    dsimp only [edgeRank]
    have hle := (Finset.card_filter_le (edgeHits X H (k t).1 (k t).2 w)
      (fun i : ℕ => (i:ℝ)/H < t)).trans hc
    split_ifs <;> omega
  · have ne (x y) (hx : x ∈ U.filter fun z => k z ∈ S)
        (hy : y ∈ U.filter fun z => k z ∈ S) (hlt : x < y) (he : k x = k y) :
        edgeRank X H (k x).1 (k x).2 w x ≠ edgeRank X H (k y).1 (k y).2 w y := by
      obtain ⟨hx,hxS⟩ := Finset.mem_filter.mp hx
      have hy := (Finset.mem_filter.mp hy).1
      obtain ⟨he1,e2,e3,e4,e5,e6⟩ := hk x hx
      obtain ⟨-, -, -, -, f5, f6⟩ := hk y hy
      rw [← he] at f5 f6 ⊢
      have hlr := (fit.1.proper _ he1).2.1
      have hh := (s.height hf.cont hn hb e2 hlr e3 e4 e6 e5.1 e5.2.le).trans hM
      have h2 : x-(k x).1 < w ∨ (k x).2-y < w := by
        by_cases hd : 2*w < (k x).2-(k x).1
        · exact (pair_bound_adaptive fit he1 hf hc ha hg hm hw mesh (size _ hxS e2 e3 hd) hh
            e2 e3 e5.1 f5.2.le hlt (hU x hx).1 e6 f6).2
        · by_contra! h
          linarith [h.1,h.2]
      exact (rank_lt hH hm aux small hh (fit.1.proper _ he1).1 (fit.1.proper _ he1).2.2
        e5.1 f5.2.le hlt e6 f6 h2).ne
    intro x hx y hy he
    obtain ⟨e,h⟩ := Prod.mk.inj he
    exact le_antisymm (le_of_not_gt (fun h' => ne y x hy hx h' e.symm h.symm))
      (le_of_not_gt (fun h' => ne x y hx hy h' e h))

theorem RobustSupply.edge_pack (supply : RobustSupply f X P G A B lo η β R O)
    (fit : GridFit f X G P) (hf : Dens f g) (s : Spot f lo hi A B)
    (hc : Calm g a A B O) (ha : a ≠ 0) (hn : 0 < n) (hg : 0 < G)
    (hb : 0 < β) (hM : 2*hi + 4*(lo*η^2)/β ≤ M) (hw : 0 < w)
    (mesh : 8*M*(3/G) ≤ β/n) (size : ∀ e ∈ P, A ≤ e.1 → e.2 ≤ B → 2*w < e.2-e.1 →
      2*M*(3/G) ≤ |a| * max (w^2) (w*(e.2-e.1)/2)/4)
    (hH : 0 < H) (aux : 8*M*(3/H) ≤ β/n) (small : (n:ℝ)*(2*M*(3/H)) ≤ 1)
    (hA : 0 < A) (hx : Reg f X) (hcount : Counted f H X)
    (bound : ∀ a ≤ G, ∀ b ≤ G, ∀ p ≤ n, ∀ q ≤ n,
        hitTotal (window G H a w) (clockProbe (spotClock f A B H) 1
          (edgeLine G H a b p q)) (times f X) ≤ K) :
    R ≤ (occupied X P:ℝ) * ((2*K+3:ℕ):ℝ) := by
  obtain ⟨U,hcard,hU⟩ := supply
  choose! k hk using fun x hx => (hU x hx).2
  let S := P.filter fun e => 0 < sampleMass X e.1 e.2
  have h := edge_pack_on S hU hk fit hf s hc ha hn hg hb hM hw mesh
    (fun e he => size e (Finset.mem_filter.mp he).1) hH aux small hA hx hcount bound
  rw [Finset.filter_true_of_mem] at h
  · exact hcard.trans (by rw [← Nat.cast_mul]; exact Nat.cast_le.mpr h)
  intro x hx
  obtain ⟨he,_,_,_,hmem,hr⟩ := hk x hx
  exact Finset.mem_filter.mpr ⟨he,hr.occupied_bin (by positivity) (fit.1.proper _ he).2.1 hmem.1⟩

end OracleCount.GridH1
