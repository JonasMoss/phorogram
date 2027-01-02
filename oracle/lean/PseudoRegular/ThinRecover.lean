module

public import PseudoRegular.ThinDecompose
public import PseudoRegular.ThinCut
import Mathlib.Tactic

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Pointwise
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

open AlmostSure
variable {Z : Set ℝ} {x y z d c s ε : ℝ} {r : Bool} {n : ℕ} {B : Bins}

theorem ThinStride.grid (h : ThinStride r Z x y d) (hd : 0 < d) :
    ∃ n : ℕ, y = x + n*d ∧ ∀ i : ℕ, i ≤ n → x + i*d ∈ Z := by
  have hu : ∃ n : ℕ, y ≤ x + n*d := by
    obtain ⟨n,hn⟩ := exists_nat_gt ((y-x)/d)
    exact ⟨n,by linarith [(div_lt_iff₀ hd).mp hn]⟩
  let n := Nat.find hu
  have h1 : y ≤ x + n*d := Nat.find_spec hu
  have h2 (i : ℕ) (hi : i < n) : x + (i+1:ℝ)*d ∈ Z ∧ x + (i+1:ℝ)*d ≤ y :=
    h.next i (lt_of_not_ge (Nat.find_min hu hi))
  have h3 (i : ℕ) (hi : i ≤ n) : x + i*d ∈ Z ∧ x + i*d ≤ y := by
    cases i with
    | zero => simpa using And.intro h.left h.le
    | succ i => simpa only [Nat.cast_succ] using h2 i hi
  exact ⟨n,le_antisymm h1 (h3 n le_rfl).2,fun i hi => (h3 i hi).1⟩

theorem thin_regular (hd : 0 < d) (he : y = x + n*d) (hk : ∀ i : ℕ, i ≤ n → x+i*d ∈ Z) :
    ∃ B, PartOn x y B ∧ KnotsIn B Z ∧ B.card = n ∧ runs B ≤ 1 ∧
      thinCubes B = (y-x)*d^2/12 := by
  let e := fun i : ℕ => (x+i*d,x+(i+1:ℝ)*d)
  let B := (Finset.range n).image e
  have hinj : Function.Injective e := by
    intro i j h
    have hh : x+i*d = x+j*d := congrArg Prod.fst h
    exact_mod_cast (mul_right_cancel₀ hd.ne' (add_left_cancel hh))
  have hm (a) : a ∈ B ↔ ∃ i : ℕ, i < n ∧ e i = a := by simp [B]
  have hsep (i j : ℕ) (hij : i < j) : (e i).2 ≤ (e j).1 :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hij :
      (i:ℝ)+1 ≤ j) hd.le) x
  have hpart : PartOn x y B := by
    constructor
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := (hm a).mp ha
      exact ⟨le_add_of_nonneg_right (by positivity),by dsimp [e]; linarith,he ▸ hsep i n hi⟩
    · intro a ha b hb
      obtain ⟨i,hi,rfl⟩ := (hm a).mp ha
      obtain ⟨j,hj,rfl⟩ := (hm b).mp hb
      rcases lt_trichotomy i j with h|rfl|h
      · exact Or.inr (.inl (hsep i j h))
      · exact Or.inl rfl
      exact Or.inr (.inr (hsep j i h))

    · intro t ht
      let i := ⌊(t-x)/d⌋₊
      have h1 : (i:ℝ)*d ≤ t-x := (le_div_iff₀ hd).mp
        (Nat.floor_le (div_nonneg (sub_nonneg.mpr ht.1) hd.le))
      have h2 : t-x < (i+1:ℝ)*d := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
      have hi : i < n := by
        have : (i:ℝ) < n := (mul_lt_mul_iff_left₀ hd).mp (by linarith [ht.2])
        exact_mod_cast this
      exact ⟨e i,(hm _).mpr ⟨i,hi,rfl⟩,by dsimp [e]; linarith,by dsimp [e]; linarith⟩
  refine ⟨B,hpart,?_,by simp [B,Finset.card_image_of_injective _ hinj],?_,?_⟩
  · intro a ha
    refine ⟨(hpart.proper _ ha).2.1,?_⟩
    obtain ⟨i,hi,rfl⟩ := (hm a).mp ha
    exact ⟨hk i hi.le,by simpa [e] using hk (i+1) hi⟩
  · suffices runStarts B ⊆ {e 0} from (Finset.card_le_card this).trans_eq (Finset.card_singleton _)
    intro a ha
    obtain ⟨ha,hp⟩ := mem_runStarts.mp ha
    obtain ⟨i,hi,rfl⟩ := (hm a).mp ha
    cases i with
    | zero => exact Finset.mem_singleton_self _
    | succ i =>
      refine (hp ((hm _).mpr ⟨i,by omega,?_⟩)).elim
      simp [prev,e]
      ring
  · unfold thinCubes B
    rw [Finset.sum_image hinj.injOn,he]
    simp [e,show ∀ i : ℝ, x+(i+1)*d-(x+i*d)=d by intro; ring]
    ring


theorem ThinStride.recover (h : ThinStride r Z x y d) (hε : 0 < ε) :
    ∃ B, PartOn x y B ∧ KnotsIn B Z ∧ thinCount r B ≤ 1 ∧
      thinCubes B ≤ (y-x)*d^2/12 + ε := by
  rcases h.le.eq_or_lt with rfl|hlt
  · refine ⟨∅,PartOn.empty _,by simp [KnotsIn],?_,by simpa [thinCubes] using hε.le⟩
    cases r <;> simp [thinCount,runs,runStarts]
  rcases h.nonneg.eq_or_lt with hd|hd
  · subst d
    obtain rfl : r = true := by
      cases r
      · have := h.mode rfl
        linarith
      rfl
    have hv : Tendsto (fun n : ℕ => (y-x)/(n:ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have ht := ((hv.pow 2).const_mul (y-x)).div_const 12
    obtain ⟨n,hn,h1⟩ := ((eventually_gt_atTop 0).and
      (ht.eventually_lt_const (show (y-x)*(0:ℝ)^2/12 < ε by simpa using hε))).exists
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    let w := (y-x)/(n:ℝ)
    have hw : 0 < w := div_pos (sub_pos.mpr hlt) hn'
    have hy : y = x + n*w := by unfold w; field_simp; ring
    have hk (i : ℕ) (hi : i ≤ n) : x + i*w ∈ Z := by
      have hi' : (i:ℝ) ≤ n := by exact_mod_cast hi
      rcases (le_add_of_nonneg_right (a := x)
        (show 0 ≤ (i:ℝ)*w by positivity)).eq_or_lt with he|h2
      · rw [← he]; exact h.left
      rcases ((add_le_add_right (mul_le_mul_of_nonneg_right hi' hw.le) x).trans
        hy.ge).eq_or_lt with he|h3
      · rw [he]; exact h.right
      obtain ⟨u,hu,h4,h5⟩ := h.dense _ h2 h3
      rwa [show x + i*w = u by linarith]

    obtain ⟨B,hb,hk,-,hr,hc⟩ := thin_regular hw hy hk
    exact ⟨B,hb,hk,hr,by simpa [hc,w] using h1.le⟩
  obtain ⟨n,he,hk⟩ := h.grid hd
  obtain ⟨B,hb,hk,hcard,hr,hc⟩ := thin_regular hd he hk
  refine ⟨B,hb,hk,?_,hc.le.trans (le_add_of_nonneg_right hε.le)⟩
  cases r
  · have h1 := h.mode rfl
    have h2 : (n:ℝ) ≤ 1 := (mul_le_mul_iff_left₀ hd).mp (by linarith)
    exact hcard.le.trans (by exact_mod_cast h2)
  exact hr

theorem ThinTrace.recover (h : ThinTrace r Z n x y c) (hε : 0 < ε) :
    ∃ B, PartOn x y B ∧ KnotsIn B Z ∧ thinCount r B ≤ n ∧ thinCubes B ≤ c + ε := by
  induction n generalizing x c ε with
  | zero =>
    obtain ⟨rfl,rfl⟩ := h
    refine ⟨∅,PartOn.empty _,by simp [KnotsIn],?_,by simpa [thinCubes] using hε.le⟩
    cases r <;> simp [thinCount,runs,runStarts]
  | succ n ih =>
    obtain ⟨z,d,hs,ht⟩ := h
    obtain ⟨B,hb,hbk,hbc,hc⟩ := hs.recover (half_pos hε)
    obtain ⟨D,hd,hdk,hdc,he⟩ := ih ht (half_pos hε)
    refine ⟨B ∪ D,hb.union hd hs.le ht.le,fun e he => ?_,?_,?_⟩
    · exact (Finset.mem_union.mp he).elim (hbk e) (hdk e)
    · have := thinCount_union r B D
      omega
    unfold thinCubes at *
    rw [Finset.sum_union (hb.disjoint hd)]
    linarith


theorem thinCover_of_part (hc : IsCompact Z) (hb : PartOn (sInf Z) (sSup Z) B)
    (hk : KnotsIn B Z) : ThinCover Z B where
  knots := hk
  sep := hb.sep
  covers := fun _ hx _ hy t ht hu => hb.covers t
    ⟨(csInf_le hc.bddBelow hx).trans ht,hu.trans_le (le_csSup hc.bddAbove hy)⟩

theorem thinRaw_of_trace (hs : 0 ≤ s) (hc : IsCompact Z)
    (ht : ThinTrace r Z n (sInf Z) (sSup Z) c) : thinRaw r s Z ≤ c + s * n := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨B,hb,hk,h1,h2⟩ := ht.recover hε
  apply (thinRaw_le hs (thinCover_of_part hc hb hk)).trans
  linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h1 : (thinCount r B:ℝ) ≤ n) hs]

end OracleCount.PseudoRegular
