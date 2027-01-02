module

public import GridMiddle.WindowCount
public import GridFine.FineActive

/-! Send one observation to b consecutive sites. All preimages of a site k
belong to the same b-cell window, including when k lies beyond the last cut. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridMiddle
open GridFine

variable {n G b m : ℕ} {X : Fin n → ℝ} {B : Bins} {g : ℕ → ℕ} {u a : ℝ}

private theorem in_window {x : ℝ} (hG : 0 < G) (hx : x ∈ Ioo (0:ℝ) 1)
    {j : ℕ} (hj : j < b) :
    let k := ⌊(G:ℝ)*x⌋₊ + j
    let e := k+1-b
    e < G ∧ x ∈ Ico ((e:ℝ)/G) (((e:ℝ)+b)/G) ∧
      (k:ℝ)/G ∈ Ico ((e:ℝ)/G) (((e:ℝ)+b)/G) := by
  intro k e
  have hg : (0:ℝ) < G := by exact_mod_cast hG
  have h0 := mul_nonneg hg.le hx.1.le
  have hf : ⌊(G:ℝ)*x⌋₊ < G := (Nat.floor_lt h0).mpr (by nlinarith [hx.2])
  have h1 : (e:ℝ) ≤ ⌊(G:ℝ)*x⌋₊ := by exact_mod_cast (show e ≤ ⌊(G:ℝ)*x⌋₊ by omega)
  have h2 : (⌊(G:ℝ)*x⌋₊:ℝ)+1 ≤ e+b := by exact_mod_cast
    (show ⌊(G:ℝ)*x⌋₊+1 ≤ e+b by omega)
  refine ⟨by omega,⟨?_,?_⟩,?_,?_⟩
  · rw [div_le_iff₀ hg,mul_comm x]; exact h1.trans (Nat.floor_le h0)
  · rw [lt_div_iff₀ hg,mul_comm x]; exact (Nat.lt_floor_add_one _).trans_le h2
  · rw [div_le_div_iff_of_pos_right hg]; exact_mod_cast (show e ≤ k by omega)
  · rw [div_lt_div_iff_of_pos_right hg]; exact_mod_cast (show k < e+b by omega)

private theorem drift_window (h : GridMinimizer X G B) (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    (hn : 0 < n) (hG : 0 < G) (hw : WindowBound X G b u) {e : ℕ} (he : e < G)
    {p : ℝ × ℝ} (hp : p ∈ B) (hc : |sampleHeight X p.1 p.2| ≤ 2)
    {x y : ℝ} (hxp : x ∈ Ico p.1 p.2) (hyp : y ∈ Ico p.1 p.2)
    (hxe : x ∈ Ico ((e:ℝ)/G) (((e:ℝ)+b)/G))
    (hye : y ∈ Ico ((e:ℝ)/G) (((e:ℝ)+b)/G)) (hd : |drift X B x| ≤ a) :
    |drift X B y| ≤ a + u + 2*n*(b/(G:ℝ)) := by
  let L := (e:ℝ)/G
  let R := ((e:ℝ)+b)/G
  have hcdf : (n:ℝ)*(leftCDF X R - leftCDF X L) ≤ u := by
    rw [← sampleMass_eq X (hxe.1.trans hxe.2.le),sampleMass_card,mul_div_cancel₀ _
      (by positivity : (n:ℝ) ≠ 0)]
    exact hw e he
  have hN : |(n:ℝ)*(leftCDF X y - leftCDF X x)| ≤ u := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    refine le_trans (mul_le_mul_of_nonneg_left (abs_le.mpr ?_) (Nat.cast_nonneg _)) hcdf
    constructor <;> linarith [leftCDF_mono X hxe.1,leftCDF_mono X hxe.2.le,
      leftCDF_mono X hye.1,leftCDF_mono X hye.2.le]
  have hxy : |y-x| ≤ (b:ℝ)/G := by
    have hr : R = L + b/(G:ℝ) := add_div _ _ _
    apply abs_le.mpr
    constructor <;> unfold L R at hr <;> linarith [hxe.1,hxe.2,hye.1,hye.2]
  have hP : |(n:ℝ)*((y-x)*sampleHeight X p.1 p.2)| ≤ 2*n*(b/(G:ℝ)) := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hxy hc (abs_nonneg _) (by positivity))
      (Nat.cast_nonneg n)).trans_eq (by ring)
  have eq : drift X B y = drift X B x + n*(leftCDF X y - leftCDF X x) -
      n*((y-x)*sampleHeight X p.1 p.2) := by
    unfold drift
    rw [h.valid.integral_eq_fittedCDF (fun i => (hx i).1.le) hp (Ico_subset_Icc_self hyp),
      h.valid.integral_eq_fittedCDF (fun i => (hx i).1.le) hp (Ico_subset_Icc_self hxp)]
    unfold fittedCDF
    ring
  rw [eq]
  exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hd hN)) hP)

/-- Retain the local fitted height cutoff when moving to the grid. -/
def nearSites (X : Fin n → ℝ) (B : Bins) (G m : ℕ) (g : ℕ → ℕ)
    (ok : ℝ → Prop) (radius tol : ℝ) : Finset ℕ :=
  (okActive X B G m g ok radius).filter fun k =>
    |histogram X B ((k:ℝ)/G) - density ((k:ℝ)/G)| ≤ tol

/-- A selected observation pays for b sites, with multiplicity at most u.
Crossings of knot j are charged to the b sites starting at that knot. -/
theorem transfer_sites (h : GridMinimizer X G B) (s : GridSeq B G m g)
    (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hn : 0 < n) (hG : 0 < G)
    (hw : WindowBound X G b u) (hu : 0 ≤ u) {radius tol : ℝ}
    (hr : a + u + 2*n*(b/(G:ℝ)) ≤ radius)
    (S : Finset (Fin n)) (ok : ℝ → Prop)
    (sel : ∀ i ∈ S, |drift X B (X i)| ≤ a ∧ ∃ j < m,
      X i ∈ Ico ((g j:ℝ)/G) ((g (j+1):ℝ)/G) ∧
      |sampleHeight X ((g j:ℝ)/G) ((g (j+1):ℝ)/G)| ≤ 2 ∧ ok (binHeight X G g j) ∧
      |histogram X B (X i) - density (X i)| + b/(G:ℝ) ≤ tol) :
    (S.card:ℝ)*b ≤ u*(((nearSites X B G m g ok radius tol).card:ℝ) + m*b) := by
  let P := S ×ˢ Finset.range b
  let f (p : Fin n × ℕ) := ⌊(G:ℝ)*X p.1⌋₊ + p.2
  let A := nearSites X B G m g ok radius tol
  let D := (Finset.range m).biUnion fun j => Finset.Ico (g (j+1)) (g (j+1)+b)
  have hg : (0:ℝ) < G := by exact_mod_cast hG
  have maps : ∀ p ∈ P, f p ∈ A ∪ D := by
    rintro ⟨i,q⟩ hp
    obtain ⟨hi,hq⟩ := Finset.mem_product.mp hp
    obtain ⟨hd,j,hj,hij,hc,ho,hnear⟩ := sel i hi
    have hq' := Finset.mem_range.mp hq
    let k := ⌊(G:ℝ)*X i⌋₊ + q
    have h1 : g j ≤ ⌊(G:ℝ)*X i⌋₊ := Nat.le_floor (by
      rw [mul_comm]; exact (div_le_iff₀ hg).mp hij.1)
    have h2 : ⌊(G:ℝ)*X i⌋₊ < g (j+1) := (Nat.floor_lt (mul_nonneg hg.le (hx i).1.le)).mpr
      (by rw [mul_comm]; exact (lt_div_iff₀ hg).mp hij.2)
    change k ∈ A ∪ D
    by_cases hk : k < g (j+1)
    · have h3 := s.le_of_le (show j+1 ≤ m by omega) le_rfl
      rw [s.last] at h3
      have h4 : g j ≤ k := by omega
      obtain ⟨he,hxe,hye⟩ := in_window hG (hx i) hq'
      have hy : (k:ℝ)/G ∈ Ico ((g j:ℝ)/G) ((g (j+1):ℝ)/G) :=
        ⟨div_le_div_of_nonneg_right (by exact_mod_cast h4) hg.le,
          div_lt_div_of_pos_right (by exact_mod_cast hk) hg⟩
      have hd' := (drift_window h hx hn hG hw he (s.mem j hj) hc hij hy hxe hye hd).trans hr
      refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (hk.trans_le h3),hd',j,hj,h4,hk,ho⟩,?_⟩)
      rw [h.valid.histogram_eq X (s.mem j hj) hij] at hnear
      rw [h.valid.histogram_eq X (s.mem j hj) hy]
      have hdist : |X i - (k:ℝ)/G| ≤ (b:ℝ)/G := by
        simp only [add_div] at hxe hye
        unfold k
        apply abs_le.mpr
        constructor <;> linarith [hxe.1,hxe.2,hye.1,hye.2]
      simp only [density] at hnear ⊢
      apply abs_le.mpr
      constructor <;> linarith [(abs_le.mp hdist).1,(abs_le.mp hdist).2,
        le_abs_self (sampleHeight X ((g j:ℝ)/G) ((g (j+1):ℝ)/G) - (1/2+X i)),
        neg_le_abs (sampleHeight X ((g j:ℝ)/G) ((g (j+1):ℝ)/G) - (1/2+X i))]
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨j,Finset.mem_range.mpr hj,Finset.mem_Ico.mpr ⟨by omega,by omega⟩⟩)
  have mult (k : ℕ) : (((P.filter fun p => f p = k).card):ℝ) ≤ u := by
    let e := k+1-b
    by_cases hem : (P.filter fun p => f p = k).Nonempty
    · obtain ⟨p,hp⟩ := hem
      obtain ⟨hp,hpk⟩ := Finset.mem_filter.mp hp
      have he : e < G := by
        unfold e
        rw [← hpk]
        exact (in_window hG (hx p.1) (Finset.mem_range.mp (Finset.mem_product.mp hp).2)).1
      refine le_trans ?_ (hw e he)
      apply Nat.cast_le.mpr
      refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
      · intro q hq
        obtain ⟨hq,hqk⟩ := Finset.mem_filter.mp hq
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
        unfold e
        rw [← hqk]
        exact (in_window hG (hx q.1) (Finset.mem_range.mp (Finset.mem_product.mp hq).2)).2.1
      · intro q hq r hr' hqr
        have hfr := (Finset.mem_filter.mp hq).2.trans (Finset.mem_filter.mp hr').2.symm
        unfold f at hfr
        rw [hqr] at hfr
        exact Prod.ext hqr (Nat.add_left_cancel hfr)
    · simpa [Finset.not_nonempty_iff_eq_empty.mp hem] using hu
  have hD : D.card ≤ m*b := Finset.card_biUnion_le.trans (by simp)
  have hP := Finset.sum_fiberwise_of_maps_to maps (fun _ => (1:ℝ))
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at hP
  have hbound := Finset.sum_le_sum (fun k (_ : k ∈ A ∪ D) => mult k)
  rw [hP,Finset.sum_const,nsmul_eq_mul,mul_comm] at hbound
  simp only [P,Finset.card_product,Finset.card_range,Nat.cast_mul] at hbound
  refine hbound.trans (mul_le_mul_of_nonneg_left ?_ hu)
  exact_mod_cast (Finset.card_union_le A D).trans (Nat.add_le_add_left hD A.card)

end OracleCount.GridMiddle
