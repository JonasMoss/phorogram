module
public import GridCounts.PriceEdge
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Tactic

/-! # Endpoint error for the stationary comparison

For oracle/notes/ratio-one-general.md §3, (3.2). On the event of
finite uniqueness both constrained extrema count the same knots.
Each charged cell is bounded by a single optimal subpath.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {n k r : ℕ} {u U β : ℝ} {p : Path × Path}

theorem BestPath.unit_subset {S Z : Set ℝ} {F : ℝ → ℝ → ℝ} {x : ℕ → ℝ} {L V : ℝ}
    (h : BestPath S F x n) (hz : Z ⊆ x '' Iic n) (hl : Z ⊆ Icc L (L+1))
    (hv : 0 ≤ V) (hbound : ∀ {y : ℕ → ℝ} {m : ℕ},
      BestPath S F y m → L ≤ y 0 → y m ≤ L+1 → (m:ℝ)+1 ≤ V) : (Z.ncard:ℝ) ≤ V := by
  by_cases he : Z.Nonempty
  · let I := Iic n ∩ x ⁻¹' Z
    have hf : I.Finite := (finite_Iic n).inter_of_left _
    have hi : I.Nonempty := by
      obtain ⟨z,hz'⟩ := he
      obtain ⟨i,hii,rfl⟩ := hz hz'
      exact ⟨i,hii,hz'⟩
    obtain ⟨i,hii,hmin⟩ := exists_min_image I id hf hi
    obtain ⟨j,hjj,hmax⟩ := exists_max_image I id hf hi
    have hij : i ≤ j := hmin j hjj
    have hy := h.restrict hij hjj.1
    have hb := hbound hy (by simpa only [Nat.add_zero] using (hl hii.2).1)
      (by simpa only [Nat.add_sub_of_le hij] using (hl hjj.2).2)
    have hs : Z ⊆ (fun a => x (i+a)) '' Iic (j-i) := by
      intro z hZ
      obtain ⟨a,ha,rfl⟩ := hz hZ
      have ha' : a ∈ I := ⟨ha,hZ⟩
      exact ⟨a-i,Nat.sub_le_sub_right (hmax a ha') i,by simp [Nat.add_sub_of_le (show i ≤ a from hmin a ha')]⟩
    have hn := (ncard_le_ncard hs ((finite_Iic _).image _)).trans
      (ncard_image_le (s := Iic (j-i)) (f := fun a => x (i+a)) (finite_Iic _))
    rw [ncard_Iic_nat] at hn
    exact (show (Z.ncard:ℝ) ≤ ((j-i:ℕ):ℝ)+1 by exact_mod_cast hn).trans hb
  · simpa [not_nonempty_iff_eq_empty.mp he] using hv

def LineEnvelope (u β L V : ℝ) (p : Path × Path) : Prop :=
  0 ≤ V ∧ ∀ {y : ℕ → ℝ} {m : ℕ},
    BestPath (latticeSites 0 u) (fee (linePath p) id (linePrice u β)) y m →
      L ≤ y 0 → y m ≤ L+1 → (m:ℝ)+1 ≤ V

theorem line_charge {V : Fin r → Path × Path → ℝ}
    (hu : 0 < u) (hk : 0 < k)
    (hp : linePrice u β ∈ Icc (-(u/10^13)) (1/10^26))
    (hlen : (r:ℝ)-1 < u*k) (hlen' : u*k ≤ r)
    (hf : uniqueFirst (latticeSites 0 u) (fee (linePath p) id (linePrice u β)))
    (hs : optimalLine (latticeSites 0 u) (fee (linePath p) id (linePrice u β)) (priceKnots 0 u β p))
    (hv : ∀ i, LineEnvelope u β i.val (V i p) p) :
    |((lineBins k u β p:ℝ)+1) - lineTotal k u β p| ≤ windowCharge (lineMiss u (u*k)) V p := by
  have hpos : 0 < u*k := by positivity
  have hr : 0 < r := Nat.cast_pos.mp (hpos.trans_le hlen')
  obtain ⟨l,hl,hl'⟩ := hs.1 0
  obtain ⟨b,hb,hb'⟩ := hs.2.1 (u*k)
  obtain ⟨x,j,hxl,hxr,hx,he⟩ := hs.2.2 l hl b hb (by linarith)
  obtain ⟨y,h0,hm,hy⟩ := lineBins_attained hk hu β p
  have hfin := sampleSites_finite 0 0 (u*k) hu
  have hcov := windowCell_cover (T := 1) (L := 0) (U := u*k) one_pos hr (by simpa using hlen')
  have hsub (i : Fin r) : windowCell 1 0 (u*k) i ⊆ Icc i.val ((i.val:ℝ)+1) := by
    simp only [windowCell,zero_add,div_one]
    exact Icc_subset_Icc le_rfl (min_le_right _ _)
  obtain ⟨h1,h2⟩ := hx.window_charge (E := lineMiss u (u*k)) (K := V) (ω := p) hy h0 hm hfin
    hcov (fun _ => lineMiss_bracket hp hx hy (by linarith) (by linarith) h0 hm hlen)
    (fun i => hx.unit_subset (inter_subset_left.trans inter_subset_left)
      (inter_subset_right.trans (hsub i)) (hv i).1 (hv i).2)
    (fun i => hy.unit_subset inter_subset_left (inter_subset_right.trans (hsub i)) (hv i).1 (hv i).2)
  have huniq {m : ℕ} (ha : m ∈ optimalCounts (latticeSites 0 u)
      (fee (linePath p) id (linePrice u β)) 0 (u*k)) : m = lineBins k u β p + 1 := by
    obtain ⟨z,q,hz0,hzq,hz,rfl⟩ := ha
    rw [hf.knots hz hy (hz0.trans h0.symm) (hzq.trans hm.symm),
      (hy.route h0 hm).mono.injOn.ncard_image,ncard_Iic_nat]
  have hm' := optimalCounts_attained (S := latticeSites 0 u) (l := 0) (r := u*k) (fee (linePath p) id (linePrice u β))
    ⟨0,by simp⟩ ⟨k,by simp⟩ hpos hfin
  have htotal : x '' Iic j ∩ Icc 0 (u*k) = priceKnots 0 u β p ∩ Icc 0 (u*k) := by
    rw [← he,inter_assoc,inter_eq_self_of_subset_right (Icc_subset_Icc hl' hb')]
  rw [htotal,huniq hm'.1,Nat.cast_add,Nat.cast_one] at h1
  rw [htotal,huniq hm'.2,Nat.cast_add,Nat.cast_one] at h2
  rw [lineTotal,abs_sub_le_iff]
  exact ⟨by linarith only [h1],by linarith only [h2]⟩

end OracleCount.GridCone
