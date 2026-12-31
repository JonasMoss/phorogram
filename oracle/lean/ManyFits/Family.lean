module
public import ManyFits.Rows
import SharpCount.UpsLimitLoss
import Mathlib.Tactic

/-! The family of all choices of halved bins in K windows, at one sample size. One random variable
of small mean bounds the extra loss of every member. -/
open MeasureTheory Set
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.ManyFits
open GeneralPilot
variable {f g : ℝ → ℝ} {n G q s L K : ℕ} {X : Fin n → ℝ} {B : Bins} {c S : ℝ}

/-- Windows of s bins with 2q cells each, one in each of K blocks of L cells. -/
structure Layout (G q s L K : ℕ) : Prop where
  cells : 0 < G
  half : 0 < q
  bins : 0 < s
  fits : 2*q*s ≤ L
  blocks : K*L ≤ G

def left (G L i : ℕ) : ℝ := ((i*L : ℕ):ℝ)/G
def right (G q s L i : ℕ) : ℝ := ((i*L+2*q*s : ℕ):ℝ)/G

/-- Halve the bins listed in U. -/
def member (G q s L K : ℕ) (B : Bins) (U : Finset (ℕ × ℕ)) : Bins :=
  blend B (left G L) (right G q s L) (fun i => row (left G L i) (q/G) {j | (i,j) ∈ U} s) K

def family (G q s L K : ℕ) (B : Bins) : Finset Bins :=
  (Finset.range K ×ˢ Finset.range s).powerset.image (member G q s L K B)

theorem family_nonempty (B : Bins) : (family G q s L K B).Nonempty :=
  (Finset.powerset_nonempty _).image _

/-- The sum of the squared noise of all grid bins that begin or end at cell m. -/
def ends (f : ℝ → ℝ) (X : Fin n → ℝ) (G m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (G+1), nz f X (min j m/G) (max j m/G)^2

theorem end_noise (hG : 0 < G) (hc : 0 < c) (m : ℕ) :
    EndNoise f X (OnGrid G) ((m:ℝ)/G) ((ends f X G m/c+c)/2) := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have h0 : 0 ≤ ends f X G m := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have key (j : ℕ) (hj : j ≤ G) : nz f X (min j m/G) (max j m/G) ≤ (ends f X G m/c+c)/2 := by
    have h1 : nz f X (min j m/G) (max j m/G)^2 ≤ ends f X G m :=
      Finset.single_le_sum (f := fun j : ℕ => nz f X (min j m/G) (max j m/G)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    have h2 := div_le_div_of_nonneg_right h1 hc.le
    set t := nz f X (min j m/G) (max j m/G)
    have h3 : t^2/c+c-2*t = (t-c)^2/c := by field_simp; ring
    have : 0 ≤ (t-c)^2/c := by positivity
    linarith
  refine ⟨by positivity,?_,?_⟩
  · rintro l ⟨j,hj,rfl⟩ - hlt
    have h := key j hj
    have h1 : j ≤ m := by exact_mod_cast ((div_lt_div_iff_of_pos_right hG').mp hlt).le
    rwa [min_eq_left h1,max_eq_right h1] at h
  · rintro r ⟨j,hj,rfl⟩ hlt -
    have h := key j hj
    have h1 : m ≤ j := by exact_mod_cast ((div_lt_div_iff_of_pos_right hG').mp hlt).le
    rwa [min_eq_right h1,max_eq_left h1] at h

/-- The extra loss that any member can have. -/
def extra (f g : ℝ → ℝ) (X : Fin n → ℝ) (c : ℝ) (G q s L K : ℕ) : ℝ :=
  ∑ i ∈ Finset.range K, (4*((ends f X G (i*L)/c+c)/2+(ends f X G (i*L+2*q*s)/c+c)/2)+
    ∑ j ∈ Finset.range s, fee f g X (left G L i) (q/G) j)

theorem Layout.block (h : Layout G q s L K) {i : ℕ} (hi : i < K) : i*L+2*q*s ≤ G := by
  have h1 : (i+1)*L ≤ K*L := Nat.mul_le_mul_right L hi
  have := h.fits
  have := h.blocks
  rw [Nat.succ_mul] at h1
  omega

theorem member_spec (h : Layout G q s L K) (hD : Dens f g) (hB : PartitionOn (OnGrid G) B)
    (hc : 0 < c) (U : Finset (ℕ × ℕ)) :
    PartitionOn (OnGrid G) (member G q s L K B U) ∧
      (∀ i < K, ∀ j < s, tile (left G L i) (q/G) j ((i,j) ∈ U) ⊆ member G q s L K B U) ∧
      lossOf f X (member G q s L K B U) ≤ lossOf f X B+extra f g X c G q s L K := by
  have hG' : (0:ℝ) < G := by exact_mod_cast h.cells
  have hq : (0:ℝ) < q := by exact_mod_cast h.half
  have hqs : 0 < 2*q*s := Nat.mul_pos (Nat.mul_pos two_pos h.half) h.bins
  have on (m : ℕ) (hm : m ≤ G) : OnGrid G ((m:ℝ)/G) := ⟨m,hm,rfl⟩
  have hR (i : ℕ) (hi : i < K) := row_spec (X := X) (allowed := OnGrid G) hD
    (a := left G L i) (w := q/G) (by positivity) {j | (i,j) ∈ U} s fun k hk => by
      have h1 := h.block hi
      have h2 : k*q ≤ 2*q*s := by
        calc
          k*q ≤ 2*s*q := Nat.mul_le_mul_right q hk
          _ = _ := by ring
      have := on (i*L+k*q) (by omega)
      convert this using 1
      unfold left; push_cast; ring
  have e (i : ℕ) : left G L i+2*s*(q/G) = right G q s L i := by
    unfold left right; push_cast; ring
  obtain ⟨g1,g2,g3⟩ := blend_all (X := X) (K := K) hD.cont hB (a := left G L) (b := right G q s L)
    (P := fun i => row (left G L i) (q/G) {j | (i,j) ∈ U} s)
    (z := fun i => (ends f X G (i*L)/c+c)/2+(ends f X G (i*L+2*q*s)/c+c)/2)
    (fun i hi => by
      have h1 := h.block hi
      refine ⟨on _ (by omega),on _ h1,by unfold left; positivity,?_,?_⟩
      · exact div_lt_div_of_pos_right (by exact_mod_cast (by omega : i*L < i*L+2*q*s)) hG'
      · unfold right; rw [div_le_one hG']; exact_mod_cast h1)
    (fun i j hij _ => by
      have h1 : (i+1)*L ≤ j*L := Nat.mul_le_mul_right L hij
      have h2 := h.fits
      rw [Nat.succ_mul] at h1
      exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : i*L+2*q*s ≤ j*L)) hG'.le)
    (fun i hi => by have := (hR i hi).1; rwa [e] at this)
    (fun i _ => by
      obtain ⟨a1,a2,a3⟩ := end_noise (f := f) (X := X) h.cells hc (i*L)
      obtain ⟨b1,b2,b3⟩ := end_noise (f := f) (X := X) h.cells hc (i*L+2*q*s)
      exact ⟨⟨by positivity,fun l h1 h2 h3 => (a2 l h1 h2 h3).trans (by linarith),
        fun l h1 h2 h3 => (a3 l h1 h2 h3).trans (by linarith)⟩,
        ⟨by positivity,fun l h1 h2 h3 => (b2 l h1 h2 h3).trans (by linarith),
        fun l h1 h2 h3 => (b3 l h1 h2 h3).trans (by linarith)⟩⟩)
  refine ⟨g1,fun i hi j hj => ((hR i hi).2.2 j hj).trans (g2 i hi),g3.trans ?_⟩
  unfold extra
  gcongr with i hi
  exact (hR i (Finset.mem_range.mp hi)).2.1

/-- The two halves of bin j in window i hold the same number of observations. -/
def Tied (X : Fin n → ℝ) (G q L : ℕ) (v : ℕ × ℕ) : Prop :=
  sampleMass X (left G L v.1+2*v.2*(q/G)) (left G L v.1+(2*v.2+1)*(q/G)) =
    sampleMass X (left G L v.1+(2*v.2+1)*(q/G)) (left G L v.1+(2*v.2+2)*(q/G))

/-- The histogram as an element of L²[0,1], so up to null sets. -/
def fit (X : Fin n → ℝ) (C : Bins) : Lp ℝ 2 unitVol := (histogram_memLp X C).toLp (histogram X C)

/-- Each set of untied bins gives its own function. -/
theorem family_card (h : Layout G q s L K) (hD : Dens f g) (hB : PartitionOn (OnGrid G) B)
    (X : Fin n → ℝ) :
    2^((Finset.range K ×ˢ Finset.range s).filter fun v => ¬Tied X G q L v).card ≤
      ((family G q s L K B).image (fit X)).card := by
  set T := (Finset.range K ×ˢ Finset.range s).filter fun v => ¬Tied X G q L v
  have hG' : (0:ℝ) < G := by exact_mod_cast h.cells
  have hq : (0:ℝ) < q := by exact_mod_cast h.half
  have key : ∀ U ⊆ T, ∀ V ⊆ T, ∀ v ∈ U, v ∉ V →
      fit X (member G q s L K B U) ≠ fit X (member G q s L K B V) := by
    intro U hU V hV v hvU hvV
    obtain ⟨hv,ht⟩ := Finset.mem_filter.mp (hU hvU)
    obtain ⟨i,j⟩ := v
    simp only [Finset.mem_product,Finset.mem_range] at hv
    obtain ⟨p1,p2,-⟩ := member_spec (X := X) h hD hB one_pos U
    obtain ⟨p3,p4,-⟩ := member_spec (X := X) h hD hB one_pos V
    have t1 := p2 i hv.1 j hv.2
    have t2 := p4 i hv.1 j hv.2
    rw [eq_true hvU] at t1
    rw [eq_false hvV] at t2
    refine fits_differ p1 p3 (by positivity) (by unfold left; positivity) ?_ t1 t2 ht
    have h1 := h.block hv.1
    have h2 : (2*j+2)*q ≤ 2*q*s := by
      calc
        (2*j+2)*q = 2*q*(j+1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hv.2
    have h3 : ((i*L+(2*j+2)*q : ℕ):ℝ) ≤ G := by exact_mod_cast (by omega : i*L+(2*j+2)*q ≤ G)
    have e : left G L i+(2*j+2)*(q/G) = ((i*L+(2*j+2)*q : ℕ):ℝ)/G := by
      unfold left; push_cast; ring
    rw [e,div_le_one hG']; exact h3
  rw [← Finset.card_powerset,← Finset.card_image_of_injOn (s := T.powerset)
    (f := fun U => fit X (member G q s L K B U))]
  · refine Finset.card_le_card fun y hy => ?_
    obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_powerset.mpr
      ((Finset.mem_powerset.mp hU).trans (Finset.filter_subset _ _))))
  · intro U hU V hV he
    rw [Finset.mem_coe,Finset.mem_powerset] at hU hV
    by_contra hne
    by_cases hs : U ⊆ V
    · obtain ⟨v,hv,hv'⟩ := Finset.not_subset.mp fun hs' => hne (hs.antisymm hs')
      exact key V hV U hU v hv hv' he.symm
    · obtain ⟨v,hv,hv'⟩ := Finset.not_subset.mp hs
      exact key U hU V hV v hv hv' he

end OracleCount.ManyFits
