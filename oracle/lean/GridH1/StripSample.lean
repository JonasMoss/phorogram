module

public import GridH1.GridBlock
public import GridH1.GridShift
public import H1Counts.Scale

/-! # Observations near the fitted curve, on one sample

If many disjoint blocks are good, then every minimizer on the grid has many observations with drift
at most b. They lie next to points outside the exceptional set, so the bins around them have slope
close to a. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk
variable {f g : ℝ → ℝ} {n G : ℕ} {X : Fin n → ℝ} {P : Bins}
  {a lo hi A B A₀ L d ρ γ V κ₀ η β δ c₀ T : ℝ} {O : Set ℝ}

/-- The grid point e is next to the middle of [A,B] and next to a point outside O. -/
def SpotAt (A B : ℝ) (O : Set ℝ) (G e : ℕ) : Prop :=
  ∃ x ∈ Icc (A+(B-A)/4) (B-(B-A)/4), ∃ z ∈ Icc A B, z ∉ O ∧
    |x-(e:ℝ)/G| ≤ 1/G ∧ |z-(e:ℝ)/G| ≤ 2/G

/-- A bin that contains Q ≥ 2 cells on both sides of such a point lies in [A,B]. -/
theorem SpotAt.inside {e Q l r : ℕ} (h : SpotAt A B O G e) (hG : 0 < G)
    (hin : ∀ e ∈ P, ∀ x ∈ Icc (A+(B-A)/4) (B-(B-A)/4),
      x ∈ Ico e.1 e.2 → A ≤ e.1 ∧ e.2 ≤ B)
    (he : ((l:ℝ)/G, (r:ℝ)/G) ∈ P) (hQ : 2 ≤ Q) (hl : l+Q ≤ e) (hr : e+Q ≤ r) :
    A ≤ (l:ℝ)/G ∧ (r:ℝ)/G ≤ B := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  obtain ⟨x, hx, z, hz, hO, h1, h2⟩ := h
  have b1 : (l:ℝ)/G + 2/G ≤ (e:ℝ)/G := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega)) hG'.le
  have b2 : (e:ℝ)/G + 2/G ≤ (r:ℝ)/G := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega)) hG'.le
  have b3 : 2/(G:ℝ) = 1/G + 1/G := by ring
  have b4 : 0 < 1/(G:ℝ) := by positivity
  have h3 := abs_le.mp h1
  exact hin _ he x hx ⟨by linarith [h3.1], by linarith [h3.2]⟩

/-- A bin that contains Q ≥ 2 cells on both sides of such a point has slope close to a. -/
theorem SpotAt.near {e Q l r : ℕ} (h : SpotAt A B O G e) (hD : Dens f g) (hc : Calm g a A B O)
    (hG : 0 < G) (hin : ∀ e ∈ P, ∀ x ∈ Icc (A+(B-A)/4) (B-(B-A)/4),
      x ∈ Ico e.1 e.2 → A ≤ e.1 ∧ e.2 ≤ B)
    (he : ((l:ℝ)/G, (r:ℝ)/G) ∈ P) (hQ : 2 ≤ Q) (hl : l+Q ≤ e) (hr : e+Q ≤ r) :
    NearSlope g a ((l:ℝ)/G) ((r:ℝ)/G) := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  obtain ⟨x, hx, z, hz, hO, h1, h2⟩ := h
  have b1 : (l:ℝ)/G + 2/G ≤ (e:ℝ)/G := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega)) hG'.le
  have b2 : (e:ℝ)/G + 2/G ≤ (r:ℝ)/G := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega)) hG'.le
  have b3 : 1/(G:ℝ) < 2/G := div_lt_div_of_pos_right (by norm_num) hG'
  have b0 : 0 < 1/(G:ℝ) := by positivity
  obtain ⟨h3, h4⟩ := abs_le.mp h1
  obtain ⟨h5, h6⟩ := abs_le.mp h2
  obtain ⟨h7, h8⟩ := hin _ he x hx ⟨by simp only; linarith, by simp only; linarith⟩
  exact hc.near hD h7 (by linarith) h8 hz hO (by linarith) (by linarith)

/-- The constants of the blocks. They are fixed before n and G. -/
structure Blocks (f g : ℝ → ℝ) (a lo hi A B A₀ L d ρ γ V κ₀ η δ c₀ : ℝ) (O : Set ℝ) : Prop where
  spot : Spot f lo hi A B
  calm : Calm g a A B O
  par : Par a lo hi (A₀+130) L d ρ γ V κ₀ (η/2)
  hκ₀ : 0 ≤ κ₀
  wide : Wide a hi (A₀+130+2) (L/2)
  two : 2 ≤ L
  hV : V = 2*(2*a^2*((8*L+2)/lo) + 2)
  hA₀ : 0 ≤ A₀
  hδ1 : δ ≤ 1
  inside : ∀ (n : ℕ) (X : Fin n → ℝ) (P : Bins), FreePartition P → lossOf f X P < c₀ →
    ∀ e ∈ P, ∀ x ∈ Icc (A+(B-A)/4) (B-(B-A)/4), x ∈ Ico e.1 e.2 → A ≤ e.1 ∧ e.2 ≤ B

/-- A crossing in a low-loss bin close to the good slope set. -/
def MarkedCross (f : ℝ → ℝ) (X : Fin n → ℝ) (P : Bins) (G : ℕ)
    (A B lo η β : ℝ) (O : Set ℝ) (x : ℝ) : Prop :=
  (∃ z ∈ Icc A B, z ∉ O ∧ |x-z| ≤ 1/(G:ℝ)) ∧
    ∃ e ∈ P, A ≤ e.1 ∧ e.2 ≤ B ∧ (n:ℝ)*binLossOf f X e.1 e.2 ≤ lo*η^2 ∧
      x ∈ Ico e.1 e.2 ∧ RobustCrossing X e.1 e.2 (β/n) x

def RobustSupply (f : ℝ → ℝ) (X : Fin n → ℝ) (P : Bins) (G : ℕ)
    (A B lo η β R : ℝ) (O : Set ℝ) : Prop :=
  ∃ U : Finset ℝ, R ≤ (U.card:ℝ) ∧ ∀ x ∈ U, MarkedCross f X P G A B lo η β O x

theorem strip_sample (S : Blocks f g a lo hi A B A₀ L d ρ γ V κ₀ η δ c₀ O)
    (hD : Dens f g) (hT : 0 < T) (hn : (n:ℝ) = T^3) (hX : Reg f X) (hG : 0 < G) (hβ : 0 < β)
    (hT1 : 1 ≤ T^2*d) (hj : 1/T ≤ γ/8) (hGT : hi*(T/G) ≤ 1) (hGρ : T/G ≤ ρ/4) {R : ℝ}
    (hg : ∀ s ∈ Icc (0:ℝ) T, ∀ t ∈ Icc (0:ℝ) T,
      |batchZ n T (times f X) s - batchZ n T (times f X) t| ≤ R) (s : Finset ℝ)
    (hs : ∀ p ∈ s, T*prim f (A+(B-A)/4) ≤ p-4*L ∧ p+2*d+4*L ≤ T*prim f (B-(B-A)/4) ∧
      Keep f g a A B hi O T L d δ p ∧ LocalBlock n T A₀ L d (γ/4) η β R p (times f X) ∧
      CoreOff n T p d η β (badTimes f T A B O p d (T*lo/(d*G))) (times f X))
    (hdis : (s : Set ℝ).PairwiseDisjoint (fun p => Ioc p (p+d))) (hP : GridFit f X G P)
    (hloss : lossOf f X P < c₀) {κ b : ℝ} (h0 : 0 < κ) (hκ : κ ≤ 1/2) (hκ' : κ ≤ η*√d/2)
    (hb : 2 ≤ κ*b) (hbT : b ≤ T) :
    RobustSupply f X P G A B lo (η/2) β (s.card*(β*T*√d)) O ∧
    (s.card:ℝ)*((κ*b/2)*(β*T*√d)) ≤ ((Finset.univ.filter fun i : Fin n =>
      SpotAt A B O G ⌊X i*G⌋₊ ∧ |drift X P (X i)| ≤ b).card:ℝ) := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have sp := S.spot
  have hlo := sp.pos
  have hAB := sp.lt
  have hd := S.par.hd
  have hd1 := S.par.hd1
  have hL1 := S.par.wide.one
  have hA₀ := S.hA₀
  have hγ := S.par.hγ
  have hη := S.par.hη
  have hin := S.inside n X P hP.1.free hloss
  have hsd : 0 < √d := sqrt_pos.mpr hd
  have hb0 : 0 < b := pos_of_mul_pos_right (by linarith) h0.le
  have hm : 1 ≤ (n:ℝ)*(d/T) := by rw [hn, show T^3*(d/T) = T^2*d by field_simp]; exact hT1
  let J := ⌊κ*b⌋₊
  have hJ1 : (J:ℝ) ≤ κ*b := Nat.floor_le (by positivity)
  have hJ2 : κ*b/2 ≤ J := by
    have := Nat.lt_floor_add_one (κ*b); change κ*b < (J:ℝ)+1 at this; linarith
  have hJ3 : (J:ℝ)+1 ≤ b := by nlinarith
  have hJε : (J:ℝ)*(1/√((n:ℝ)*(d/T))) ≤ η/2 := by
    rw [block_sqrt hT hn, mul_one_div, div_le_iff₀ (by positivity)]
    calc (J:ℝ) ≤ κ*b := hJ1
      _ ≤ (η*√d/2)*T := mul_le_mul hκ' hbT hb0.le (h0.le.trans hκ')
      _ = _ := by ring
  let U (p : ℝ) := Finset.univ.filter fun i : Fin n => T*prim f (X i) ∈ Ioc p (p+d) ∧
    (T*prim f (X i) - p)/d ∉ badTimes f T A B O p d (T*lo/(d*G)) ∧ |drift X P (X i)| ≤ J+1
  have hAu := mul_le_mul_of_nonneg_left (hD.mono (show A ≤ A+(B-A)/4 by linarith)) hT.le
  have hBu := mul_le_mul_of_nonneg_left (hD.mono (show B-(B-A)/4 ≤ B by linarith)) hT.le
  have both (p : ℝ) (hp : p ∈ s) :
      (∃ F : Finset ℝ, β*T*√d ≤ (F.card:ℝ) ∧ ∀ x ∈ F, T*prim f x ∈ Ioc p (p+d) ∧
        MarkedCross f X P G A B lo (η/2) β O x) ∧ J*(β*T*√d) ≤ ((U p).card:ℝ) := by
    obtain ⟨h1, h2, hk, hl, hc⟩ := hs p hp
    have hs' (l r : ℝ) (hAl : A ≤ l) (hlr : l < r) (hrB : r ≤ B)
        (ho : (T*prim f l ≤ p-4*L ∧ p-2*L ≤ T*prim f r) ∨
          (T*prim f l ≤ p+2*d+2*L ∧ p+2*d+4*L ≤ T*prim f r)) : NearSlope g a l r := by
      rcases ho with ⟨o1, o2⟩ | ⟨o1, o2⟩
      · exact hk.near hD sp S.calm hT hL1 hd hd1 S.hδ1 hAl hlr hrB o1
          (by linarith : p-4*L+2*L ≤ _) le_rfl (by linarith)
      · exact hk.near hD sp S.calm hT hL1 hd hd1 S.hδ1 hAl hlr hrB o1
          (by linarith : p+2*d+2*L+2*L ≤ _) (by linarith) (by linarith)
    have hV' (l r : ℝ) (hAl : A ≤ l) (hlr : l ≤ r) (hrB : r ≤ B) (o1 : p-4*L ≤ T*prim f l)
        (o2 : T*prim f r ≤ p+2*d+4*L) : T*(∫ x in l..r, g x ^ 2) ≤ V/2 := by
      rw [S.hV, mul_div_cancel_left₀ _ (two_ne_zero)]
      exact hk.energy hD sp hT hd1 hAl hlr hrB o1 o2
    obtain ⟨loss, hu, ha⟩ := grid_block hP hD sp S.par S.wide S.two S.hκ₀
      (by rw [S.hV]; positivity) hG hT hn hX hj hGT hGρ (u := A+(B-A)/4) (v := B-(B-A)/4)
      (by linarith) (by linarith) (by linarith) hin h1 h2 hs' hV'
      (hX.buff hT hn hd hd1 (by linarith) S.hA₀ (by linarith [S.par.hγ1]) hl hc hg)
    constructor
    · obtain ⟨F,hF,hx⟩ := GoodOff.lift (η := η) (p := p) hD sp hT hn hd hm hX hP.1
        (by linarith) (by linarith) hc (hu.mono le_rfl le_rfl (by nlinarith))
        (fun t ht => (ha t ht).trans (by linarith))
      refine ⟨F,hF,fun x hxf => ?_⟩
      obtain ⟨hxAB,hw,hbad,e,he,hmem,hrob⟩ := hx x hxf
      obtain ⟨z,hz,hO,hzx⟩ := badTimes_near hD sp hT hd (by positivity) hxAB hbad
      rw [show d*(T*lo/(d*G))/(T*lo) = 1/G by field_simp] at hzx
      obtain ⟨h1,h2,h3⟩ := loss x hw e he hmem
      exact ⟨hw,⟨z,hz,hO,hzx⟩,e,he,h1,h2,h3,hmem,hrob⟩
    exact shift_cross hD sp hT hn hd hm hX (by linarith) (by linarith) hβ hc hu ha J hJε
  constructor
  · choose! F hF hh using fun p hp => (both p hp).1
    have df : (s : Set ℝ).PairwiseDisjoint F := by
      intro p hp q hq hne
      exact Finset.disjoint_left.mpr fun x hx hy =>
        Set.disjoint_left.mp (hdis hp hq hne) (hh p hp x hx).1 (hh q hq x hy).1
    refine ⟨s.biUnion F, ?_, fun x hx => ?_⟩
    · rw [Finset.card_biUnion df, Nat.cast_sum, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hF
    obtain ⟨p,hp,hx⟩ := Finset.mem_biUnion.mp hx
    exact (hh p hp x hx).2
  have hU (p : ℝ) (hp : p ∈ s) := (both p hp).2
  have hUdis : (s : Set ℝ).PairwiseDisjoint U := by
    intro q hq q' hq' hne
    refine Finset.disjoint_left.mpr fun i h1 h2 => ?_
    exact Set.disjoint_left.mp (hdis hq hq' hne) (Finset.mem_filter.mp h1).2.1
      (Finset.mem_filter.mp h2).2.1
  have hsub : s.biUnion U ⊆ Finset.univ.filter fun i : Fin n =>
      SpotAt A B O G ⌊X i*G⌋₊ ∧ |drift X P (X i)| ≤ b := by
    intro i hi'
    obtain ⟨p, hp, hq⟩ := Finset.mem_biUnion.mp hi'
    obtain ⟨-, hw, hbad, hdr⟩ := Finset.mem_filter.mp hq
    obtain ⟨h1, h2, -⟩ := hs p hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hdr.trans hJ3⟩
    have hx : X i ∈ Icc (A+(B-A)/4) (B-(B-A)/4) := by
      constructor
      · by_contra! hlt
        have := mul_le_mul_of_nonneg_left (hD.mono hlt.le) hT.le
        linarith [hw.1]
      · by_contra! hlt
        have := mul_le_mul_of_nonneg_left (hD.mono hlt.le) hT.le
        linarith [hw.2]
    have hxAB : X i ∈ Icc A B := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨z, hz, hO, hzx⟩ := badTimes_near hD sp hT hd (by positivity) hxAB hbad
    have e1 : d*(T*lo/(d*G))/(T*lo) = 1/G := by field_simp
    rw [e1] at hzx
    obtain ⟨r1, r2, -, -⟩ := round_pair hG (hX.mem i).1.le
    have h3 : |X i - ((⌊X i*G⌋₊:ℕ):ℝ)/G| ≤ 1/G := by
      rw [abs_of_nonneg (by linarith)]; linarith
    refine ⟨X i, hx, z, hz, hO, h3, ?_⟩
    have h4 := abs_sub_le z (X i) (((⌊X i*G⌋₊:ℕ):ℝ)/G)
    rw [abs_sub_comm z (X i)] at h4
    have h5 : 2/(G:ℝ) = 1/G+1/G := by ring
    linarith
  have hc := Finset.card_le_card hsub
  rw [Finset.card_biUnion hUdis] at hc
  have hc' : ∑ q ∈ s, ((U q).card:ℝ) ≤ ((Finset.univ.filter fun i : Fin n =>
      SpotAt A B O G ⌊X i*G⌋₊ ∧ |drift X P (X i)| ≤ b).card:ℝ) := by exact_mod_cast hc
  refine le_trans ?_ hc'
  calc _ ≤ (s.card:ℝ)*(J*(β*T*√d)) := by gcongr
    _ = ∑ _ ∈ s, J*(β*T*√d) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum hU

end OracleCount.GridH1
