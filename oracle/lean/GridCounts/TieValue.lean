module
public import GridCounts.TieSplit
import Mathlib.Tactic

/-! # The value through a site is a sum of two minima

For oracle/notes/ratio-one-general.md, §5, Step 3a(c).
Fees F and G may differ on the edges incident to p. Use G throughout
the two outer paths and for the entire avoiding problem.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {l r a b p d ε : ℝ} {F G : ℝ → ℝ → ℝ}

def leftSites (hs : (S ∩ Icc l r).Finite) (p d : ℝ) :=
  hs.toFinset.filter fun v => v < p ∧ p-v ≤ d

def rightSites (hs : (S ∩ Icc l r).Finite) (p d : ℝ) :=
  hs.toFinset.filter fun v => p < v ∧ v-p ≤ d

theorem SiteTie.sites (h : SiteTie S l r p d ε F) (hs : (S ∩ Icc l r).Finite) :
    p ∈ S ∩ Ioo l r ∧ l ∈ S ∧ r ∈ S ∧
      (leftSites hs p d).Nonempty ∧ (rightSites hs p d).Nonempty := by
  obtain ⟨_,x,j,hx,hp,_⟩ := h.1
  refine ⟨hx.interior hp,hx.left ▸ hx.mem 0 (Nat.zero_le j),hx.right ▸ hx.mem j le_rfl,?_⟩
  obtain ⟨i,hi,rfl,ha,hb⟩ := hp
  exact ⟨⟨_,Finset.mem_filter.mpr ⟨hs.mem_toFinset.mpr (hx.site (show i ≤ j by omega)),
    hx.inc _ (by omega),ha⟩⟩,
    ⟨_,Finset.mem_filter.mpr ⟨hs.mem_toFinset.mpr (hx.site hi),hx.inc _ hi,hb⟩⟩⟩

def AwayEq (S : Set ℝ) (l r p : ℝ) (F G : ℝ → ℝ → ℝ) : Prop :=
  ∀ a ∈ S ∩ Icc l r, ∀ b ∈ S ∩ Icc l r, a < b → a ≠ p → b ≠ p → F a b = G a b

theorem AwayEq.avoid (he : AwayEq S l r p F G) :
    routeCosts S l r (avoiding p) F = routeCosts S l r (avoiding p) G := by
  ext v
  rw [mem_routeCosts,mem_routeCosts]
  refine exists_congr fun x => exists_congr fun j => and_congr_right fun hx =>
    and_congr_right fun hp => ?_
  have eq : pathCost F x 0 j = pathCost G x 0 j := by
    apply Finset.sum_congr rfl
    intro i hi
    have h := (Finset.mem_Ico.mp hi).2
    exact he _ (hx.site h.le) _ (hx.site h) (hx.inc _ h)
      (fun e => hp ⟨_,h.le,e⟩) (fun e => hp ⟨_,h,e⟩)
  rw [eq]

private theorem AwayEq.outer (he : AwayEq S l r p F G) (hs : (S ∩ Icc l r).Finite)
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≤ b) (hl : l ≤ a) (hr : b ≤ r)
    (h : b < p ∨ p < a) :
    IsLeast (routeCosts S a b (fun _ _ => True) F) (segmentValue S a b G) := by
  have hsub : S ∩ Icc a b ⊆ S ∩ Icc l r := inter_subset_inter_right _ (Icc_subset_Icc hl hr)
  have hn {u} (hu : u ∈ S ∩ Icc a b) : u ≠ p := by
    rcases h with h|h
    · exact (hu.2.2.trans_lt h).ne
    · exact (h.trans_le hu.2.1).ne'
  have eq : routeCosts S a b (fun _ _ => True) F = routeCosts S a b (fun _ _ => True) G := by
    ext v
    rw [mem_routeCosts,mem_routeCosts]
    refine exists_congr fun x => exists_congr fun j => and_congr_right fun hx => ?_
    rw [hx.cost_eq (F := F) (G := G)
      fun _ hu _ hv huv => he _ (hsub hu) _ (hsub hv) huv (hn hu) (hn hv)]
  rw [eq]
  exact segment_min (hs.subset hsub) ha hb hab G

theorem through_min (he : AwayEq S l r p F G) (hs : (S ∩ Icc l r).Finite)
    (hl : l ∈ S) (hr : r ∈ S) (hp : p ∈ S ∩ Ioo l r)
    (ha : a ∈ leftSites hs p d) (hb : b ∈ rightSites hs p d)
    (h₁ : ∀ u ∈ leftSites hs p d, segmentValue S l a G + F a p ≤ segmentValue S l u G + F u p)
    (h₂ : ∀ v ∈ rightSites hs p d, F p b + segmentValue S b r G ≤ F p v + segmentValue S v r G) :
    sInf (routeCosts S l r (through p d) F) =
      (segmentValue S l a G + F a p) + (F p b + segmentValue S b r G) := by
  refine IsLeast.csInf_eq ⟨?_,?_⟩
  · obtain ⟨ha',hap,hd⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb',hpb,he'⟩ := Finset.mem_filter.mp hb
    obtain ⟨hsa,hla,har⟩ := hs.mem_toFinset.mp ha'
    obtain ⟨hsb,hlb,hbr⟩ := hs.mem_toFinset.mp hb'
    obtain ⟨x,j,hx,_,hx'⟩ := mem_routeCosts.mp
      (he.outer hs hl hsa hla le_rfl har (.inl hap)).1
    obtain ⟨y,k,hy,_,hy'⟩ := mem_routeCosts.mp
      (he.outer hs hsb hr hbr hlb le_rfl (.inr hpb)).1
    rw [← hx',← hy']
    exact hx.join_short hy hp.1 hap hpb hd he' F
  · intro w hw
    obtain ⟨x,j,hx,hthrough,rfl⟩ := mem_routeCosts.mp hw
    obtain ⟨u,v,y,z,i,k,hy,hz,hu,hv,hd,he',eq⟩ := hx.split_short hthrough F
    have hsu : u ∈ S ∩ Icc l u := hy.right ▸ hy.site (le_refl i)
    have hsv : v ∈ S ∩ Icc v r := hz.left ▸ hz.site (Nat.zero_le k)
    have hur := hu.le.trans hp.2.2.le
    have hlv := hp.2.1.le.trans hv.le
    have hy' := (he.outer hs hl hsu.1 hsu.2.1 le_rfl hur (.inl hu)).2
      (mem_routeCosts.mpr ⟨_,_,hy,trivial,rfl⟩)
    have hz' := (he.outer hs hsv.1 hr hsv.2.2 hlv le_rfl (.inr hv)).2
      (mem_routeCosts.mpr ⟨_,_,hz,trivial,rfl⟩)
    have hu' := h₁ u (Finset.mem_filter.mpr
      ⟨hs.mem_toFinset.mpr ⟨hsu.1,hsu.2.1,hur⟩,hu,hd⟩)
    have hv' := h₂ v (Finset.mem_filter.mpr
      ⟨hs.mem_toFinset.mpr ⟨hsv.1,hlv,hsv.2.2⟩,hv,he'⟩)
    exact (add_le_add (hu'.trans (add_le_add hy' le_rfl))
      (hv'.trans (add_le_add le_rfl hz'))).trans_eq eq

end OracleCount.GridCone
