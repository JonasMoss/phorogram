module
public import GridCounts.StableSlidePlan
public import GridCounts.ConeSampleSites
import Mathlib.Tactic

/-! # Lattice positions for the endpoint slide

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Write h = n g. The n possible starts lie between b+h and b+2h, and
the common destination is b+3h. Only differences of positions must
be lattice shifts, so the cell origin b can be arbitrary.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def slideOffsets (b g : ℝ) (n : ℕ) :=
  (range n).image (fun i : ℕ => b+(n+i:ℝ)*g)

theorem slideOffsets_card {g : ℝ} (hg : 0 < g) (b : ℝ) (n : ℕ) :
    (slideOffsets b g n).card = n := by
  have h : StrictMono fun i : ℕ => b+(n+i:ℝ)*g := by
    intro i j hij
    dsimp
    gcongr
  rw [slideOffsets,card_image_of_injective _ h.injective,card_range]

theorem slideOffsets_mem {g b a : ℝ} {n : ℕ} (hg : 0 < g) (ha : a ∈ slideOffsets b g n) :
    b+n*g ≤ a ∧ a < b+2*(n*g) ∧ a ∈ latticeSites b g := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  have hi' : (i:ℝ) < n := Nat.cast_lt.mpr (mem_range.mp hi)
  refine ⟨by linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hg.le],
    by linarith only [mul_lt_mul_of_pos_right hi' hg],(n:ℤ)+i,?_⟩
  push_cast
  ring

def slideSites {u : ℝ} (hu : 0 < u) (a b : ℝ) :=
  (sampleSites_finite 0 a b hu).toFinset

theorem mem_slideSites {u a b p : ℝ} {hu : 0 < u} :
    p ∈ slideSites hu a b ↔ p ∈ latticeSites 0 u ∩ Set.Icc a b :=
  (sampleSites_finite 0 a b hu).mem_toFinset

private theorem slide_grid_shift {u g a b d p : ℝ} {m : ℕ} (hm : g = m*u)
    (ha : a ∈ latticeSites b g) (hd : d ∈ latticeSites b g) (hp : p ∈ latticeSites 0 u) :
    p+(d-a) ∈ latticeSites 0 u := by
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hd
  obtain ⟨k,rfl⟩ := hp
  refine ⟨k+(j-i)*m,?_⟩
  rw [hm]
  push_cast
  ring

theorem slide_grid_pair {u D γ b L r g B : ℝ} {m n : ℕ}
    (hu : 0 < u) (hD : 0 < D) (hb : 0 ≤ b) (hr : b+L ≤ r)
    (hg : 0 < g) (hm : g = m*u) (hn : 0 < n)
    (hB : 0 ≤ B) (hL : 16*(n*g)+B ≤ L) (hd : 8*(n*g) ≤ D) (hγ : 32*γ < D^2*g) :
    let h := n*g
    SlidePlan (latticeSites 0 u) r D γ b (b+L-(4*h+B)) (4*h+B) (b+3*h) (slideOffsets b g n)
      (slideSites hu (b+2*h) (b+3*h+B)) (slideSites hu (b+2*h) (b+4*h+B)) := by
  intro h
  have hh : 0 < h := by unfold h; positivity
  have hz : b+3*h ∈ latticeSites b g := by
    refine ⟨3*(n:ℤ),?_⟩
    unfold h
    push_cast
    ring
  have ht {a d : ℝ} (ha : a ∈ latticeSites b g) (hd : d ∈ latticeSites b g) (had : a < d) :
      32*γ < D^2*(d-a) := hγ.trans_le
    (mul_le_mul_of_nonneg_left (lattice_sep b hg a ha d hd had) (sq_nonneg D))
  refine ⟨hb,hD,by positivity,by linarith only [hL,hh],by linarith only [hL],?_,?_,?_,?_,?_⟩
  · intro a ha
    obtain ⟨ha₁,ha₂,ha₃⟩ := slideOffsets_mem hg ha
    have haz : a < b+3*h := by linarith only [ha₂,hh]
    exact ⟨by linarith only [ha₁,hh],haz,by linarith only [ha₁,hh],
      by linarith only [ha₁,hd],ht ha₃ hz haz⟩
  · intro a ha d hd had
    exact ht (slideOffsets_mem hg ha).2.2 (slideOffsets_mem hg hd).2.2 had
  · intro a ha p hp
    obtain ⟨ha₁,ha₂,ha₃⟩ := slideOffsets_mem hg ha
    obtain ⟨hp₀,hp₁,hp₂⟩ := mem_slideSites.mp hp
    refine ⟨?_,?_,slide_grid_shift hm ha₃ hz hp₀,?_,?_⟩ <;>
      linarith only [ha₁,ha₂,hp₁,hp₂,hh,hL,hb,hr,hB]
  · intro a ha d hd had p hp
    obtain ⟨ha₁,_,ha₃⟩ := slideOffsets_mem hg ha
    obtain ⟨_,hd₂,hd₃⟩ := slideOffsets_mem hg hd
    obtain ⟨hp₀,hp₁,hp₂⟩ := mem_slideSites.mp hp
    exact mem_slideSites.mpr ⟨slide_grid_shift hm ha₃ hd₃ hp₀,
      by linarith only [hp₁,had],by linarith only [hp₂,ha₁,hd₂]⟩
  intro a ha q hq
  obtain ⟨ha₁,ha₂,_⟩ := slideOffsets_mem hg ha
  obtain ⟨hq₀,hq₁,hq₂⟩ := mem_slideSites.mp hq
  refine ⟨?_,?_,hq₀,?_,?_⟩ <;> linarith only [ha₁,ha₂,hq₁,hq₂,hh,hL,hb,hr,hB]

theorem slide_grid {u D γ b L r g : ℝ} {m n : ℕ}
    (hu : 0 < u) (hD : 0 < D) (hb : 0 ≤ b) (hr : b+L ≤ r)
    (hg : 0 < g) (hm : g = m*u) (hn : 0 < n)
    (hL : 16*(n*g) ≤ L) (hd : 8*(n*g) ≤ D) (hγ : 32*γ < D^2*g) :
    let h := n*g
    SlidePlan (latticeSites 0 u) r D γ b (b+L-4*h) (4*h) (b+3*h) (slideOffsets b g n)
      (slideSites hu (b+2*h) (b+3*h)) (slideSites hu (b+2*h) (b+4*h)) := by
  simpa only [add_zero] using slide_grid_pair hu hD hb hr hg hm hn
    (le_refl (0:ℝ)) (by simpa using hL) hd hγ

end OracleCount.GridCone
