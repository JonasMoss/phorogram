/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified: excerpt of TauCetiProject/TauCeti, TauCeti/Data/Set/Countable.lean, reduced to the
declarations needed here. See vendor/kmt/README.md. -/
module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Set.Countable

public section

/-- If `f` and `g` have countable ranges, then so does `fun x ↦ op (f x) (g x)` for any binary
operation `op`. -/
theorem Set.Countable.range_comp₂ {α : Sort*} {β γ δ : Type*} {f : α → β} {g : α → γ}
    (hf : (Set.range f).Countable) (hg : (Set.range g).Countable) (op : β → γ → δ) :
    (Set.range fun x ↦ op (f x) (g x)).Countable :=
  (hf.image2 hg op).mono (by rintro _ ⟨x, rfl⟩; exact ⟨f x, ⟨x, rfl⟩, g x, ⟨x, rfl⟩, rfl⟩)

namespace TauCeti

open Set

variable {X : Type*} {ι : Sort*} [Countable ι]

end TauCeti
