module

public import StableAdams.Algebra.Homology.EilenbergZilber.CochainRetract
public import StableAdams.Algebra.Homology.TotalComplex.MappingConeTotal

@[expose] public section

/-!
# Cochain systems of diagrams of bisimplicial sets

Let `J` be a category, `A B : J ⥤ Bis` diagrams of bisimplicial sets, `ρ : A ⟶ B`, and `k` an
abelian group. The `k`-cochains `XA k A j p q = (A_j).cell p q → k` carry the horizontal and
vertical coboundaries `dhA`, `dvA` and the restrictions `resA` along the maps of `J`, which are
functorial (`resA_comp`). The pullback `gρ k ρ` along `ρ` maps the cochains of `B` to those of `A`
and commutes with the restrictions (`gρ_res`).
-/

noncomputable section

open CategoryTheory Opposite Simplicial SimplexCategory

namespace StableAdams.EtaleHomotopyType

namespace Diag

open Staircase

variable (k : Type*) [AddCommGroup k] {J : Type*} [Category J]

/-- The cochain system of a diagram of bisimplicial sets. -/
abbrev XA (A : J ⥤ Bis) (j : J) (p q : ℕ) : Type _ := cell (A.obj j) p q → k

/-- Its horizontal coboundary. -/
abbrev dhA (A : J ⥤ Bis) : ∀ j p q, XA k A j p q →+ XA k A j (p + 1) q :=
  fun j p q => dhC k (A.obj j) p q

/-- Its vertical coboundary. -/
abbrev dvA (A : J ⥤ Bis) : ∀ j p q, XA k A j p q →+ XA k A j p (q + 1) :=
  fun j p q => dvC k (A.obj j) p q

/-- Its restrictions. -/
abbrev resA (A : J ⥤ Bis) : ∀ {j j' : J} (_f : j' ⟶ j) (p q : ℕ), XA k A j p q →+ XA k A j' p q :=
  fun f p q => preC k (A.map f) p q

/-- The pullback along `ρ`. -/
abbrev gρ {A B : J ⥤ Bis} (ρ : A ⟶ B) : ∀ j p q, XA k B j p q →+ XA k A j p q :=
  fun j p q => preC k (ρ.app j) p q

variable {k} {A B : J ⥤ Bis} (ρ : A ⟶ B)

lemma resA_comp (A : J ⥤ Bis) {j j' j'' : J} (g' : j'' ⟶ j') (f : j' ⟶ j) (p q : ℕ)
    (x : XA k A j p q) : resA k A (g' ≫ f) p q x = resA k A g' p q (resA k A f p q x) := by
  change preC k (A.map (g' ≫ f)) p q x = _
  rw [A.map_comp]
  rfl

lemma gρ_res {j j' : J} (f : j' ⟶ j) (p q : ℕ) (y : XA k B j p q) :
    resA k A f p q (gρ k ρ j p q y) = gρ k ρ j' p q (resA k B f p q y) := by
  change preC k (A.map f ≫ ρ.app j) p q y = preC k (ρ.app j' ≫ B.map f) p q y
  rw [ρ.naturality]

variable (hI0 : ColInj0 (dvA k B) (resA k B) (gρ k ρ))
  (hIS : ColInjS (dvA k A) (dvA k B) (resA k B) (gρ k ρ))
  (hS0 : ColSurj0 (dvA k A) (dvA k B) (resA k A) (gρ k ρ))
  (hSS : ColSurjS (dvA k A) (dvA k B) (resA k A) (gρ k ρ))

include hI0 hIS hS0 hSS

end Diag

end StableAdams.EtaleHomotopyType
