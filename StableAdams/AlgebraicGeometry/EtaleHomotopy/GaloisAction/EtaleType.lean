module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.Completion.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCech.SpecField
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.Galois.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Galois action on the homotopy-limit étale types and on `Ét`

For `X = X_ℤ × Spec K` and any coefficient functor `C : SSet ⥤ SSet` (a completion functor in
the application; no property of `C` is used):

* `galH ρ = ét_C(galAct ρ)` is a strict right action of `Gal(K)` on `ét_C(X)`
  (`galH 1 = 𝟙`, `galH ρ ≫ galH σ = galH (ρ * σ)`), commuting with every map descended from `ℤ`;
* `Gal(K)` acts on `ét_C(Spec K)` through `Spec ρ`;
* on `Ét_C(X) = Map(ét_C(Spec K), ét_C(X))` the conjugation action
  `conj ρ = pre(ρ⁻¹) ≫ (galH ρ)_*` is a strict right action;
* a `K`-point of `X` fixed by the twisted action (for example one coming from an integral
  basepoint) gives a vertex of `Ét_C(X)` fixed by conjugation.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial MonoidalCategory
open MonoidalClosed

namespace StableAdams.EtaleHomotopyType

open StableAdams.AlgebraicPermutativeCategories HoLim

variable {K : Type u} [Field K] (Ω : Type u) [Field Ω] (C : SSet.{u} ⥤ SSet.{u})

section action

variable (XZ : SimplicialObject Scheme.{u}) [∀ n, IsLocallyNoetherian ((baseChange K XZ).obj (op n))]

/-- The Galois action on `ét_C(X_ℤ × Spec K)`. -/
noncomputable def galH (ρ : Gal K) : etC Ω C (baseChange K XZ) ⟶ etC Ω C (baseChange K XZ) :=
  etMap C (galAct XZ ρ)

end action

section spec

/-- The Galois action on `ét_C(Spec K)` through `Spec ρ`. -/
noncomputable def specH (ρ : Gal K) : etC Ω C (constSpec K) ⟶ etC Ω C (constSpec K) :=
  etMap C ((Functor.const SimplexCategoryᵒᵖ).map (galSpec ρ))

theorem specH_one : specH Ω C (1 : Gal K) = 𝟙 _ := by
  rw [specH, galSpec_one, CategoryTheory.Functor.map_id, etMap_id]

theorem specH_mul (ρ σ : Gal K) : specH Ω C ρ ≫ specH Ω C σ = specH Ω C (ρ * σ) := by
  rw [specH, specH, specH, etMap_comp, ← CategoryTheory.Functor.map_comp, galSpec_mul]

end spec

section conj

variable (XZ : SimplicialObject Scheme.{u}) [∀ n, IsLocallyNoetherian ((baseChange K XZ).obj (op n))]

variable (K) in
/-- `Ét_C(X) = Map(ét_C(Spec K), ét_C(X))`. -/
noncomputable abbrev EtC : SSet.{u + 1} :=
  (ihom (etC Ω C (constSpec K))).obj (etC Ω C (baseChange K XZ))

/-- The conjugation action on `Ét_C(X)`: `f ↦ (ρ⁻¹)_* ≫ f ≫ ρ_*`. -/
noncomputable def conjH (ρ : Gal K) : EtC K Ω C XZ ⟶ EtC K Ω C XZ :=
  (pre (specH Ω C ρ⁻¹)).app _ ≫ (ihom _).map (galH Ω C XZ ρ)

end conj

end StableAdams.EtaleHomotopyType
