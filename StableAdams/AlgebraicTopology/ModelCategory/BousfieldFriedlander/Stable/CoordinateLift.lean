module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.Factorization
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.DerivedMappingSpace
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The simplicial category of bifibrant sequential spectra

* `Cbf`: the bifibrant objects (strictly cofibrant, stable fibrant) of the retained stable simplicial
  model of sequential spectra (`SequentialStableModelStructure.stableModelCategory`, enrichment `Spectrum.mapSSet`), objects
  in `Type (u + 1)`, homs in `SSet.{u}`; `Cbf.enriched` is its simplicial category (the full
  simplicial subcategory of `SequentialStableModelStructure.stableSimplicialCategory`,
  `sHom = mapSSet`), which is locally Kan (`Cbf.kan`).
* `zQ`: the zero spectrum.
* `pre`, `post`: precomposition `Map(Y, Z) → Map(X, Z)` and postcomposition `Map(X, Y) → Map(X, Z)`.
-/

open CategoryTheory Limits HomotopicalAlgebra Opposite SimplicialCategory MorphismProperty Simplicial

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.CoherentNerveTrivialFibration.Coord

open StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure Spectrum

attribute [local instance] stableModelCategory stableSimplicialCategory

/-- The sequential stable model category. -/
abbrev SpQ : Type (u + 1) := StableDerivedMappingSpace.SpQ.{u}

/-! ### The bifibrant simplicial category -/

/-- **The objects of `𝒞`**: bifibrant objects of the stable model (strictly cofibrant, stable
fibrant, i.e. levelwise Kan `Ω`-spectra). -/
structure Cbf : Type (u + 1) where
  /-- the spectrum -/
  obj : SpQ.{u}
  cof : IsCofibrant obj
  fib : IsFibrant obj

attribute [instance] Cbf.cof Cbf.fib

/-- **`𝒞`**: the full simplicial subcategory on the bifibrant objects, with `𝒞(A, B) = Map(A, B)`. -/
@[instance_reducible]
def Cbf.enriched : EnrichedCategory SSet.{u} Cbf.{u} where
  Hom A B := mapSSet A.obj B.obj
  id A := idMap A.obj
  comp A B C := comp A.obj B.obj C.obj
  id_comp A B := Spectrum.id_comp A.obj B.obj
  comp_id A B := Spectrum.comp_id A.obj B.obj
  assoc A B C D := comp_assoc A.obj B.obj C.obj D.obj

attribute [local instance] Cbf.enriched

/-- The hom objects of `𝒞` are the specified function complexes of the stable simplicial model. -/
lemma Cbf.hom_eq (A B : Cbf.{u}) :
    (EnrichedCategory.Hom (V := SSet.{u}) A B : SSet.{u}) = sHom (C := SpQ.{u}) A.obj B.obj := rfl

/-- **`𝒞` is locally Kan.** -/
theorem Cbf.kan (A B : Cbf.{u}) : SSet.KanComplex (EnrichedCategory.Hom (V := SSet.{u}) A B) :=
  PuncturedCellRetraction.SimplicialModelData.kanComplex_sHom stableSimplicialModelData A.obj B.obj

/-! ### The zero spectrum -/

/-- The zero spectrum in the stable model. -/
abbrev zQ : SpQ.{u} := Spectrum.zero

/-! ### Precomposition and postcomposition -/

/-- Precomposition `Map(Y, Z) → Map(X, Z)` with `h : X → Y`. -/
abbrev pre {X Y : SpQ.{u}} (h : X ⟶ Y) (Z : SpQ.{u}) : sHom Y Z ⟶ sHom X Z := ((sHomFunctor SpQ.{u}).map h.op).app Z

/-- Postcomposition `Map(X, Y) → Map(X, Z)` with `h : Y → Z`. -/
abbrev post (X : SpQ.{u}) {Y Z : SpQ.{u}} (h : Y ⟶ Z) : sHom X Y ⟶ sHom X Z := ((sHomFunctor SpQ.{u}).obj (op X)).map h

end StableAdams.GammaSpaceHomotopyTheory.CoherentNerveTrivialFibration.Coord
