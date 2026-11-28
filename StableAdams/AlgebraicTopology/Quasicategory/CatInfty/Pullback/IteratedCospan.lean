module

public import StableAdams.AlgebraicTopology.Quasicategory.CatInfty.Pullback.Cospan
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The cospans of a cospan chain as maps into `Cat_∞`

For a cospan chain `E →a S ←b F →c R ←e G` of quasicategories (objects of `Cat_∞`), the cospans
`d₁ a b = (E → S ← F)` and `d₁' c e = (F → R ← G)` are the maps `K → Cat_∞` given by
`DerPB.cospanD`. For a cospan `d : K → Cat_∞`, `ptK d` is the vertex `fst ≫ d` of the mapping object
`Cat_∞^K`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite MorphismProperty

namespace StableAdams.SectionedFibrationClassification

namespace IterPB3

universe u

open SSet QCat QCatEnr DerPB SufCone FunComplex OrdJoin ProductCone ConeCollapse StableAdams.GammaSpaceHomotopyTheory Binerve CubeNerve

/-! ### Apex identification -/

/-- The point `fst ≫ d` of `X^K` of a cospan `d`. -/
noncomputable abbrev ptK (d : (Kc.{u} : SSet.{u + 1}) ⟶ hcNerve.{u, u + 1} QCatObj.{u}) :
    (mapObj (Kc.{u} : SSet.{u + 1}) CatInf.{u}) _⦋0⦌ :=
  (fst ((Kc.{u} : SSet.{u + 1})) (Δ[0] : SSet.{u + 1}) ≫ d : _)

/-! ### The cospan chain -/

section Chain

variable {E F G S R : QCatObj.{u}} (a : E ⟶ S) (b : F ⟶ S) (c : F ⟶ R) (e : G ⟶ R)

/-- The first cospan `E → S ← F`. -/
noncomputable abbrev d₁ : (Kc.{u} : SSet.{u + 1}) ⟶ hcNerve.{u, u + 1} QCatObj.{u} := cospanD a b

/-- The first cospan of the right bracketing, `F → R ← G`. -/
noncomputable abbrev d₁' : (Kc.{u} : SSet.{u + 1}) ⟶ hcNerve.{u, u + 1} QCatObj.{u} := cospanD c e

end Chain

end IterPB3

end StableAdams.SectionedFibrationClassification
