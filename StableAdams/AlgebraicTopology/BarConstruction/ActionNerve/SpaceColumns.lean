module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.AnalyticPoints.RigidSectionSplitting
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.DiscreteToAnalytic.SectionMap
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Decomposing action nerves in the space direction

For a simplicial action `D` of `H` on a simplicial set `X`, `ptDiag D` is the diagonal of the bisimplicial set
`spaceBis D` whose column in space degree `b` is the nerve `ptNerve (D.act b)` of the action on the set `X_b`
(`diagSpaceBisIso`). For a continuous simplicial action `A` on a simplicial space, `diag Sing (topDiag A)` is the
diagonal of `spaceBisTop A`, column `b` the singular bar of the action on the space `X_b` (`diagSpaceBisTopIso`).
Hence a map `Ψ.ptDiagHom ≫ csA A` is an `R`-chain quasi-isomorphism as soon as every fixed-degree column map is
(`chainQI_of_spaceColumns`).
-/

open CategoryTheory Opposite Simplicial StableAdams.AlgebraicPermutativeCategories StableAdams.ArithmeticFractureSquare.Bar

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

variable {X : SimplexCategoryᵒᵖ ⥤ TopCat.{0}} {H : Type} [TopologicalSpace H] [Group H] [IsTopologicalGroup H]
  (A : TopSimpAct X H)

/-- The action at a fixed space degree, on the constant simplicial space. -/
def constAct (b : SimplexCategoryᵒᵖ) : TopSimpAct (constTop (X.obj b)) H where
  D :=
    { act := fun _ => A.D.act b
      equivariant := fun _ _ _ => rfl }
  cont _ := A.cont b

/-- The space operators as maps of fixed-degree actions. -/
def constActMap {b b' : SimplexCategoryᵒᵖ} (β : b ⟶ b') : TopSimpCoord (constAct A b) (constAct A b') where
  Ψ :=
    { Φ := fun _ =>
        { F := fun x => X.map β x
          L := fun _ g => g
          tgt := fun x g => A.D.equivariant β x g
          one := fun _ => rfl
          mul := fun _ _ _ => rfl }
      F_natural := fun _ _ => rfl
      L_natural := fun _ _ _ => rfl }
  contF _ := (X.map β).hom.continuous
  contL _ := continuous_snd

/-- **The bisimplicial singular bar in the space direction.** -/
def spaceBisTop : SimplicialObject SSet.{0} where
  obj b := diagSing (topDiag (constAct A b))
  map β := diagSingMap (constActMap A β).topDiagHom
  map_id b := NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => by
    apply (TopCat.toSSetObjEquiv _ n).injective
    ext t : 1
    apply Prod.ext
    · exact ConcreteCategory.congr_hom (X.map_id b) _
    · rfl)
  map_comp β β' := NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => by
    apply (TopCat.toSSetObjEquiv _ n).injective
    ext t : 1
    apply Prod.ext
    · exact ConcreteCategory.congr_hom (X.map_comp β β') _
    · rfl)

/-- **`diag Sing (topDiag A)` is the diagonal of `spaceBisTop A`.** -/
def diagSpaceBisTopIso :
    StableAdams.ArithmeticFractureSquare.SimplicialFiltration.diagFunctor.obj (spaceBisTop A) ≅ diagSing (topDiag A) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl

section discrete

variable {Y : SimplexCategoryᵒᵖ ⥤ Type} {K : Type} [Group K] (D : SimpActData Y K)

/-- The space operators as coordinate functors of fixed-degree actions. -/
def spaceOp {b b' : SimplexCategoryᵒᵖ} (β : b ⟶ b') : CoordFunctor (D.act b) (D.act b') where
  F x := Y.map β x
  L _ g := g
  tgt x g := D.equivariant β x g
  one _ := rfl
  mul _ _ _ := rfl

/-- **The bisimplicial action nerve in the space direction.** -/
def spaceBis : SimplicialObject SSet.{0} where
  obj b := ptNerve (D.act b)
  map β := ptNerveHom (spaceOp D β)
  map_id b := NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun p => by
    apply Prod.ext
    · exact Y.map_id_apply _ p.1
    · rfl)
  map_comp β β' := NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun p => by
    apply Prod.ext
    · exact Y.map_comp_apply β β' p.1
    · rfl)

/-- **`ptDiag D` is the diagonal of `spaceBis D`.** -/
def diagSpaceBisIso : StableAdams.ArithmeticFractureSquare.SimplicialFiltration.diagFunctor.obj (spaceBis D) ≅ ptDiag D :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl

end discrete

variable {Y : SimplexCategoryᵒᵖ ⥤ Type} {K : Type} [Group K] {D : SimpActData Y K} (Ψ : SimpCoord D A.D)

/-- **The column maps** of `Ψ.ptDiagHom ≫ csA A`: at space degree `b`, the nerve map of `Ψ` at `b` followed by
constant singular simplices. -/
def spaceCol : spaceBis D ⟶ spaceBisTop A where
  app b := ptNerveHom (Ψ.Φ b) ≫ csA (constAct A b)
  naturality b b' β := NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun p => by
    apply (TopCat.toSSetObjEquiv _ n).injective
    ext t : 1
    obtain ⟨x, g⟩ := p
    apply Prod.ext
    · exact (Ψ.F_natural β x).symm
    · funext k
      change (Ψ.Φ b').L ((D.act b').act (Y.map β x) (prefixProd g k.castSucc)) (g k) =
        (Ψ.Φ b).L ((D.act b).act x (prefixProd g k.castSucc)) (g k)
      rw [← D.equivariant, Ψ.L_natural])

lemma diag_spaceCol :
    (diagSpaceBisIso D).inv ≫ StableAdams.ArithmeticFractureSquare.SimplicialFiltration.diagFunctor.map (spaceCol A Ψ) ≫
      (diagSpaceBisTopIso A).hom = Ψ.ptDiagHom ≫ csA A := rfl

variable (R : Type) [CommRing R]

/-- **Columnwise reduction**: if every fixed-degree column map is an `R`-chain quasi-isomorphism, so is
`Ψ.ptDiagHom ≫ csA A`. -/
theorem chainQI_of_spaceColumns (h : ∀ a : ℕ, ChainQI R ((spaceCol A Ψ).app (op ⦋a⦌))) :
    ChainQI R (Ψ.ptDiagHom ≫ csA A) := by
  rw [← diag_spaceCol]
  exact chainQI_comp R (chainQI_of_isIso R _) (chainQI_comp R
    (StableAdams.ArithmeticFractureSquare.SimplicialFiltration.quasiIso_diag_of_columnwise _ h) (chainQI_of_isIso R _))

end StableAdams.ArithmeticFractureSquare.PointNerve
