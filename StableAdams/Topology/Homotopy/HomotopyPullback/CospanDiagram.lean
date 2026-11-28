module

public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Basic
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Diagrams of cospans and the functorial homotopy pullback

* `CospanDiag J`: a diagram `J ⥤` cospans of spaces (`Y → B ← C`), and `hoPbFunctor`, its
  functorial (mapping-path) homotopy pullback `J ⥤ TopCat`;
* `CospanDiagHom`: a map of cospan diagrams (natural transformations commuting with both
  cospan arrows), and `hoPbNat`, the induced natural transformation of homotopy pullbacks;
* `canonCospan p : CospanDiag SSet`: the canonical arithmetic cospan
  `|ℚ_∞ K| → |ℚ_∞ C_p K| ← |C_p K|`, with `hoPbFunctor (canonCospan p) = pbUFunctor p` (`rfl`).
-/

open CategoryTheory

noncomputable section

universe w v u

namespace StableAdams.ArithmeticFractureSquare.ModP

open StableAdams.ArithmeticFractureSquare.ArithmeticFracture StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.BKRational

/-- **A diagram of cospans of spaces.** -/
structure CospanDiag (J : Type w) [Category.{v} J] where
  Y : J ⥤ TopCat.{u}
  B : J ⥤ TopCat.{u}
  C : J ⥤ TopCat.{u}
  r : Y ⟶ B
  l : C ⟶ B

variable {J : Type w} [Category.{v} J]

namespace CospanDiag

variable (D : CospanDiag.{w, v, u} J)

lemma r_square {j j' : J} (φ : j ⟶ j') :
    (D.r.app j').hom.comp (D.Y.map φ).hom = (D.B.map φ).hom.comp (D.r.app j).hom :=
  congrArg TopCat.Hom.hom (D.r.naturality φ)

lemma l_square {j j' : J} (φ : j ⟶ j') :
    (D.l.app j').hom.comp (D.C.map φ).hom = (D.B.map φ).hom.comp (D.l.app j).hom :=
  congrArg TopCat.Hom.hom (D.l.naturality φ)

/-- **The functorial homotopy pullback** of a cospan diagram. -/
def hoPbFunctor : J ⥤ TopCat.{u} where
  obj j := TopCat.of (hoPullback (D.r.app j).hom (D.l.app j).hom)
  map φ := TopCat.ofHom (hoPbMap (D.Y.map φ).hom (D.B.map φ).hom (D.C.map φ).hom
    (D.r_square φ) (D.l_square φ))
  map_id j := by
    apply TopCat.hom_ext
    refine ContinuousMap.ext fun z => Subtype.ext (Prod.ext ?_ (Subtype.ext (Prod.ext ?_ ?_)))
    · exact ConcreteCategory.congr_hom (D.C.map_id j) z.1.1
    · exact ConcreteCategory.congr_hom (D.Y.map_id j) z.1.2.1.1
    · exact ContinuousMap.ext fun s => ConcreteCategory.congr_hom (D.B.map_id j) (z.1.2.1.2 s)
  map_comp φ ψ := by
    apply TopCat.hom_ext
    refine ContinuousMap.ext fun z => Subtype.ext (Prod.ext ?_ (Subtype.ext (Prod.ext ?_ ?_)))
    · exact ConcreteCategory.congr_hom (D.C.map_comp φ ψ) z.1.1
    · exact ConcreteCategory.congr_hom (D.Y.map_comp φ ψ) z.1.2.1.1
    · exact ContinuousMap.ext fun s => ConcreteCategory.congr_hom (D.B.map_comp φ ψ) (z.1.2.1.2 s)

end CospanDiag

/-- **A map of cospan diagrams**: natural transformations commuting with both cospan arrows. -/
structure CospanDiagHom (D D' : CospanDiag.{w, v, u} J) where
  a : D.Y ⟶ D'.Y
  b : D.B ⟶ D'.B
  c : D.C ⟶ D'.C
  h1 : a ≫ D'.r = D.r ≫ b
  h2 : c ≫ D'.l = D.l ≫ b

namespace CospanDiagHom

variable {D D' : CospanDiag.{w, v, u} J} (F : CospanDiagHom D D')

lemma h1_app (j : J) : (D'.r.app j).hom.comp (F.a.app j).hom = (F.b.app j).hom.comp (D.r.app j).hom :=
  congrArg TopCat.Hom.hom (congrArg (fun τ => τ.app j) F.h1)

lemma h2_app (j : J) : (D'.l.app j).hom.comp (F.c.app j).hom = (F.b.app j).hom.comp (D.l.app j).hom :=
  congrArg TopCat.Hom.hom (congrArg (fun τ => τ.app j) F.h2)

/-- **The induced natural transformation of functorial homotopy pullbacks.** -/
def hoPbNat : D.hoPbFunctor ⟶ D'.hoPbFunctor where
  app j := TopCat.ofHom (hoPbMap (F.a.app j).hom (F.b.app j).hom (F.c.app j).hom (F.h1_app j)
    (F.h2_app j))
  naturality j j' φ := by
    apply TopCat.hom_ext
    refine ContinuousMap.ext fun z => Subtype.ext (Prod.ext ?_ (Subtype.ext (Prod.ext ?_ ?_)))
    · exact ConcreteCategory.congr_hom (F.c.naturality φ) z.1.1
    · exact ConcreteCategory.congr_hom (F.a.naturality φ) z.1.2.1.1
    · exact ContinuousMap.ext fun s => ConcreteCategory.congr_hom (F.b.naturality φ) (z.1.2.1.2 s)

end CospanDiagHom

/-! ### The canonical arithmetic cospan -/

variable (p : ℕ) [Fact p.Prime]

/-- **The canonical arithmetic cospan** `|ℚ_∞ K| → |ℚ_∞ C_p K| ← |C_p K|` as a diagram over
`SSet`. -/
def canonCospan : CospanDiag.{u + 1, u, u} SSet.{u} where
  Y := ratCompletionFunctor ⋙ SSet.toTop
  B := completionFunctor p ⋙ ratCompletionFunctor ⋙ SSet.toTop
  C := completionFunctor p ⋙ SSet.toTop
  r := Functor.whiskerRight (Functor.whiskerRight (completionUnitNatTrans p) ratCompletionFunctor)
    SSet.toTop
  l := Functor.whiskerRight (Functor.whiskerLeft (completionFunctor p) ratCompletionUnitNatTrans)
    SSet.toTop

lemma hoPbFunctor_canonCospan_obj (K : SSet.{u}) :
    (canonCospan p).hoPbFunctor.obj K = (pbUFunctor p).obj K := rfl

lemma hoPbFunctor_canonCospan_map {K K' : SSet.{u}} (φ : K ⟶ K') :
    (canonCospan p).hoPbFunctor.map φ = (pbUFunctor p).map φ := rfl

end StableAdams.ArithmeticFractureSquare.ModP
