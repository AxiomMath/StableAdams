module

public import StableAdams.AlgebraicTopology.BarConstruction.ActionNerve.SingularProduct
public import StableAdams.AlgebraicTopology.BarConstruction.ActionNerve.Product
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Topological simplicial actions and their diagonal nerves as simplicial spaces

A continuous simplicial action of a topological group `H` on a simplicial space `X` (`TopSimpAct`) has a diagonal
nerve simplicial space `topDiag` (`s ↦ X_s × H^s` with the nerve operators, continuous by `continuous_nerveMap`), whose
underlying simplicial set is the set-level `ptDiag`; continuous coordinate functors (`TopSimpCoord`) give maps of nerve
spaces (`topDiagHom`, underlying the set-level `ptDiagHom`: `topDiagHom_forget`). The nerve space of
a product action is the product of the nerve spaces (`topDiagProdIso`). This is the topological form
of the product splitting `ptDiagProdIso`, for the analytic rigid sections.
-/

open CategoryTheory Opposite Simplicial StableAdams.AlgebraicPermutativeCategories

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

variable {H : Type} [TopologicalSpace H] [Group H] [IsTopologicalGroup H]

lemma continuous_prefixProd {r : ℕ} (m : Fin (r + 1)) : Continuous fun g : Fin r → H => prefixProd g m := by
  induction m using Fin.induction with
  | zero => simp only [prefixProd_zero]; exact continuous_const
  | succ k ih => simp only [prefixProd_succ]; exact ih.mul (continuous_apply k)

/-- **A continuous simplicial action** of a topological group on a simplicial space. -/
structure TopSimpAct (X : SimplexCategoryᵒᵖ ⥤ TopCat.{0}) (H : Type) [TopologicalSpace H] [Group H]
    [IsTopologicalGroup H] where
  /-- the underlying simplicial action -/
  D : SimpActData (X ⋙ forget TopCat) H
  cont : ∀ s, Continuous (X := X.obj s × H) (Y := X.obj s) fun p => (D.act s).act p.1 p.2

variable {X : SimplexCategoryᵒᵖ ⥤ TopCat.{0}}

lemma continuous_nerveMap (A : TopSimpAct X H) {s t : SimplexCategoryᵒᵖ} (α : s ⟶ t) :
    Continuous (X := X.obj s × (Fin s.unop.len → H)) (Y := X.obj t × (Fin t.unop.len → H))
      fun p => nerveOp (A.D.act t) α.unop ((X ⋙ forget TopCat).map α p.1, p.2) := by
  have h1 : Continuous (X := X.obj s × (Fin s.unop.len → H)) (Y := X.obj t)
      fun p => (A.D.act t).act ((X ⋙ forget TopCat).map α p.1) (prefixProd p.2 (α.unop.toOrderHom 0)) :=
    (A.cont t).comp (((X.map α).hom.continuous.comp continuous_fst).prodMk
      ((continuous_prefixProd (α.unop.toOrderHom 0)).comp continuous_snd))
  have h2 : Continuous (X := X.obj s × (Fin s.unop.len → H)) (Y := Fin t.unop.len → H)
      fun p k => (prefixProd p.2 (α.unop.toOrderHom k.castSucc))⁻¹ * prefixProd p.2 (α.unop.toOrderHom k.succ) :=
    continuous_pi fun k => ((continuous_prefixProd _).comp continuous_snd).inv.mul
      ((continuous_prefixProd _).comp continuous_snd)
  exact h1.prodMk h2

/-- **The diagonal action nerve as a simplicial space**: `s ↦ X_s × H^s` with the nerve operators. -/
def topDiag (A : TopSimpAct X H) : SimplexCategoryᵒᵖ ⥤ TopCat.{0} where
  obj s := TopCat.of (X.obj s × (Fin s.unop.len → H))
  map {_ t} α := TopCat.ofHom ⟨fun p => nerveOp (A.D.act t) α.unop ((X ⋙ forget TopCat).map α p.1, p.2),
    continuous_nerveMap A α⟩
  map_id s := ConcreteCategory.hom_ext _ _ fun p => ConcreteCategory.congr_hom ((ptDiag A.D).map_id s) p
  map_comp α β := ConcreteCategory.hom_ext _ _ fun p => ConcreteCategory.congr_hom ((ptDiag A.D).map_comp α β) p

variable {X' : SimplexCategoryᵒᵖ ⥤ TopCat.{0}} {H' : Type} [TopologicalSpace H'] [Group H'] [IsTopologicalGroup H']

/-- A continuous simplicial coordinate functor. -/
structure TopSimpCoord (A : TopSimpAct X H) (A' : TopSimpAct X' H') where
  /-- the underlying coordinate functor -/
  Ψ : SimpCoord A.D A'.D
  contF : ∀ s, Continuous (X := X.obj s) (Y := X'.obj s) fun x => (Ψ.Φ s).F x
  contL : ∀ s, Continuous (X := X.obj s × H) (Y := H') fun p => (Ψ.Φ s).L p.1 p.2

/-- **The map of diagonal nerve spaces of a continuous coordinate functor.** -/
def TopSimpCoord.topDiagHom {A : TopSimpAct X H} {A' : TopSimpAct X' H'} (Ψ : TopSimpCoord A A') :
    topDiag A ⟶ topDiag A' where
  app s := TopCat.ofHom ⟨(Ψ.Ψ.Φ s).op, by
    have h2 : Continuous (X := X.obj s × (Fin s.unop.len → H)) (Y := Fin s.unop.len → H')
        fun p k => (Ψ.Ψ.Φ s).L ((A.D.act s).act p.1 (prefixProd p.2 k.castSucc)) (p.2 k) :=
      continuous_pi fun k => (Ψ.contL s).comp (((A.cont s).comp (continuous_fst.prodMk
        ((continuous_prefixProd k.castSucc).comp continuous_snd))).prodMk ((continuous_apply k).comp continuous_snd))
    exact ((Ψ.contF s).comp continuous_fst).prodMk h2⟩
  naturality _ _ α := ConcreteCategory.hom_ext _ _ fun p => ConcreteCategory.congr_hom (Ψ.Ψ.ptDiagHom.naturality α) p

/-- The underlying map of simplicial sets is the set-level diagonal nerve map. -/
lemma topDiagHom_forget {A : TopSimpAct X H} {A' : TopSimpAct X' H'} (Ψ : TopSimpCoord A A') (s : SimplexCategoryᵒᵖ)
    (p : X.obj s × (Fin s.unop.len → H)) : (Ψ.topDiagHom.app s) p = (Ψ.Ψ.ptDiagHom.app s) p := rfl

/-! ### Products -/

variable {X1 X2 : SimplexCategoryᵒᵖ ⥤ TopCat.{0}} {H1 H2 : Type} [TopologicalSpace H1] [Group H1]
  [IsTopologicalGroup H1] [TopologicalSpace H2] [Group H2] [IsTopologicalGroup H2]

/-- The product of two continuous simplicial actions. -/
def prodTopAct (A1 : TopSimpAct X1 H1) (A2 : TopSimpAct X2 H2) : TopSimpAct (topProd X1 X2) (H1 × H2) where
  D :=
    { act := fun s => prodAct (A1.D.act s) (A2.D.act s)
      equivariant := fun α x g => Prod.ext (A1.D.equivariant α x.1 g.1) (A2.D.equivariant α x.2 g.2) }
  cont s := ((A1.cont s).comp ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))).prodMk
    ((A2.cont s).comp ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))

/-- **The diagonal nerve space of a product action is the product of the diagonal nerve spaces.** -/
def topDiagProdIso (A1 : TopSimpAct X1 H1) (A2 : TopSimpAct X2 H2) :
    topDiag (prodTopAct A1 A2) ≅ topProd (topDiag A1) (topDiag A2) :=
  NatIso.ofComponents (fun s =>
    { hom := TopCat.ofHom ⟨fun p => ((p.1.1, fun k => (p.2 k).1), (p.1.2, fun k => (p.2 k).2)), by fun_prop⟩
      inv := TopCat.ofHom ⟨fun p => ((p.1.1, p.2.1), fun k => (p.1.2 k, p.2.2 k)), by fun_prop⟩
      hom_inv_id := rfl
      inv_hom_id := rfl })
    fun {s t} α => ConcreteCategory.hom_ext _ _ fun p => by
      obtain ⟨x, g⟩ := p
      exact congrArg (fun z => ((z.1.1, fun k => (z.2 k).1), (z.1.2, fun k => (z.2 k).2)))
        (nerveOp_prodAct (A1.D.act t) (A2.D.act t) α.unop
          (ConcreteCategory.hom (X1.map α) x.1, ConcreteCategory.hom (X2.map α) x.2) g)

end StableAdams.ArithmeticFractureSquare.PointNerve
