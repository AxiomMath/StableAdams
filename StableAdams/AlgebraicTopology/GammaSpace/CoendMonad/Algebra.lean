module

public import StableAdams.AlgebraicTopology.GammaSpace.CoendMonad.Basic
public import Mathlib.CategoryTheory.Monad.Algebra
public import StableAdams.AlgebraicTopology.GammaSpace.OperatorCategory.EnrichedDiagram
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.MappingObject.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Algebras over the coend monad are reduced enriched `𝒟`-diagrams

The Eilenberg–Moore category of
the coend monad `Coend.Dmonad` is equivalent to the category `RedEDiag` of reduced enriched
diagrams `𝒟 → sSet_*` (`UniverseGeneralGammaRectification.BEOp.EDiagram` with `IsReduced`), with morphisms the natural
pointed maps commuting with all operator actions (`algEquiv`). An algebra `a : D X ⟶ X` gives the
action `(d, x) ↦ a [d, x]` (`algToE`); a reduced enriched diagram restricts to a `Π`-diagram along
`piLift` and acts on representatives (`eToAlg`).

Universe-general version of `StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.Coend`.
-/

open CategoryTheory Opposite Simplicial

noncomputable section

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.Coend

open StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PiSegal FinPt PtSSet
open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.BEOp hiding EDiagram ofGamma isReduced_ofGamma
open StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.BEOp

/-! ### The category of reduced enriched diagrams -/

/-- Morphisms of enriched diagrams: pointed simplicial maps commuting with every operator. -/
@[ext]
structure EHom (E F : EDiagram) where
  /-- the components -/
  f : ∀ n : FinPt, E.obj n ⟶ F.obj n
  comm : ∀ {m n : FinPt} (q : ℕ) (d : DHom q m n) (x : (E.obj m).obj (op ⦋q⦌)),
    ((f n).app (op ⦋q⦌)).toFun (E.act q d x) = F.act q d (((f m).app (op ⦋q⦌)).toFun x)

/-- Reduced enriched diagrams `𝒟 → sSet_*`. -/
def RedEDiag : Type (u + 1) := {E : EDiagram // E.IsReduced}

instance : Category RedEDiag where
  Hom E F := EHom E.1 F.1
  id E := ⟨fun n => 𝟙 _, fun _ _ _ => rfl⟩
  comp φ ψ := ⟨fun n => φ.f n ≫ ψ.f n, fun q d x => by
    change ((ψ.f _).app _).toFun (((φ.f _).app _).toFun _) = _
    rw [φ.comm, ψ.comm]; rfl⟩
  id_comp _ := EHom.ext (funext fun _ => Category.id_comp _)
  comp_id _ := EHom.ext (funext fun _ => Category.comp_id _)
  assoc _ _ _ := EHom.ext (funext fun _ => Category.assoc _ _ _)

@[simp] lemma RedEDiag.id_f (E : RedEDiag) (n : FinPt) : EHom.f (𝟙 E) n = 𝟙 _ := rfl

@[simp] lemma RedEDiag.comp_f {E F G : RedEDiag} (φ : E ⟶ F) (ψ : F ⟶ G) (n : FinPt) :
    EHom.f (φ ≫ ψ) n = φ.f n ≫ ψ.f n := rfl

/-! ### From algebras to enriched diagrams -/

section AlgToE

variable (A : Dmonad.{u}.Algebra)

/-- The action of an algebra: `(d, x) ↦ a [d, x]`. -/
def algAct {m n : FinPt} (q : ℕ) (d : DHom q m n) (x : (A.A.obj.obj ⟨m⟩).obj (op ⦋q⦌)) :
    (A.A.obj.obj ⟨n⟩).obj (op ⦋q⦌) :=
  ((A.a.hom.app ⟨n⟩).app (op ⦋q⦌)).toFun (DSet.mk (X := A.A.obj) (m := ⟨m⟩) (n := ⟨n⟩) d x)

lemma algAct_id {m : FinPt} (q : ℕ) (x : (A.A.obj.obj ⟨m⟩).obj (op ⦋q⦌)) :
    algAct A q (DHom.id q m) x = x := by
  have h := congrArg (fun φ => ((φ.hom.app ⟨m⟩).app (op ⦋q⦌)).toFun x) A.unit
  exact h

lemma algAct_comp {k m n : FinPt} (q : ℕ) (f : DHom q k m) (g : DHom q m n)
    (x : (A.A.obj.obj ⟨k⟩).obj (op ⦋q⦌)) :
    algAct A q (f.comp g) x = algAct A q g (algAct A q f x) := by
  have h := congrArg (fun φ => ((φ.hom.app ⟨n⟩).app (op ⦋q⦌)).toFun
    (DSet.mk (X := Dobj A.A.obj) (m := ⟨m⟩) (n := ⟨n⟩) g
      (DSet.mk (X := A.A.obj) (m := ⟨k⟩) (n := ⟨m⟩) f x))) A.assoc
  exact h

lemma algAct_point {m n : FinPt} (q : ℕ) (f : DHom q m n) :
    algAct A q f ((A.A.obj.obj ⟨m⟩).obj (op ⦋q⦌)).point =
      ((A.A.obj.obj ⟨n⟩).obj (op ⦋q⦌)).point := by
  unfold algAct
  rw [DSet.mk_point]
  exact ((A.a.hom.app ⟨n⟩).app (op ⦋q⦌)).map_point

lemma algAct_natural {m n : FinPt} {q q' : ℕ} (θ : ⦋q'⦌ ⟶ ⦋q⦌) (f : DHom q m n)
    (x : (A.A.obj.obj ⟨m⟩).obj (op ⦋q⦌)) :
    algAct A q' (f.map θ) (((A.A.obj.obj ⟨m⟩).map θ.op).toFun x) =
      ((A.A.obj.obj ⟨n⟩).map θ.op).toFun (algAct A q f x) :=
  app_naturality_toFun (A.a.hom.app ⟨n⟩) θ.op (DSet.mk (X := A.A.obj) (m := ⟨m⟩) (n := ⟨n⟩) f x)

/-- The reduced enriched diagram of an algebra. -/
def algE : EDiagram where
  obj n := A.A.obj.obj ⟨n⟩
  act q d x := algAct A q d x
  act_natural θ f x := algAct_natural A θ f x
  act_id q x := algAct_id A q x
  act_comp q f g x := algAct_comp A q f g x
  act_point q f := algAct_point A q f

lemma algE_reduced : (algE A).IsReduced := fun q => A.A.property (op ⦋q⦌)

/-- **Algebras to reduced enriched diagrams.** -/
def algToE : Dmonad.{u}.Algebra ⥤ RedEDiag where
  obj A := ⟨algE A, algE_reduced A⟩
  map {A B} h := ⟨fun n => h.f.hom.app ⟨n⟩, fun q d x => by
    have e := congrArg (fun φ => ((φ.hom.app ⟨_⟩).app (op ⦋q⦌)).toFun
      (DSet.mk (X := A.A.obj) (m := ⟨_⟩) (n := ⟨_⟩) d x)) h.h
    exact e.symm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end AlgToE

/-! ### From enriched diagrams to algebras -/

section EToAlg

variable (E : RedEDiag)

/-- The `Π`-diagram of an enriched diagram, by restriction along `piLift`. -/
def eDiag : PiCat ⥤ PtSSet.{u} where
  obj m := E.1.obj m.obj
  map u :=
    { app := fun k => ⟨E.1.act k.unop.len (piLift _ u.hom), E.1.act_point _ _⟩
      naturality := fun k l θ => Pointed.Hom.ext <| funext fun x => by
        obtain ⟨⟨k⟩⟩ := k
        obtain ⟨⟨l⟩⟩ := l
        obtain ⟨θ⟩ := θ
        change E.1.act l (piLift l u.hom) _ = _
        rw [← piLift_map θ u.hom]
        exact E.1.act_natural θ _ x }
  map_id m := NatTrans.ext <| funext fun k => Pointed.Hom.ext <| funext fun x => by
    obtain ⟨⟨k⟩⟩ := k
    exact E.1.act_id k x
  map_comp u v := NatTrans.ext <| funext fun k => Pointed.Hom.ext <| funext fun x => by
    obtain ⟨⟨k⟩⟩ := k
    change E.1.act k (piLift k (u.hom ≫ v.hom)) x = E.1.act k _ (E.1.act k _ x)
    rw [← piLift_comp u.property v.property]
    exact E.1.act_comp k _ _ x

lemma eDiag_reduced : redProp (eDiag E) := by
  rintro ⟨⟨k⟩⟩
  exact E.2 k

/-- The structure map `[d, x] ↦ d · x`. -/
def eStrSet {n : PiCat} {k : SimplexCategoryᵒᵖ} : DSet (eDiag E) n k → (E.1.obj n.obj).obj k :=
  match k with
  | ⟨⟨q⟩⟩ => DSet.lift (fun _ d x => E.1.act q d x) fun _ d x => E.1.act_comp q _ d x

lemma eStrSet_mk {n m : PiCat} (q : ℕ) (d : DHom q m.obj n.obj) (x : (E.1.obj m.obj).obj (op ⦋q⦌)) :
    eStrSet E (DSet.mk (X := eDiag E) (k := op ⦋q⦌) d x) = E.1.act q d x := rfl

/-- The algebra structure of an enriched diagram. -/
def eStr : Dfun.obj ⟨eDiag E, eDiag_reduced E⟩ ⟶ ⟨eDiag E, eDiag_reduced E⟩ :=
  ObjectProperty.homMk
    { app := fun n =>
        { app := fun k => ⟨eStrSet E, by
            obtain ⟨⟨q⟩⟩ := k
            exact E.1.act_point q _⟩
          naturality := fun k l θ => Pointed.Hom.ext <| funext <| DSet.ind fun m d x => by
            obtain ⟨⟨k⟩⟩ := k
            obtain ⟨⟨l⟩⟩ := l
            obtain ⟨θ⟩ := θ
            exact E.1.act_natural θ d x }
      naturality := fun n n' v => NatTrans.ext <| funext fun k => Pointed.Hom.ext <| funext <|
        DSet.ind fun m d x => by
          obtain ⟨⟨q⟩⟩ := k
          exact E.1.act_comp q d _ x }

/-- **The algebra of a reduced enriched diagram.** -/
def eAlg : Dmonad.{u}.Algebra where
  A := ⟨eDiag E, eDiag_reduced E⟩
  a := eStr E
  unit := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun n => NatTrans.ext <|
    funext fun k => Pointed.Hom.ext <| funext fun x => by
      obtain ⟨⟨q⟩⟩ := k
      exact E.1.act_id q x
  assoc := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun n => NatTrans.ext <|
    funext fun k => Pointed.Hom.ext <| funext <| DSet.ind fun m d y => by
      induction y using DSet.ind with
      | h m' e x =>
        obtain ⟨⟨q⟩⟩ := k
        exact E.1.act_comp q e d x

/-- **Reduced enriched diagrams to algebras.** -/
def eToAlg : RedEDiag ⥤ Dmonad.{u}.Algebra where
  obj E := eAlg E
  map {E F} φ :=
    { f := ObjectProperty.homMk
        { app := fun m =>
            { app := fun k => φ.f m.obj |>.app k
              naturality := fun k l θ => (φ.f m.obj).naturality θ }
          naturality := fun m m' u => NatTrans.ext <| funext fun k => Pointed.Hom.ext <|
            funext fun x => by
              obtain ⟨⟨q⟩⟩ := k
              exact φ.comm q (piLift q u.hom) x }
      h := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun n => NatTrans.ext <|
        funext fun k => Pointed.Hom.ext <| funext <| DSet.ind fun m d x => by
          obtain ⟨⟨q⟩⟩ := k
          exact (φ.comm q d x).symm }
  map_id _ := Monad.Algebra.Hom.ext (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ => rfl)))
  map_comp _ _ :=
    Monad.Algebra.Hom.ext (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ => rfl)))

end EToAlg

/-! ### The equivalence -/

end StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.Coend
