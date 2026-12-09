module

public import StableAdams.AlgebraicTopology.BarConstruction.Monad.PointwiseMonad
public import StableAdams.AlgebraicTopology.GammaSpace.FreeAlgebraMonad.PowerDiagram
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The diagonal of a simplicial algebra is an algebra

Both monads are
computed degreewise, so they commute with the diagonal of bisimplicial objects, compatibly with the
units and multiplications (`UniverseGeneralGammaRectification.PowerDiag.Compat`):

* `compatT : Compat (pointwise Tmonad) Tmonad diagT`, with identity components
  `T (diag V) = diag (T ∘ V)`;
* `diagRP`: the diagonal of a simplicial reduced `Π`-diagram (objectwise), and
  `compatD : Compat (pointwise Dmonad) Dmonad diagRP`, whose components relabel the coend
  representatives `[d, x]`;
* hence `diagAlgT`, `diagAlgD` (`liftAlg`): the diagonal of a simplicial `T`- (resp. `D`-)
  algebra is a `T`- (resp. `D`-) algebra, with structure map the row structure maps applied in
  the diagonal degree.

Universe-general: the label universe is an arbitrary `u`.
-/

open CategoryTheory Opposite Simplicial

noncomputable section

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.DiagAlg

open StableAdams.GammaSpaceHomotopyTheory.MonadicBarRectification.PW StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PowerDiag StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PiSegal StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.Coend StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralFreeAlgebraMonad.FreeEU StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.FreeE StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.BarrattEccles
open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.BEOp hiding EDiagram ofGamma isReduced_ofGamma

/-! ### The free `ℰ`-algebra monad commutes with the diagonal -/

/-- The diagonal of bisimplicial pointed sets. -/
abbrev diagT : (SimplexCategoryᵒᵖ ⥤ PtSSet.{u}) ⥤ PtSSet.{u} := diagFun Pointed.{u}

lemma T_diag_map (V : SimplexCategoryᵒᵖ ⥤ PtSSet.{u}) {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l)
    (u : ((Tmonad.obj (diagT.obj V)).obj k)) :
    ((Tmonad.obj (diagT.obj V)).map θ).toFun u =
      ((diagT.obj (V ⋙ Tmonad.toFunctor)).map θ).toFun u := by
  induction u using Quot.ind with
  | mk a =>
    obtain ⟨r, x, z⟩ := a
    change mk ⟨r, (barrattEccles.O r).map θ x, _⟩ =
      mk ⟨r, (barrattEccles.O r).map θ ((barrattEccles.O r).map (𝟙 k) x), _⟩
    rw [Functor.map_id_apply]
    rfl

/-- `T (diag V) ≅ diag (T ∘ V)`, identity components. -/
def lamT : diagT ⋙ Tmonad.toFunctor ≅ (pointwise SimplexCategoryᵒᵖ Tmonad).toFunctor ⋙ diagT :=
  NatIso.ofComponents
    (fun V => NatIso.ofComponents (fun k => Iso.refl _) fun θ => Pointed.Hom.ext <| funext fun u =>
      T_diag_map V θ u)
    fun φ => NatTrans.ext <| funext fun k => Pointed.Hom.ext <| funext fun u => rfl

/-- **The diagonal commutes with `T`, compatibly with the monad structure.** -/
def compatT : Compat (pointwise SimplexCategoryᵒᵖ Tmonad) Tmonad diagT where
  lam := lamT
  unit V := NatTrans.ext <| funext fun k => Pointed.Hom.ext <| funext fun u => rfl
  mul V := NatTrans.ext <| funext fun k => Pointed.Hom.ext <| funext fun u => by
    induction u using Quot.ind with
    | mk a =>
      obtain ⟨r, x, z⟩ := a
      change muSet (mk ⟨r, x, z⟩) = muSet (mk ⟨r, (barrattEccles.O r).map (𝟙 k) x, _⟩)
      rw [Functor.map_id_apply]
      rfl

/-- **The diagonal of a simplicial `T`-algebra is a `T`-algebra.** -/
def diagAlgT : (pointwise SimplexCategoryᵒᵖ Tmonad).Algebra ⥤ Tmonad.{u}.Algebra := liftAlg compatT

lemma diagAlgT_obj_A (V : (pointwise SimplexCategoryᵒᵖ Tmonad).Algebra) :
    (diagAlgT.obj V).A = diagT.obj V.A := rfl

/-! ### The diagonal of a simplicial reduced `Π`-diagram -/

/-- The diagonal, objectwise. -/
def diagRPobj (W : SimplexCategoryᵒᵖ ⥤ RedPi) : PiCat ⥤ PtSSet.{u} :=
  (W ⋙ redProp.ι).flip ⋙ diagT

lemma diagRPobj_reduced (W : SimplexCategoryᵒᵖ ⥤ RedPi) : redProp (diagRPobj W) :=
  fun k => (W.obj k).property k

/-- **The diagonal of simplicial reduced `Π`-diagrams.** -/
def diagRP : (SimplexCategoryᵒᵖ ⥤ RedPi) ⥤ RedPi where
  obj W := ⟨diagRPobj W, diagRPobj_reduced W⟩
  map φ := ObjectProperty.homMk (Functor.whiskerRight
    ((flipFunctor _ _ _).map (Functor.whiskerRight φ redProp.ι)) diagT)
  map_id _ := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun _ => NatTrans.ext <|
    funext fun _ => rfl
  map_comp _ _ := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun _ => NatTrans.ext <|
    funext fun _ => rfl

lemma diagRP_obj_obj (W : SimplexCategoryᵒᵖ ⥤ RedPi) (n : PiCat) (k : SimplexCategoryᵒᵖ) :
    ((diagRP.obj W).obj.obj n).obj k = ((W.obj k).obj.obj n).obj k := rfl

/-- Relabel a coend representative of `D (diag W)` as one of `D (W_k)`. -/
def relab (W : SimplexCategoryᵒᵖ ⥤ RedPi) (n : PiCat) (k : SimplexCategoryᵒᵖ) :
    DSet (diagRP.obj W).obj n k → DSet (W.obj k).obj n k :=
  DSet.lift (fun _ d x => DSet.mk (X := (W.obj k).obj) d x) fun u d x =>
    DSet.mk_rel (X := (W.obj k).obj) u d x

/-- The inverse relabelling. -/
def relabInv (W : SimplexCategoryᵒᵖ ⥤ RedPi) (n : PiCat) (k : SimplexCategoryᵒᵖ) :
    DSet (W.obj k).obj n k → DSet (diagRP.obj W).obj n k :=
  DSet.lift (fun _ d x => DSet.mk (X := (diagRP.obj W).obj) d x) fun u d x =>
    DSet.mk_rel (X := (diagRP.obj W).obj) u d x

lemma relab_mk (W : SimplexCategoryᵒᵖ ⥤ RedPi) (n : PiCat) (k : SimplexCategoryᵒᵖ) {m : PiCat}
    (d : DHom k.unop.len m.obj n.obj) (x : ((W.obj k).obj.obj m).obj k) :
    relab W n k (DSet.mk d x) = DSet.mk d x := rfl

/-- The relabelling, as a pointed bijection. -/
def relabIso (W : SimplexCategoryᵒᵖ ⥤ RedPi) (n : PiCat) (k : SimplexCategoryᵒᵖ) :
    ((Dmonad.obj (diagRP.obj W)).obj.obj n).obj k ≅
      ((diagRP.obj ((pointwise SimplexCategoryᵒᵖ Dmonad).obj W)).obj.obj n).obj k :=
  Pointed.Iso.mk
    { toFun := relab W n k
      invFun := relabInv W n k
      left_inv := DSet.ind fun _ _ _ => rfl
      right_inv := DSet.ind fun _ _ _ => rfl } rfl

/-- `D (diag W) ≅ diag (D ∘ W)`, on underlying `Π`-diagrams. -/
def lamDobj (W : SimplexCategoryᵒᵖ ⥤ RedPi) :
    (Dmonad.obj (diagRP.obj W)).obj ≅ (diagRP.obj ((pointwise SimplexCategoryᵒᵖ Dmonad).obj W)).obj :=
  NatIso.ofComponents
    (fun n => NatIso.ofComponents (fun k => relabIso W n k) fun _ =>
      Pointed.Hom.ext <| funext <| DSet.ind fun _ _ _ => rfl)
    fun _ => NatTrans.ext <| funext fun _ => Pointed.Hom.ext <| funext <| DSet.ind fun _ _ _ => rfl

/-- `D (diag W) ≅ diag (D ∘ W)`, natural in `W`. -/
def lamD : diagRP ⋙ Dmonad.toFunctor ≅ (pointwise SimplexCategoryᵒᵖ Dmonad).toFunctor ⋙ diagRP :=
  NatIso.ofComponents (fun W => redProp.isoMk (lamDobj W)) fun _ =>
    ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun _ => NatTrans.ext <| funext fun _ =>
      Pointed.Hom.ext <| funext <| DSet.ind fun _ _ _ => rfl

/-- **The diagonal commutes with `D`, compatibly with the monad structure.** -/
def compatD : Compat (pointwise SimplexCategoryᵒᵖ Dmonad) Dmonad diagRP where
  lam := lamD
  unit W := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun _ => NatTrans.ext <|
    funext fun _ => Pointed.Hom.ext <| funext fun _ => rfl
  mul W := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun _ => NatTrans.ext <|
    funext fun _ => Pointed.Hom.ext <| funext <| DSet.ind fun _ _ y => by
      induction y using DSet.ind with
      | h _ _ _ => rfl

/-- **The diagonal of a simplicial `D`-algebra is a `D`-algebra.** -/
def diagAlgD : (pointwise SimplexCategoryᵒᵖ Dmonad).Algebra ⥤ Dmonad.{u}.Algebra := liftAlg compatD

lemma diagAlgD_obj_A (W : (pointwise SimplexCategoryᵒᵖ Dmonad).Algebra) :
    (diagAlgD.obj W).A = diagRP.obj W.A := rfl

end StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.DiagAlg
