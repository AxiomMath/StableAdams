module

public import StableAdams.AlgebraicTopology.Completion.Product.LinearHom
public import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.HomotopyInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Joint linear matching for bicosimplicial simplicial sets

Supporting API for `affine-completion-finite-product-projections`: the content of
`bicosimplicial-linear-joint-matching` and `bicosimplicial-iterated-totalization` used by
`proof-double-affine-resolution-product-span` ("both iterated totalizations are Reedy fibrant in
the remaining direction").

A bicosimplicial simplicial set is `W : SimplexCategory ⥤ CosimplicialObject SSet`; `W.obj ⦋j⦌` is
cosimplicial in the *inner* index `i`, and `j` is the *outer* index. A `JointLinear R W` structure
gives every `W^{j,i}` a simplicial `R`-module structure for which all codegeneracies and all
positive cofaces, in both directions, are linear. Then:

* `JointLinear.flip`: the same data for the transposed object `W.flip`;
* `Q W m`, `qmap W m`: the outer matching objects, cosimplicial in the inner index, and the
  outer matching map `W^{m+1} ⟶ Q W m`;
* `totMatchIso`: the matching object of `W ⋙ Tot` is `Tot (Q W m)`, compatibly with matching maps;
* `JointLinear.reedyFib_qmap`: the outer matching maps are Reedy fibrations in the inner direction
  (the joint relative matching maps are split linear surjections);
* `JointLinear.reedyFibrant_tot`: **`j ↦ Tot (W^{j,•})` is Reedy fibrant**, and by `flip` also
  `i ↦ Tot (W^{•,i})`.
-/

open CategoryTheory Limits Opposite Simplicial MorphismProperty HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.AffineProducts

open StableAdams.ArithmeticFractureSquare.Reedy StableAdams.ArithmeticFractureSquare.Totalization

variable (R : Type u) [Ring R]

/-- Joint linear structure on a bicosimplicial simplicial set `W` (outer index `j`, inner `i`). -/
structure JointLinear (W : SimplexCategory ⥤ CosimplicialObject SSet.{u}) where
  /-- The simplicial module structure on `W^{j,i}`. -/
  M : ℕ → ℕ → SimplicialObject (ModuleCat.{u} R)
  /-- Its underlying simplicial set is `W^{j,i}`. -/
  e : ∀ j i, M j i ⋙ forget (ModuleCat.{u} R) ≅ (W.obj ⦋j⦌).obj ⦋i⦌
  /-- Inner codegeneracies. -/
  sI : ∀ j i (_ : Fin (i + 1)), M j (i + 1) ⟶ M j i
  sI_comm : ∀ j i a, Functor.whiskerRight (sI j i a) (forget _) ≫ (e j i).hom =
    (e j (i + 1)).hom ≫ (W.obj ⦋j⦌).σ a
  /-- Inner positive cofaces. -/
  dI : ∀ j i (a : Fin (i + 2)), a ≠ 0 → (M j i ⟶ M j (i + 1))
  dI_comm : ∀ j i a ha, Functor.whiskerRight (dI j i a ha) (forget _) ≫ (e j (i + 1)).hom =
    (e j i).hom ≫ (W.obj ⦋j⦌).δ a
  /-- Outer codegeneracies. -/
  sO : ∀ j i (_ : Fin (j + 1)), M (j + 1) i ⟶ M j i
  sO_comm : ∀ j i b, Functor.whiskerRight (sO j i b) (forget _) ≫ (e j i).hom =
    (e (j + 1) i).hom ≫ (W.map (SimplexCategory.σ b)).app ⦋i⦌
  /-- Outer positive cofaces. -/
  dO : ∀ j i (b : Fin (j + 2)), b ≠ 0 → (M j i ⟶ M (j + 1) i)
  dO_comm : ∀ j i b hb, Functor.whiskerRight (dO j i b hb) (forget _) ≫ (e (j + 1) i).hom =
    (e j i).hom ≫ (W.map (SimplexCategory.δ b)).app ⦋i⦌

variable {R}

/-! ### Matching data of the outer direction -/

section Q

variable (W : SimplexCategory ⥤ CosimplicialObject SSet.{u})

/-- The outer matching objects in degree `m + 1`, cosimplicial in the inner index. -/
def Q (m : ℕ) : CosimplicialObject SSet.{u} := W.flip ⋙ matchingSSetFunctor m

lemma Q_obj (m : ℕ) (i : SimplexCategory) : (Q W m).obj i = matchingSSet (W.flip.obj i) m := rfl

/-- The outer matching map `W^{m+1} ⟶ Q W m`. -/
def qmap (m : ℕ) : W.obj ⦋m + 1⦌ ⟶ Q W m where
  app i := matchingMapSSet (W.flip.obj i) m
  naturality _ _ α := (matchingMapSSet_naturality (W.flip.map α) m).symm

/-- The tuple projections `Q W m ⟶ W^m`. -/
def qproj (m : ℕ) (a : Fin (m + 1)) : Q W m ⟶ W.obj ⦋m⦌ where
  app _ :=
    { app _ := TypeCat.ofHom fun t => t.1 a
      naturality _ _ _ := rfl }
  naturality _ _ _ := rfl

/-- The forward map of `totMatchIso` on `p`-simplices. -/
def totMatchFun (m : ℕ) (p : SimplexCategoryᵒᵖ) (t : (matchingSSet (W ⋙ Tot) m).obj p) :
    cyl.obj p.unop ⟶ Q W m where
  app i :=
    { app p' := TypeCat.ofHom fun y =>
        ⟨fun a => (((t.1 a : cyl.obj p.unop ⟶ W.obj ⦋m⦌).app i).app p' y), by
          rcases m with _ | k
          · trivial
          · intro a b hab hb
            have := t.2 a b hab hb
            change (t.1 ⟨b, hb⟩ : cyl.obj p.unop ⟶ _) ≫ W.map (SimplexCategory.σ _) =
              (t.1 ⟨a, _⟩ : cyl.obj p.unop ⟶ _) ≫ W.map (SimplexCategory.σ _) at this
            exact congrArg (fun g => (g.app i).app p' y) this⟩
      naturality p₁ p₂ θ := by
        ext y
        apply Subtype.ext
        funext a
        exact NatTrans.naturality_apply ((t.1 a : cyl.obj p.unop ⟶ W.obj ⦋m⦌).app i) θ y }
  naturality i i' α := by
    ext p' : 2
    ext y
    apply Subtype.ext
    funext a
    exact congrArg (fun g => g.app p' y) ((t.1 a : cyl.obj p.unop ⟶ W.obj ⦋m⦌).naturality α)

/-- The inverse map of `totMatchIso` on `p`-simplices. -/
def totMatchInv (m : ℕ) (p : SimplexCategoryᵒᵖ) (z : cyl.obj p.unop ⟶ Q W m) :
    (matchingSSet (W ⋙ Tot) m).obj p :=
  ⟨fun a => (z ≫ qproj W m a : cyl.obj p.unop ⟶ W.obj ⦋m⦌), by
    rcases m with _ | k
    · trivial
    · intro a b hab hb
      change (z ≫ qproj W _ _) ≫ W.map (SimplexCategory.σ _) =
        (z ≫ qproj W _ _) ≫ W.map (SimplexCategory.σ _)
      ext i p' y
      exact (((z.app i).app p' y).2 a b hab hb)⟩

lemma cylHom_ext {p : SimplexCategoryᵒᵖ} {m : ℕ} {z z' : cyl.obj p.unop ⟶ Q W m}
    (h : ∀ i p' y (a : Fin (m + 1)), ((z.app i).app p' y).1 a = ((z'.app i).app p' y).1 a) :
    z = z' := by
  ext i p' y
  exact Subtype.ext (funext fun a => h i p' y a)

/-- **The matching object of `j ↦ Tot W^j` is the totalization of the outer matching objects.** -/
def totMatchIso (m : ℕ) : matchingSSet (W ⋙ Tot) m ≅ Tot.obj (Q W m) :=
  NatIso.ofComponents
    (fun p => Equiv.toIso
      { toFun := totMatchFun W m p
        invFun := totMatchInv W m p
        left_inv t := by
          apply Subtype.ext
          funext a
          rfl
        right_inv z := cylHom_ext W fun _ _ _ _ => rfl })
    (fun θ => by
      ext t
      exact cylHom_ext W fun _ _ _ _ => rfl)

/-- The identification intertwines the matching maps. -/
theorem matchingMapSSet_totMatchIso (m : ℕ) :
    matchingMapSSet (W ⋙ Tot) m ≫ (totMatchIso W m).hom = Tot.map (qmap W m) := by
  ext p z
  exact cylHom_ext W fun _ _ _ _ => rfl

end Q

namespace JointLinear

variable {W : SimplexCategory ⥤ CosimplicialObject SSet.{u}} (JL : JointLinear R W)

/-- The inner linear structure of `W^{j,•}`. -/
def innerLS (j : ℕ) : LinearStructure R (W.obj ⦋j⦌) where
  M := JL.M j
  e := JL.e j
  s := JL.sI j
  s_comm := JL.sI_comm j
  d := JL.dI j
  d_comm := JL.dI_comm j

/-- The outer linear structure of `W^{•,i}`. -/
def outerLS (i : ℕ) : LinearStructure R (W.flip.obj ⦋i⦌) where
  M j := JL.M j i
  e j := JL.e j i
  s j b := JL.sO j i b
  s_comm j b := JL.sO_comm j i b
  d j b hb := JL.dO j i b hb
  d_comm j b hb := JL.dO_comm j i b hb

/-- The transposed joint structure. -/
def flip : JointLinear R W.flip where
  M i j := JL.M j i
  e i j := JL.e j i
  sI i j b := JL.sO j i b
  sI_comm i j b := JL.sO_comm j i b
  dI i j b hb := JL.dO j i b hb
  dI_comm i j b hb := JL.dO_comm j i b hb
  sO i j a := JL.sI j i a
  sO_comm i j a := JL.sI_comm j i a
  dO i j a ha := JL.dI j i a ha
  dO_comm i j a ha := JL.dI_comm j i a ha

/-- Inner codegeneracies are linear maps of outer linear structures. -/
def innerσHom (i : ℕ) (a : Fin (i + 1)) :
    LinearHom (JL.outerLS (i + 1)) (JL.outerLS i) (W.flip.map (SimplexCategory.σ a)) where
  f j := JL.sI j i a
  comm j := JL.sI_comm j i a

/-- Inner positive cofaces are linear maps of outer linear structures. -/
def innerδHom (i : ℕ) (a : Fin (i + 2)) (ha : a ≠ 0) :
    LinearHom (JL.outerLS i) (JL.outerLS (i + 1)) (W.flip.map (SimplexCategory.δ a)) where
  f j := JL.dI j i a ha
  comm j := JL.dI_comm j i a ha

/-- The linear structure on the outer matching objects (inner direction). -/
def LQ (m : ℕ) : LinearStructure R (Q W m) where
  M i := (JL.outerLS i).matchingMod m
  e i := (JL.outerLS i).matchingIso m
  s i a := (JL.innerσHom i a).matchingModMap m
  s_comm i a := (JL.innerσHom i a).matchingIso_comm m
  d i a ha := (JL.innerδHom i a ha).matchingModMap m
  d_comm i a ha := (JL.innerδHom i a ha).matchingIso_comm m

/-- The outer matching map is linear. -/
def qHom (m : ℕ) : LinearHom (JL.innerLS (m + 1)) (JL.LQ m) (qmap W m) where
  f i := (JL.outerLS i).matchingMapMod m
  comm i := (JL.outerLS i).matchingIso_comm m

open StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.Reedy StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.SimplexReedy
  SSet.modelCategoryQuillen in
include JL in
/-- **Joint linear matching**: the outer matching maps are Reedy fibrations in the inner
direction. -/
theorem reedyFib_qmap (m : ℕ) : reedyFib reedy SSet.{u} (qmap W m) :=
  reedyFib_of_linearHom (JL.qHom m) (fun i => (JL.outerLS i).matchingSection m)
    (fun i => (JL.outerLS i).matchingSection_spec m)

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

open StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.Reedy StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.SimplexReedy
  SSet.modelCategoryQuillen in
include JL in
/-- **The iterated totalization `j ↦ Tot (W^{j,•})` is Reedy fibrant.** -/
theorem reedyFibrant_tot : ReedyFibrant (W ⋙ Tot) := by
  intro n
  rcases n with _ | m
  · have h0 := (StableAdams.ArithmeticFractureSquare.CosimplicialReedyFibrancy.Reedy.reedyFibrant_iff_reedyFib _).1
      (JL.innerLS 0).reedyFibrant
    have := StableAdams.ArithmeticFractureSquare.BKCoefficient.tot_kanComplex_of_reedyFib (W.obj ⦋0⦌) h0
    exact this
  · have hfib := (StableAdams.ArithmeticFractureSquare.BKCoefficient.tot_fibration_of_reedyFib (qmap W m)
      (JL.reedyFib_qmap m)).2
    constructor
    refine ((fibrations SSet.{u}).arrow_mk_iso_iff ?_).2 hfib.mem
    exact CategoryTheory.Arrow.isoMk (Iso.refl _) (totMatchIso W m)
      (by
        simp only [CategoryTheory.Arrow.mk_left, CategoryTheory.Arrow.mk_right,
          CategoryTheory.Arrow.mk_hom, Iso.refl_hom, Category.id_comp]
        exact (matchingMapSSet_totMatchIso W m).symm)

include JL in
/-- The transposed iterated totalization `i ↦ Tot (W^{•,i})` is Reedy fibrant. -/
theorem reedyFibrant_tot_flip : ReedyFibrant (W.flip ⋙ Tot) := JL.flip.reedyFibrant_tot

end JointLinear

end StableAdams.ArithmeticFractureSquare.AffineProducts
