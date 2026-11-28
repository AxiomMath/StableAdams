module

public import StableAdams.AlgebraicTopology.SimplicialSet.BoundaryFaceColimit
public import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Topology.Sheaves.Presheaf
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Latching objects of `K ⊗ Δ[•]`

For a simplicial set `K`, `tensorDelta K = K ⊗ Δ[•]` is the cosimplicial simplicial set
`[n] ↦ K ⊗ Δ[n]`. For the Reedy structure `SimplexReedy.reedy` on `Δ`:

* `boundaryLatchIsColimit`: `∂Δ[n]` is the latching object of `Δ[•]` at `[n]` (the colimit of
  the proper faces, reindexed from `StableAdams.GammaSpaceHomotopyTheory.Diagonal.faceCoconeIsColimit`);
* `latchTensorIso`: the latching object of `K ⊗ Δ[•]` at `[n]` is `K ⊗ ∂Δ[n]`, compatibly with
  the latching map (`latchTensorIso_hom_latchMap`) and natural in `K` (`latchFMap_latchTensorIso`);
* `relLatchPushoutObjObj`: the relative latching map of `f ▷ Δ[•]` at `[n]` is the
  pushout-product of `f` with `∂Δ[n] ↪ Δ[n]`;
* `mono_relLatch_tensorDeltaMap`, `anodyne_relLatch_horn`: for a subcomplex inclusion the
  relative latching maps are monomorphisms, and for a horn inclusion anodyne extensions.
-/

open CategoryTheory Limits Opposite Simplicial MorphismProperty MonoidalCategory
  CartesianMonoidalCategory HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCoefficient

open StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.Reedy StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.SimplexReedy
  StableAdams.GammaSpaceHomotopyTheory.Diagonal SSet

/-- `K ⊗ Δ[•]`. -/
abbrev tensorDelta (K : SSet.{u}) : CosimplicialObject SSet.{u} :=
  SSet.stdSimplex ⋙ tensorLeft K

/-- `f ▷ Δ[•]`. -/
@[simps]
def tensorDeltaMap {K L : SSet.{u}} (f : K ⟶ L) : tensorDelta K ⟶ tensorDelta L where
  app n := f ▷ SSet.stdSimplex.obj n
  naturality _ _ α := (whisker_exchange f (SSet.stdSimplex.map α)).symm

lemma tensorDeltaMap_comp {K L M : SSet.{u}} (f : K ⟶ L) (g : L ⟶ M) :
    tensorDeltaMap (f ≫ g) = tensorDeltaMap f ≫ tensorDeltaMap g := by
  exact NatTrans.ext (funext fun n => comp_whiskerRight f g _)

/-! ### The latching index of `[m]` versus the proper faces -/

/-- Latching index objects (proper monomorphisms into `[m]`) as proper faces. -/
def latchToFace (m : ℕ) : LatchObj (monomorphisms SimplexCategory) ⦋m⦌ ⥤ (Face m)ᵒᵖ where
  obj a := op (Face.mk' a.hom a.dir (by
    have := LatchObj.deg_lt (r := reedy) a
    simpa [reedy] using this))
  map {a b} g := Quiver.Hom.op
    (⟨g.hom.op, g.dir, by
      change b.hom.op ≫ g.hom.op = a.hom.op
      rw [← op_comp, g.w]⟩ : MatchHom _ _)

/-- Proper faces as latching index objects. -/
def faceToLatch (m : ℕ) : (Face m)ᵒᵖ ⥤ LatchObj (monomorphisms SimplexCategory) ⦋m⦌ where
  obj b := ⟨b.unop.tgt.unop, b.unop.hom.unop, b.unop.inv, fun h => by
    have h1 := congrArg SimplexCategory.len (eq_of_identities h)
    have h2 := Face.len_lt b.unop
    simp only at h1 h2
    omega⟩
  map {a b} g := ⟨g.unop.hom.unop, g.unop.inv, by
    change g.unop.hom.unop ≫ b.unop.hom.unop = a.unop.hom.unop
    rw [← unop_comp, g.unop.w]⟩

/-- The latching index of `[m]` is the opposite of the face index. -/
def latchFaceEquiv (m : ℕ) : LatchObj (monomorphisms SimplexCategory) ⦋m⦌ ≌ (Face m)ᵒᵖ where
  functor := latchToFace m
  inverse := faceToLatch m
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by
    apply LatchObj.hom_ext; rfl)
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by
    apply Quiver.Hom.unop_inj; apply MatchObj.hom_ext; rfl)
  functor_unitIso_comp _ := by apply Quiver.Hom.unop_inj; apply MatchObj.hom_ext; rfl

/-- The latching diagram of `Δ[•]` at `[m]`. -/
abbrev deltaLatchDiag (m : ℕ) : LatchObj (monomorphisms SimplexCategory) ⦋m⦌ ⥤ SSet.{u} :=
  latchDiag reedy (le_refl (reedy.deg ⦋m⦌)) ⋙ restr reedy SSet.stdSimplex.{u} (reedy.deg ⦋m⦌)

/-- The cocone of proper faces on `∂Δ[m]`, indexed by the latching index. -/
def boundaryLatchCocone (m : ℕ) : Cocone (deltaLatchDiag.{u} m) :=
  (faceCocone.{u} m).whisker (latchFaceEquiv m).functor

@[simp]
lemma boundaryLatchCocone_ι_app (m : ℕ) (a : LatchObj (monomorphisms SimplexCategory) ⦋m⦌) :
    (boundaryLatchCocone.{u} m).ι.app a ≫ (∂Δ[m]).ι = SSet.stdSimplex.map a.hom := rfl

/-- **`∂Δ[m]` is the latching object of `Δ[•]` at `[m]`.** -/
def boundaryLatchIsColimit (m : ℕ) : IsColimit (boundaryLatchCocone.{u} m) :=
  (faceCoconeIsColimit.{u} m).whiskerEquivalence (latchFaceEquiv m)

/-! ### Latching objects of `K ⊗ Δ[•]` -/

/-- The cocone `K ⊗ Δ[k] ⟶ K ⊗ ∂Δ[m]`. -/
abbrev tensorLatchCocone (K : SSet.{u}) (m : ℕ) :
    Cocone (latchDiag reedy (le_refl (reedy.deg ⦋m⦌)) ⋙ restr reedy (tensorDelta K)
      (reedy.deg ⦋m⦌)) :=
  (tensorLeft K).mapCocone (boundaryLatchCocone.{u} m)

/-- It is a colimit (`K ⊗ -` is a left adjoint). -/
def tensorLatchIsColimit (K : SSet.{u}) (m : ℕ) : IsColimit (tensorLatchCocone K m) :=
  isColimitOfPreserves (tensorLeft K) (boundaryLatchIsColimit m)

/-- **The latching object of `K ⊗ Δ[•]` at `[m]` is `K ⊗ ∂Δ[m]`.** -/
def latchTensorIso (K : SSet.{u}) (m : ℕ) :
    latchF reedy (tensorDelta K) ⦋m⦌ ≅ K ⊗ (∂Δ[m] : SSet.{u}) :=
  (colimit.isColimit _).coconePointUniqueUpToIso (tensorLatchIsColimit K m)

@[reassoc (attr := simp)]
lemma latchι_latchTensorIso_hom (K : SSet.{u}) (m : ℕ)
    (a : LatchObj (monomorphisms SimplexCategory) ⦋m⦌) :
    latchι reedy (restr reedy (tensorDelta K) (reedy.deg ⦋m⦌)) le_rfl a ≫
        (latchTensorIso K m).hom =
      K ◁ (boundaryLatchCocone.{u} m).ι.app a :=
  (colimit.isColimit _).comp_coconePointUniqueUpToIso_hom (tensorLatchIsColimit K m) a

lemma latchTensorIso_hom_latchMap (K : SSet.{u}) (m : ℕ) :
    (latchTensorIso K m).hom ≫ K ◁ (∂Δ[m]).ι = latchMap reedy (tensorDelta K) ⦋m⦌ := by
  refine latching_hom_ext reedy _ le_rfl fun a => ?_
  rw [latchι_latchTensorIso_hom_assoc, latchι_latchMap]
  exact (MonoidalCategory.whiskerLeft_comp _ _ _).symm

lemma latchFMap_latchTensorIso {K L : SSet.{u}} (f : K ⟶ L) (m : ℕ) :
    latchFMap reedy (tensorDeltaMap f) ⦋m⦌ ≫ (latchTensorIso L m).hom =
      (latchTensorIso K m).hom ≫ f ▷ (∂Δ[m] : SSet.{u}) := by
  refine latching_hom_ext reedy _ le_rfl fun a => ?_
  rw [← Category.assoc, latchι_latchingMap, Category.assoc, latchι_latchTensorIso_hom,
    latchι_latchTensorIso_hom_assoc]
  exact (whisker_exchange f _).symm

attribute [local instance] hasPushouts_of_small

/-- **The relative latching map of `f ▷ Δ[•]` at `[m]` is a pushout-product** of `f` with
`∂Δ[m] ↪ Δ[m]`. -/
def relLatchPushoutObjObj {K L : SSet.{u}} (f : K ⟶ L) (m : ℕ) :
    (curriedTensor SSet.{u}).PushoutObjObj f (∂Δ[m]).ι where
  pt := pushout (latchMap reedy (tensorDelta K) ⦋m⦌) (latchFMap reedy (tensorDeltaMap f) ⦋m⦌)
  inl := (latchTensorIso L m).inv ≫ pushout.inr _ _
  inr := pushout.inl _ _
  isPushout := by
    refine (IsPushout.of_iso (IsPushout.of_hasPushout
      (latchMap reedy (tensorDelta K) ⦋m⦌) (latchFMap reedy (tensorDeltaMap f) ⦋m⦌)).flip
      (latchTensorIso K m) (latchTensorIso L m) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_)
    · exact latchFMap_latchTensorIso f m
    · simpa using (latchTensorIso_hom_latchMap K m).symm
    · simp
    · simp
  ι := relLatch reedy (tensorDeltaMap f) ⦋m⦌
  inl_ι := by
    rw [Category.assoc, inr_relLatch, ← latchTensorIso_hom_latchMap, Iso.inv_hom_id_assoc]
    rfl
  inr_ι := by rw [inl_relLatch]; rfl

/-- For a subcomplex `A ⊆ L`, the relative latching map of `A.ι ▷ Δ[•]` at `[m]` is isomorphic
to the inclusion `A ⊗ Δ[m] ∪ L ⊗ ∂Δ[m] ⊆ L ⊗ Δ[m]`. -/
def relLatchArrowIso {L : SSet.{u}} (A : L.Subcomplex) (m : ℕ) :
    CategoryTheory.Arrow.mk (relLatch reedy (tensorDeltaMap A.ι) ⦋m⦌) ≅
      CategoryTheory.Arrow.mk (A.unionProd ∂Δ[m]).ι :=
  let sq' : (curriedTensor SSet.{u}).PushoutObjObj A.ι (∂Δ[m]).ι :=
    Subcomplex.unionProd.pushoutObjObj A ∂Δ[m]
  Functor.PushoutObjObj.ι_iso_of_iso_left (f₁ := CategoryTheory.Arrow.mk A.ι)
    (f₁' := CategoryTheory.Arrow.mk A.ι)
    (f₂ := CategoryTheory.Arrow.mk (∂Δ[m]).ι) (relLatchPushoutObjObj A.ι m) sq' (Iso.refl _)

/-- **Relative latching maps of a subcomplex inclusion are monomorphisms.** -/
theorem mono_relLatch_tensorDeltaMap {L : SSet.{u}} (A : L.Subcomplex) (m : ℕ) :
    Mono (relLatch reedy (tensorDeltaMap A.ι) ⦋m⦌) :=
  ((monomorphisms SSet.{u}).arrow_mk_iso_iff (relLatchArrowIso A m)).2
    (monomorphisms.infer_property _)

/-- **Relative latching maps of a horn inclusion are anodyne extensions.** -/
theorem anodyne_relLatch_horn {n : ℕ} (k : Fin (n + 2)) (m : ℕ) :
    SSet.anodyneExtensions
      (relLatch reedy (tensorDeltaMap (Λ[n + 1, k] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι) ⦋m⦌) :=
  (SSet.anodyneExtensions.arrow_mk_iso_iff (relLatchArrowIso _ m)).2
    (prodStdSimplex.anodyneExtensions_unionProd_ι k m)

end StableAdams.ArithmeticFractureSquare.BKCoefficient
