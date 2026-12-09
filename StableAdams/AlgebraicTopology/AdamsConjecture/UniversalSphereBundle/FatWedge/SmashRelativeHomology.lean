module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FatWedge.SmashExcision
import all Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import all Mathlib.AlgebraicTopology.SingularSet
import all Mathlib.CategoryTheory.Iso
import all TauCeti.AlgebraicTopology.Singular.Excision
import all TauCeti.AlgebraicTopology.Singular.Homotopy.Basic
import all TauCeti.AlgebraicTopology.Singular.Relative
import all TauCeti.Topology.Category.TopPair
import all TauCeti.Topology.PathSpace.Moore
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `Sing` of the actual smash is a relative homology isomorphism `(Sing ∏_t V_t, W) → (Sing Y, Sing {∞})`

For a block `A` of the actual rigid bundle with a positive-rank index (`Y = (∏_{t ∈ PosIdx} ℂ^{i_t})⁺`):

* `wPair`: the simplicial pair `(Sing ∏_t V_t, W)` of the strict collapse fibre `W`;
* `wToPunct : wPair ⟶ (Sing ∏ V_t, Sing punct)` (the identity on the ambient part), a relative homology isomorphism
  (`isIso_homologyMap_wToPunct`);
* **`smashRel : wPair ⟶ (Sing Y, Sing {∞})`**: the actual `Sing(smash)` on the ambient part, `W` going to the vertex `∞`;
* `smashRel_square`: `wToPunct ≫ Sing(smashPair) = smashRel ≫ Sing(inftyPair)` as maps of pairs;
* **`isIso_homologyMap_smashRel`**: with `isIso_smashPair` and `isIso_inftyPair`, `smashRel` induces isomorphisms on
  relative homology in every degree, with any coefficients in an abelian category with coproducts.
-/

open CategoryTheory Limits Topology OnePoint Simplicial StableAdams.ConnectiveComplexKTheory

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

universe v u

variable {n : ℕ} (I : Fin n → ℕ) (A : Finset (Fin n))

/-- The simplicial pair `(Sing ∏_t V_t, W)`. -/
abbrev wPair : SSetPair.{0} := (fibreW I A).pair

/-- The simplicial pair of the punctured fibre. -/
abbrev punctSPair : SSetPair.{0} :=
  TopPair.toSSetPair.obj (TopPair.ofSubset (X := TopCat.of (FibX n I A)) (punct I A))

/-- The simplicial pair `(Sing Y, Sing {∞})`. -/
abbrev inftySPair : SSetPair.{0} :=
  TopPair.toSSetPair.obj (TopPair.ofSubset (X := TopCat.of (SmashY I A)) ({∞} : Set (SmashY I A)))

theorem fibreW_le_punct [Nonempty (PosIdx I A)] : fibreW I A ≤ singSub (punct I A) :=
  ((fibreW_eq_iSup I A).le.trans (iSup_mono fun t =>
    singSub_mono ((fatPiece_eq_pieceT I A t.1).le.trans (pieceT_subset_thick I A {t.1})))).trans
    (iSup_singSub_thick_le I A)

/-- The inverse of `Sing U ≅ singSub U`. -/
def singSubInv {X : Type} [TopologicalSpace X] (U : Set X) : (singSub U).toSSet ⟶ Untwist.singF U :=
  @inv _ _ _ _ (singSubIso U) (isIso_singSubIso U)

instance isIso_singSubInv {X : Type} [TopologicalSpace X] (U : Set X) : IsIso (singSubInv U) :=
  @IsIso.inv_isIso _ _ _ _ (singSubIso U) (isIso_singSubIso U)

theorem singSubInv_ι {X : Type} [TopologicalSpace X] (U : Set X) :
    singSubInv U ≫ TopCat.toSSet.map (TopCat.ofHom (subIncl U)) = (singSub U).ι := by
  have := isIso_singSubIso U
  rw [← singSubIso_ι, singSubInv, IsIso.inv_hom_id_assoc]

/-- `W ↪ Sing punct` as a map of pairs over the identity of `Sing ∏_t V_t`. -/
def wToPunct [Nonempty (PosIdx I A)] : wPair I A ⟶ punctSPair I A :=
  SSetPair.homMk (SSet.Subcomplex.homOfLE (fibreW_le_punct I A) ≫ singSubInv (punct I A)) (𝟙 _) (by
    change (SSet.Subcomplex.homOfLE (fibreW_le_punct I A) ≫ singSubInv (punct I A)) ≫
      TopCat.toSSet.map (TopCat.ofHom (subIncl (punct I A))) = (fibreW I A).ι ≫ 𝟙 _
    rw [Category.assoc, singSubInv_ι, SSet.Subcomplex.homOfLE_ι, Category.comp_id])

/-- The vertex `∞` of `Sing {∞}`. -/
abbrev vInfty' : (TopCat.toSSet.obj (TopCat.of ({∞} : Set (SmashY I A)))) _⦋0⦌ :=
  TopCat.toSSetObj₀Equiv.symm (⟨∞, rfl⟩ : ({∞} : Set (SmashY I A)))

/-- **`Sing` of the actual smash as a map of pairs** `(Sing ∏_t V_t, W) ⟶ (Sing Y, Sing {∞})`. -/
def smashRel [Nonempty (PosIdx I A)] : wPair I A ⟶ inftySPair I A :=
  SSetPair.homMk (toPt0 I A ≫ SSet.const (vInfty' I A)) (singSmash I A) (by
    change (toPt0 I A ≫ SSet.const (vInfty' I A)) ≫ TopCat.toSSet.map (TopCat.ofHom (subIncl ({∞} : Set (SmashY I A)))) =
      (fibreW I A).ι ≫ singSmash I A
    rw [fibreW_smash, Category.assoc, SSet.const_comp]
    rfl)

theorem smashRel_square [Nonempty (PosIdx I A)] :
    wToPunct I A ≫ TopPair.toSSetPair.map (smashPair I A) =
      smashRel I A ≫ TopPair.toSSetPair.map (inftyPair I A) := by
  have hr : (wToPunct I A ≫ TopPair.toSSetPair.map (smashPair I A)).right =
      (smashRel I A ≫ TopPair.toSSetPair.map (inftyPair I A)).right := by
    change 𝟙 _ ≫ TopCat.toSSet.map (smashHom I A) = singSmash I A ≫ TopCat.toSSet.map (𝟙 _)
    rw [Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]
  refine MorphismProperty.Arrow.Hom.ext ?_ hr
  apply (cancel_mono (TopPair.toSSetPair.obj
    (TopPair.ofSubset (X := TopCat.of (SmashY I A)) ({zeroY I A}ᶜ))).hom).1
  have w1 := (wToPunct I A ≫ TopPair.toSSetPair.map (smashPair I A)).hom.w
  have w2 := (smashRel I A ≫ TopPair.toSSetPair.map (inftyPair I A)).hom.w
  simp only [Functor.id_obj, Functor.id_map] at w1 w2
  change _ = (wPair I A).hom ≫ (wToPunct I A ≫ TopPair.toSSetPair.map (smashPair I A)).right at w1
  change _ = (wPair I A).hom ≫ (smashRel I A ≫ TopPair.toSSetPair.map (inftyPair I A)).right at w2
  exact w1.trans (hr ▸ w2.symm)

variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C] (R : C)

theorem isIso_homologyMap_wToPunct [Nonempty (PosIdx I A)] (k : ℕ) :
    IsIso (SSetPair.homologyMap (wToPunct I A) R k) := by
  have q : QuasiIso (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (fibreW_le_punct I A)) R) :=
    subQI_fibreW_punct R I A
  have hl : QuasiIso (SSet.chainComplexMap (wToPunct I A).left R) := by
    have e : (wToPunct I A).left = SSet.Subcomplex.homOfLE (fibreW_le_punct I A) ≫ singSubInv (punct I A) := rfl
    rw [e]
    change QuasiIso (((SSet.chainComplexFunctor C).obj R).map
      (SSet.Subcomplex.homOfLE (fibreW_le_punct I A) ≫ singSubInv (punct I A)))
    rw [CategoryTheory.Functor.map_comp]
    have : QuasiIso (((SSet.chainComplexFunctor C).obj R).map (SSet.Subcomplex.homOfLE (fibreW_le_punct I A))) := q
    infer_instance
  have hr : QuasiIso (SSet.chainComplexMap (wToPunct I A).right R) := by
    have e : (wToPunct I A).right = 𝟙 _ := rfl
    rw [e]
    change QuasiIso (((SSet.chainComplexFunctor C).obj R).map (𝟙 _))
    rw [CategoryTheory.Functor.map_id]
    infer_instance
  exact SSetPair.isIso_homologyMap_of_quasiIso (wToPunct I A) R k

/-- **`Sing` of the actual smash is a relative homology isomorphism** `H(Sing ∏_t V_t, W) ≅ H(Sing Y, Sing {∞})`. -/
theorem isIso_homologyMap_smashRel [Nonempty (PosIdx I A)] (k : ℕ) :
    IsIso (SSetPair.homologyMap (smashRel I A) R k) := by
  have h1 := isIso_homologyMap_wToPunct I A R k
  have h2 : IsIso (SSetPair.homologyMap (TopPair.toSSetPair.map (smashPair I A)) R k) := isIso_smashPair I A R k
  have h3 : IsIso (SSetPair.homologyMap (TopPair.toSSetPair.map (inftyPair I A)) R k) := isIso_inftyPair I A R k
  have hw : SSetPair.homologyMap (wToPunct I A) R k ≫ SSetPair.homologyMap (TopPair.toSSetPair.map (smashPair I A)) R k =
      SSetPair.homologyMap (smashRel I A) R k ≫ SSetPair.homologyMap (TopPair.toSSetPair.map (inftyPair I A)) R k := by
    rw [← SSetPair.homologyMap_comp, ← SSetPair.homologyMap_comp, smashRel_square]
  have : IsIso (SSetPair.homologyMap (smashRel I A) R k ≫
      SSetPair.homologyMap (TopPair.toSSetPair.map (inftyPair I A)) R k) := by
    rw [← hw]
    infer_instance
  exact IsIso.of_isIso_comp_right (SSetPair.homologyMap (smashRel I A) R k)
    (SSetPair.homologyMap (TopPair.toSSetPair.map (inftyPair I A)) R k)

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
