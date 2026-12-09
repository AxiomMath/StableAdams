module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.Completion.MappingSpace
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCech.SpecField
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.Completion.Basic
public import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.LeftAdjoint
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleHomotopy.Completion.HomotopyInverse
import StableAdams.AlgebraicGeometry.EtaleHomotopy.Completion.Discrete
import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.Fibrant
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Anodyne
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Mapping out of a simplicially contractible source

If `E` carries a simplicial homotopy `𝟙 E ≃ (E ⟶ * ⟶ E)` contracting it onto a vertex `e`, then
the constant-map embedding `F ⟶ Map(E, F)` and evaluation at `e` are mutually inverse
simplicial homotopy equivalences, so `constMap E F` is a weak equivalence for every `F`.

This is the mapping-space half of the comparison `ét_C(X) ≃ Ét_C(X)`; the other half,
contractibility of `ét_C(Spec K)`, is a property of the coefficient functor `C` and is taken as
the explicit hypothesis `H`.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory Simplicial SSet StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.EtaleHomotopyType

variable {E : SSet.{u + 1}} (F : SSet.{u + 1}) (e : 𝟙_ SSet.{u + 1} ⟶ E)

/-- The reshuffle `E ⊗ (M ⊗ Δ[1]) ⟶ (E ⊗ Δ[1]) ⊗ M`. -/
noncomputable def contrShuffle (M : SSet.{u + 1}) : E ⊗ (M ⊗ Δ[1]) ⟶ (E ⊗ Δ[1]) ⊗ M :=
  lift (lift (fst _ _) (snd _ _ ≫ snd _ _)) (snd _ _ ≫ fst _ _)

lemma whiskerLeft_ι₀_contrShuffle (M : SSet.{u + 1}) :
    E ◁ ι₀ ≫ contrShuffle M = ι₀ ▷ M := by
  apply CartesianMonoidalCategory.hom_ext <;> [apply CartesianMonoidalCategory.hom_ext; skip] <;>
    simp [contrShuffle]

lemma whiskerLeft_ι₁_contrShuffle (M : SSet.{u + 1}) :
    E ◁ ι₁ ≫ contrShuffle M = ι₁ ▷ M := by
  apply CartesianMonoidalCategory.hom_ext <;> [apply CartesianMonoidalCategory.hom_ext; skip] <;>
    simp [contrShuffle]

variable {e}

/-- Precomposition with a contraction of `E`, as a homotopy on `Map(E, F)`. -/
noncomputable def contrHomotopy (H : SSet.Homotopy (𝟙 E) (toUnit E ≫ e)) :
    SSet.Homotopy (𝟙 ((ihom E).obj F)) (evalAt E F e ≫ constMap E F) :=
  HoLim.mkHomotopy (curry (contrShuffle _ ≫ H.h ▷ _ ≫ (ihom.ev E).app F))
    (by
      rw [← curry_natural_left, ← Category.assoc, whiskerLeft_ι₀_contrShuffle,
        ← comp_whiskerRight_assoc, H.h₀, id_whiskerRight, Category.id_comp, ← uncurry_id_eq_ev,
        curry_uncurry])
    (by
      rw [← curry_natural_left, ← Category.assoc, whiskerLeft_ι₁_contrShuffle,
        ← comp_whiskerRight_assoc, H.h₁, constMap, evalAt, ← curry_natural_left,
        whiskerLeft_snd, comp_whiskerRight_assoc]
      congr 1)

/-- **Mapping out of a contractible source.** If `E` is simplicially contractible onto the
vertex `e`, then the constant-map embedding `F ⟶ Map(E, F)` is a weak equivalence, with homotopy
inverse evaluation at `e`. -/
theorem constMap_isWeakEquivalence_of_homotopy (H : SSet.Homotopy (𝟙 E) (toUnit E ≫ e)) :
    SSetW.IsWeakEquivalence (constMap E F) :=
  HoLim.isWeakEquivalence_of_homotopyEquiv
    StableAdams.GammaSpaceHomotopyTheory.KanQuillen.anodyneExtensions_le_weakEquivalences (constMap E F) (evalAt E F e)
    (HoLim.homotopyOfEq (constMap_evalAt E F e)) (contrHomotopy F H)

/-- Evaluation at the contraction vertex is a weak equivalence. -/
theorem evalAt_isWeakEquivalence_of_homotopy (H : SSet.Homotopy (𝟙 E) (toUnit E ≫ e)) :
    SSetW.IsWeakEquivalence (evalAt E F e) := by
  have h := constMap_isWeakEquivalence_of_homotopy F H
  have hid : SSetW.IsWeakEquivalence (constMap E F ≫ evalAt E F e) := by
    rw [constMap_evalAt]; exact SSetW.isWeakEquivalence_id F
  exact SSetW.IsWeakEquivalence.of_comp_right h hid

open SSet.modelCategoryQuillen KanQuillen in
/-- **A weakly contractible Kan complex is simplicially contractible** onto any of its vertices:
the vertex `e` is a trivial cofibration, hence anodyne (`trivialCofibrations_le_anodyne` with the
proved `keyFacts`), and `𝟙 E`, `E ⟶ * ⟶ E` agree on it. -/
theorem nonempty_contraction_of_isWeakEquivalence [KanComplex E] (e : 𝟙_ SSet.{u + 1} ⟶ E)
    (hE : SSetW.IsWeakEquivalence (toUnit E)) :
    Nonempty (SSet.Homotopy (𝟙 E) (toUnit E ≫ e)) := by
  have hr : e ≫ toUnit E = 𝟙 _ := toUnit_unique _ _
  have : IsSplitMono e := ⟨⟨⟨toUnit E, hr⟩⟩⟩
  have hw : SSetW.IsWeakEquivalence e :=
    SSetW.IsWeakEquivalence.of_comp_left hE (by rw [hr]; exact SSetW.isWeakEquivalence_id _)
  have ha : anodyneExtensions e :=
    KanQuillen.trivialCofibrations_le_anodyne KanQuillen.keyFacts _
      ⟨(HomotopicalAlgebra.cofibration_iff _).1 (SSet.modelCategoryQuillen.cofibration_of_mono _),
        hw⟩
  obtain ⟨H, h₀, h₁⟩ := KanQuillen.exists_homotopy_of_eq ha (𝟙 E) (toUnit E ≫ e)
    (by rw [Category.comp_id, ← Category.assoc, hr, Category.id_comp])
  exact ⟨HoLim.mkHomotopy H h₀ h₁⟩

/-- **Mapping out of a weakly contractible Kan complex.** If `E` is a Kan complex whose map to the
point is a weak equivalence, then for any vertex `e` of `E` and any `F`, the constant-map
embedding `F ⟶ Map(E, F)` and evaluation at `e` are weak equivalences. -/
theorem constMap_isWeakEquivalence_of_contractible [KanComplex E] (e : 𝟙_ SSet.{u + 1} ⟶ E)
    (hE : SSetW.IsWeakEquivalence (toUnit E)) :
    SSetW.IsWeakEquivalence (constMap E F) ∧ SSetW.IsWeakEquivalence (evalAt E F e) :=
  let ⟨H⟩ := nonempty_contraction_of_isWeakEquivalence e hE
  ⟨constMap_isWeakEquivalence_of_homotopy F H, evalAt_isWeakEquivalence_of_homotopy F H⟩

/-! ### Contractibility of `ét_C(Spec K)` from properties of `C` -/

open SSet.modelCategoryQuillen in
/-- A contractible Kan complex (`X ⟶ *` a weak equivalence) has `X ⟶ *` a trivial fibration,
via the proved `keyFacts`. -/
lemma rlp_I_toUnit_of_contractible {X : SSet.{u}} [KanComplex X]
    (h : SSetW.IsWeakEquivalence (toUnit X)) : I.rlp (toUnit X) := by
  let φ : ⊤_ SSet.{u} ≅ 𝟙_ SSet.{u} := terminalIsoIsTerminal isTerminalTensorUnit
  have hX : J.rlp (terminal.from X) :=
    (fibration_iff _).1 ((HomotopicalAlgebra.isFibrant_iff X).1 inferInstance)
  have hφ : J.rlp φ.hom := fun _ _ _ _ => inferInstance
  have hJ : J.rlp (toUnit X) := by
    rw [show toUnit X = terminal.from X ≫ φ.hom from toUnit_unique _ _]
    exact MorphismProperty.comp_mem _ _ _ hX hφ
  exact KanQuillen.keyFacts.trivialFibration_of_fibration _ hJ h

open SSet.modelCategoryQuillen in
/-- A simplicial set whose map to the point is a trivial fibration has a vertex. -/
lemma nonempty_vertex_of_rlp_I {X : SSet.{u}} (h : I.rlp (toUnit X)) :
    Nonempty (𝟙_ SSet.{u} ⟶ X) := by
  have := h _ (boundary_ι_mem_I 0)
  have sq : CommSq (Subcomplex.homOfLE boundary_zero.le ≫ Subcomplex.isInitialBot.to X)
      (∂Δ[0]).ι (toUnit X) (toUnit _) := ⟨toUnit_unique _ _⟩
  exact ⟨stdSimplex.isTerminalObj₀.from _ ≫ sq.lift⟩

/-- A contractible Kan complex has a vertex. -/
lemma nonempty_vertex_of_contractible {X : SSet.{u}} [KanComplex X]
    (h : SSetW.IsWeakEquivalence (toUnit X)) : Nonempty (𝟙_ SSet.{u} ⟶ X) :=
  nonempty_vertex_of_rlp_I (rlp_I_toUnit_of_contractible h)

section Etale

open AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories Opposite

variable {K : Type u} [Field K] (Ω : Type u) [Field Ω] (C : SSet.{u} ⥤ SSet.{u})
  [hC : ∀ A, SSet.KanComplex (C.obj A)]

variable [IsAlgClosed K] in
open SSet.modelCategoryQuillen in
include hC in
/-- **`ét_C(Spec K)` is contractible** for a coefficient functor `C` with Kan values that preserves
weak equivalences and has contractible value on the point, as soon as a geometric point
`K →+* Ω` exists. Uses `ét_C(Spec K) ≅ C(EGal)` and the trivial fibration `EGal ⟶ *`. -/
theorem etC_specField_contractible
    (hCw : ∀ {A B : SSet.{u}} (f : A ⟶ B), SSetW.IsWeakEquivalence f →
      SSetW.IsWeakEquivalence (C.map f))
    (hC0 : SSetW.IsWeakEquivalence (toUnit (C.obj (𝟙_ SSet.{u}))))
    (h : Nonempty (K →+* Ω)) :
    SSetW.IsWeakEquivalence (toUnit (etC Ω C (constSpec K))) := by
  have hsurj : Function.Surjective
      (fun _ : (Spec (.of Ω) ⟶ Spec (.of K)) => PUnit.unit.{u + 1}) := by
    obtain ⟨φ⟩ := h
    exact fun _ => ⟨Spec.map (CommRingCat.ofHom φ), rfl⟩
  have hI : SSet.modelCategoryQuillen.I.rlp
      (cechAug (fun _ : (Spec (.of Ω) ⟶ Spec (.of K)) => PUnit.unit.{u + 1})) :=
    cechAug_trivialFibration _ hsurj
  have hconst : IsIso (toUnit (constSSet PUnit.{u + 1})) :=
    ⟨⟨{ app := fun _ => TypeCat.ofHom fun _ => PUnit.unit }, by ext; rfl, toUnit_unique _ _⟩⟩
  have hE : SSetW.IsWeakEquivalence (toUnit (egal K Ω)) := by
    rw [show toUnit (egal K Ω) = cechAug _ ≫ toUnit (constSSet PUnit.{u + 1}) from
      toUnit_unique _ _]
    exact (KanQuillen.rlp_I_le_weakEquivalences _ hI).comp
      (SSetW.isWeakEquivalence_of_isIso _)
  have hCE : SSetW.IsWeakEquivalence (toUnit (C.obj (egal K Ω))) := by
    rw [show toUnit (C.obj (egal K Ω)) = C.map (toUnit _) ≫ toUnit (C.obj (𝟙_ SSet.{u})) from
      toUnit_unique _ _]
    exact (hCw _ hE).comp hC0
  have hU : SSetW.IsWeakEquivalence
      (SSet.uliftFunctor.{u + 1, u}.map (toUnit (C.obj (egal K Ω)))) :=
    KanQuillen.rlp_I_le_weakEquivalences _
      (HoLim.rlp_I_uliftFunctor_map _ (rlp_I_toUnit_of_contractible hCE))
  have hT : IsIso (toUnit (SSet.uliftFunctor.{u + 1, u}.obj (𝟙_ SSet.{u}))) :=
    ⟨⟨{ app := fun _ => TypeCat.ofHom fun _ => ULift.up PUnit.unit }, by ext; rfl,
      toUnit_unique _ _⟩⟩
  rw [show toUnit (etC Ω C (constSpec K)) = (etSpecIso C).hom ≫
      SSet.uliftFunctor.map (toUnit (C.obj (egal K Ω))) ≫ toUnit _ from toUnit_unique _ _]
  exact (SSetW.isWeakEquivalence_of_isIso _).comp (hU.comp (SSetW.isWeakEquivalence_of_isIso _))

end Etale

end StableAdams.EtaleHomotopyType
