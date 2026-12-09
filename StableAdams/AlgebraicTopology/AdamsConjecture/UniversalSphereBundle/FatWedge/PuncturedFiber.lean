module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FatWedge.ThickeningQuasiIso
import all Mathlib.Basic.Real.Basic
import all Mathlib.CategoryTheory.Iso
import all Mathlib.Geometry.Convex.ConvexSpace.Topology
import all TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Chains
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Topology.Sheaves.Presheaf
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The collapse fibre is quasi-isomorphic to the singular complex of the punctured fibre

* `subQI_trans`, `subQI_top_of_quasiIso`, **`subQI_range`** (transport of `SubQI` along a monomorphism of simplicial
  sets), `image_preimage_of_le_range`, **`small_eq_iSup`** (the small singular subcomplex of a family is the union of
  the singular subcomplexes of its members);
* for a block `A` of the actual rigid bundle, the punctured fibre `punct = ⋃_{t ∈ PosIdx} {x_t ≠ 0}` and its open
  cover by the thickenings; **`subQI_thick_punct`**: the small-simplices theorem (from Tau Ceti) on `punct` gives
  `⋃_t Sing {x_t ≠ 0} → Sing punct` a quasi-isomorphism;
* **`subQI_fibreW_punct`**: the strict collapse fibre `W = ⋃_t Sing F_t` includes quasi-isomorphically into
  `Sing punct` (any abelian coefficients).
-/

open CategoryTheory Limits Topology StableAdams.ConnectiveComplexKTheory

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

universe v u

variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C] (R : C)

section Generic

theorem subQI_trans {K : SSet.{0}} {A B D : K.Subcomplex} (h₁ : A ≤ B) (h₂ : B ≤ D) (q₁ : SubQI R A B h₁)
    (q₂ : SubQI R B D h₂) : SubQI R A D (h₁.trans h₂) := by
  unfold SubQI at *
  rw [← SSet.Subcomplex.homOfLE_comp h₁ h₂]
  change QuasiIso (((SSet.chainComplexFunctor C).obj R).map (SSet.Subcomplex.homOfLE h₁ ≫ SSet.Subcomplex.homOfLE h₂))
  rw [CategoryTheory.Functor.map_comp]
  have : QuasiIso (((SSet.chainComplexFunctor C).obj R).map (SSet.Subcomplex.homOfLE h₁)) := q₁
  have : QuasiIso (((SSet.chainComplexFunctor C).obj R).map (SSet.Subcomplex.homOfLE h₂)) := q₂
  infer_instance

theorem subQI_top_of_quasiIso {K : SSet.{0}} (S : K.Subcomplex) (hq : QuasiIso (SSet.chainComplexMap S.ι R)) :
    SubQI R S ⊤ le_top := by
  let F := (SSet.chainComplexFunctor C).obj R
  have hι : IsIso (⊤ : K.Subcomplex).ι := by
    rw [← SSet.Subcomplex.topIso_hom]
    infer_instance
  have h1 : QuasiIso (F.map (⊤ : K.Subcomplex).ι) := inferInstance
  have h2 : QuasiIso (F.map (SSet.Subcomplex.homOfLE (le_top : S ≤ ⊤)) ≫ F.map (⊤ : K.Subcomplex).ι) := by
    rw [← CategoryTheory.Functor.map_comp, SSet.Subcomplex.homOfLE_ι]
    exact hq
  exact quasiIso_of_comp_right (F.map (SSet.Subcomplex.homOfLE (le_top : S ≤ ⊤))) (F.map (⊤ : K.Subcomplex).ι)

/-- **Transport of `SubQI` along a monomorphism.** -/
theorem subQI_range {K L : SSet.{0}} (g : K ⟶ L) [Mono g] {S S' : K.Subcomplex} (h : S ≤ S')
    (hr : SSet.Subcomplex.range (S.ι ≫ g) ≤ SSet.Subcomplex.range (S'.ι ≫ g)) (q : SubQI R S S' h) :
    SubQI R _ _ hr := by
  have hsq : SSet.Subcomplex.homOfLE h ≫ SSet.Subcomplex.toRange (S'.ι ≫ g) =
      SSet.Subcomplex.toRange (S.ι ≫ g) ≫ SSet.Subcomplex.homOfLE hr := by
    refine (cancel_mono (SSet.Subcomplex.range (S'.ι ≫ g)).ι).1 ?_
    simp only [Category.assoc, SSet.Subcomplex.toRange_ι, SSet.Subcomplex.homOfLE_ι,
      SSet.Subcomplex.homOfLE_ι_assoc]
  have e : SSet.Subcomplex.homOfLE hr =
      inv (SSet.Subcomplex.toRange (S.ι ≫ g)) ≫ SSet.Subcomplex.homOfLE h ≫ SSet.Subcomplex.toRange (S'.ι ≫ g) := by
    rw [hsq, IsIso.inv_hom_id_assoc]
  unfold SubQI
  rw [e]
  let F := (SSet.chainComplexFunctor C).obj R
  change QuasiIso (F.map (inv (SSet.Subcomplex.toRange (S.ι ≫ g)) ≫ SSet.Subcomplex.homOfLE h ≫
    SSet.Subcomplex.toRange (S'.ι ≫ g)))
  rw [F.map_comp, F.map_comp]
  have : QuasiIso (F.map (SSet.Subcomplex.homOfLE h)) := q
  infer_instance

theorem image_preimage_of_le_range {K L : SSet.{0}} (g : K ⟶ L) {B : L.Subcomplex}
    (hB : B ≤ SSet.Subcomplex.range g) : (B.preimage g).image g = B := by
  refine le_antisymm (SSet.Subcomplex.image_preimage_le B g) ?_
  intro m σ hσ
  obtain ⟨τ, hτ⟩ := hB _ hσ
  exact ⟨τ, by simpa [SSet.Subcomplex.preimage_obj, hτ] using hσ, hτ⟩

/-- **The small singular subcomplex of a family is the union of the singular subcomplexes of its members.** -/
theorem small_eq_iSup {X : Type} [TopologicalSpace X] {ι : Type} (U : ι → Set X) :
    (TopCat.of X).smallSingularSubcomplex U = ⨆ i, singSub (U i) := by
  refine le_antisymm ?_ ?_
  · intro m σ hσ
    rw [TopCat.mem_smallSingularSubcomplex_iff] at hσ
    obtain ⟨i, hi⟩ := hσ
    rw [Subfunctor.iSup_obj, Set.mem_iUnion]
    exact ⟨i, (TopCat.mem_range_toSSet_subtypeVal_iff (X := TopCat.of X) (U i) m σ).2 hi⟩
  · intro m σ hσ
    rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hσ
    obtain ⟨i, hi⟩ := hσ
    exact ⟨i, (TopCat.mem_range_toSSet_subtypeVal_iff (X := TopCat.of X) (U i) m σ).1 hi⟩

end Generic

variable {n : ℕ} (I : Fin n → ℕ) (A : Finset (Fin n))

/-- The punctured fibre `⋃_{t ∈ PosIdx} {x_t ≠ 0}`. -/
def punct : Set (FibX n I A) := ⋃ t : PosIdx I A, thick I A {t.1}

theorem thick_subset_punct (t : PosIdx I A) : thick I A {t.1} ⊆ punct I A :=
  Set.subset_iUnion (fun t : PosIdx I A => thick I A {t.1}) t

/-- The open cover of the punctured fibre by the thickenings. -/
def punctCover (t : PosIdx I A) : Set (punct I A) := subIncl (punct I A) ⁻¹' thick I A {t.1}

theorem isOpen_punctCover (t : PosIdx I A) : IsOpen (punctCover I A t) :=
  (isOpen_thick I A {t.1}).preimage (subIncl (punct I A)).continuous

theorem iUnion_punctCover : ⋃ t, punctCover I A t = Set.univ := by
  refine Set.eq_univ_of_forall fun z => ?_
  obtain ⟨t, ht⟩ := Set.mem_iUnion.1 z.2
  exact Set.mem_iUnion.2 ⟨t, ht⟩

theorem iSup_singSub_thick_le : (⨆ t : PosIdx I A, singSub (thick I A {t.1})) ≤ singSub (punct I A) :=
  iSup_le fun t => singSub_mono (thick_subset_punct I A t)

/-- The inclusion of the punctured fibre on singular complexes. -/
abbrev punctIncl : Untwist.singF (punct I A) ⟶ Untwist.singF (FibX n I A) :=
  TopCat.toSSet.map (TopCat.ofHom (subIncl (punct I A)))

/-- The small singular subcomplex of the cover of the punctured fibre. -/
abbrev punctSmall : (Untwist.singF (punct I A)).Subcomplex :=
  (TopCat.of (punct I A)).smallSingularSubcomplex (punctCover I A)

theorem quasiIso_punctSmall_ι : QuasiIso (SSet.chainComplexMap (punctSmall I A).ι R) :=
  TauCeti.quasiIso_chainComplexMap_smallSingularSubcomplex_ι R
    (X := TopCat.of (punct I A)) (punctCover I A) (isOpen_punctCover I A) (iUnion_punctCover I A)

theorem punctSmall_eq_preimage :
    punctSmall I A = ((TopCat.of (FibX n I A)).smallSingularSubcomplex
      (fun t : PosIdx I A => thick I A {t.1})).preimage (punctIncl I A) :=
  (TopCat.preimage_smallSingularSubcomplex (X := TopCat.of (FibX n I A)) (Y := TopCat.of (punct I A))
    (fun t : PosIdx I A => thick I A {t.1}) (TopCat.ofHom (subIncl (punct I A)))).symm

theorem range_punctSmall :
    SSet.Subcomplex.range ((punctSmall I A).ι ≫ punctIncl I A) = ⨆ t : PosIdx I A, singSub (thick I A {t.1}) := by
  have hB := small_eq_iSup (fun t : PosIdx I A => thick I A {t.1})
  have hBr : (TopCat.of (FibX n I A)).smallSingularSubcomplex (fun t : PosIdx I A => thick I A {t.1}) ≤
      SSet.Subcomplex.range (punctIncl I A) := by
    rw [hB]
    exact iSup_singSub_thick_le I A
  rw [← SSet.Subcomplex.image_eq_range, punctSmall_eq_preimage, image_preimage_of_le_range _ hBr, hB]

theorem range_punctTop :
    SSet.Subcomplex.range ((⊤ : (Untwist.singF (punct I A)).Subcomplex).ι ≫ punctIncl I A) = singSub (punct I A) := by
  rw [← SSet.Subcomplex.image_eq_range]
  refine le_antisymm (SSet.Subcomplex.image_le_range _ _) ?_
  rintro m _ ⟨τ, rfl⟩
  exact ⟨τ, trivial, rfl⟩

/-- **Small simplices on the punctured fibre.** -/
theorem subQI_thick_punct :
    SubQI R (⨆ t : PosIdx I A, singSub (thick I A {t.1})) (singSub (punct I A)) (iSup_singSub_thick_le I A) := by
  have q1 : SubQI R (punctSmall I A) ⊤ le_top := subQI_top_of_quasiIso R _ (quasiIso_punctSmall_ι R I A)
  have hr : SSet.Subcomplex.range ((punctSmall I A).ι ≫ punctIncl I A) ≤
      SSet.Subcomplex.range ((⊤ : (Untwist.singF (punct I A)).Subcomplex).ι ≫ punctIncl I A) := by
    rw [range_punctSmall, range_punctTop]
    exact iSup_singSub_thick_le I A
  exact subQI_congr R hr _ (range_punctSmall I A) (range_punctTop I A) (subQI_range R (punctIncl I A) le_top hr q1)

/-- **The collapse fibre includes quasi-isomorphically into the singular complex of the punctured fibre.** -/
theorem subQI_fibreW_punct [Nonempty (PosIdx I A)] :
    SubQI R (fibreW I A) (singSub (punct I A))
      (((fibreW_eq_iSup I A).le.trans (iSup_mono fun t =>
        singSub_mono ((fatPiece_eq_pieceT I A t.1).le.trans (pieceT_subset_thick I A {t.1})))).trans
        (iSup_singSub_thick_le I A)) :=
  subQI_trans R _ _ (subQI_fibreW_thick R I A) (subQI_thick_punct R I A)

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
