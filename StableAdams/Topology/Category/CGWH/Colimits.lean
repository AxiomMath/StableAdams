module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.RealizationReplacement
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Category.CGWH.WeakHausdorff.CellAttachment
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Colimits of compactly generated weak Hausdorff spaces

* `uCompactlyGeneratedSpace_of_isColimit`: a colimit in `TopCat` of compactly generated spaces is
  compactly generated.
* `createsColimit_of_isWeakHausdorff`: if the `TopCat` colimit of a diagram of CGWH spaces is weak
  Hausdorff, the inclusion `cgwhToTop : CGWH ⥤ TopCat` creates (in particular preserves) the
  colimit.
* `whReflectObj`: the weak Hausdorff reflection of a compactly generated space `X`, the quotient of
  `X` by the kernel of its map to the product of all its weak Hausdorff quotients
  (`isWeakHausdorff_quotient_ker`: the quotient of a compactly generated space by the kernel of a
  map to a weak Hausdorff space is weak Hausdorff). `CGWH` is reflective in `CompactlyGenerated`,
  so it has all small colimits (`hasColimitsOfSize`).
-/

open CategoryTheory Limits Topology

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.TopModel

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback

/-! ### Compact generation of `TopCat` colimits -/

lemma uCompactlyGeneratedSpace_of_isColimit {J : Type*} [Category J] {F : J ⥤ TopCat.{u}}
    (hF : ∀ j, UCompactlyGeneratedSpace.{u} (F.obj j)) {c : Cocone F} (hc : IsColimit c) :
    UCompactlyGeneratedSpace.{u} c.pt := by
  refine uCompactlyGeneratedSpace_of_isClosed fun s hs => ?_
  refine (TopCat.isClosed_iff_of_isColimit _ hc s).2 fun j => ?_
  refine UCompactlyGeneratedSpace.isClosed fun K g => ?_
  exact hs K ((c.ι.app j).hom.comp g)

instance : cgwhToTop.{u}.Full := cgwhToTopFullyFaithful.full
instance : cgwhToTop.{u}.Faithful := cgwhToTopFullyFaithful.faithful

/-- A CGWH object with prescribed underlying compactly generated weak Hausdorff space. -/
noncomputable def CGWH.mk (X : Type u) [TopologicalSpace X] [UCompactlyGeneratedSpace.{u} X]
    (hX : IsWeakHausdorff X) : CGWH.{u} :=
  ⟨CompactlyGenerated.of X, hX⟩

instance (X : CGWH.{u}) : UCompactlyGeneratedSpace.{u} (cgwhToTop.obj X) :=
  inferInstanceAs (UCompactlyGeneratedSpace.{u} X.obj)

/-- **Creation of weak Hausdorff colimits.** -/
@[instance_reducible]
noncomputable def createsColimit_of_isWeakHausdorff {J : Type*} [Category J] (K : J ⥤ CGWH.{u})
    [HasColimit (K ⋙ cgwhToTop)] (h : IsWeakHausdorff ((colimit (K ⋙ cgwhToTop) : TopCat.{u}) : Type u)) :
    CreatesColimit K cgwhToTop := by
  have : UCompactlyGeneratedSpace.{u} ((colimit (K ⋙ cgwhToTop) : TopCat.{u}) : Type u) :=
    uCompactlyGeneratedSpace_of_isColimit (fun j => inferInstanceAs
      (UCompactlyGeneratedSpace.{u} (cgwhToTop.obj (K.obj j)))) (colimit.isColimit _)
  exact createsColimitOfFullyFaithfulOfIso
    (CGWH.mk ((colimit (K ⋙ cgwhToTop) : TopCat.{u}) : Type u) h) (Iso.refl _)

lemma preservesColimit_of_isWeakHausdorff {J : Type*} [Category J] (K : J ⥤ CGWH.{u})
    [HasColimit (K ⋙ cgwhToTop)] (h : IsWeakHausdorff ((colimit (K ⋙ cgwhToTop) : TopCat.{u}) : Type u)) :
    PreservesColimit K cgwhToTop := by
  have := createsColimit_of_isWeakHausdorff K h
  exact preservesColimit_of_createsColimit_and_hasColimit K cgwhToTop

lemma preservesColimit_of_isColimit {J : Type*} [Category J] (K : J ⥤ CGWH.{u})
    {c : Cocone (K ⋙ cgwhToTop)} (hc : IsColimit c) (h : IsWeakHausdorff c.pt) :
    PreservesColimit K cgwhToTop := by
  have : HasColimit (K ⋙ cgwhToTop) := ⟨⟨⟨c, hc⟩⟩⟩
  refine preservesColimit_of_isWeakHausdorff K ?_
  exact h.of_homeomorph (TopCat.homeoOfIso (hc.coconePointUniqueUpToIso (colimit.isColimit _)))

/-! ### The weak Hausdorff reflection -/

section Reflection

variable {X : Type u} [TopologicalSpace X] [UCompactlyGeneratedSpace.{u} X]

/-- **The quotient by the kernel of a map to a weak Hausdorff space is weak Hausdorff.** -/
theorem isWeakHausdorff_quotient_ker {Z : Type u} [TopologicalSpace Z] (hZ : IsWeakHausdorff Z)
    (φ : C(X, Z)) : IsWeakHausdorff (Quotient (Setoid.ker φ)) := by
  intro K g
  let φb : Quotient (Setoid.ker φ) → Z := Quotient.lift φ fun _ _ h => h
  have hφb : Continuous φb := φ.continuous.quotient_lift _
  have hinj : Function.Injective φb := by
    intro p q hpq
    induction p using Quotient.inductionOn
    induction q using Quotient.inductionOn
    exact Quotient.sound hpq
  rw [isClosed_coinduced]
  refine UCompactlyGeneratedSpace.isClosed fun L h => ?_
  have hE := IsWeakHausdorff.eqClosed hZ (CompHaus.of (L × K))
    ⟨fun p : L × K => φ (h p.1), φ.continuous.comp (h.continuous.comp continuous_fst)⟩
    ⟨fun p : L × K => φb (g p.2), hφb.comp (g.continuous.comp continuous_snd)⟩
  have : h ⁻¹' (Quotient.mk (Setoid.ker φ) ⁻¹' Set.range g) =
      Prod.fst '' {p : L × K | φ (h p.1) = φb (g p.2)} := by
    ext l
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨(l, k), ?_, rfl⟩
      change φ (h l) = φb (g k)
      rw [hk]; rfl
    · rintro ⟨⟨l', k⟩, hk, rfl⟩
      refine ⟨k, hinj ?_⟩
      exact hk.symm
  change IsClosed (h ⁻¹' (Quotient.mk (Setoid.ker φ) ⁻¹' Set.range g))
  rw [this]
  exact isClosedMap_fst_of_compactSpace _ hE

variable (X) in
/-- The weak Hausdorff quotients of `X`. -/
def WHQuot : Type u := {r : Setoid X // IsWeakHausdorff (Quotient r)}

variable (X) in
/-- The map to the product of all weak Hausdorff quotients. -/
def toProdWH : C(X, ∀ s : WHQuot X, Quotient s.1) :=
  ⟨fun x s => Quotient.mk _ x, continuous_pi fun _ => continuous_quotient_mk'⟩

variable (X) in
/-- The weak Hausdorff reflection of `X`. -/
def WHR : Type u := Quotient (Setoid.ker (toProdWH X))

instance : TopologicalSpace (WHR X) := inferInstanceAs (TopologicalSpace (Quotient _))

instance : UCompactlyGeneratedSpace.{u} (WHR X) :=
  inferInstanceAs (UCompactlyGeneratedSpace.{u} (Quotient _))

lemma isWeakHausdorff_WHR : IsWeakHausdorff (WHR X) :=
  isWeakHausdorff_quotient_ker (isWeakHausdorff_pi fun s => s.2) _

/-- The reflection map. -/
def toWHR : C(X, WHR X) := ⟨Quotient.mk _, continuous_quotient_mk'⟩

lemma toWHR_surjective : Function.Surjective (toWHR (X := X)) := Quotient.mk_surjective

/-- Every map to a weak Hausdorff space factors through the reflection. -/
def liftWHR {Y : Type u} [TopologicalSpace Y] (hY : IsWeakHausdorff Y) (f : C(X, Y)) :
    C(WHR X, Y) :=
  ⟨Quotient.lift f fun x x' hxx' => by
    let s : WHQuot X := ⟨Setoid.ker f, isWeakHausdorff_quotient_ker hY f⟩
    have := congrFun hxx' s
    exact Quotient.exact this, f.continuous.quotient_lift _⟩

@[simp]
lemma liftWHR_toWHR {Y : Type u} [TopologicalSpace Y] (hY : IsWeakHausdorff Y) (f : C(X, Y))
    (x : X) : liftWHR hY f (toWHR x) = f x := rfl

end Reflection

/-- The weak Hausdorff reflection as an object of `CGWH`. -/
noncomputable def whReflectObj (X : CompactlyGenerated.{u, u}) : CGWH.{u} :=
  CGWH.mk (WHR X) isWeakHausdorff_WHR

/-- The reflection adjunction hom-equivalence. -/
noncomputable def whReflectEquiv (X : CompactlyGenerated.{u, u}) (Y : CGWH.{u}) :
    (whReflectObj X ⟶ Y) ≃ (X ⟶ weakHausdorff.ι.obj Y) where
  toFun g := CompactlyGenerated.ofHom ((ConcreteCategory.hom g.hom).comp toWHR)
  invFun f := ObjectProperty.homMk (CompactlyGenerated.ofHom (liftWHR Y.2 (ConcreteCategory.hom f)))
  left_inv g := by
    apply ObjectProperty.hom_ext
    ext p
    obtain ⟨x, rfl⟩ := toWHR_surjective p
    rfl
  right_inv f := rfl

/-- **`CGWH` is reflective in compactly generated spaces.** -/
noncomputable def whReflectAdj :
    Adjunction.leftAdjointOfEquiv whReflectEquiv (fun _ _ _ _ _ => rfl) ⊣ weakHausdorff.{u}.ι :=
  Adjunction.adjunctionOfEquivLeft _ _

noncomputable instance : Reflective weakHausdorff.{u}.ι where
  L := Adjunction.leftAdjointOfEquiv whReflectEquiv (fun _ _ _ _ _ => rfl)
  adj := whReflectAdj

/-! ### Colimits in `CompactlyGenerated` and `CGWH` -/

instance : CompactlyGenerated.compactlyGeneratedToTop.{u, u}.Full :=
  CompactlyGenerated.fullyFaithfulCompactlyGeneratedToTop.full
instance : CompactlyGenerated.compactlyGeneratedToTop.{u, u}.Faithful :=
  CompactlyGenerated.fullyFaithfulCompactlyGeneratedToTop.faithful

noncomputable instance createsColimit_compactlyGenerated {J : Type u} [SmallCategory J]
    (K : J ⥤ CompactlyGenerated.{u, u}) :
    CreatesColimit K CompactlyGenerated.compactlyGeneratedToTop := by
  have : UCompactlyGeneratedSpace.{u}
      ((colimit (K ⋙ CompactlyGenerated.compactlyGeneratedToTop) : TopCat.{u}) : Type u) :=
    uCompactlyGeneratedSpace_of_isColimit (fun j => (K.obj j).is_compactly_generated)
      (colimit.isColimit _)
  exact createsColimitOfFullyFaithfulOfIso
    (CompactlyGenerated.of
      ((colimit (K ⋙ CompactlyGenerated.compactlyGeneratedToTop) : TopCat.{u}) : Type u))
    (Iso.refl _)

instance hasColimitsOfSize_compactlyGenerated :
    HasColimitsOfSize.{u, u} CompactlyGenerated.{u, u} :=
  ⟨fun J _ => ⟨fun K => hasColimit_of_created K CompactlyGenerated.compactlyGeneratedToTop⟩⟩

/-- **`CGWH` has all small colimits.** -/
instance hasColimitsOfSize : HasColimitsOfSize.{u, u} CGWH.{u} :=
  ⟨fun _ _ => hasColimitsOfShape_of_reflective weakHausdorff.ι⟩

instance : HasFiniteColimits CGWH.{u} := hasFiniteColimits_of_hasColimitsOfSize CGWH.{u}

end StableAdams.GammaSpaceHomotopyTheory.TopModel
