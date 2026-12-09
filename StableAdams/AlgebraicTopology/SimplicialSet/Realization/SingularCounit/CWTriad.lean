module

public import StableAdams.Topology.CWComplex.Whitehead.Triad
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CWComplex.WellPointed
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.MappingPathSpace.Fibration
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Fiber.SubcomplexIntersection
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.ClosedEmbedding
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The singular counit of a CW triad

Let `(Z; U, V)` be a Hausdorff CW triad:
`Y ⊆ Z` a CW complex and `U, V` CW subcomplexes of `Y`. Put `T = Y` (as a topological space).

* For `W ⊆ T`, `singSub T W` is the image simplicial subset of the singular inclusion
  `Sing W ⟶ Sing T` (`singMap`); a simplex lies in it iff its image lies in `W`
  (`mem_singSub_iff`); the singular inclusion is degreewise injective
  (`singMap_app_injective`) and identifies `Sing W` with `singSub T W` (`singIso`).
* `singSub T U ⊓ singSub T V = singSub T (U ∩ V)` (`singSub_inter`).
* The realization of `singMap` has the same range as that of the subcomplex inclusion
  (`range_toTop_singMap`), so its range is the CW subcomplex `realSubcomplex (singSub T W)` of
  `|Sing T|`.
* The Mathlib counit `sSetTopAdj.counit.app T` restricted to `|Sing W|` is the counit of
  `W` (`counit_singMap_apply`), hence every restriction of the counit to the realized singular
  subcomplexes is a cubical weak equivalence (`isCubicalWeakEquivalence_counitRestrict`).
* The bridge between `StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence` and
  `StableAdams.ArithmeticFractureSquare.Serre.IsCubicalWeakEquivalence` (`isCubicalWeakEquivalence_iff`), including the
  `π_0 = Fin 0` case through `HomotopyGroup.pi0EquivZerothHomotopy`.
* `singular_counit_cw_triad_equivalence`: the triad Whitehead theorem applied to the counit.

No nonemptiness is assumed anywhere.
-/

open CategoryTheory Opposite Set Topology
open scoped unitInterval Topology.Homotopy

universe u

namespace StableAdams.ArithmeticFractureSquare.SingularCounitTriad

open StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.RealizationIntersections StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison

/-! ### The bridge between the two notions of weak homotopy equivalence -/

section Bridge

variable {X : Type*} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem zerothHomotopy_mk_eq_iff {x y : X} :
    ZerothHomotopy.mk x = ZerothHomotopy.mk y ↔ Joined x y :=
  Quotient.eq (r := pathSetoid X)

/-- `StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap` is `StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map` at the reflexive basepoint. -/
theorem homotopyGroupMap_eq_sffc (N : Type*) (f : C(X, Y)) (x : X) :
    homotopyGroupMap N f x = StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := N) f (rfl : f x = f x) := rfl

theorem pi0Equiv_map (f : C(X, Y)) (x : X) (a : HomotopyGroup (Fin 0) X x) :
    HomotopyGroup.pi0EquivZerothHomotopy
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin 0) f (rfl : f x = f x) a) =
      zerothMap f (HomotopyGroup.pi0EquivZerothHomotopy a) := by
  induction a using Quotient.inductionOn
  rfl

/-- The `Fin 0` homotopy map is bijective iff the map on path components is. -/
theorem bijective_homotopyGroupMap_zero_iff (f : C(X, Y)) (x : X) :
    Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin 0) f (rfl : f x = f x)) ↔
      Function.Bijective (zerothMap f) := by
  have h : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin 0) f (rfl : f x = f x) =
      (HomotopyGroup.pi0EquivZerothHomotopy (X := Y) (x := f x)).symm ∘ zerothMap f ∘
        HomotopyGroup.pi0EquivZerothHomotopy (X := X) (x := x) := by
    funext a
    simp only [Function.comp_apply]
    rw [← pi0Equiv_map, Equiv.symm_apply_apply]
  rw [h, Equiv.comp_bijective, Equiv.bijective_comp]

theorem bijective_zerothMap_iff (f : C(X, Y)) :
    Function.Bijective (zerothMap f) ↔
      (∀ b, ∃ e, Joined (f e) b) ∧ (∀ e e', Joined (f e) (f e') → Joined e e') := by
  constructor
  · rintro ⟨hi, hs⟩
    refine ⟨fun b => ?_, fun e e' h => ?_⟩
    · obtain ⟨a, ha⟩ := hs (ZerothHomotopy.mk b)
      induction a with
      | mk e => exact ⟨e, zerothHomotopy_mk_eq_iff.1 ha⟩
    · exact zerothHomotopy_mk_eq_iff.1 (hi (zerothHomotopy_mk_eq_iff.2 h))
  · rintro ⟨hs, hi⟩
    refine ⟨fun a a' h => ?_, fun b => ?_⟩
    · induction a with
      | mk e =>
        induction a' with
        | mk e' => exact zerothHomotopy_mk_eq_iff.2 (hi e e' (zerothHomotopy_mk_eq_iff.1 h))
    · induction b with
      | mk b =>
        obtain ⟨e, he⟩ := hs b
        exact ⟨ZerothHomotopy.mk e, zerothHomotopy_mk_eq_iff.2 he⟩

/-- **The two notions of weak homotopy equivalence agree.** -/
theorem isCubicalWeakEquivalence_iff (f : C(X, Y)) :
    IsCubicalWeakEquivalence f ↔ IsWeakHomotopyEquivalence f := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(bijective_zerothMap_iff f).2 ⟨h1, h2⟩, fun n x => h3 (n + 1) x⟩
  · rintro ⟨h0, hn⟩
    obtain ⟨h1, h2⟩ := (bijective_zerothMap_iff f).1 h0
    refine ⟨h1, h2, fun n x => ?_⟩
    cases n with
    | zero => exact (bijective_homotopyGroupMap_zero_iff f x).2 h0
    | succ n => exact hn n x

theorem isCubicalWeakEquivalence_of_isWeakHomotopyEquivalence {f : C(X, Y)}
    (hf : IsWeakHomotopyEquivalence f) : IsCubicalWeakEquivalence f :=
  (isCubicalWeakEquivalence_iff f).2 hf

theorem isWeakHomotopyEquivalence_of_isCubicalWeakEquivalence {f : C(X, Y)}
    (hf : IsCubicalWeakEquivalence f) : IsWeakHomotopyEquivalence f :=
  (isCubicalWeakEquivalence_iff f).1 hf

/-- A map conjugate by homeomorphisms to a cubical weak equivalence is one. -/
theorem isCubicalWeakEquivalence_of_conj {A A' C C' : Type*} [TopologicalSpace A]
    [TopologicalSpace A'] [TopologicalSpace C] [TopologicalSpace C'] {φ : C(A, C)} {ψ : C(A', C')}
    (h₁ : A ≃ₜ A') (h₂ : C ≃ₜ C') (hcomm : ∀ a, h₂ (φ a) = ψ (h₁ a))
    (hψ : IsCubicalWeakEquivalence ψ) : IsCubicalWeakEquivalence φ := by
  have hc : (h₂ : C(C, C')).comp φ = ψ.comp (h₁ : C(A, A')) := ContinuousMap.ext hcomm
  refine (isCubicalWeakEquivalence_homeomorph h₂).of_comp ?_
  rw [hc]
  exact hψ.comp (isCubicalWeakEquivalence_homeomorph h₁)

end Bridge

/-! ### Singular simplicial subsets -/

section Sing

variable (T : TopCat.{u})

/-- The inclusion of a subspace, as a morphism of `TopCat`. -/
def incl (W : Set T) : TopCat.of ↥W ⟶ T := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The singular inclusion `Sing W ⟶ Sing T`. -/
noncomputable def singMap (W : Set T) : TopCat.toSSet.obj (TopCat.of ↥W) ⟶ TopCat.toSSet.obj T :=
  TopCat.toSSet.map (incl T W)

/-- The image simplicial subset of `Sing W` in `Sing T`. -/
noncomputable def singSub (W : Set T) : (TopCat.toSSet.obj T).Subcomplex :=
  SSet.Subcomplex.range (singMap T W)

theorem toSSetObjEquiv_map {A B : TopCat.{u}} (g : A ⟶ B) (n : SimplexCategoryᵒᵖ)
    (τ : (TopCat.toSSet.obj A).obj n) :
    B.toSSetObjEquiv n ((TopCat.toSSet.map g).app n τ) = g.hom.comp (A.toSSetObjEquiv n τ) :=
  rfl

/-- **A singular simplex lies in the image of `Sing W` iff its image lies in `W`.** -/
theorem mem_singSub_iff (W : Set T) {n : SimplexCategoryᵒᵖ} (s : (TopCat.toSSet.obj T).obj n) :
    s ∈ (singSub T W).obj n ↔ Set.range (T.toSSetObjEquiv n s) ⊆ W := by
  constructor
  · rintro ⟨τ, rfl⟩
    change Set.range (T.toSSetObjEquiv n ((TopCat.toSSet.map (incl T W)).app n τ)) ⊆ W
    rw [toSSetObjEquiv_map]
    rintro _ ⟨t, rfl⟩
    exact ((TopCat.of ↥W).toSSetObjEquiv n τ t).2
  · intro h
    refine ⟨((TopCat.of ↥W).toSSetObjEquiv n).symm
      ⟨fun t => ⟨T.toSSetObjEquiv n s t, h ⟨t, rfl⟩⟩, by fun_prop⟩, ?_⟩
    apply (T.toSSetObjEquiv n).injective
    change T.toSSetObjEquiv n ((TopCat.toSSet.map (incl T W)).app n _) = _
    rw [toSSetObjEquiv_map, Equiv.apply_symm_apply]
    rfl

/-- The singular inclusion is degreewise injective. -/
theorem singMap_app_injective (W : Set T) (n : SimplexCategoryᵒᵖ) :
    Function.Injective ((singMap T W).app n) := by
  intro τ τ' h
  apply ((TopCat.of ↥W).toSSetObjEquiv n).injective
  have h' := congrArg (T.toSSetObjEquiv n) h
  change T.toSSetObjEquiv n ((TopCat.toSSet.map (incl T W)).app n τ) =
    T.toSSetObjEquiv n ((TopCat.toSSet.map (incl T W)).app n τ') at h'
  rw [toSSetObjEquiv_map, toSSetObjEquiv_map] at h'
  ext t
  exact congrArg (fun g : C(_, T) => g t) h'

instance mono_singMap (W : Set T) : Mono (singMap T W) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  exact (mono_iff_injective _).2 (singMap_app_injective T W n)

instance isIso_toRange_singMap (W : Set T) : IsIso (SSet.Subcomplex.toRange (singMap T W)) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  rw [isIso_iff_bijective]
  refine ⟨fun τ τ' h => singMap_app_injective T W n (congrArg Subtype.val h), ?_⟩
  rintro ⟨_, ⟨τ, rfl⟩⟩
  exact ⟨τ, rfl⟩

/-- `Sing W` is isomorphic to its image simplicial subset. -/
noncomputable def singIso (W : Set T) :
    TopCat.toSSet.obj (TopCat.of ↥W) ≅ (singSub T W : SSet.{u}) :=
  @asIso _ _ _ _ (SSet.Subcomplex.toRange (singMap T W)) (isIso_toRange_singMap T W)

theorem singIso_hom_ι (W : Set T) : (singIso T W).hom ≫ (singSub T W).ι = singMap T W := rfl

/-- **The intersection of the image subsets is the image of `Sing (U ∩ V)`.** -/
theorem singSub_inter (W W' : Set T) : singSub T W ⊓ singSub T W' = singSub T (W ∩ W') := by
  ext n s
  change s ∈ (singSub T W).obj n ∩ (singSub T W').obj n ↔ s ∈ (singSub T (W ∩ W')).obj n
  rw [Set.mem_inter_iff, mem_singSub_iff, mem_singSub_iff, mem_singSub_iff,
    Set.subset_inter_iff]

/-- The realized singular inclusion has the same range as the realized subcomplex inclusion. -/
theorem range_toTop_singMap (W : Set T) :
    Set.range (SSet.toTop.map (singMap T W)) = Set.range (SSet.toTop.map (singSub T W).ι) := by
  have h : SSet.toTop.map (singMap T W) =
      SSet.toTop.map (singIso T W).hom ≫ SSet.toTop.map (singSub T W).ι := by
    rw [← Functor.map_comp, singIso_hom_ι]
  rw [h]
  change Set.range ((SSet.toTop.map (singSub T W).ι).hom ∘
    (SSet.toTop.map (singIso T W).hom).hom) = _
  exact (TopCat.homeoOfIso (SSet.toTop.mapIso (singIso T W))).surjective.range_comp _

theorem coe_realSubcomplex_singSub (W : Set T) :
    (realSubcomplex (singSub T W) : Set (SSet.toTop.obj (TopCat.toSSet.obj T))) =
      Set.range (SSet.toTop.map (singMap T W)) :=
  (range_toTop_singMap T W).symm

/-- The realized singular inclusion is a closed embedding. -/
theorem isClosedEmbedding_toTop_singMap (W : Set T) :
    IsClosedEmbedding (SSet.toTop.map (singMap T W)) :=
  StableAdams.GammaSpaceHomotopyTheory.ClosedMono.isClosedEmbedding_toTop_map (singMap T W)

/-! ### The counit -/

/-- The original counit `|Sing T| → T`, as a map out of `univ` (the CW complex `|Sing T|`). -/
noncomputable def counitMap :
    C(↥(Set.univ : Set (SSet.toTop.obj (TopCat.toSSet.obj T))), T) :=
  (sSetTopAdj.counit.app T).hom.comp ⟨Subtype.val, continuous_subtype_val⟩

@[simp]
theorem counitMap_apply (x : ↥(Set.univ : Set (SSet.toTop.obj (TopCat.toSSet.obj T)))) :
    counitMap T x = (sSetTopAdj.counit.app T).hom x.1 := rfl

/-- **Naturality**: the counit of `T` on `|Sing W|` is the counit of `W`. -/
theorem counit_singMap_apply (W : Set T) (p : SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of ↥W))) :
    (sSetTopAdj.counit.app T).hom ((SSet.toTop.map (singMap T W)).hom p) =
      ((sSetTopAdj.counit.app (TopCat.of ↥W)).hom p).1 :=
  congrArg (fun g => g.hom p) (sSetTopAdj.counit.naturality (incl T W))

theorem isCubicalWeakEquivalence_counit (T' : TopCat.{u}) :
    IsCubicalWeakEquivalence (sSetTopAdj.counit.app T').hom :=
  isCubicalWeakEquivalence_of_isWeakHomotopyEquivalence
    (KanQuillen.isWeakHomotopyEquivalence_counit T')

theorem isCubicalWeakEquivalence_counitMap : IsCubicalWeakEquivalence (counitMap T) :=
  isCubicalWeakEquivalence_of_conj (Homeomorph.Set.univ _) (Homeomorph.refl _)
    (fun _ => rfl) (isCubicalWeakEquivalence_counit T)

theorem mapsTo_counitMap (W : Set T)
    (S : Set ↥(Set.univ : Set (SSet.toTop.obj (TopCat.toSSet.obj T))))
    (hS : ∀ x, x ∈ S → x.1 ∈ Set.range (SSet.toTop.map (singMap T W))) :
    MapsTo (counitMap T) S W := by
  intro x hx
  obtain ⟨p, hp⟩ := hS x hx
  rw [counitMap_apply, ← hp, counit_singMap_apply]
  exact ((sSetTopAdj.counit.app (TopCat.of ↥W)).hom p).2

/-- The realized singular subspace as a subset of `univ`, homeomorphic to `|Sing W|`. -/
noncomputable def realHomeo (W : Set T)
    (S : Set ↥(Set.univ : Set (SSet.toTop.obj (TopCat.toSSet.obj T))))
    (hS : ∀ x, x ∈ S ↔ x.1 ∈ Set.range (SSet.toTop.map (singMap T W))) :
    SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of ↥W)) ≃ₜ S := by
  let g : SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of ↥W)) → S :=
    fun p => ⟨⟨(SSet.toTop.map (singMap T W)).hom p, Set.mem_univ _⟩, (hS _).2 ⟨p, rfl⟩⟩
  have hemb := isClosedEmbedding_toTop_singMap T W
  have hcomp : (fun x : S => (x.1.1 : SSet.toTop.obj (TopCat.toSSet.obj T))) ∘ g =
      (SSet.toTop.map (singMap T W)).hom := rfl
  refine IsEmbedding.toHomeomorphOfSurjective (f := g) ⟨?_, ?_⟩ ?_
  · refine IsInducing.subtypeVal.of_comp_iff.1 (IsInducing.subtypeVal.of_comp_iff.1 ?_)
    exact hcomp ▸ hemb.isInducing
  · intro p q hpq
    exact hemb.injective (congrArg (fun x : S => (x.1.1 : SSet.toTop.obj _)) hpq)
  · rintro ⟨x, hx⟩
    obtain ⟨p, hp⟩ := (hS x).1 hx
    exact ⟨p, Subtype.ext (Subtype.ext hp)⟩

theorem realHomeo_apply (W : Set T)
    (S : Set ↥(Set.univ : Set (SSet.toTop.obj (TopCat.toSSet.obj T))))
    (hS : ∀ x, x ∈ S ↔ x.1 ∈ Set.range (SSet.toTop.map (singMap T W)))
    (p : SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of ↥W))) :
    ((realHomeo T W S hS p : S) : SSet.toTop.obj (TopCat.toSSet.obj T)) =
      (SSet.toTop.map (singMap T W)).hom p := rfl

/-- **Every restriction of the counit to a realized singular subspace is a weak equivalence**:
it is conjugate to the counit of `W`. -/
theorem isCubicalWeakEquivalence_counitRestrict (W : Set T)
    (S : Set ↥(Set.univ : Set (SSet.toTop.obj (TopCat.toSSet.obj T))))
    (hS : ∀ x, x ∈ S ↔ x.1 ∈ Set.range (SSet.toTop.map (singMap T W)))
    (h : MapsTo (counitMap T) S W) :
    IsCubicalWeakEquivalence (triadRestrict (counitMap T) S W h) := by
  refine isCubicalWeakEquivalence_of_conj (realHomeo T W S hS).symm
    (Homeomorph.refl ↥W) (ψ := (sSetTopAdj.counit.app (TopCat.of ↥W)).hom) (fun a => ?_)
    (isCubicalWeakEquivalence_counit _)
  obtain ⟨p, rfl⟩ := (realHomeo T W S hS).surjective a
  rw [Homeomorph.symm_apply_apply]
  apply Subtype.ext
  change (sSetTopAdj.counit.app T).hom ((SSet.toTop.map (singMap T W)).hom p) = _
  exact counit_singMap_apply T W p

end Sing

/-! ### The triad -/

section Triad

variable {Z : Type u} [TopologicalSpace Z] [T2Space Z] {Y : Set Z} [Topology.CWComplex Y]

/-- The subspace of `Y` carried by a subcomplex. -/
abbrev triadPart (U : Topology.CWComplex.Subcomplex Y) : Set ↥Y := {y : Y | (y : Z) ∈ (U : Set Z)}

/-- The closed CW subcomplex `|Sing U|` of `|Sing Y|`. -/
noncomputable abbrev singReal (U : Topology.CWComplex.Subcomplex Y) :
    Topology.CWComplex.Subcomplex
      (Set.univ : Set (SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of ↥Y)))) :=
  realSubcomplex (singSub (TopCat.of ↥Y) (triadPart U))

omit [T2Space Z] in
theorem singReal_inter (U V : Topology.CWComplex.Subcomplex Y) :
    ((singReal U : Set (SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of ↥Y)))) ∩ singReal V) =
      Set.range (SSet.toTop.map (singMap (TopCat.of ↥Y) (triadPart U ∩ triadPart V))) := by
  rw [← coe_realSubcomplex_singSub, ← singSub_inter, coe_realSubcomplex_inf]

/-- **The singular counit of a CW triad is a triad homotopy equivalence.**
For a Hausdorff CW triad `(Y; U, V)`:
the image simplicial subsets `Sing U, Sing V ⊆ Sing Y` intersect in the image of `Sing (U ∩ V)`,
the realized intersection is the realized image of `Sing (U ∩ V)`, and the Mathlib counit
`sSetTopAdj.counit.app Y : |Sing Y| → Y` is the forward map of a homotopy equivalence of triads
`(|Sing Y|; |Sing U|, |Sing V|) → (Y; U, V)` whose inverse and both homotopies preserve the two
designated subspaces (hence their intersection) at every time. -/
theorem singular_counit_cw_triad_equivalence (U V : Topology.CWComplex.Subcomplex Y) :
    singSub (TopCat.of ↥Y) (triadPart U) ⊓ singSub (TopCat.of ↥Y) (triadPart V) =
      singSub (TopCat.of ↥Y) (triadPart U ∩ triadPart V) ∧
    ((singReal U : Set (SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of ↥Y)))) ∩ singReal V) =
      Set.range (SSet.toTop.map (singMap (TopCat.of ↥Y) (triadPart U ∩ triadPart V))) ∧
    MapsTo (counitMap (TopCat.of ↥Y))
      {x | (x : SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of ↥Y))) ∈ (singReal U : Set _)}
      (triadPart U) ∧
    MapsTo (counitMap (TopCat.of ↥Y))
      {x | (x : SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of ↥Y))) ∈ (singReal V : Set _)}
      (triadPart V) ∧
    ∃ (e : ContinuousMap.HomotopyEquiv
        ↥(Set.univ : Set (SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of ↥Y)))) ↥Y)
      (H : ContinuousMap.Homotopy (e.toFun.comp e.invFun) (ContinuousMap.id ↥Y))
      (J : ContinuousMap.Homotopy (e.invFun.comp e.toFun) (ContinuousMap.id _)),
      e.toFun = counitMap (TopCat.of ↥Y) ∧
      MapsTo e.invFun (triadPart U)
        {x | (x : SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of ↥Y))) ∈ (singReal U : Set _)} ∧
      MapsTo e.invFun (triadPart V)
        {x | (x : SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of ↥Y))) ∈ (singReal V : Set _)} ∧
      MapsTo e.invFun (triadPart U ∩ triadPart V)
        ({x | (x : SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of ↥Y))) ∈ (singReal U : Set _)} ∩
          {x | (x : SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of ↥Y))) ∈ (singReal V : Set _)}) ∧
      (∀ (t : I) (y : Y), (y : Z) ∈ (U : Set Z) → (H (t, y) : Z) ∈ (U : Set Z)) ∧
      (∀ (t : I) (y : Y), (y : Z) ∈ (V : Set Z) → (H (t, y) : Z) ∈ (V : Set Z)) ∧
      (∀ (t : I) (y : Y), (y : Z) ∈ (U : Set Z) ∩ (V : Set Z) →
        (H (t, y) : Z) ∈ (U : Set Z) ∩ (V : Set Z)) ∧
      (∀ (t : I) (x : ↥(Set.univ : Set (SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of ↥Y))))),
        (x : SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of ↥Y))) ∈ (singReal U : Set _) →
          (J (t, x) : SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of ↥Y))) ∈ (singReal U : Set _)) ∧
      (∀ (t : I) (x : ↥(Set.univ : Set (SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of ↥Y))))),
        (x : SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of ↥Y))) ∈ (singReal V : Set _) →
          (J (t, x) : SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of ↥Y))) ∈ (singReal V : Set _)) ∧
      (∀ (t : I) (x : ↥(Set.univ : Set (SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of ↥Y))))),
        (x : SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of ↥Y))) ∈ (singReal U : Set _) ∩ (singReal V : Set _) →
          (J (t, x) : SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of ↥Y))) ∈ (singReal U : Set _) ∩ (singReal V : Set _)) := by
  have hSU : ∀ x : ↥(Set.univ : Set (SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of ↥Y)))),
      x ∈ ({x | (x : SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of ↥Y))) ∈ (singReal U : Set _)} :
        Set ↥(Set.univ : Set (SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of ↥Y))))) ↔
        x.1 ∈ Set.range (SSet.toTop.map (singMap (TopCat.of ↥Y) (triadPart U))) := fun x => by
    rw [Set.mem_ofPred_eq, coe_realSubcomplex_singSub]
  have hSV : ∀ x : ↥(Set.univ : Set (SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of ↥Y)))),
      x ∈ ({x | (x : SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of ↥Y))) ∈ (singReal V : Set _)} :
        Set ↥(Set.univ : Set (SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of ↥Y))))) ↔
        x.1 ∈ Set.range (SSet.toTop.map (singMap (TopCat.of ↥Y) (triadPart V))) := fun x => by
    rw [Set.mem_ofPred_eq, coe_realSubcomplex_singSub]
  have hSUV : ∀ x : ↥(Set.univ : Set (SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of ↥Y)))),
      x ∈ (({x | (x : SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of ↥Y))) ∈ (singReal U : Set _)} ∩
          {x | (x : SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of ↥Y))) ∈ (singReal V : Set _)}) :
        Set ↥(Set.univ : Set (SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of ↥Y))))) ↔
        x.1 ∈ Set.range (SSet.toTop.map (singMap (TopCat.of ↥Y) (triadPart U ∩ triadPart V))) :=
    fun x => by
      rw [← singReal_inter]
      rfl
  have hA := mapsTo_counitMap (TopCat.of ↥Y) (triadPart U) _ fun x => (hSU x).1
  have hB := mapsTo_counitMap (TopCat.of ↥Y) (triadPart V) _ fun x => (hSV x).1
  refine ⟨singSub_inter _ _ _, singReal_inter U V, hA, hB, ?_⟩
  exact cw_triad_weak_equivalence_whitehead (counitMap (TopCat.of ↥Y)) (singReal U) (singReal V)
    U V hA hB (isCubicalWeakEquivalence_counitMap _)
    (isCubicalWeakEquivalence_counitRestrict _ _ _ hSU hA)
    (isCubicalWeakEquivalence_counitRestrict _ _ _ hSV hB)
    (isCubicalWeakEquivalence_counitRestrict _ _ _ hSUV (hA.inter_inter hB))

end Triad

end StableAdams.ArithmeticFractureSquare.SingularCounitTriad
