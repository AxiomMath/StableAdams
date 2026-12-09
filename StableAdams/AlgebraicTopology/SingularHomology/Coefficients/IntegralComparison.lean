module

public import StableAdams.AlgebraicTopology.SingularHomology.Coefficients.RelativeChains
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The integral coefficient comparison on (relative) singular chains

Generic part. Let `F : C ⥤ D` be an additive functor commuting with coproducts and `e : F M ≅ N`.
* `absIso F e X : F(C(X; M)) ≅ C(X; N)` (from Mathlib's `chainComplexFunctorObjCompMapIso`),
  natural in `X`, `F(ι_x) ≫ absIso = e ≫ ι_x` on the generator of each simplex `x`;
* for abelian `C, D` and right exact `F`: `relIso F e P : F(C(P; M)) ≅ C(P; N)` for every pair of
  simplicial sets `P`, defined on the cokernel presentation, compatible with the quotient maps,
  the inclusions and the generators, and natural in maps of pairs; `pairSCIso` packages the three
  isomorphisms as an isomorphism of the pair short exact sequences;
* `bMap F K i : F(H_i K) ⟶ H_i(F K)` for any complex `K` (no flatness: `F` is only right exact),
  `F([z]) ↦ [F z]` (`map_homologyπ_bMap`), natural in `K`, and compatible with the connecting maps
  of short exact sequences (`bMap_δ`).

Specialisation (`F = R ⊗_ℤ -`, extension of scalars along `ℤ → R`, coefficients `ℤ` in universe
`u` being `ULift ℤ`): `t P : R ⊗_ℤ C(P; ℤ) ≅ C(P; R)` for every simplicial pair `P`, in particular
every ordinary topological pair `(Sing X, Sing A)` (`singSub X A`, `A = ∅` allowed), with
`r ⊗ [σ] ↦ r [σ]`; the induced natural map
`b P n : R ⊗_ℤ H_n(P; ℤ) ⟶ H_n(P; R)`, `r ⊗ [z] ↦ [t(r ⊗ z)]`, commutes with the connecting maps,
the quotient maps and the maps of pairs.

Convention: the tensor product is written `R ⊗_ℤ C` (Mathlib's `extendScalars`), which is the
`R`-module `C ⊗_ℤ R` up to the symmetry of `⊗`.
-/

open CategoryTheory Limits Simplicial Opposite
open scoped ChangeOfRings

universe u

namespace StableAdams.ArithmeticFractureSquare.IntegralCoeff

open StableAdams.ArithmeticFractureSquare.SingularRingPair

/-! ### Generic: absolute chains -/

section Absolute

variable {C : Type*} [Category C] [Preadditive C] [HasCoproducts.{u} C]
  {D : Type*} [Category D] [Preadditive D] [HasCoproducts.{u} D]
  (F : C ⥤ D) [F.Additive] [∀ T : Type u, PreservesColimitsOfShape (Discrete T) F]
  {M : C} {N : D} (e : F.obj M ≅ N)

/-- The coefficient change `C(X; M) ⟶ C(X; M')` along `φ : M ⟶ M'`. -/
noncomputable abbrev coeffMap {M M' : C} (φ : M ⟶ M') (X : SSet.{u}) :
    X.chainComplex M ⟶ X.chainComplex M' :=
  ((SSet.chainComplexFunctor C).map φ).app X

@[reassoc (attr := simp)]
lemma ι_coeffMap_f {M M' : C} (φ : M ⟶ M') (X : SSet.{u}) {n : ℕ} (x : X _⦋n⦌) :
    X.ιChainComplex x ≫ (coeffMap φ X).f n = φ ≫ X.ιChainComplex x := by
  dsimp [coeffMap, SSet.ιChainComplex, SSet.chainComplexFunctor, SimplicialObject.whiskering]
  simp

/-- `F` applied to chain complexes. -/
noncomputable abbrev Fc : ChainComplex C ℕ ⥤ ChainComplex D ℕ := F.mapHomologicalComplex _

/-- The absolute comparison as a natural isomorphism of functors of simplicial sets. -/
noncomputable def absNatIso :
    (SSet.chainComplexFunctor C).obj M ⋙ Fc F ≅ (SSet.chainComplexFunctor D).obj N :=
  SSet.chainComplexFunctorObjCompMapIso F M ≪≫ (SSet.chainComplexFunctor D).mapIso e

/-- **The absolute comparison** `F(C(X; M)) ≅ C(X; N)`. -/
noncomputable def absIso (X : SSet.{u}) : (Fc F).obj (X.chainComplex M) ≅ X.chainComplex N :=
  (absNatIso F e).app X

/-- Naturality of the absolute comparison in maps of simplicial sets. -/
@[reassoc]
lemma absIso_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    (Fc F).map (SSet.chainComplexMap f M) ≫ (absIso F e Y).hom =
      (absIso F e X).hom ≫ SSet.chainComplexMap f N :=
  (absNatIso F e).hom.naturality f

@[reassoc]
lemma absIso_incl (P : SSetPair.{u}) :
    (Fc F).map (SSet.chainComplexMap P.hom M) ≫ (absIso F e P.right).hom =
      (absIso F e P.left).hom ≫ SSet.chainComplexMap P.hom N :=
  absIso_naturality F e P.hom

end Absolute

/-! ### Generic: relative chains -/

section Relative

variable {C : Type*} [Category C] [Abelian C] [HasCoproducts.{u} C]
  {D : Type*} [Category D] [Abelian D] [HasCoproducts.{u} D]
  (F : C ⥤ D) [F.Additive] [∀ T : Type u, PreservesColimitsOfShape (Discrete T) F]
  [PreservesFiniteColimits F]
  {M : C} {N : D} (e : F.obj M ≅ N)

/-- `F` applied to the cokernel presentation of `C(P; M)` is again a cokernel. -/
noncomputable def isColimitMapCokernel (P : SSetPair.{u}) :
    IsColimit ((P.cokernelCoforkChainComplex M).map (Fc F)) :=
  CokernelCofork.mapIsColimit _ (P.isColimitCokernelCoforkChainComplex M) (Fc F)

/-- The forward relative comparison `F(C(P; M)) ⟶ C(P; N)`. -/
noncomputable def relHom (P : SSetPair.{u}) :
    (Fc F).obj (P.chainComplex M) ⟶ P.chainComplex N :=
  (isColimitMapCokernel F P).desc (CokernelCofork.ofπ
    ((absIso F e P.right).hom ≫ P.chainComplexπ N) (by
      rw [← Category.assoc, absIso_incl, Category.assoc, SSetPair.chainComplex_condition,
        comp_zero]))

/-- The inverse relative comparison `C(P; N) ⟶ F(C(P; M))`. -/
noncomputable def relInv (P : SSetPair.{u}) :
    P.chainComplex N ⟶ (Fc F).obj (P.chainComplex M) :=
  (P.isColimitCokernelCoforkChainComplex N).desc (CokernelCofork.ofπ
    ((absIso F e P.right).inv ≫ (Fc F).map (P.chainComplexπ M)) (by
      have h : SSet.chainComplexMap P.hom N ≫ (absIso F e P.right).inv =
          (absIso F e P.left).inv ≫ (Fc F).map (SSet.chainComplexMap P.hom M) := by
        rw [Iso.comp_inv_eq, Category.assoc, absIso_incl, Iso.inv_hom_id_assoc]
      rw [← Category.assoc, h, Category.assoc, ← Functor.map_comp,
        SSetPair.chainComplex_condition, Functor.map_zero, comp_zero]))

@[reassoc (attr := simp)]
lemma π_relHom (P : SSetPair.{u}) :
    (Fc F).map (P.chainComplexπ M) ≫ relHom F e P = (absIso F e P.right).hom ≫ P.chainComplexπ N :=
  (isColimitMapCokernel F P).fac _ WalkingParallelPair.one

omit [PreservesFiniteColimits F] in
@[reassoc (attr := simp)]
lemma π_relInv (P : SSetPair.{u}) :
    P.chainComplexπ N ≫ relInv F e P = (absIso F e P.right).inv ≫ (Fc F).map (P.chainComplexπ M) :=
  (P.isColimitCokernelCoforkChainComplex N).fac _ WalkingParallelPair.one

/-- **The relative comparison** `F(C(P; M)) ≅ C(P; N)`, for every pair of simplicial sets. -/
noncomputable def relIso (P : SSetPair.{u}) : (Fc F).obj (P.chainComplex M) ≅ P.chainComplex N where
  hom := relHom F e P
  inv := relInv F e P
  hom_inv_id := Cofork.IsColimit.hom_ext (isColimitMapCokernel F P) (by
    change (Fc F).map (P.chainComplexπ M) ≫ _ = (Fc F).map (P.chainComplexπ M) ≫ _
    simp)
  inv_hom_id := Cofork.IsColimit.hom_ext (P.isColimitCokernelCoforkChainComplex N) (by
    change P.chainComplexπ N ≫ _ = P.chainComplexπ N ≫ _
    simp)

@[simp] lemma relIso_hom (P : SSetPair.{u}) : (relIso F e P).hom = relHom F e P := rfl

/-- Compatibility with the quotient maps `C(Y) ⟶ C(Y, X)`. -/
@[reassoc]
lemma π_relIso_hom (P : SSetPair.{u}) :
    (Fc F).map (P.chainComplexπ M) ≫ (relIso F e P).hom =
      (absIso F e P.right).hom ≫ P.chainComplexπ N :=
  π_relHom F e P

/-- **Naturality of the relative comparison in maps of pairs.** -/
@[reassoc]
lemma relIso_naturality {P P' : SSetPair.{u}} (f : P ⟶ P') :
    (Fc F).map (SSetPair.chainComplexMap f M) ≫ (relIso F e P').hom =
      (relIso F e P).hom ≫ SSetPair.chainComplexMap f N := by
  apply Cofork.IsColimit.hom_ext (isColimitMapCokernel F P)
  change (Fc F).map (P.chainComplexπ M) ≫ _ = (Fc F).map (P.chainComplexπ M) ≫ _
  rw [← Functor.map_comp_assoc, ← chainComplexπ_naturality, Functor.map_comp_assoc,
    π_relIso_hom, π_relIso_hom_assoc, absIso_naturality_assoc, chainComplexπ_naturality]

/-- **The pair short exact sequences correspond**: `F` applied to
`0 → C(X; M) → C(Y; M) → C(Y, X; M) → 0` is isomorphic to the sequence for `N`. -/
noncomputable def pairSCIso (P : SSetPair.{u}) :
    (P.chainComplexShortComplex M).map (Fc F) ≅ P.chainComplexShortComplex N :=
  ShortComplex.isoMk (absIso F e P.left) (absIso F e P.right) (relIso F e P)
    (absIso_incl F e P).symm (π_relIso_hom F e P).symm

end Relative

/-! ### Generic: the homology comparison `F(H K) ⟶ H(F K)` for a right exact `F` -/

section HomologyComparison

variable {C : Type*} [Category C] [Abelian C] {D : Type*} [Category D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteColimits F]
  {ι : Type*} {c : ComplexShape ι}

/-- `F` of the cycles maps to the cycles of `F K`. -/
noncomputable def cyclesCmp (K : HomologicalComplex C c) (i : ι) :
    F.obj (K.cycles i) ⟶ ((F.mapHomologicalComplex c).obj K).cycles i :=
  ((F.mapHomologicalComplex c).obj K).liftCycles (F.map (K.iCycles i)) (c.next i) rfl (by
    dsimp
    rw [← F.map_comp, K.iCycles_d, F.map_zero])

omit [PreservesFiniteColimits F] in
@[reassoc (attr := simp)]
lemma cyclesCmp_i (K : HomologicalComplex C c) (i : ι) :
    cyclesCmp F K i ≫ ((F.mapHomologicalComplex c).obj K).iCycles i = F.map (K.iCycles i) :=
  HomologicalComplex.liftCycles_i _ _ _ _ _

omit [PreservesFiniteColimits F] in
@[reassoc]
lemma map_toCycles_cyclesCmp (K : HomologicalComplex C c) (i j : ι) :
    F.map (K.toCycles i j) ≫ cyclesCmp F K j = ((F.mapHomologicalComplex c).obj K).toCycles i j := by
  rw [← cancel_mono (HomologicalComplex.iCycles _ j), Category.assoc, cyclesCmp_i,
    ← F.map_comp, HomologicalComplex.toCycles_i, HomologicalComplex.toCycles_i]
  rfl

omit [PreservesFiniteColimits F] in
@[reassoc]
lemma map_cyclesMap_cyclesCmp {K L : HomologicalComplex C c} (φ : K ⟶ L) (i : ι) :
    F.map (HomologicalComplex.cyclesMap φ i) ≫ cyclesCmp F L i =
      cyclesCmp F K i ≫ HomologicalComplex.cyclesMap ((F.mapHomologicalComplex c).map φ) i := by
  rw [← cancel_mono (HomologicalComplex.iCycles _ i), Category.assoc, cyclesCmp_i,
    Category.assoc, HomologicalComplex.cyclesMap_i, cyclesCmp_i_assoc, ← F.map_comp,
    HomologicalComplex.cyclesMap_i, F.map_comp]
  rfl

/-- `F` of the homology presentation is again a cokernel (`F` is right exact). -/
noncomputable def isColimitMapHomology (K : HomologicalComplex C c) (i : ι) :
    IsColimit ((CokernelCofork.ofπ (K.homologyπ i)
      (K.toCycles_comp_homologyπ (c.prev i) i)).map F) :=
  CokernelCofork.mapIsColimit _ (K.homologyIsCokernel _ i rfl) F

/-- **The homology comparison** `b : F(H_i K) ⟶ H_i(F K)`, `F[z] ↦ [F z]`; no flatness. -/
noncomputable def bMap (K : HomologicalComplex C c) (i : ι) :
    F.obj (K.homology i) ⟶ ((F.mapHomologicalComplex c).obj K).homology i :=
  (isColimitMapHomology F K i).desc (CokernelCofork.ofπ
    (cyclesCmp F K i ≫ ((F.mapHomologicalComplex c).obj K).homologyπ i) (by
      rw [← Category.assoc, map_toCycles_cyclesCmp, HomologicalComplex.toCycles_comp_homologyπ]))

/-- The formula `b(F[z]) = [F z]`. -/
@[reassoc (attr := simp)]
lemma map_homologyπ_bMap (K : HomologicalComplex C c) (i : ι) :
    F.map (K.homologyπ i) ≫ bMap F K i =
      cyclesCmp F K i ≫ ((F.mapHomologicalComplex c).obj K).homologyπ i :=
  (isColimitMapHomology F K i).fac _ WalkingParallelPair.one

instance (K : HomologicalComplex C c) (i : ι) : Epi (F.map (K.homologyπ i)) :=
  Cofork.IsColimit.epi (isColimitMapHomology F K i)

/-- **Naturality of `b` in the complex.** -/
@[reassoc]
lemma bMap_naturality {K L : HomologicalComplex C c} (φ : K ⟶ L) (i : ι) :
    F.map (HomologicalComplex.homologyMap φ i) ≫ bMap F L i =
      bMap F K i ≫ HomologicalComplex.homologyMap ((F.mapHomologicalComplex c).map φ) i := by
  rw [← cancel_epi (F.map (K.homologyπ i)), ← F.map_comp_assoc,
    HomologicalComplex.homologyπ_naturality, F.map_comp_assoc, map_homologyπ_bMap,
    map_homologyπ_bMap_assoc, map_cyclesMap_cyclesCmp_assoc,
    HomologicalComplex.homologyπ_naturality]

/-- **`b` commutes with the connecting maps.** For a short exact sequence `S` in `C`, a short
exact sequence `S'` in `D` and a morphism `φ : F(S) ⟶ S'`, the square
`F(H_i S₃) ⟶ F(H_j S₁) ⟶ H_j S'₁` / `F(H_i S₃) ⟶ H_i S'₃ ⟶ H_j S'₁` commutes. -/
theorem bMap_δ {S : ShortComplex (HomologicalComplex C c)} (hS : S.ShortExact)
    {S' : ShortComplex (HomologicalComplex D c)} (hS' : S'.ShortExact)
    (φ : S.map (F.mapHomologicalComplex c) ⟶ S') (i j : ι) (hij : c.Rel i j) :
    F.map (hS.δ i j hij) ≫ bMap F S.X₁ j ≫ HomologicalComplex.homologyMap φ.τ₁ j =
      bMap F S.X₃ i ≫ HomologicalComplex.homologyMap φ.τ₃ i ≫ hS'.δ i j hij := by
  have hSi := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 hS i
  have hSj := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 hS j
  have : Epi (S.g.f i) := hSi.epi_g
  have : Mono (S.f.f j) := hSj.mono_f
  have := hSj.mono_f
  let q := pullback.snd (S.g.f i) (S.X₃.iCycles i)
  let p₂ := pullback.fst (S.g.f i) (S.X₃.iCycles i)
  let x₃ := q ≫ S.X₃.iCycles i
  have hx₃ : x₃ ≫ S.X₃.d i j = 0 := by simp [x₃]
  have hx₂ : p₂ ≫ S.g.f i = x₃ := pullback.condition
  have hk : (p₂ ≫ S.X₂.d i j) ≫ S.g.f j = 0 := by
    rw [Category.assoc, ← S.g.comm, reassoc_of% hx₂, hx₃]
  let x₁ := hSj.exact.lift (p₂ ≫ S.X₂.d i j) hk
  have hx₁ : x₁ ≫ S.f.f j = p₂ ≫ S.X₂.d i j := hSj.exact.lift_f _ hk
  obtain ⟨z₁, hz₁, hδ⟩ : ∃ z₁ : _ ⟶ S.X₁.cycles j, z₁ ≫ S.X₁.iCycles j = x₁ ∧
      S.X₃.liftCycles x₃ j (c.next_eq' hij) hx₃ ≫ S.X₃.homologyπ i ≫ hS.δ i j hij =
        z₁ ≫ S.X₁.homologyπ j :=
    ⟨_, HomologicalComplex.liftCycles_i _ _ _ _ _,
      hS.δ_eq i j hij x₃ hx₃ p₂ hx₂ x₁ hx₁ (c.next j) rfl⟩
  have hq : S.X₃.liftCycles x₃ j (c.next_eq' hij) hx₃ = q := by
    rw [← cancel_mono (S.X₃.iCycles i), HomologicalComplex.liftCycles_i]
  rw [hq] at hδ
  -- the corresponding computation in `D`
  let y₃ := F.map x₃ ≫ φ.τ₃.f i
  let y₂ := F.map p₂ ≫ φ.τ₂.f i
  let y₁ := F.map x₁ ≫ φ.τ₁.f j
  have hy₃ : y₃ ≫ S'.X₃.d i j = 0 := by
    simp only [y₃, Category.assoc, HomologicalComplex.Hom.comm]
    change F.map x₃ ≫ F.map (S.X₃.d i j) ≫ _ = 0
    rw [← F.map_comp_assoc, hx₃, F.map_zero, zero_comp]
  have hy₂ : y₂ ≫ S'.g.f i = y₃ := by
    simp only [y₂, y₃, Category.assoc]
    rw [← HomologicalComplex.comp_f, φ.comm₂₃, HomologicalComplex.comp_f]
    change F.map p₂ ≫ F.map (S.g.f i) ≫ _ = _
    rw [← F.map_comp_assoc, hx₂]
  have hy₁ : y₁ ≫ S'.f.f j = y₂ ≫ S'.X₂.d i j := by
    simp only [y₁, y₂, Category.assoc]
    rw [← HomologicalComplex.comp_f, φ.comm₁₂, HomologicalComplex.comp_f,
      HomologicalComplex.Hom.comm]
    change F.map x₁ ≫ F.map (S.f.f j) ≫ _ = F.map p₂ ≫ F.map (S.X₂.d i j) ≫ _
    rw [← F.map_comp_assoc, hx₁, F.map_comp_assoc]
  obtain ⟨w₁, hw₁, hδ'⟩ : ∃ w₁ : _ ⟶ S'.X₁.cycles j, w₁ ≫ S'.X₁.iCycles j = y₁ ∧
      S'.X₃.liftCycles y₃ j (c.next_eq' hij) hy₃ ≫ S'.X₃.homologyπ i ≫ hS'.δ i j hij =
        w₁ ≫ S'.X₁.homologyπ j :=
    ⟨_, HomologicalComplex.liftCycles_i _ _ _ _ _,
      hS'.δ_eq i j hij y₃ hy₃ y₂ hy₂ y₁ hy₁ (c.next j) rfl⟩
  have h₃ : S'.X₃.liftCycles y₃ j (c.next_eq' hij) hy₃ =
      F.map q ≫ cyclesCmp F S.X₃ i ≫ HomologicalComplex.cyclesMap φ.τ₃ i := by
    rw [← cancel_mono (S'.X₃.iCycles i), HomologicalComplex.liftCycles_i, Category.assoc,
      Category.assoc, HomologicalComplex.cyclesMap_i]
    erw [cyclesCmp_i_assoc]
    simp only [y₃, x₃, F.map_comp, Category.assoc]
  have h₁ : w₁ = F.map z₁ ≫ cyclesCmp F S.X₁ j ≫ HomologicalComplex.cyclesMap φ.τ₁ j := by
    rw [← cancel_mono (S'.X₁.iCycles j), hw₁, Category.assoc, Category.assoc,
      HomologicalComplex.cyclesMap_i]
    erw [cyclesCmp_i_assoc]
    rw [← F.map_comp_assoc, hz₁]
  rw [h₃, h₁] at hδ'
  have : Epi (F.map q) := F.map_epi q
  rw [← cancel_epi (F.map q ≫ F.map (S.X₃.homologyπ i))]
  calc (F.map q ≫ F.map (S.X₃.homologyπ i)) ≫ F.map (hS.δ i j hij) ≫ bMap F S.X₁ j ≫
          HomologicalComplex.homologyMap φ.τ₁ j
      = F.map (q ≫ S.X₃.homologyπ i ≫ hS.δ i j hij) ≫ bMap F S.X₁ j ≫
          HomologicalComplex.homologyMap φ.τ₁ j := by simp only [F.map_comp, Category.assoc]
    _ = _ := by
      rw [hδ, F.map_comp_assoc, map_homologyπ_bMap_assoc, HomologicalComplex.homologyπ_naturality]
      simp only [Category.assoc] at hδ' ⊢
      rw [← hδ', map_homologyπ_bMap_assoc, HomologicalComplex.homologyπ_naturality_assoc]
end HomologyComparison

/-! ### Specialisation: `R ⊗_ℤ -` -/

section Integral

variable (R : Type u) [CommRing R]

/-- Integral coefficients in universe `u`. -/
abbrev Zu : ModuleCat.{u} ℤ := ModuleCat.of ℤ (ULift.{u} ℤ)

/-- Extension of scalars `R ⊗_ℤ - : ModuleCat ℤ ⥤ ModuleCat R`. -/
noncomputable abbrev tensR : ModuleCat.{u} ℤ ⥤ ModuleCat.{u} R :=
  ModuleCat.extendScalars.{0, u, u} (Int.castRingHom R)

/-- Restriction of scalars `ModuleCat R ⥤ ModuleCat ℤ`. -/
noncomputable abbrev restrR : ModuleCat.{u} R ⥤ ModuleCat.{u} ℤ :=
  ModuleCat.restrictScalars.{u} (Int.castRingHom R)

/-- The adjunction `R ⊗_ℤ - ⊣ restriction`; its unit is `c ↦ 1 ⊗ c`. -/
noncomputable abbrev adjR : tensR R ⊣ restrR R :=
  ModuleCat.extendRestrictScalarsAdj.{u, 0, u} (Int.castRingHom R)

instance : (tensR R).Additive := (adjR R).left_adjoint_additive

/-- The restriction of `R` is the abelian group `R` (linear equivalence). -/
noncomputable def eZLin : ((restrR R).obj (ModuleCat.of R R)) ≃ₗ[ℤ] R where
  toFun r := (r : R)
  invFun r := (r : (restrR R).obj (ModuleCat.of R R))
  map_add' _ _ := rfl
  map_smul' z r := by
    rw [ModuleCat.restrictScalars.smul_def]
    change (Int.castRingHom R z) * (show R from r) = z • (show R from r)
    rw [zsmul_eq_mul]
    rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The restriction of `R` is the abelian group `R`. -/
noncomputable def eZ : (restrR R).obj (ModuleCat.of R R) ≅ ModuleCat.of ℤ R :=
  (eZLin R).toModuleIso

/-- The integral unit `ULift ℤ ⟶ R`, as a map into the restriction of `R`. -/
noncomputable def unitToRestr : Zu ⟶ (restrR R).obj (ModuleCat.of R R) :=
  intUnit R ≫ (eZ R).inv

lemma unitToRestr_apply (k : ULift.{u} ℤ) : (unitToRestr R).hom k = (k.down : R) := rfl

/-- `R ⊗_ℤ ℤ ⟶ R`, `r ⊗ k ↦ k r`: the adjoint of the integral unit. -/
noncomputable def eRHom : (tensR R).obj Zu ⟶ ModuleCat.of R R :=
  ((adjR R).homEquiv _ _).symm (unitToRestr R)

lemma unit_eRHom : (adjR R).unit.app Zu ≫ (restrR R).map (eRHom R) = unitToRestr R := by
  have h := ((adjR R).homEquiv _ _).apply_symm_apply (unitToRestr R)
  rw [Adjunction.homEquiv_unit] at h
  exact h

/-- The element `1 ⊗ 1` of `R ⊗_ℤ ℤ`. -/
noncomputable def oneTmul : (tensR R).obj Zu := (adjR R).unit.app Zu (ULift.up 1)

/-- `R ⟶ R ⊗_ℤ ℤ`, `r ↦ r ⊗ 1`. -/
noncomputable def eRInv : ModuleCat.of R R ⟶ (tensR R).obj Zu :=
  ConcreteCategory.ofHom (C := ModuleCat R) (X := ModuleCat.of R R) (Y := (tensR R).obj Zu)
    (@LinearMap.toSpanSingleton R ((tensR R).obj Zu) _ _ ((tensR R).obj Zu).isModule (oneTmul R))

lemma eRInv_apply (r : R) : (eRInv R).hom r = r • oneTmul R := rfl

/-- The unit `k ↦ 1 ⊗ k`, as a function into `R ⊗_ℤ ℤ`. -/
noncomputable def uz (k : ℤ) : (tensR R).obj Zu := (adjR R).unit.app Zu (ULift.up k)

lemma uz_add (a b : ℤ) : uz R (a + b) = uz R a + uz R b :=
  ((adjR R).unit.app Zu).hom.map_add (ULift.up a) (ULift.up b)

lemma uz_eq (k : ℤ) : uz R k = (k : R) • oneTmul R := by
  induction k using Int.induction_on with
  | zero =>
    have : uz R 0 = 0 := ((adjR R).unit.app Zu).hom.map_zero
    rw [this, Int.cast_zero, zero_smul]
  | succ n ih =>
    rw [uz_add, ih, Int.cast_add, Int.cast_one, add_smul, one_smul]
    rfl
  | pred n ih =>
    have h := uz_add R (-(n : ℤ) - 1) 1
    rw [sub_add_cancel, ih] at h
    have h1 : uz R 1 = oneTmul R := rfl
    rw [h1] at h
    rw [eq_sub_of_add_eq h.symm, Int.cast_sub, Int.cast_one, sub_smul, one_smul]

/-- **`R ⊗_ℤ ℤ ≅ R`.** -/
noncomputable def eR : (tensR R).obj Zu ≅ ModuleCat.of R R where
  hom := eRHom R
  inv := eRInv R
  hom_inv_id := by
    apply ((adjR R).homEquiv _ _).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp,
      ← Category.assoc, unit_eRHom, CategoryTheory.Functor.map_id]
    erw [Category.comp_id]
    ext ⟨k⟩
    change (eRInv R).hom (k : R) = uz R k
    rw [eRInv_apply, uz_eq]
  inv_hom_id := by
    ext
    change (eRHom R).hom ((eRInv R).hom 1) = 1
    rw [eRInv_apply, one_smul]
    have h := congrArg (fun φ => φ.hom (ULift.up 1)) (unit_eRHom R)
    refine h.trans ?_
    change ((1 : ℤ) : R) = 1
    simp

@[simp] lemma eR_hom : (eR R).hom = eRHom R := rfl

/-- **The coefficient chain isomorphism** `t_P : R ⊗_ℤ C(P; ℤ) ≅ C(P; R)` for every pair of
simplicial sets `P` (in particular `P = (Sing X, Sing A)`), `r ⊗ [σ] ↦ r [σ]`. -/
noncomputable def t (P : SSetPair.{u}) :
    (Fc (tensR R)).obj (P.chainComplex Zu) ≅ P.chainComplex (ModuleCat.of R R) :=
  relIso (tensR R) (eR R) P

/-- The absolute version `t_X : R ⊗_ℤ C(X; ℤ) ≅ C(X; R)`. -/
noncomputable def tAbs (X : SSet.{u}) :
    (Fc (tensR R)).obj (X.chainComplex Zu) ≅ X.chainComplex (ModuleCat.of R R) :=
  absIso (tensR R) (eR R) X

/-- **The homology map** `b_P : R ⊗_ℤ H_n(P; ℤ) ⟶ H_n(P; R)`, `r ⊗ [z] ↦ [t(r ⊗ z)]`. -/
noncomputable def b (P : SSetPair.{u}) (n : ℕ) :
    (tensR R).obj (P.homology Zu n) ⟶ P.homology (ModuleCat.of R R) n :=
  bMap (tensR R) (P.chainComplex Zu) n ≫ HomologicalComplex.homologyMap (t R P).hom n

/-- The absolute homology map `b_X : R ⊗_ℤ H_n(X; ℤ) ⟶ H_n(X; R)`. -/
noncomputable def bAbs (X : SSet.{u}) (n : ℕ) :
    (tensR R).obj (X.homology Zu n) ⟶ X.homology (ModuleCat.of R R) n :=
  bMap (tensR R) (X.chainComplex Zu) n ≫ HomologicalComplex.homologyMap (tAbs R X).hom n

/-- **`b` is natural in maps of pairs.** -/
lemma b_naturality {P P' : SSetPair.{u}} (f : P ⟶ P') (n : ℕ) :
    (tensR R).map (SSetPair.homologyMap f Zu n) ≫ b R P' n =
      b R P n ≫ SSetPair.homologyMap f (ModuleCat.of R R) n := by
  rw [b, bMap_naturality_assoc, b, Category.assoc, ← HomologicalComplex.homologyMap_comp,
    ← HomologicalComplex.homologyMap_comp]
  congr 2
  exact relIso_naturality _ _ f

/-- **`b` commutes with the quotient maps** `H_n(Y) ⟶ H_n(Y, X)`. -/
lemma b_homologyπ (P : SSetPair.{u}) (n : ℕ) :
    (tensR R).map (P.homologyπ Zu n) ≫ b R P n =
      bAbs R P.right n ≫ P.homologyπ (ModuleCat.of R R) n := by
  rw [b, bMap_naturality_assoc, bAbs, Category.assoc, ← HomologicalComplex.homologyMap_comp,
    ← HomologicalComplex.homologyMap_comp]
  congr 2
  exact π_relIso_hom _ _ P

/-- **`b` commutes with the connecting maps of pairs** `H_n(Y, X) ⟶ H_m(X)`, `m + 1 = n`. -/
theorem b_homologyδ (P : SSetPair.{u}) (n m : ℕ) (h : m + 1 = n) :
    (tensR R).map (P.homologyδ Zu n m h) ≫ bAbs R P.left m =
      b R P n ≫ P.homologyδ (ModuleCat.of R R) n m h :=
  bMap_δ (tensR R) (P.shortExact_chainComplexShortComplex Zu)
    (P.shortExact_chainComplexShortComplex (ModuleCat.of R R))
    (pairSCIso (tensR R) (eR R) P).hom n m (by simpa using h)

end Integral

/-! ### The ring `ℤ/2` -/

section NotIso

/-- `ℤ/2` in universe `u`. -/
abbrev F2 : Type u := ULift.{u} (ZMod 2)

end NotIso

end StableAdams.ArithmeticFractureSquare.IntegralCoeff
