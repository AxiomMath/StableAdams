module

public import StableAdams.AlgebraicTopology.Localization.SimplyConnected.GeneratorRelativeCW
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Transfer of singular homology isomorphisms along universe and coefficient changes

* `isIso_homologyMap_of_iso_square`: homology isomorphisms are invariant under conjugation by
  isomorphisms of chain complexes;
* `isIso_homologyMap_of_isZero` / `isZero_of_isIso_homologyMap`: in the long exact sequence of a
  pair, the inclusion is a homology isomorphism in every degree iff the relative homology
  vanishes in every degree (any universe, any abelian coefficient category);
* `isIso_homologyMap_coeff`: a homology isomorphism of simplicial sets with coefficients `M`
  stays one with coefficients `N ≅ F M` for every additive, coproduct-preserving,
  homology-preserving `F` (`SSet.chainComplexFunctorObjCompMapIso`);
* `coeffFunctor`: `ModuleCat.{0} R₀ ⥤ ModuleCat.{u} (ULift R₀)` (universe lift, then restriction
  along `ULift R₀ ≃+* R₀`), which is such a functor, with `coeffFunctor.obj R₀ ≅ ULift R₀`;
* `isIso_homologyMap_uliftC`: for spaces `X, Y : Type`, the singular homology map of
  `f : X → Y` is an isomorphism iff (here: if) that of `ULift f : ULift X → ULift Y` in
  `TopCat.{u}` is, with the same coefficients (`ulChainIso`: the singular chains of `ULift X` and
  of `X` agree, naturally).
-/

open CategoryTheory Limits Simplicial Opposite

noncomputable section

universe u w

namespace StableAdams.ArithmeticFractureSquare.StrictLocalization

/-! ### Conjugation by isomorphisms -/

section Square

variable {C : Type*} [Category C] [HasZeroMorphisms C] [CategoryWithHomology C]
  {ι : Type*} {c : ComplexShape ι}

theorem isIso_homologyMap_of_iso_square {K L K' L' : HomologicalComplex C c} (φ : K ⟶ L)
    (φ' : K' ⟶ L') (eK : K ≅ K') (eL : L ≅ L') (w : φ ≫ eL.hom = eK.hom ≫ φ') (i : ι)
    (h : IsIso (HomologicalComplex.homologyMap φ i)) :
    IsIso (HomologicalComplex.homologyMap φ' i) := by
  have hφ' : φ' = eK.inv ≫ φ ≫ eL.hom := by rw [w, Iso.inv_hom_id_assoc]
  rw [hφ', HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp]
  infer_instance

end Square

/-! ### The long exact sequence of a pair -/

section Pair

variable {A : Type*} [Category A] [HasCoproducts.{w} A] [Abelian A] (P : TopPair.{w}) (M : A)

/-- If the relative homology of a pair vanishes in every degree, its inclusion induces
isomorphisms on homology in every degree. -/
theorem isIso_homologyMap_of_isZero (h : ∀ q, IsZero (P.singularHomology M q)) (q : ℕ) :
    IsIso (SSet.homologyMap (TopCat.toSSet.map P.map) M q) := by
  have hmono : Mono (SSet.homologyMap (TopCat.toSSet.map P.map) M q) :=
    (P.singularHomology_exact_subspace M (q + 1) q rfl).mono_g ((h (q + 1)).eq_of_src _ _)
  have hepi : Epi (SSet.homologyMap (TopCat.toSSet.map P.map) M q) :=
    (P.singularHomology_exact_space M q).epi_f ((h q).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- If the inclusion of a pair induces isomorphisms on homology in every degree, its relative
homology vanishes in every degree. -/
theorem isZero_of_isIso_homologyMap
    (h : ∀ q, IsIso (SSet.homologyMap (TopCat.toSSet.map P.map) M q)) (q : ℕ) :
    IsZero (P.singularHomology M q) := by
  have hπ : ∀ q, P.singularHomologyπ M q = 0 := fun q =>
    (P.singularHomology_exact_space M q).epi_f_iff.1 inferInstance
  cases q with
  | zero =>
    have : Epi (P.singularHomologyπ M 0) := inferInstance
    exact IsZero.of_epi_eq_zero _ (hπ 0)
  | succ p =>
    have hδ : P.singularHomologyδ M (p + 1) p = 0 :=
      (P.singularHomology_exact_subspace M (p + 1) p rfl).mono_g_iff.1
        (@IsIso.mono_of_iso _ _ _ _ _ (h p))
    exact (P.singularHomology_exact_relative M (p + 1) p rfl).isZero_X₂ (hπ (p + 1)) hδ

end Pair

/-- Isomorphisms of spaces induce isomorphisms on singular homology. -/
theorem isIso_homologyMap_of_isIso {A : Type*} [Category A] [Preadditive A]
    [HasCoproducts.{w} A] [CategoryWithHomology A] (M : A) {X Y : TopCat.{w}} (f : X ⟶ Y)
    [IsIso f] (q : ℕ) : IsIso (SSet.homologyMap (TopCat.toSSet.map f) M q) :=
  (inferInstance : IsIso ((SSet.homologyFunctor M q).map (TopCat.toSSet.map f)))

/-- Post-composing with an isomorphism of spaces preserves homology isomorphisms. -/
theorem isIso_homologyMap_comp_iso {A : Type*} [Category A] [Preadditive A]
    [HasCoproducts.{w} A] [CategoryWithHomology A] (M : A) {X Y Y' : TopCat.{w}} (f : X ⟶ Y)
    (e : Y ≅ Y') (f' : X ⟶ Y') (hf : f ≫ e.hom = f') (q : ℕ)
    (h : IsIso (SSet.homologyMap (TopCat.toSSet.map f) M q)) :
    IsIso (SSet.homologyMap (TopCat.toSSet.map f') M q) := by
  subst hf
  rw [Functor.map_comp, SSet.homologyMap_comp]
  have := isIso_homologyMap_of_isIso M e.hom q
  infer_instance

/-- Pre-composing with an isomorphism of spaces preserves homology isomorphisms. -/
theorem isIso_homologyMap_iso_comp {A : Type*} [Category A] [Preadditive A]
    [HasCoproducts.{w} A] [CategoryWithHomology A] (M : A) {X X' Y : TopCat.{w}} (f : X ⟶ Y)
    (e : X' ≅ X) (f' : X' ⟶ Y) (hf : e.hom ≫ f = f') (q : ℕ)
    (h : IsIso (SSet.homologyMap (TopCat.toSSet.map f) M q)) :
    IsIso (SSet.homologyMap (TopCat.toSSet.map f') M q) := by
  subst hf
  rw [Functor.map_comp, SSet.homologyMap_comp]
  have := isIso_homologyMap_of_isIso M e.hom q
  infer_instance

/-! ### Change of coefficients -/

section Coeff

variable {C : Type*} {D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
  [HasCoproducts.{w} C] [HasCoproducts.{w} D] [CategoryWithHomology C] [CategoryWithHomology D]
  (F : C ⥤ D) [F.Additive] [∀ T : Type w, PreservesColimitsOfShape (Discrete T) F]
  [F.PreservesHomology] {M : C} {N : D} (e : F.obj M ≅ N)

include e in
/-- **Coefficient change.** A homology isomorphism with coefficients `M` is one with coefficients
`N ≅ F M`. -/
theorem isIso_homologyMap_coeff {X Y : SSet.{w}} (g : X ⟶ Y) (q : ℕ)
    (h : IsIso (SSet.homologyMap g M q)) : IsIso (SSet.homologyMap g N q) := by
  have h1 : QuasiIsoAt (SSet.chainComplexMap g M) q :=
    (quasiIsoAt_iff_isIso_homologyMap _ q).2 h
  have h2 : QuasiIsoAt ((F.mapHomologicalComplex _).map (SSet.chainComplexMap g M)) q :=
    inferInstance
  rw [quasiIsoAt_iff_isIso_homologyMap] at h2
  let α := SSet.chainComplexFunctorObjCompMapIso F M
  let β := (SSet.chainComplexFunctor D).mapIso e
  refine isIso_homologyMap_of_iso_square
    ((F.mapHomologicalComplex _).map (SSet.chainComplexMap g M)) (SSet.chainComplexMap g N)
    (α.app X ≪≫ β.app X) (α.app Y ≪≫ β.app Y) ?_ q h2
  have hα : (F.mapHomologicalComplex _).map (SSet.chainComplexMap g M) ≫ α.hom.app Y =
      α.hom.app X ≫ SSet.chainComplexMap g (F.obj M) := α.hom.naturality g
  have hβ : SSet.chainComplexMap g (F.obj M) ≫ β.hom.app Y =
      β.hom.app X ≫ SSet.chainComplexMap g N := β.hom.naturality g
  simp only [Iso.trans_hom, Iso.app_hom]
  rw [reassoc_of% hα, hβ, Category.assoc]

end Coeff

/-! ### The coefficient functor `ModuleCat.{0} R₀ ⥤ ModuleCat.{u} (ULift R₀)` -/

section CoeffFunctor

variable (R₀ : Type) [CommRing R₀]

/-- The universe lift is compatible with the universe lift of abelian groups. -/
def uliftForgetIso : ModuleCat.uliftFunctor.{u, 0} R₀ ⋙ forget₂ _ AddCommGrpCat ≅
    forget₂ _ AddCommGrpCat ⋙ AddCommGrpCat.uliftFunctor.{u} :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)

instance preservesCoproducts_uliftFunctor (T : Type) :
    PreservesColimitsOfShape (Discrete T) (ModuleCat.uliftFunctor.{u, 0} R₀) := by
  have h1 : PreservesColimitsOfShape (Discrete T)
      (forget₂ (ModuleCat.{0} R₀) AddCommGrpCat ⋙ AddCommGrpCat.uliftFunctor.{u, 0}) :=
    inferInstance
  have : PreservesColimitsOfShape (Discrete T)
      (ModuleCat.uliftFunctor.{u, 0} R₀ ⋙ forget₂ (ModuleCat.{u} R₀) AddCommGrpCat) :=
    preservesColimitsOfShape_of_natIso (uliftForgetIso.{u} R₀).symm
  exact preservesColimitsOfShape_of_reflects_of_preserves _
    (forget₂ (ModuleCat.{u} R₀) AddCommGrpCat)

/-- **The coefficient functor** `M ↦ ULift M`, an `ULift R₀`-module through `ULift R₀ ≃+* R₀`. -/
abbrev coeffFunctor : ModuleCat.{0} R₀ ⥤ ModuleCat.{u} (ULift.{u} R₀) :=
  ModuleCat.uliftFunctor.{u, 0} R₀ ⋙
    ModuleCat.restrictScalars (ULift.ringEquiv : ULift.{u} R₀ ≃+* R₀).toRingHom

instance (T : Type) : PreservesColimitsOfShape (Discrete T) (coeffFunctor.{u} R₀) :=
  inferInstance

/-- `coeffFunctor R₀ = ULift R₀`. -/
def coeffFunctorIso :
    (coeffFunctor.{u} R₀).obj (ModuleCat.of R₀ R₀) ≅
      ModuleCat.of (ULift.{u} R₀) (ULift.{u} R₀) :=
  LinearEquiv.toModuleIso
    { toFun := fun x => ULift.up x.down
      invFun := fun x => ULift.up x.down
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- **Coefficient change** `R₀ ↦ ULift R₀` for simplicial sets in `Type`. -/
theorem isIso_homologyMap_uliftCoeff {X Y : SSet.{0}} (g : X ⟶ Y) (q : ℕ)
    (h : IsIso (SSet.homologyMap g (ModuleCat.of R₀ R₀) q)) :
    IsIso (SSet.homologyMap g (ModuleCat.of (ULift.{u} R₀) (ULift.{u} R₀)) q) :=
  isIso_homologyMap_coeff (coeffFunctor.{u} R₀) (coeffFunctorIso.{u} R₀) g q h

end CoeffFunctor

/-! ### Change of the universe of spaces -/

section ULiftSpace

/-- The lift `ULift X` of a space in `Type`, in `TopCat.{u}`. -/
abbrev ulTop (X : TopCat.{0}) : TopCat.{u} := TopCat.of (ULift.{u} X)

/-- Singular simplices of `ULift X` are singular simplices of `X`. -/
def ulSimplexEquiv (X : TopCat.{0}) (n : SimplexCategoryᵒᵖ) :
    (TopCat.toSSet.obj (ulTop.{u} X)).obj n ≃ (TopCat.toSSet.obj X).obj n :=
  ((ulTop.{u} X).toSSetObjEquiv n).trans
    (((⟨fun g => (downC.{u} X).comp g, fun g => (upC.{u} X).comp g, fun _ => rfl,
        fun _ => rfl⟩ : C(Convexity.StdSimplex ℝ (Fin (n.unop.len + 1)), ULift.{u} X) ≃
          C(Convexity.StdSimplex ℝ (Fin (n.unop.len + 1)), X))).trans (X.toSSetObjEquiv n).symm)

theorem ulSimplexEquiv_δ (X : TopCat.{0}) {n : ℕ} (i : Fin (n + 2))
    (x : (TopCat.toSSet.obj (ulTop.{u} X)) _⦋n + 1⦌) :
    ulSimplexEquiv.{u} X _ ((TopCat.toSSet.obj (ulTop.{u} X)).δ i x) =
      (TopCat.toSSet.obj X).δ i (ulSimplexEquiv.{u} X _ x) := rfl

theorem ulSimplexEquiv_map {X Y : TopCat.{0}} (f : X ⟶ Y) (n : SimplexCategoryᵒᵖ)
    (x : (TopCat.toSSet.obj (ulTop.{u} X)).obj n) :
    ulSimplexEquiv.{u} Y n ((TopCat.toSSet.map (TopCat.ofHom (uliftC.{u} f.hom))).app n x) =
      (TopCat.toSSet.map f).app n (ulSimplexEquiv.{u} X n x) := rfl

variable {C : Type*} [Category C] [Preadditive C] [HasCoproducts.{0} C] [HasCoproducts.{u} C]
  (M : C)

/-- The chain groups of `ULift X` and of `X` agree. -/
def ulChainXIso (X : TopCat.{0}) (n : ℕ) :
    ((TopCat.toSSet.obj (ulTop.{u} X)).chainComplex M).X n ≅
      ((TopCat.toSSet.obj X).chainComplex M).X n where
  hom := Sigma.desc fun x => (TopCat.toSSet.obj X).ιChainComplex (ulSimplexEquiv.{u} X _ x)
  inv := Sigma.desc fun x =>
    (TopCat.toSSet.obj (ulTop.{u} X)).ιChainComplex ((ulSimplexEquiv.{u} X _).symm x)
  hom_inv_id := by
    refine SSet.chainComplex_hom_ext fun x => ?_
    change Sigma.ι _ x ≫ _ ≫ _ = Sigma.ι _ x ≫ 𝟙 _
    rw [Sigma.ι_desc_assoc]
    change Sigma.ι _ _ ≫ Sigma.desc _ = _
    rw [Sigma.ι_desc, Equiv.symm_apply_apply, Category.comp_id]
    rfl
  inv_hom_id := by
    refine SSet.chainComplex_hom_ext fun x => ?_
    change Sigma.ι _ x ≫ _ ≫ _ = Sigma.ι _ x ≫ 𝟙 _
    rw [Sigma.ι_desc_assoc]
    change Sigma.ι _ _ ≫ Sigma.desc _ = _
    rw [Sigma.ι_desc, Equiv.apply_symm_apply, Category.comp_id]
    rfl

theorem ι_ulChainXIso_hom (X : TopCat.{0}) {n : ℕ}
    (x : (TopCat.toSSet.obj (ulTop.{u} X)) _⦋n⦌) :
    (TopCat.toSSet.obj (ulTop.{u} X)).ιChainComplex x ≫ (ulChainXIso.{u} M X n).hom =
      (TopCat.toSSet.obj X).ιChainComplex (ulSimplexEquiv.{u} X _ x) :=
  Sigma.ι_desc _ _

/-- **The singular chains of `ULift X` are those of `X`.** -/
def ulChainIso (X : TopCat.{0}) :
    (TopCat.toSSet.obj (ulTop.{u} X)).chainComplex M ≅ (TopCat.toSSet.obj X).chainComplex M :=
  HomologicalComplex.Hom.isoOfComponents (ulChainXIso.{u} M X) (by
    rintro i j (rfl : j + 1 = i)
    refine SSet.chainComplex_hom_ext fun x => ?_
    rw [reassoc_of% ι_ulChainXIso_hom, SSet.ιChainComplex_d, SSet.ιChainComplex_d_assoc,
      Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Linear.smul_comp, ι_ulChainXIso_hom, ulSimplexEquiv_δ])

theorem ulChainIso_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) :
    SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (uliftC.{u} f.hom))) M ≫
        (ulChainIso.{u} M Y).hom =
      (ulChainIso.{u} M X).hom ≫ SSet.chainComplexMap (TopCat.toSSet.map f) M := by
  ext n x
  change _ ≫ _ ≫ (ulChainXIso.{u} M Y n).hom = _ ≫ (ulChainXIso.{u} M X n).hom ≫ _
  rw [SSet.ι_chainComplexMap_f_assoc, ι_ulChainXIso_hom, reassoc_of% ι_ulChainXIso_hom,
    SSet.ι_chainComplexMap_f, ulSimplexEquiv_map]

variable [CategoryWithHomology C]

/-- **Universe change.** If `f : X → Y` (`X Y : Type`) induces an isomorphism on singular homology
with coefficients `M`, so does `ULift f : ULift X → ULift Y` in `TopCat.{u}`. -/
theorem isIso_homologyMap_uliftC {X Y : TopCat.{0}} (f : X ⟶ Y) (q : ℕ)
    (h : IsIso (SSet.homologyMap (TopCat.toSSet.map f) M q)) :
    IsIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (uliftC.{u} f.hom))) M q) :=
  isIso_homologyMap_of_iso_square (SSet.chainComplexMap (TopCat.toSSet.map f) M) _
    (ulChainIso.{u} M X).symm (ulChainIso.{u} M Y).symm (by
      rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc,
        ← ulChainIso_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]) q h

end ULiftSpace

end StableAdams.ArithmeticFractureSquare.StrictLocalization
