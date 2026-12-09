module

public import StableAdams.AlgebraicTopology.Completion.AffineResolution.AffineMonad
public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.WeakEquivalence
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.SingularFunctorModels
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# One affine stage detects homology

Let `R` be a commutative ring and `f : (X, x₀) → (Y, y₀)` a pointed map of simplicial sets inducing
isomorphisms on simplicial homology with coefficients `R` (Mathlib's `SSet.homologyMap f
(ModuleCat.of R R) n`) in every degree. Then the affine free-module map
`A_R f = (StableAdams.ArithmeticFractureSquare.Affine.simplicialMonad R).map f` is a Kan–Quillen weak equivalence
(`SSetW.IsWeakEquivalence`) between Kan complexes.

Proof (following `proof-affine-free-module-homology-detection`):

* `V X = ker (ε : R[X] → R)` degreewise is a simplicial module (`AffineFree.V`), and translation
  by the degenerate basepoint, `a ↦ a - [x₀]`, is an isomorphism of simplicial sets
  `A_R X ≅ U (V X)` conjugating `A_R f` to the underlying map of `V f` (`AffineFree.transl`,
  `AffineFree.transl_comm`);
* the basepoint section splits `R[X] = V X ⊕ R`, naturally for pointed maps; we use it in the form
  `V f` is a retract of `R[f]` in the arrow category (`AffineFree.retractArrow`);
* the alternating face complex of `R[X] = X ⋙ ModuleCat.free R` is isomorphic, naturally in `X`, to
  Mathlib's simplicial chain complex `X.chainComplex (ModuleCat.of R R)` (built from
  coproducts), by sending a basis vector `[x]` to its coproduct generator
  (`AffineFree.chainIso`);
* hence `R[f]`, and then its retract `V f`, is a quasi-isomorphism of alternating face complexes;
  via the natural normalized-to-alternating homotopy equivalence (Dold–Kan), `V f` is a
  quasi-isomorphism of normalized Moore complexes;
* by `StableAdams.ArithmeticFractureSquare.SimplicialModel.isWeakEquivalence_of_quasiIso` (the Moore-cycle lemma), `U (V f)`
  and therefore `A_R f` is a weak equivalence; Kan-ness is transported from `kanComplex_U`.
-/

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology Finsupp

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SimplicialModel

namespace AffineFree

variable (R : Type u) [CommRing R]

/-! ### The augmentation ideal as a simplicial module -/

/-- The augmentation `ε(a) = Σₓ aₓ` as a linear map. -/
def augL (S : Type u) : (S →₀ R) →ₗ[R] R := Finsupp.lsum R fun _ => LinearMap.id

theorem augL_apply {S : Type u} (a : S →₀ R) : augL R S a = Affine.aug R a := by
  rw [augL, Finsupp.lsum_apply]; rfl

/-- `V_S = ker (ε : R[S] → R)`. -/
def Vsub (S : Type u) : Submodule R (S →₀ R) := LinearMap.ker (augL R S)

theorem mem_Vsub {S : Type u} (a : S →₀ R) : a ∈ Vsub R S ↔ Affine.aug R a = 0 := by
  rw [Vsub, LinearMap.mem_ker, augL_apply]

theorem mapDomain_mem_Vsub {S T : Type u} (g : S → T) {a : S →₀ R} (ha : a ∈ Vsub R S) :
    mapDomain g a ∈ Vsub R T := by
  rw [mem_Vsub] at ha ⊢
  rw [Affine.aug_mapDomain]; exact ha

/-- Pushforward restricted to the augmentation ideals. -/
def Vlin {S T : Type u} (g : S → T) : Vsub R S →ₗ[R] Vsub R T :=
  (Finsupp.lmapDomain R R g).restrict fun _ ha => mapDomain_mem_Vsub R g ha

@[simp]
theorem Vlin_apply_val {S T : Type u} (g : S → T) (a : Vsub R S) :
    ((Vlin R g a : Vsub R T) : T →₀ R) = mapDomain g a.1 := rfl

/-- The free simplicial module `R[X] = X ⋙ ModuleCat.free R`. -/
abbrev F (X : SSet.{u}) : SimplicialObject (ModuleCat.{u} R) := X ⋙ ModuleCat.free R

/-- `R[f]`. -/
abbrev Fmap {X Y : SSet.{u}} (f : X ⟶ Y) : F R X ⟶ F R Y :=
  Functor.whiskerRight f (ModuleCat.free R)

/-- The simplicial module `V X = ker (ε : R[X] → R)`. -/
def V (X : SSet.{u}) : SimplicialObject (ModuleCat.{u} R) where
  obj n := ModuleCat.of R (Vsub R (X.obj n))
  map θ := ModuleCat.ofHom (Vlin R (X.map θ))
  map_id n := ModuleCat.hom_ext (LinearMap.ext fun (a : Vsub R (X.obj n)) => Subtype.ext (by
    change mapDomain (X.map (𝟙 n)) a.1 = a.1
    rw [X.map_id]
    exact mapDomain_id))
  map_comp {k _ _} θ θ' := ModuleCat.hom_ext (LinearMap.ext fun (a : Vsub R (X.obj k)) =>
    Subtype.ext (by
    change mapDomain (X.map (θ ≫ θ')) (a.1 : X.obj k →₀ R) =
      mapDomain (X.map θ') (mapDomain (X.map θ) (a.1 : X.obj k →₀ R))
    rw [X.map_comp, ← mapDomain_comp]
    rfl))

/-- `V f`. -/
def Vmap {X Y : SSet.{u}} (f : X ⟶ Y) : V R X ⟶ V R Y where
  app n := ModuleCat.ofHom (Vlin R (f.app n))
  naturality m n θ := ModuleCat.hom_ext (LinearMap.ext fun (a : Vsub R (X.obj m)) =>
    Subtype.ext (by
    change mapDomain (f.app n) (mapDomain (X.map θ) a.1) =
      mapDomain (Y.map θ) (mapDomain (f.app m) a.1)
    rw [← mapDomain_comp, ← mapDomain_comp]
    congr 1
    funext x
    simp only [Function.comp_apply]
    exact NatTrans.naturality_apply f θ x))

/-! ### The degenerate basepoint -/

/-- The totally degenerate simplex on the vertex `x₀`. -/
def pt (X : SSet.{u}) (x₀ : X _⦋0⦌) (n : SimplexCategoryᵒᵖ) : X.obj n :=
  X.map (SimplexCategory.const n.unop ⦋0⦌ 0).op x₀

theorem pt_map (X : SSet.{u}) (x₀ : X _⦋0⦌) {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) :
    X.map θ (pt X x₀ m) = pt X x₀ n := by
  simp only [pt]
  rw [← Functor.map_comp_apply]
  congr 2

theorem pt_app {X Y : SSet.{u}} (f : X ⟶ Y) {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌}
    (hf : f.app (op ⦋0⦌) x₀ = y₀) (n : SimplexCategoryᵒᵖ) :
    f.app n (pt X x₀ n) = pt Y y₀ n := by
  simp only [pt]
  rw [NatTrans.naturality_apply, hf]

/-! ### The basepoint splitting `R[X] = V X ⊕ R` as a retraction -/

/-- `r(a) = a - ε(a) [p]`. -/
def rlin {S : Type u} (p : S) : (S →₀ R) →ₗ[R] Vsub R S :=
  LinearMap.codRestrict (Vsub R S)
    (LinearMap.id - (LinearMap.toSpanSingleton R (S →₀ R) (single p 1)) ∘ₗ augL R S)
    fun a => by
      rw [mem_Vsub]
      simp only [LinearMap.sub_apply, LinearMap.id_coe, id_eq, LinearMap.coe_comp,
        Function.comp_apply, LinearMap.toSpanSingleton_apply, augL_apply]
      rw [sub_eq_add_neg, ← neg_smul, Affine.aug_add, Affine.aug_smul, Affine.aug_single]
      ring

@[simp]
theorem rlin_apply_val {S : Type u} (p : S) (a : S →₀ R) :
    (rlin R p a : S →₀ R) = a - Affine.aug R a • single p 1 := by
  simp [rlin, augL_apply]

/-- The inclusion `V X ⟶ R[X]`. -/
def imap (X : SSet.{u}) : V R X ⟶ F R X where
  app n := ModuleCat.ofHom (Vsub R (X.obj n)).subtype
  naturality _ _ _ := rfl

/-- The retraction `R[X] ⟶ V X`, `a ↦ a - ε(a) [x₀]`. -/
def rmap (X : SSet.{u}) (x₀ : X _⦋0⦌) : F R X ⟶ V R X where
  app n := ModuleCat.ofHom (rlin R (pt X x₀ n))
  naturality m n θ := ModuleCat.hom_ext (LinearMap.ext fun (a : X.obj m →₀ R) =>
    Subtype.ext (by
    change mapDomain (X.map θ) a - Affine.aug R (mapDomain (X.map θ) a) • single (pt X x₀ n) 1 =
      mapDomain (X.map θ) (a - Affine.aug R a • single (pt X x₀ m) 1)
    rw [mapDomain_sub, mapDomain_smul, mapDomain_single, Affine.aug_mapDomain, pt_map]))

theorem imap_rmap (X : SSet.{u}) (x₀ : X _⦋0⦌) : imap R X ≫ rmap R X x₀ = 𝟙 _ := by
  refine NatTrans.ext (funext fun n => ModuleCat.hom_ext
    (LinearMap.ext fun (a : Vsub R (X.obj n)) => Subtype.ext ?_))
  change (rlin R (pt X x₀ n) a.1 : X.obj n →₀ R) = a.1
  rw [rlin_apply_val, (mem_Vsub R a.1).1 a.2, zero_smul, sub_zero]

/-- **`V f` is a retract of `R[f]`** for a pointed map `f`. -/
def retractArrow {X Y : SSet.{u}} (f : X ⟶ Y) {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌}
    (hf : f.app (op ⦋0⦌) x₀ = y₀) : RetractArrow (Vmap R f) (Fmap R f) where
  i := Arrow.homMk (imap R X) (imap R Y) rfl
  r := Arrow.homMk (rmap R X x₀) (rmap R Y y₀) (by
    refine NatTrans.ext (funext fun n => ModuleCat.hom_ext
      (LinearMap.ext fun (a : X.obj n →₀ R) => Subtype.ext ?_))
    change mapDomain (f.app n) (a - Affine.aug R a • single (pt X x₀ n) 1) =
      mapDomain (f.app n) a - Affine.aug R (mapDomain (f.app n) a) • single (pt Y y₀ n) 1
    rw [mapDomain_sub, mapDomain_smul, mapDomain_single, Affine.aug_mapDomain, pt_app f hf])
  retract := Arrow.hom_ext _ _ (imap_rmap R X x₀) (imap_rmap R Y y₀)

/-! ### `R[X]` versus Mathlib's coproduct chains -/

/-- `R[S] ≅ ∐_S R`, sending `[s]` to the `s`-th coproduct generator. -/
def freeSigmaIsoApp (S : Type u) :
    ModuleCat.of R (S →₀ R) ≅ ∐ fun _ : S => ModuleCat.of R R where
  hom := ModuleCat.ofHom
    (Finsupp.linearCombination R fun s => (Sigma.ι (fun _ : S => ModuleCat.of R R) s).hom 1)
  inv := Sigma.desc fun s => ModuleCat.ofHom (LinearMap.toSpanSingleton R (S →₀ R) (single s 1))
  hom_inv_id := by
    apply ModuleCat.hom_ext
    refine Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp, Function.comp_apply,
      Finsupp.lsingle_apply, Finsupp.linearCombination_single, one_smul, ModuleCat.hom_id,
      LinearMap.id_coe, id_eq]
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Sigma.ι_desc]
    simp
  inv_hom_id := by
    refine Sigma.hom_ext _ _ fun s => ?_
    apply ModuleCat.hom_ext
    refine LinearMap.ext_ring ?_
    rw [← Category.assoc, Sigma.ι_desc, Category.comp_id]
    simp

/-- `ModuleCat.free R ≅ sigmaConst.obj R`, naturally. -/
def freeSigmaIso : ModuleCat.free R ≅ sigmaConst.obj (ModuleCat.of R R) :=
  NatIso.ofComponents (fun S => freeSigmaIsoApp R S) fun {S T} g => by
    change ModuleCat.ofHom (Finsupp.lmapDomain R R g) ≫ (freeSigmaIsoApp R T).hom =
      (freeSigmaIsoApp R S).hom ≫ Sigma.map' g fun _ => 𝟙 (ModuleCat.of R R)
    apply ModuleCat.hom_ext
    refine Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_
    simp only [freeSigmaIsoApp, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
      LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, Finsupp.lmapDomain_apply,
      mapDomain_single, Finsupp.linearCombination_single, one_smul]
    change (Sigma.ι (fun _ : T => ModuleCat.of R R) (g s)).hom 1 =
      (Sigma.ι (fun _ : S => ModuleCat.of R R) s ≫
        Sigma.map' g fun _ => 𝟙 (ModuleCat.of R R)).hom 1
    rw [Sigma.ι_comp_map', Category.id_comp]

/-- **The alternating face complex of `R[X]` is the simplicial chain complex of `X`.** -/
def chainIso (X : SSet.{u}) :
    (alternatingFaceMapComplex (ModuleCat.{u} R)).obj (F R X) ≅
      X.chainComplex (ModuleCat.of R R) :=
  (alternatingFaceMapComplex (ModuleCat.{u} R)).mapIso (Functor.isoWhiskerLeft X (freeSigmaIso R))

theorem chainIso_comm {X Y : SSet.{u}} (f : X ⟶ Y) :
    (chainIso R X).hom ≫ SSet.chainComplexMap f (ModuleCat.of R R) =
      (alternatingFaceMapComplex (ModuleCat.{u} R)).map (Fmap R f) ≫ (chainIso R Y).hom := by
  change (alternatingFaceMapComplex (ModuleCat.{u} R)).map _ ≫
      (alternatingFaceMapComplex (ModuleCat.{u} R)).map
        (Functor.whiskerRight f (sigmaConst.obj (ModuleCat.of R R))) = _
  rw [← Functor.map_comp, chainIso, Functor.mapIso_hom, ← Functor.map_comp]
  congr 1
  exact NatTrans.ext (funext fun n => ((freeSigmaIso R).hom.naturality (f.app n)).symm)

/-! ### Normalized versus alternating -/

theorem quasiIso_normalized_iff {G H : SimplicialObject (ModuleCat.{u} R)} (g : G ⟶ H) :
    QuasiIso ((normalizedMooreComplex (ModuleCat.{u} R)).map g) ↔
      QuasiIso ((alternatingFaceMapComplex (ModuleCat.{u} R)).map g) := by
  have : QuasiIso ((inclusionOfMooreComplex (ModuleCat.{u} R)).app H) :=
    (DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex (Y := H)).quasiIso_hom
  have : QuasiIso ((inclusionOfMooreComplex (ModuleCat.{u} R)).app G) :=
    (DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex (Y := G)).quasiIso_hom
  rw [← quasiIso_iff_comp_right _ ((inclusionOfMooreComplex (ModuleCat.{u} R)).app H),
    (inclusionOfMooreComplex (ModuleCat.{u} R)).naturality g, quasiIso_iff_comp_left]

/-! ### Translation `A_R X ≅ U (V X)` -/

/-- `a ↦ a - [p]`, from affine combinations to the augmentation ideal. -/
def translEquiv {S : Type u} (p : S) : Affine.A R S ≃ Vsub R S where
  toFun a := ⟨a.1 - single p 1, by
    rw [mem_Vsub, sub_eq_add_neg, ← neg_one_smul R (single p (1 : R)), Affine.aug_add,
      Affine.aug_smul, Affine.aug_single, a.2]; ring⟩
  invFun b := ⟨b.1 + single p 1, by
    rw [Affine.aug_add, Affine.aug_single, (mem_Vsub R b.1).1 b.2, zero_add]⟩
  left_inv a := Subtype.ext (sub_add_cancel _ _)
  right_inv b := Subtype.ext (add_sub_cancel_right _ _)

/-- **Translation by the basepoint is an isomorphism `A_R X ≅ U (V X)` of simplicial sets.** -/
def transl (X : SSet.{u}) (x₀ : X _⦋0⦌) : (Affine.simplicialMonad R).obj X ≅ U (V R X) :=
  NatIso.ofComponents (fun n => (translEquiv R (pt X x₀ n)).toIso) fun {m n} θ => by
    ext a
    apply Subtype.ext
    change mapDomain (X.map θ) a.1 - single (pt X x₀ n) 1 =
      mapDomain (X.map θ) (a.1 - single (pt X x₀ m) 1)
    rw [mapDomain_sub, mapDomain_single, pt_map]

/-- Translation conjugates `A_R f` to `V f`. -/
theorem transl_comm {X Y : SSet.{u}} (f : X ⟶ Y) {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌}
    (hf : f.app (op ⦋0⦌) x₀ = y₀) :
    (Affine.simplicialMonad R).map f ≫ (transl R Y y₀).hom =
      (transl R X x₀).hom ≫ Umap (Vmap R f) := by
  ext n a
  apply Subtype.ext
  change mapDomain (f.app n) a.1 - single (pt Y y₀ n) 1 =
    mapDomain (f.app n) (a.1 - single (pt X x₀ n) 1)
  rw [mapDomain_sub, mapDomain_single, pt_app f hf]

end AffineFree

open AffineFree SSet StableAdams.GammaSpaceHomotopyTheory

/-- **One affine stage detects homology**.
Let `R` be a commutative ring and `f : (X, x₀) → (Y, y₀)` a pointed map of simplicial sets inducing
isomorphisms on simplicial homology with coefficients `R` in every degree, including zero. Then
`A_R f` is a weak equivalence between Kan simplicial sets. -/
theorem affine_free_module_homology_detection (R : Type u) [CommRing R] {X Y : SSet.{u}}
    (f : X ⟶ Y) (x₀ : X _⦋0⦌) (y₀ : Y _⦋0⦌) (hf : f.app (op ⦋0⦌) x₀ = y₀)
    (hH : ∀ n : ℕ, IsIso (SSet.homologyMap f (ModuleCat.of R R) n)) :
    KanComplex ((Affine.simplicialMonad R).obj X) ∧
      KanComplex ((Affine.simplicialMonad R).obj Y) ∧
      SSetW.IsWeakEquivalence ((Affine.simplicialMonad R).map f) := by
  refine ⟨StableAdams.GammaSpaceHomotopyTheory.Models.kanComplex_of_iso (transl R X x₀).symm,
    StableAdams.GammaSpaceHomotopyTheory.Models.kanComplex_of_iso (transl R Y y₀).symm, ?_⟩
  -- the chain map of `f` is a quasi-isomorphism
  have hq : QuasiIso (SSet.chainComplexMap f (ModuleCat.of R R)) :=
    ⟨fun n => (quasiIsoAt_iff_isIso_homologyMap _ n).2 (hH n)⟩
  -- hence so is that of `R[f]`
  have hF : QuasiIso ((alternatingFaceMapComplex (ModuleCat.{u} R)).map (Fmap R f)) :=
    (quasiIso_iff_of_arrow_mk_iso _ _
      (Arrow.isoMk (chainIso R X) (chainIso R Y) (chainIso_comm R f))).2 hq
  -- and of its retract `V f`
  have hV : QuasiIso ((alternatingFaceMapComplex (ModuleCat.{u} R)).map (Vmap R f)) :=
    quasiIso_of_retractArrow ((retractArrow R f hf).map (alternatingFaceMapComplex _))
  have hN : QuasiIso ((normalizedMooreComplex (ModuleCat.{u} R)).map (Vmap R f)) :=
    (quasiIso_normalized_iff R (Vmap R f)).2 hV
  have hW : SSetW.IsWeakEquivalence (Umap (Vmap R f)) := isWeakEquivalence_of_quasiIso _
  refine SSetW.IsWeakEquivalence.of_comp_left (g := (transl R Y y₀).hom)
    (SSetW.isWeakEquivalence_of_isIso _) ?_
  rw [transl_comm R f hf]
  exact (SSetW.isWeakEquivalence_of_isIso _).comp hW

end StableAdams.ArithmeticFractureSquare.SimplicialModel
