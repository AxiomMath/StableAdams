module

public import StableAdams.AlgebraicTopology.Completion.Rational.Convergence.UnitHomologyInjective
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.OrdinalShift
import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.Basic
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The degree-zero evaluation of the completion lands in the equalizer

Let `R` be a commutative ring, `A = A_R` the affine monad, `Y` a simplicial set and
`Z = resolution A Y` (`Z^n = A^{n+1} Y`). Write `u : Y ⟶ Tot Z` for the completion unit,
`ev₀ : Tot Z ⟶ Z^0 = A Y` for the evaluation at cosimplicial degree `0` and
`r = H(ev₀) ≫ H(flat) : H_*(Tot Z; R) ⟶ H_*(Y; R)` for the retraction of `H_*(u)`
(`unitHomologyRetraction`, `RationalGoodness/Injectivity.lean`).

* `totEv1Homotopy`: the degree-one component of a totalization simplex is a simplicial homotopy
  `ev₀ ≫ d^1 ≃ ev₀ ≫ d^0 : Tot Z ⟶ Z^1`, for every cosimplicial simplicial set `Z`;
* `flatChain` is natural (`chainComplexMap_map_flatChain`), so `H(A f) ≫ H(flat) = H(flat) ≫ H(f)`;
* **`homologyMap_totEv0_eq`**: `H_n(ev₀) = r ≫ H_n(η_Y)` for every `Y` and `n` (the extra
  codegeneracy `flat` of the coaugmented cosimplicial homology `H_*(Y) ⟶ H_*(Z^•)`, used at
  cosimplicial degrees `0` and `1`, together with the homotopy);
* **`epi_homologyMap_completionUnit_iff_mono_totEv0`**: `H_n(u)` is onto iff `H_n(ev₀)` is
  injective — for every simplicial set `Y`, every ring `R` and every `n`.
-/

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  AlgebraicTopology

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.HomologyConvergence

open SSet StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.MonadResolution StableAdams.ArithmeticFractureSquare.Affine
  StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree StableAdams.ArithmeticFractureSquare.BKCompleteness

/-! ### Naturality of `flat` -/

section Flat

variable (R : Type u) [CommRing R]

/-- `R[A f] ≫ flat = flat ≫ R[f]`. -/
theorem Fmap_map_flatMap {X Y : SSet.{u}} (f : X ⟶ Y) :
    Fmap R ((simplicialMonad R).map f) ≫ flatMap R Y = flatMap R X ≫ Fmap R f := by
  refine NatTrans.ext (funext fun n => ?_)
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun v => ?_
  exact (Affine.mapDomain_flat (R := R) (f.app n) (v : Affine.A R (X.obj n) →₀ R)).symm

lemma chainComplexMap_eq_chainIso {X Y : SSet.{u}} (f : X ⟶ Y) :
    SSet.chainComplexMap f (ModuleCat.of R R) =
      (chainIso R X).inv ≫ (alternatingFaceMapComplex (ModuleCat.{u} R)).map (Fmap R f) ≫
        (chainIso R Y).hom := by
  rw [Iso.eq_inv_comp]
  exact chainIso_comm R f

/-- Naturality of the chain-level retraction `flatChain`. -/
theorem chainComplexMap_map_flatChain {X Y : SSet.{u}} (f : X ⟶ Y) :
    SSet.chainComplexMap ((simplicialMonad R).map f) (ModuleCat.of R R) ≫ flatChain R Y =
      flatChain R X ≫ SSet.chainComplexMap f (ModuleCat.of R R) := by
  rw [chainComplexMap_eq_chainIso, chainComplexMap_eq_chainIso, flatChain, flatChain]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Functor.map_comp_assoc, Fmap_map_flatMap, Functor.map_comp_assoc]

/-- `H_n(flat) : H_n(A Y; R) ⟶ H_n(Y; R)`. -/
abbrev flatH (Y : SSet.{u}) (n : ℕ) :
    ((simplicialMonad R).obj Y).homology (ModuleCat.of R R) n ⟶ Y.homology (ModuleCat.of R R) n :=
  HomologicalComplex.homologyMap (flatChain R Y) n

/-- `H(A f) ≫ H(flat) = H(flat) ≫ H(f)`. -/
theorem homologyMap_map_flatH {X Y : SSet.{u}} (f : X ⟶ Y) (n : ℕ) :
    SSet.homologyMap ((simplicialMonad R).map f) (ModuleCat.of R R) n ≫ flatH R Y n =
      flatH R X n ≫ SSet.homologyMap f (ModuleCat.of R R) n := by
  simp only [SSet.homologyMap, flatH, ← HomologicalComplex.homologyMap_comp,
    chainComplexMap_map_flatChain]

/-- `H(η) ≫ H(flat) = 𝟙`. -/
theorem homologyMap_eta_flatH (Y : SSet.{u}) (n : ℕ) :
    SSet.homologyMap ((simplicialMonad R).η.app Y) (ModuleCat.of R R) n ≫ flatH R Y n = 𝟙 _ :=
  homologyMap_eta_flat R Y n

instance mono_homologyMap_eta (Y : SSet.{u}) (n : ℕ) :
    Mono (SSet.homologyMap ((simplicialMonad R).η.app Y) (ModuleCat.of R R) n) :=
  (IsSplitMono.mk' ⟨_, homologyMap_eta_flatH R Y n⟩).mono

end Flat

/-! ### The degree-one evaluation: a homotopy `ev₀ ≫ d^1 ≃ ev₀ ≫ d^0` -/

section Ev1

variable (Z : CosimplicialObject SSet.{u})

open SplitAugmentedTot in
lemma totEv1_aux {r r' : SimplexCategory} (z : cyl.obj r ⟶ Z) (t : (Δ[1] : SSet.{u}).obj (op r))
    (g : r' ⟶ r) :
    SSet.yonedaEquiv (lift (𝟙 _) (SSet.yonedaEquiv.symm ((Δ[1] : SSet.{u}).map g.op t)) ≫
        zn (cyl.map g ≫ z) 1) =
      (Z.obj ⦋1⦌).map g.op
        (SSet.yonedaEquiv (lift (𝟙 _) (SSet.yonedaEquiv.symm t) ≫ zn z 1)) := by
  have ht : SSet.yonedaEquiv.symm ((Δ[1] : SSet.{u}).map g.op t) =
      SSet.stdSimplex.map g ≫ SSet.yonedaEquiv.symm t :=
    (SSet.yonedaEquiv_symm_naturality_left g t).symm
  rw [SSet.yonedaEquiv_naturality, ht, zn_cyl_map]
  congr 1

/-- `ev₁ : Tot Z ⊗ Δ[1] ⟶ Z^1`, `(z, t) ↦ z_1(·, t)`. -/
def totEv1 : Tot.obj Z ⊗ Δ[1] ⟶ Z.obj ⦋1⦌ where
  app r := TypeCat.ofHom fun x =>
    SSet.yonedaEquiv (lift (𝟙 _) (SSet.yonedaEquiv.symm x.2) ≫
      SplitAugmentedTot.zn (x.1 : cyl.obj r.unop ⟶ Z) 1)
  naturality r r' f := by
    ext ⟨z, t⟩
    exact totEv1_aux Z (z : cyl.obj r.unop ⟶ Z) t f.unop

open SplitAugmentedTot in
lemma lift_const_eq_sec (r : SimplexCategory) (j : Fin 2) :
    (lift (𝟙 _) (const (SSet.stdSimplex.obj₀Equiv.symm (1 - j))) :
        SSet.stdSimplex.obj r ⟶ SSet.stdSimplex.obj r ⊗ Δ[1]) =
      Core.sec r ≫ (SSet.stdSimplex.obj r ◁ SSet.stdSimplex.map (SimplexCategory.δ j)) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [Core.sec]
  · simp only [lift_snd, Category.assoc, whiskerLeft_snd]
    refine hom_ext_stdSimplex fun k x i => ?_
    rw [objEquiv_const_app, ← Category.assoc, objEquiv_comp_map]
    have h0 : (stdSimplex.objEquiv ((Core.sec r ≫ snd _ _).app k x)).toOrderHom i = 0 :=
      Subsingleton.elim _ _
    rw [h0]
    fin_cases j <;> rfl

open SplitAugmentedTot in
lemma totEv1_endpoint (j : Fin 2) :
    lift (𝟙 _) (const (SSet.stdSimplex.obj₀Equiv.symm (1 - j))) ≫ totEv1 Z =
      totEv0 Z ≫ Z.δ j := by
  ext r z : 4
  change SSet.yonedaEquiv (lift (𝟙 _) (SSet.yonedaEquiv.symm
      ((const (SSet.stdSimplex.obj₀Equiv.symm (1 - j)) : Tot.obj Z ⟶ Δ[1]).app r z)) ≫
        zn (z : cyl.obj r.unop ⟶ Z) 1) =
    (Z.δ j).app r (SSet.yonedaEquiv (Core.sec r.unop ≫ zn (z : cyl.obj r.unop ⟶ Z) 0))
  rw [Core.yonedaEquiv_symm_const_app, ← SSet.yonedaEquiv_comp, lift_const_eq_sec,
    Category.assoc, Category.assoc]
  congr 2
  exact zn_naturality (z : cyl.obj r.unop ⟶ Z) (SimplexCategory.δ j)

/-- **The degree-one component of a totalization is a homotopy** `ev₀ ≫ d^1 ≃ ev₀ ≫ d^0`. -/
def totEv1Homotopy : SSet.Homotopy (totEv0 Z ≫ Z.δ 1) (totEv0 Z ≫ Z.δ 0) where
  h := totEv1 Z
  h₀ := totEv1_endpoint Z 1
  h₁ := totEv1_endpoint Z 0
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    exact hx.elim

/-- On homology, `ev₀` equalizes `d^0` and `d^1`. -/
theorem homologyMap_totEv0_δ {C : Type*} [Category C] [Preadditive C] [HasCoproducts.{u} C]
    [CategoryWithHomology C] (R : C) (n : ℕ) :
    SSet.homologyMap (totEv0 Z) R n ≫ SSet.homologyMap (Z.δ 1) R n =
      SSet.homologyMap (totEv0 Z) R n ≫ SSet.homologyMap (Z.δ 0) R n := by
  rw [← SSet.homologyMap_comp, ← SSet.homologyMap_comp]
  exact (totEv1Homotopy Z).congr_homologyMap R n

end Ev1

/-! ### `H(ev₀) = r ≫ H(η)` -/

section Main

variable (R : Type u) [CommRing R] (Y : SSet.{u})

/-- **`H_n(ev₀) = r ≫ H_n(η_Y)`** for every simplicial set `Y`, every commutative ring `R`, and
every `n`, where `r = H_n(ev₀) ≫ H_n(flat)` is the retraction of the completion unit. -/
theorem homologyMap_totEv0_eq (n : ℕ) :
    SSet.homologyMap (totEv0 (resolution (simplicialMonad R) Y)) (ModuleCat.of R R) n =
      unitHomologyRetraction R Y n ≫
        SSet.homologyMap ((simplicialMonad R).η.app Y) (ModuleCat.of R R) n := by
  let Z := resolution (simplicialMonad R) Y
  let e := SSet.homologyMap (totEv0 Z) (ModuleCat.of R R) n
  have h0 : SSet.homologyMap (Z.δ (0 : Fin 2)) (ModuleCat.of R R) n ≫
      flatH R ((simplicialMonad R).obj Y) n = 𝟙 _ := by
    have : Z.δ (0 : Fin 2) = (simplicialMonad R).η.app ((simplicialMonad R).obj Y) :=
      resolution_δ_zero (simplicialMonad R) Y 0
    rw [this]
    exact homologyMap_eta_flatH R _ n
  have h1 : SSet.homologyMap (Z.δ (1 : Fin 2)) (ModuleCat.of R R) n ≫
      flatH R ((simplicialMonad R).obj Y) n =
        flatH R Y n ≫ SSet.homologyMap ((simplicialMonad R).η.app Y) (ModuleCat.of R R) n := by
    have : Z.δ (1 : Fin 2) = (simplicialMonad R).map ((simplicialMonad R).η.app Y) :=
      resolution_δ_one_zero (simplicialMonad R) Y
    rw [this]
    exact homologyMap_map_flatH R _ n
  have key : e ≫ (SSet.homologyMap (Z.δ (0 : Fin 2)) (ModuleCat.of R R) n ≫
      flatH R ((simplicialMonad R).obj Y) n) =
      e ≫ (SSet.homologyMap (Z.δ (1 : Fin 2)) (ModuleCat.of R R) n ≫
      flatH R ((simplicialMonad R).obj Y) n) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (fun x => x ≫ flatH R ((simplicialMonad R).obj Y) n)
      (homologyMap_totEv0_δ Z (ModuleCat.of R R) n).symm).trans (Category.assoc _ _ _))
  have key' : e ≫ 𝟙 _ = e ≫ (flatH R Y n ≫
      SSet.homologyMap ((simplicialMonad R).η.app Y) (ModuleCat.of R R) n) :=
    (congrArg (fun x => e ≫ x) h0).symm.trans (key.trans (congrArg (fun x => e ≫ x) h1))
  exact (Category.comp_id e).symm.trans (key'.trans (Category.assoc _ _ _).symm)

/-- The completion unit `u : Y ⟶ Tot (C^•_{A_R} Y)`. -/
abbrev unitR : Y ⟶ Tot.obj (resolution (simplicialMonad R) Y) :=
  totLift (augmentedResolution (simplicialMonad R) Y).hom

/-- The completion unit followed by `ev₀` is `η_Y`. -/
theorem completionUnit_totEv0 :
    unitR R Y ≫
      totEv0 (resolution (simplicialMonad R) Y) = (simplicialMonad R).η.app Y :=
  (totLift_totEv0 _ _).trans (augmentedResolution_hom_app_zero _ _)

/-- **Surjectivity of `H_n(u)` is injectivity of `H_n(ev₀)`**, for every simplicial set `Y`,
every commutative ring `R` and every `n`. -/
theorem epi_homologyMap_completionUnit_iff_mono_totEv0 (n : ℕ) :
    Epi (SSet.homologyMap (unitR R Y) (ModuleCat.of R R) n) ↔
      Mono (SSet.homologyMap (totEv0 (resolution (simplicialMonad R) Y)) (ModuleCat.of R R) n) := by
  set uH := SSet.homologyMap (unitR R Y) (ModuleCat.of R R) n with huH
  set r := unitHomologyRetraction R Y n with hr_def
  set e := SSet.homologyMap (totEv0 (resolution (simplicialMonad R) Y)) (ModuleCat.of R R) n
    with he_def
  have hur : uH ≫ r = 𝟙 _ := homologyMap_completionUnit_retraction R Y n
  have hue : uH ≫ e = SSet.homologyMap ((simplicialMonad R).η.app Y) (ModuleCat.of R R) n := by
    exact (SSet.homologyMap_comp _ _ _ (unitR R Y)
      (totEv0 (resolution (simplicialMonad R) Y)) (ModuleCat.of R R) n).symm.trans
        (congrArg (fun f => SSet.homologyMap f (ModuleCat.of R R) n) (completionUnit_totEv0 R Y))
  have he : e = r ≫ SSet.homologyMap ((simplicialMonad R).η.app Y) (ModuleCat.of R R) n :=
    homologyMap_totEv0_eq R Y n
  constructor
  · intro hepi
    have : IsSplitMono uH := IsSplitMono.mk' ⟨r, hur⟩
    have : IsIso uH := isIso_of_mono_of_epi uH
    have hr : r = inv uH := by
      rw [← cancel_epi uH, hur, IsIso.hom_inv_id]
    have her : e ≫ flatH R Y n = r :=
      (congrArg (fun x => x ≫ flatH R Y n) he).trans ((Category.assoc _ _ _).trans
        ((congrArg (fun x => r ≫ x) (homologyMap_eta_flatH R Y n)).trans (Category.comp_id r)))
    have : Mono (e ≫ flatH R Y n) := by
      rw [her, hr]
      infer_instance
    exact mono_of_mono e (flatH R Y n)
  · intro hmono
    have hru : r ≫ uH = 𝟙 _ := by
      rw [← cancel_mono e, Category.assoc, hue, Category.id_comp]
      exact he.symm
    have : IsIso uH := ⟨⟨r, hur, hru⟩⟩
    infer_instance

end Main

end StableAdams.ArithmeticFractureSquare.BKCompleteness.HomologyConvergence
