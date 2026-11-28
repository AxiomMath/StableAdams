module

public import StableAdams.AlgebraicTopology.Completion.Rational.Whitehead
public import StableAdams.AlgebraicTopology.Hurewicz.Cubical.Coefficients
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Completion.Rational.EilenbergMacLane.RationalizationMap
import StableAdams.AlgebraicTopology.Completion.Rational.EilenbergMacLane.Complete
import StableAdams.AlgebraicTopology.SingularHomology.Coefficients.IsoTransfer
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import Std.Internal.Order.Automation
import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The first-degree rational Hurewicz comparison for maps of Kan complexes

* `hurewiczR_surjective`: for `X` with `π_k(X, x) = 0` for `k < n + 2`, the `R`-linear cubical
  Hurewicz map `R ⊗ π_{n+2}(X, x) ⟶ H^□_{n+2}(X; R)` is onto (hence bijective, with
  `SimpleRAcyclic.hurewiczR_injective`);
* `hurewiczR_naturality`: it is natural in based maps;
* **`lTensor_bijective_of_homology`** (spaces): a based map of spaces with `π_k = 0` for
  `k < n + 2` inducing an isomorphism on `H_{n+2}(−; R)` (Mathlib singular homology) induces a
  bijection `R ⊗ π_{n+2}`;
* **`bijective_mapπ_of_isIso_homology`** (Kan complexes): a map `f : K ⟶ L` of Kan complexes with
  one component, with `π_j(K, x) = 1` and `π_j(L, f x) = 1` for `1 ≤ j < n + 2` and uniquely
  divisible `π_{n+2}`, inducing an isomorphism on `H_{n+2}(−; ℚ)`, is bijective on `π_{n+2}`.

Route: geometric realization (`realPiMulEquiv`, natural by `realMap_realPi`), the unit
`K ⟶ Sing |K|` for homology, the coefficient change `ULift ℚ ≅ ULift (S⁻¹ℤ)`, and the cubical
Hurewicz map with coefficients `ULift (S⁻¹ℤ)`.
-/

open CategoryTheory Simplicial TensorProduct AlgebraicTopology TauCeti
open scoped Topology.Homotopy Topology

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Killing

open StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.ConnectedCover
  StableAdams.ArithmeticFractureSquare.SimpleRAcyclic StableAdams.ArithmeticFractureSquare.BKCompleteness

section Top

variable (R : Type u) [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {x : X} {y : Y} {n : ℕ}

/-- **The `R`-linear Hurewicz map is onto** in the first possibly nonzero degree. -/
theorem hurewiczR_surjective (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x)) :
    Function.Surjective (hurewiczR R x n) := by
  intro a
  have h := mem_span_cubicalHurewicz R hX a
  have hle : Submodule.span R
      (Set.range (fun p : Ω^ (Fin (n + 2)) X x => GenLoop.cubicalHurewicz R p)) ≤
        LinearMap.range (hurewiczR R x n) := by
    rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    refine ⟨(1 : R) ⊗ₜ[ℤ] Additive.ofMul (⟦p⟧ : HomotopyGroup (Fin (n + 2)) X x), ?_⟩
    rw [hurewiczR_tmul, one_smul]
    exact (HomotopyGroup.cubicalHurewiczHom_apply R (n + 1) _).trans
      (HomotopyGroup.cubicalHurewicz_mk R (n + 1) p)
  exact hle h

theorem hurewiczR_bijective (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x)) :
    Function.Bijective (hurewiczR R x n) :=
  ⟨hurewiczR_injective R hX, hurewiczR_surjective R hX⟩

/-- **Naturality of the `R`-linear Hurewicz map.** -/
theorem hurewiczR_naturality (f : C(X, Y)) (hf : f x = y)
    (t : R ⊗[ℤ] Additive (HomotopyGroup (Fin (n + 2)) X x)) :
    HomologicalComplex.homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom f))
        (n + 2) (hurewiczR R x n t) =
      hurewiczR R y n ((MonoidHom.toAdditive
        (HomotopyGroup.mapHom (N := Fin (n + 2)) f hf)).toIntLinearMap.lTensor R t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul r a =>
    rw [LinearMap.lTensor_tmul, hurewiczR_tmul, hurewiczR_tmul, map_smul]
    refine congrArg (r • ·) ?_
    rw [HomotopyGroup.cubicalHurewiczHom_apply, HomotopyGroup.cubicalHurewiczHom_apply]
    exact (HomotopyGroup.cubicalHurewicz_map R (n + 1) f hf a.toMul).symm
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, map_add]

/-- **First-degree `R ⊗ π` comparison (spaces).** -/
theorem lTensor_bijective_of_homology (f : C(X, Y)) (hf : f x = y)
    (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x))
    (hY : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) Y y))
    (hH : IsIso (((singularHomologyFunctor (ModuleCat.{u} R) (n + 2)).obj
      (ModuleCat.of R R)).map (TopCat.ofHom f))) :
    Function.Bijective ((MonoidHom.toAdditive
      (HomotopyGroup.mapHom (N := Fin (n + 2)) f hf)).toIntLinearMap.lTensor R) := by
  have hc : IsIso (HomologicalComplex.homologyMap
      ((normalizedCubicalChainComplex R).map (TopCat.ofHom f)) (n + 2)) := by
    have e := singularCubicalHomologyIso_hom_naturality (k := R) (TopCat.ofHom f) (n + 2)
    have : HomologicalComplex.homologyMap
        ((normalizedCubicalChainComplex R).map (TopCat.ofHom f)) (n + 2) =
          (singularCubicalHomologyIso R (TopCat.of X) (n + 2)).inv ≫
            ((singularHomologyFunctor (ModuleCat.{u} R) (n + 2)).obj
              (ModuleCat.of R R)).map (TopCat.ofHom f) ≫
            (singularCubicalHomologyIso R (TopCat.of Y) (n + 2)).hom := by
      rw [Iso.eq_inv_comp]
      exact e.symm
    rw [this]
    exact IsIso.comp_isIso' (Iso.isIso_inv _) (IsIso.comp_isIso' hH (Iso.isIso_hom _))
  have hcb : Function.Bijective (HomologicalComplex.homologyMap
      ((normalizedCubicalChainComplex R).map (TopCat.ofHom f)) (n + 2)).hom :=
    (ConcreteCategory.isIso_iff_bijective _).1 hc
  have hsq : ⇑(hurewiczR R y n) ∘ ⇑((MonoidHom.toAdditive
      (HomotopyGroup.mapHom (N := Fin (n + 2)) f hf)).toIntLinearMap.lTensor R) =
        ⇑(HomologicalComplex.homologyMap
          ((normalizedCubicalChainComplex R).map (TopCat.ofHom f)) (n + 2)).hom ∘
          ⇑(hurewiczR R x n) :=
    funext fun t => (hurewiczR_naturality R f hf t).symm
  have h2 : Function.Bijective (⇑(hurewiczR R y n) ∘ ⇑((MonoidHom.toAdditive
      (HomotopyGroup.mapHom (N := Fin (n + 2)) f hf)).toIntLinearMap.lTensor R)) := by
    rw [hsq]
    exact hcb.comp (hurewiczR_bijective R hX)
  exact (Function.Bijective.of_comp_iff' (hurewiczR_bijective R hY) _).1 h2

end Top

section ULiftTensor

variable {R₀ : Type} [CommRing R₀] {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- `ULift R₀ ⊗ -` and `R₀ ⊗ -` agree on bijectivity. -/
theorem lTensor_bijective_of_ulift (φ : A →ₗ[ℤ] B)
    (h : Function.Bijective (φ.lTensor (ULift.{u} R₀))) : Function.Bijective (φ.lTensor R₀) := by
  let e : ULift.{u} R₀ ≃ₗ[ℤ] R₀ := ULift.moduleEquiv
  let eA := TensorProduct.congr e (LinearEquiv.refl ℤ A)
  let eB := TensorProduct.congr e (LinearEquiv.refl ℤ B)
  have hsq : ⇑(φ.lTensor R₀) = ⇑eB ∘ ⇑(φ.lTensor (ULift.{u} R₀)) ∘ ⇑eA.symm := by
    funext t
    obtain ⟨t', rfl⟩ := eA.surjective t
    simp only [Function.comp_apply, LinearEquiv.symm_apply_apply]
    induction t' using TensorProduct.induction_on with
    | zero => simp
    | tmul r a => rfl
    | add s t hs ht => simp only [map_add, hs, ht]
  rw [hsq]
  exact eB.bijective.comp (h.comp eA.symm.bijective)

end ULiftTensor

section Kan

open StableAdams.GammaSpaceHomotopyTheory

variable {K L : SSet.{u}} [SSet.KanComplex K] [SSet.KanComplex L]

/-- **The first-degree rational Hurewicz comparison for Kan complexes.** A map `f : K ⟶ L` of Kan
complexes with one component, with `π_{j+1}(K, x)` and `π_{j+1}(L, f x)` trivial for `j ≤ n`
and uniquely divisible `π_{n+2}`, inducing an isomorphism on `H_{n+2}(−; ℚ)`, is bijective on
`π_{n+2}`. -/
theorem bijective_mapπ_of_isIso_homology (f : K ⟶ L) (x : K _⦋0⦌) (n : ℕ)
    (hK0 : Subsingleton K.π₀) (hL0 : Subsingleton L.π₀)
    (hK : ∀ j < n + 1, Subsingleton (KanCx.π K (j + 1) x))
    (hL : ∀ j < n + 1, Subsingleton (KanCx.π L (j + 1) (f.app _ x)))
    (hKd : UniquelyDivisible (KanCx.π K (n + 2) x))
    (hLd : UniquelyDivisible (KanCx.π L (n + 2) (f.app _ x)))
    (hH : IsIso (SSet.homologyMap f QMod.{u} (n + 2))) :
    Function.Bijective (KanCx.mapπ f (rfl : f.app _ x = f.app _ x) :
      KanCx.π K (n + 2) x → KanCx.π L (n + 2) (f.app _ x)) := by
  have := pathConnectedSpace_realization x hK0
  have := pathConnectedSpace_realization (f.app _ x) hL0
  let g : C(SSet.toTop.obj K, SSet.toTop.obj L) := (SSet.toTop.map f).hom
  have hg : g (realPt K x) = realPt L (f.app _ x) := realMap_base f rfl
  have hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) (SSet.toTop.obj K) (realPt K x)) := by
    intro k hk
    rcases k with _ | k
    · exact subsingleton_homotopyGroup_zero_of_pathConnected _
    · have := hK k (by omega)
      exact (realPiMulEquiv K x k).symm.injective.subsingleton
  have hY : ∀ k < n + 2,
      Subsingleton (HomotopyGroup (Fin k) (SSet.toTop.obj L) (realPt L (f.app _ x))) := by
    intro k hk
    rcases k with _ | k
    · exact subsingleton_homotopyGroup_zero_of_pathConnected _
    · have := hL k (by omega)
      exact (realPiMulEquiv L (f.app _ x) k).symm.injective.subsingleton
  -- homology of the realized map
  have h1 : IsIso (SSet.homologyMap f (ModuleCat.of RS.{u} RS.{u}) (n + 2)) :=
    StrictLocalization.isIso_homologyMap_coeff ratCoeffFunctorInv.{u} ratCoeffIsoInv.{u} f (n + 2) hH
  have huK : IsIso (SSet.homologyMap (sSetTopAdj.unit.app K) (ModuleCat.of RS.{u} RS.{u}) (n + 2)) :=
    isIso_homologyMap_RS (isRatHomologyEquiv_of_isWeakEquivalence _
      (KanQuillen.isWeakEquivalence_unit K)) (n + 2)
  have huL : IsIso (SSet.homologyMap (sSetTopAdj.unit.app L) (ModuleCat.of RS.{u} RS.{u}) (n + 2)) :=
    isIso_homologyMap_RS (isRatHomologyEquiv_of_isWeakEquivalence _
      (KanQuillen.isWeakEquivalence_unit L)) (n + 2)
  have hu : sSetTopAdj.unit.app K ≫ TopCat.toSSet.map (SSet.toTop.map f) =
      f ≫ sSetTopAdj.unit.app L := (sSetTopAdj.unit.naturality f).symm
  have hcomp : IsIso (SSet.homologyMap (sSetTopAdj.unit.app K) (ModuleCat.of RS.{u} RS.{u}) (n + 2) ≫
      SSet.homologyMap (TopCat.toSSet.map (SSet.toTop.map f)) (ModuleCat.of RS.{u} RS.{u}) (n + 2)) := by
    rw [← SSet.homologyMap_comp, hu, SSet.homologyMap_comp]
    exact IsIso.comp_isIso' h1 huL
  have hH' : IsIso (SSet.homologyMap (TopCat.toSSet.map (SSet.toTop.map f))
      (ModuleCat.of RS.{u} RS.{u}) (n + 2)) := IsIso.of_isIso_comp_left (SSet.homologyMap (sSetTopAdj.unit.app K) (ModuleCat.of RS.{u} RS.{u}) (n + 2)) _
  have hT := lTensor_bijective_of_homology RS.{u} g hg hX hY hH'
  have hT0 := lTensor_bijective_of_ulift _ hT
  have hA : LocalizationCalculus.IsLocal LocalizationCalculus.Spositive
      (Additive (HomotopyGroup (Fin (n + 2)) (SSet.toTop.obj K) (realPt K x))) :=
    (StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber.isLocalMul_iff _ _).1 fun s hs =>
      hKd.of_mulEquiv (realPiMulEquiv K x (n + 1)).symm s (ne_of_gt (show (0 : ℤ) < s from hs))
  have hB : LocalizationCalculus.IsLocal LocalizationCalculus.Spositive
      (Additive (HomotopyGroup (Fin (n + 2)) (SSet.toTop.obj L) (realPt L (f.app _ x)))) :=
    (StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber.isLocalMul_iff _ _).1 fun s hs =>
      hLd.of_mulEquiv (realPiMulEquiv L (f.app _ x) (n + 1)).symm s
        (ne_of_gt (show (0 : ℤ) < s from hs))
  have hb := bijective_of_lTensor_bijective (S := LocalizationCalculus.Spositive)
    (MonoidHom.toAdditive (HomotopyGroup.mapHom (N := Fin (n + 2)) g hg)).toIntLinearMap hA hB hT0
  have hmap : Function.Bijective (HomotopyGroup.map (N := Fin (n + 2)) g hg) :=
    (Additive.toMul.bijective.comp hb).comp Additive.ofMul.bijective
  have hsq : ⇑(realPiMulEquiv L (f.app _ x) (n + 1)) ∘ (KanCx.mapπ f rfl) =
      HomotopyGroup.map (N := Fin (n + 2)) g hg ∘ ⇑(realPiMulEquiv K x (n + 1)) :=
    funext fun s => (realMap_realPi f rfl (n + 1) s).symm
  have h2 : Function.Bijective (⇑(realPiMulEquiv L (f.app _ x) (n + 1)) ∘ (KanCx.mapπ f rfl)) := by
    rw [hsq]
    exact hmap.comp (realPiMulEquiv K x (n + 1)).bijective
  exact (Function.Bijective.of_comp_iff' (realPiMulEquiv L (f.app _ x) (n + 1)).bijective _).1 h2

end Kan

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Killing
