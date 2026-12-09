

module

public import StableAdams.AlgebraicTopology.RationalHomotopy.OddSphere.EilenbergMacLaneModel
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.Coefficients.TensorIso
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.GroupTheory.Torsion
public import Mathlib.Order.CompletePartialOrder
public import StableAdams.AlgebraicTopology.Completion.Rational.Basic
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SerreSpectralSequence.SecondPage.HurewiczFibration.SimplyConnectedBase
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.HomotopyGroup.SingularWeakEquivalence
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.WeakEquivalence
import StableAdams.AlgebraicTopology.EilenbergMacLane.RationalHomology.LoopSpace
import StableAdams.AlgebraicTopology.EilenbergMacLane.RationalHomology.SphereHomology
import StableAdams.AlgebraicTopology.RationalHomotopy.OddSphere.RationalHomologyEquiv
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rational homology of `K(ℤ, n)` from the torsion of the higher homotopy groups of `Sⁿ`

`StableAdams.OddSphereHomotopyType.Rational.oddEM_of_sphere_torsion`: let `n ≥ 2` and suppose `π_{j+2}(Sⁿ)` is a torsion
group whenever `j + 2 > n`.  Then every `K(ℤ, n)` space `Z` has the rational homology of `Sⁿ`
(`OddEM n`).  This is a conditional transfer: the torsion hypothesis is an input.

* The inclusion `Sⁿ → M` of the sphere into the model `M = SpherePostnikovSection n` (the sphere with
  the homotopy groups above `n` killed by cells) is a rational homology equivalence under the
  torsion hypothesis (`SpherePostnikovSection.isRatHomologyEquiv_incl_of_torsion`, `ULift ℚ`
  coefficients; transported to `ℚ` by restriction of scalars, `isIso_homologyMap_rat`).
* For an arbitrary `K(ℤ, n)` space `Z` (no CW, HEP or separation hypothesis), the sphere map
  `s = GenLoop.toSphere p` of a representative `p` of a generator of `π_n(Z, z)` extends over `M`
  (`SpherePostnikovSection.exists_extend`, since `π_k(Z) = 0` for `k > n`), and the extension `F : M → Z` is a
  weak homotopy equivalence (`exists_weakHomotopyEquivalence`): the groups `π_k` vanish on both
  sides for `k ≠ n`, and in degree `n`, `s_*` sends the class of the canonical cube of the sphere
  to the generator `[p]`, so `s_* : ℤ → ℤ` is a bijection (`bijective_of_exists_eq_one`).
* A weak homotopy equivalence induces isomorphisms on rational singular homology, and the rational
  homology of `Sⁿ` is `sphere_homology_finite_finrank`.
-/

set_option autoImplicit false

open CategoryTheory Limits
open scoped Topology.Homotopy

noncomputable section

namespace StableAdams.OddSphereHomotopyType.Rational

namespace EilenbergMacLaneSphereComparison

open EM StableAdams.SphereKTheory.EuclideanUnitSphere StableAdams.SphereKTheory.DiagonalSupport TauCeti

/-! ### Change of coefficients `ULift ℚ → ℚ` -/

section Naturality

universe w v v' u u'

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Preadditive C] [Preadditive D] [HasCoproducts.{w} C] [HasCoproducts.{w} D]
  [CategoryWithHomology C] [CategoryWithHomology D]
  (F : C ⥤ D) [F.Additive] [F.PreservesHomology]
  [∀ T : Type w, PreservesColimitsOfShape (Discrete T) F] (R : C)

/-- Naturality of `H_n(Y; F R) ≅ F (H_n(Y; R))` in the simplicial set. -/
theorem homologyCoeffIso_naturality {X Y : SSet.{w}} (f : X ⟶ Y) (n : ℕ) :
    SSet.homologyMap f (F.obj R) n ≫
        (StableAdams.EtaleHomotopyType.OddSphere.LoopHomology.homologyCoeffIso F R Y n).hom =
      (StableAdams.EtaleHomotopyType.OddSphere.LoopHomology.homologyCoeffIso F R X n).hom ≫
        F.map (SSet.homologyMap f R n) := by
  have h := congrArg (fun g => HomologicalComplex.homologyMap g n)
    ((SSet.chainComplexFunctorObjCompMapIso F R).inv.naturality f)
  simp only [HomologicalComplex.homologyMap_comp] at h
  have h2 : HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map (SSet.chainComplexMap f R)) n ≫
        (((Y.chainComplex R).sc n).mapHomologyIso F).hom =
      (((X.chainComplex R).sc n).mapHomologyIso F).hom ≫
        F.map (HomologicalComplex.homologyMap (SSet.chainComplexMap f R) n) :=
    ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor C (ComplexShape.down ℕ) n).map
        (SSet.chainComplexMap f R)) F
  change HomologicalComplex.homologyMap (SSet.chainComplexMap f (F.obj R)) n ≫
      (HomologicalComplex.homologyMap ((SSet.chainComplexFunctorObjCompMapIso F R).inv.app Y) n ≫
        (((Y.chainComplex R).sc n).mapHomologyIso F).hom) = _
  erw [reassoc_of% h, h2]
  exact (Category.assoc _ _ _).symm

end Naturality

/-- Restriction of scalars along `ℚ ≃+* ULift ℚ`. -/
abbrev unliftFunctor : ModuleCat.{0} StableAdams.ArithmeticFractureSquare.BKRational.Qu.{0} ⥤ ModuleCat.{0} ℚ :=
  ModuleCat.restrictScalars (ULift.ringEquiv : StableAdams.ArithmeticFractureSquare.BKRational.Qu.{0} ≃+* ℚ).symm.toRingHom

instance (T : Type) : PreservesColimitsOfShape (Discrete T) unliftFunctor := by
  have : unliftFunctor.IsEquivalence := inferInstance
  infer_instance

instance : unliftFunctor.PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun S hS => by
    rw [ShortComplex.moduleCat_exact_iff] at hS ⊢
    exact fun x hx => hS x hx

/-- Restriction of scalars sends `ULift ℚ` to `ℚ`. -/
def unliftIso : unliftFunctor.obj StableAdams.ArithmeticFractureSquare.BKRational.QMod.{0} ≅ ModuleCat.of ℚ ℚ :=
  LinearEquiv.toModuleIso
    ({ toFun := fun x => (x : StableAdams.ArithmeticFractureSquare.BKRational.Qu.{0}).down
       invFun := fun x => (ULift.up x : StableAdams.ArithmeticFractureSquare.BKRational.Qu.{0})
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl } :
      (unliftFunctor.obj StableAdams.ArithmeticFractureSquare.BKRational.QMod.{0} : ModuleCat ℚ) ≃ₗ[ℚ] ℚ)

/-- **A rational homology equivalence (`ULift ℚ` coefficients) induces isomorphisms on homology with
coefficients in `ℚ`.** -/
theorem isIso_homologyMap_rat {X Y : SSet.{0}} (f : X ⟶ Y)
    (hf : StableAdams.ArithmeticFractureSquare.BKRational.IsRatHomologyEquiv f) (n : ℕ) :
    IsIso (SSet.homologyMap f (ModuleCat.of ℚ ℚ) n) := by
  have := hf n
  have h1 : IsIso (SSet.homologyMap f (unliftFunctor.obj StableAdams.ArithmeticFractureSquare.BKRational.QMod.{0}) n) := by
    have hn := homologyCoeffIso_naturality unliftFunctor StableAdams.ArithmeticFractureSquare.BKRational.QMod.{0} f n
    have h : IsIso ((StableAdams.EtaleHomotopyType.OddSphere.LoopHomology.homologyCoeffIso unliftFunctor
        StableAdams.ArithmeticFractureSquare.BKRational.QMod.{0} X n).hom ≫
          unliftFunctor.map (SSet.homologyMap f StableAdams.ArithmeticFractureSquare.BKRational.QMod.{0} n)) :=
      inferInstance
    rw [← hn] at h
    exact IsIso.of_isIso_comp_right _
      (StableAdams.EtaleHomotopyType.OddSphere.LoopHomology.homologyCoeffIso unliftFunctor
        StableAdams.ArithmeticFractureSquare.BKRational.QMod.{0} Y n).hom
  have hn2 := StableAdams.EtaleHomotopyType.OddSphere.Serre.homologyCoeffIso_naturality unliftIso f n
  have h : IsIso ((StableAdams.EtaleHomotopyType.OddSphere.Serre.homologyCoeffIso unliftIso X n).hom ≫
      SSet.homologyMap f (ModuleCat.of ℚ ℚ) n) := by
    rw [← hn2]
    infer_instance
  exact IsIso.of_isIso_comp_left (StableAdams.EtaleHomotopyType.OddSphere.Serre.homologyCoeffIso unliftIso X n).hom _

/-! ### The extension is a weak homotopy equivalence -/

/-- An additive endomorphism of `ℤ` taking the value `1` is a bijection. -/
theorem bijective_of_exists_eq_one (ψ : ℤ →+ ℤ) (h : ∃ a, ψ a = 1) : Function.Bijective ψ := by
  obtain ⟨a, ha⟩ := h
  have h1 : ∀ m, ψ m = m * ψ 1 := fun m => by
    rw [← smul_eq_mul, ← map_zsmul, smul_eq_mul, mul_one]
  rw [h1] at ha
  have hu : ψ 1 * ψ 1 = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' ha with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> norm_num
  have h0 : ψ 1 ≠ 0 := fun h => by rw [h, mul_zero] at hu; exact zero_ne_one hu
  refine ⟨fun m m' hm => ?_, fun y => ⟨y * ψ 1, by rw [h1, mul_assoc, hu, mul_one]⟩⟩
  rw [h1 m, h1 m'] at hm
  exact mul_right_cancel₀ h0 hm

/-- Bijectivity of `f_*` on `π_k` does not depend on how the base point of the target is named. -/
theorem bijective_map_iff {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (F : C(X, Y))
    {x : X} {y : Y} (h : F x = y) (k : ℕ) :
    Function.Bijective (HomotopyGroup.map (N := Fin k) F (rfl : F x = F x)) ↔
      Function.Bijective (HomotopyGroup.map (N := Fin k) F h) := by
  subst h
  rfl

/-- A map between types with at most one element, the source nonempty, is bijective. -/
theorem bijective_of_subsingleton {α β : Type*} [Subsingleton α] [Subsingleton β] (a : α)
    (f : α → β) : Function.Bijective f :=
  ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨a, Subsingleton.elim _ _⟩⟩

/-- **The sphere map of a generator induces a bijection on `π_n`.**  If `p` represents a generator
`e⁻¹(1)` of `π_n(Z, z) ≅ ℤ`, then `(GenLoop.toSphere p)_* : π_n(Sⁿ, north pole) → π_n(Z, z)` is a
bijection: it sends the class of the canonical cube `cubeToSphere n` to `[p]`. -/
theorem bijective_map_toSphere {m : ℕ} {Z : Type} [TopologicalSpace Z] {z : Z}
    (e : HomotopyGroup.Pi (m + 2) Z z ≃* Multiplicative ℤ) (p : Ω^ (Fin (m + 2)) Z z)
    (hp : (⟦p⟧ : HomotopyGroup (Fin (m + 2)) Z z) = e.symm (Multiplicative.ofAdd 1)) :
    Function.Bijective (HomotopyGroup.map (N := Fin (m + 2)) (GenLoop.toSphere p)
      (GenLoop.toSphere_sphereNorthPole p)) := by
  obtain ⟨eS⟩ := SpherePostnikovSection.pi_sphere_mulEquiv (n := m + 2) (sphereNorthPole (m + 2))
  let s : C(Sphere (m + 2), Z) := GenLoop.toSphere p
  have hs0 : s (sphereNorthPole (m + 2)) = z := GenLoop.toSphere_sphereNorthPole p
  let q : Ω^ (Fin (m + 2)) (Sphere (m + 2)) (sphereNorthPole (m + 2)) :=
    ⟨TauCeti.cubeToSphere (m + 2), fun y hy =>
      TauCeti.cubeToSphere_eq_sphereNorthPole_iff.2 hy⟩
  let gq : HomotopyGroup.Pi (m + 2) (Sphere (m + 2)) (sphereNorthPole (m + 2)) := ⟦q⟧
  have hq : HomotopyGroup.map s hs0 gq =
      e.symm (Multiplicative.ofAdd 1) := by
    rw [HomotopyGroup.map_mk, ← hp]
    congr 1
    ext y
    rw [GenLoop.map_apply]
    exact GenLoop.toSphere_cubeToSphere p y
  let Φ : Multiplicative ℤ →* Multiplicative ℤ :=
    e.toMonoidHom.comp ((HomotopyGroup.mapHom s hs0).comp eS.symm.toMonoidHom)
  let ψ : ℤ →+ ℤ :=
    { toFun := fun a => Multiplicative.toAdd (Φ (Multiplicative.ofAdd a))
      map_zero' := by simp
      map_add' := fun a b => by simp only [ofAdd_add, map_mul, toAdd_mul] }
  have hψ : Function.Bijective ψ := bijective_of_exists_eq_one ψ
    ⟨Multiplicative.toAdd (eS gq), by
      change Multiplicative.toAdd (Φ (Multiplicative.ofAdd (Multiplicative.toAdd (eS gq)))) = 1
      simp only [Φ, ofAdd_toAdd, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
        MulEquiv.symm_apply_apply, HomotopyGroup.mapHom_apply]
      rw [hq, MulEquiv.apply_symm_apply, toAdd_ofAdd]⟩
  have hfun : (HomotopyGroup.map (N := Fin (m + 2)) s hs0 : _ → _) =
      e.symm ∘ (Multiplicative.ofAdd ∘ ψ ∘ Multiplicative.toAdd) ∘ eS := by
    funext a
    simp only [Function.comp_apply, ψ, Φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ofAdd_toAdd,
      MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply,
      HomotopyGroup.mapHom_apply]
  change Function.Bijective (HomotopyGroup.map (N := Fin (m + 2)) s hs0)
  rw [hfun]
  exact e.symm.bijective.comp
    ((Multiplicative.ofAdd.bijective.comp (hψ.comp Multiplicative.toAdd.bijective)).comp
      eS.bijective)

/-- **The extension over the model is a weak homotopy equivalence.**  For an arbitrary
`K(ℤ, m + 2)` space `Z` there is a weak homotopy equivalence `SpherePostnikovSection (m + 2) → Z`, extending
the sphere map of a generator of `π_{m+2}(Z)`. -/
theorem exists_weakHomotopyEquivalence {m : ℕ} {Z : Type} [TopologicalSpace Z]
    (hZ : IsKZ (m + 2) Z) :
    ∃ F : C(SpherePostnikovSection (m + 2), Z), F.IsWeakHomotopyEquivalence := by
  have := hZ.pathConnectedSpace
  obtain ⟨z⟩ : Nonempty Z := inferInstance
  obtain ⟨e⟩ := hZ.mulEquiv_all z
  obtain ⟨p, hp⟩ : ∃ p : Ω^ (Fin (m + 2)) Z z,
      (⟦p⟧ : HomotopyGroup (Fin (m + 2)) Z z) = e.symm (Multiplicative.ofAdd 1) :=
    Quotient.exists_rep _
  let s : C(Sphere (m + 2), Z) := GenLoop.toSphere p
  obtain ⟨F, hF⟩ := SpherePostnikovSection.exists_extend s
    (fun k hk => hZ.subsingleton_pi k (by omega) (by omega) _)
  refine ⟨F, ?_⟩
  have := SpherePostnikovSection.pathConnectedSpace (m + 2) (by omega)
  let b : SpherePostnikovSection (m + 2) := SpherePostnikovSection.incl (m + 2) (sphereNorthPole (m + 2))
  rw [ContinuousMap.isWeakHomotopyEquivalence_iff_forall_bijective b]
  intro k
  have hb : F b = z := by
    have h := congrArg (fun g : C(Sphere (m + 2), Z) => g (sphereNorthPole (m + 2))) hF
    exact h.trans (GenLoop.toSphere_sphereNorthPole p)
  rw [bijective_map_iff F hb k]
  by_cases hkn : k = m + 2
  · subst hkn
    have hcomp : HomotopyGroup.map (N := Fin (m + 2)) F hb ∘
        HomotopyGroup.map (SpherePostnikovSection.incl (m + 2)) (rfl : SpherePostnikovSection.incl (m + 2)
          (sphereNorthPole (m + 2)) = b) =
        HomotopyGroup.map s (GenLoop.toSphere_sphereNorthPole p) :=
      HomotopyGroup.map_comp_map_of_comp_eq hF hb rfl _
    have hi := SpherePostnikovSection.piMap_incl_bijective (m + 2) (m + 2) le_rfl (sphereNorthPole (m + 2))
    have hs := bijective_map_toSphere e p hp
    rw [← hcomp] at hs
    exact (Function.Bijective.of_comp_iff _ hi).1 hs
  · have hsrc := SpherePostnikovSection.subsingleton_pi_ne (m + 2) k (by omega) hkn b
    have htgt : Subsingleton (HomotopyGroup (Fin k) Z z) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact HomotopyGroup.pi0EquivZerothHomotopy.subsingleton
      · exact hZ.subsingleton_pi k hk hkn z
    exact @bijective_of_subsingleton _ _ hsrc htgt
      (⟦GenLoop.const⟧ : HomotopyGroup (Fin k) (SpherePostnikovSection (m + 2)) b) _

end EilenbergMacLaneSphereComparison

open EilenbergMacLaneSphereComparison EM in
/-- **Reverse universal rational transfer.**  Let `n ≥ 2` and suppose that the homotopy groups
`π_{j+2}(Sⁿ)` above degree `n` are torsion groups.  Then every `K(ℤ, n)` space has the rational
homology of the sphere `Sⁿ`.  This is a conditional transfer: the torsion of the higher homotopy
groups of `Sⁿ` is a hypothesis. -/
theorem oddEM_of_sphere_torsion (n : ℕ) (hn : 2 ≤ n)
    (ht : ∀ j, n < j + 2 → IsMulTorsion
      (HomotopyGroup.Pi (j + 2) (StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere n)
        (StableAdams.SphereKTheory.DiagonalSupport.sphereBasepoint n))) : OddEM n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  intro Z _ hZ p
  have hi := SpherePostnikovSection.isRatHomologyEquiv_incl_of_torsion (m + 2) hn ht
  obtain ⟨F, hF⟩ := exists_weakHomotopyEquivalence hZ
  have hw := StableAdams.ArithmeticFractureSquare.BKCompleteness.isWeakEquivalence_toSSet_map' F hF
  have hq := StableAdams.ArithmeticFractureSquare.SimplicialModel.quasiIso_chainComplexMap_of_weakEquivalence _ hw ℚ
  have h1 : IsIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom F)) (ModuleCat.of ℚ ℚ) p) :=
    (quasiIsoAt_iff_isIso_homologyMap _ p).1 (hq.quasiIsoAt p)
  have h2 := isIso_homologyMap_rat _ hi p
  let L : (HQ (StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere (m + 2)) p : ModuleCat.{0} ℚ) ≃ₗ[ℚ] HQ Z p :=
    (asIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (SpherePostnikovSection.incl (m + 2))))
        (ModuleCat.of ℚ ℚ) p) ≪≫
      asIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom F)) (ModuleCat.of ℚ ℚ) p)).toLinearEquiv
  obtain ⟨hfin, hrank⟩ := sphere_homology_finite_finrank (m + 2) (by omega) p
  exact ⟨Module.Finite.equiv L, by rw [← L.finrank_eq, hrank]⟩

end StableAdams.OddSphereHomotopyType.Rational
