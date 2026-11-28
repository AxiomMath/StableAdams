module

public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.HomotopyGroup.SingularWeakEquivalence
public import StableAdams.AlgebraicTopology.Localization.SimplyConnected.FiberSequence.FiveLemma
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Field.ULift
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Completion.Rational.EilenbergMacLane.RationalizationMap
import StableAdams.AlgebraicTopology.Completion.Rational.EilenbergMacLane.RationalizationHomologyEquiv
import StableAdams.Topology.CWComplex.HomotopyType.SequentialColimit
import StableAdams.AlgebraicTopology.Localization.Acyclicity.HomologyEquivalence
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.SourceSimplyConnected
import StableAdams.AlgebraicTopology.SingularHomology.Coefficients.IsoTransfer
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rational Whitehead theorem for Kan complexes

* `UniquelyDivisible G`: every power map `g ↦ g ^ s`, `s ≠ 0` an integer, is bijective (for an
  abelian group: a `ℚ`-vector space structure, necessarily unique);
* `unit_bijective_of_isLocal`, `bijective_of_lTensor_bijective`: for `S`-local abelian groups
  the unit `A → S⁻¹ℤ ⊗ A` is bijective, so a homomorphism of `S`-local groups is bijective as soon
  as it is after `S⁻¹ℤ ⊗ -`;
* `isWeakHomotopyEquivalence_of_rational`: a based map of simply connected spaces of pointed CW
  type, with uniquely divisible higher homotopy groups at the base points, inducing isomorphisms
  on homology with coefficients `ULift (S⁻¹ℤ)` (`S` the positive integers) is a weak homotopy
  equivalence (`bijective_lTensor_homotopyGroup` + the algebra above);
* **`isWeakEquivalence_of_isRatHomologyEquiv`** (rational Whitehead theorem, Kan form): a map
  `f : K ⟶ L` of Kan complexes with `π₀ = *`, `π₁ = 1` and uniquely divisible `π_{k+2}` at a base
  vertex `x₀` and at `f x₀`, which is a `Qu`-homology isomorphism (`IsRatHomologyEquiv`), is a
  weak equivalence. Route: geometric realization (Hausdorff CW), `π_n(K, x) ≃* π_n(|K|, x)`
  (`realPiMulEquiv`), the unit `K → Sing |K|` (a weak equivalence) for homology, coefficient
  change `ULift ℚ ≅ ULift (S⁻¹ℤ)`.
-/

open CategoryTheory Simplicial TensorProduct AlgebraicTopology
open scoped Topology.Homotopy Topology

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness

open StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber

/-! ### Uniquely divisible groups -/

/-- A group is **uniquely divisible** when every power map `g ↦ g ^ s` with `s` a nonzero integer
is bijective (for an abelian group: it is a `ℚ`-vector space). -/
def UniquelyDivisible (G : Type*) [Group G] : Prop :=
  ∀ s : ℤ, s ≠ 0 → Function.Bijective fun g : G => g ^ s

theorem UniquelyDivisible.of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (h : UniquelyDivisible H) : UniquelyDivisible G := by
  intro s hs
  have hfun : (fun g : G => g ^ s) = e.symm ∘ (fun g : H => g ^ s) ∘ e := by
    funext g
    simp [map_zpow]
  rw [hfun]
  exact e.symm.bijective.comp ((h s hs).comp e.bijective)

theorem uniquelyDivisible_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    UniquelyDivisible G := fun _ _ =>
  ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨1, Subsingleton.elim _ _⟩⟩

/-- Unique divisibility of `G` gives `S`-locality of a commutative group for `S` the positive
integers. -/
theorem isLocalMul_of_uniquelyDivisible {G : Type*} [CommGroup G] (h : UniquelyDivisible G) :
    IsLocalMul LocalizationCalculus.Spositive G := fun s hs =>
  h s (ne_of_gt (show (0 : ℤ) < s from hs))

/-- Unique divisibility of an abelian group from bijectivity of all `s •`, `s ≠ 0`. -/
theorem uniquelyDivisible_of_addEquiv {G W : Type*} [Group G] [AddCommGroup W]
    (e : Additive G ≃+ W) (h : ∀ s : ℤ, s ≠ 0 → Function.Bijective fun w : W => s • w) :
    UniquelyDivisible G := fun s hs =>
  bijective_pow_of_addEquiv e s (h s hs)

/-- A `ULift ℚ`-module is uniquely divisible. -/
theorem zsmul_bijective_of_qu_module {W : Type*} [AddCommGroup W] [Module Qu.{u} W] (s : ℤ)
    (hs : s ≠ 0) : Function.Bijective fun w : W => s • w := by
  have hfun : (fun w : W => s • w) = fun w => (s : Qu.{u}) • w := by
    funext w
    exact (Int.cast_smul_eq_zsmul Qu.{u} s w).symm
  rw [hfun]
  have : CharZero Qu.{u} := RingHom.charZero (ULift.ringEquiv.toRingHom)
  have hs' : (s : Qu.{u}) ≠ 0 := Int.cast_ne_zero.2 hs
  refine ⟨smul_right_injective _ hs', fun w => ⟨(s : Qu.{u})⁻¹ • w, ?_⟩⟩
  change (s : Qu.{u}) • ((s : Qu.{u})⁻¹ • w) = w
  rw [smul_smul, mul_inv_cancel₀ hs', one_smul]

/-! ### Local groups and `S⁻¹ℤ ⊗ -` -/

section Local

variable {𝕜 : Type*} [CommRing 𝕜] {S : Submonoid 𝕜}

/-- **The unit `A → S⁻¹𝕜 ⊗ A` of an `S`-local module is bijective.** -/
theorem unit_bijective_of_isLocal {A : Type*} [AddCommGroup A] [Module 𝕜 A]
    (hA : LocalizationCalculus.IsLocal S A) :
    Function.Bijective (LocalizationCalculus.unit S A) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨⟨s, hs⟩, h⟩ := (IsLocalizedModule.eq_zero_iff S
      (LocalizationCalculus.unit S A)).mp ha
    exact (hA s hs).1 (show s • a = s • (0 : A) by rw [smul_zero]; exact h)
  · intro z
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalizedModule.mk'_surjective S (LocalizationCalculus.unit S A) z
    obtain ⟨a', rfl⟩ := (hA s.1 s.2).2 a
    refine ⟨a', ?_⟩
    change _ = IsLocalizedModule.mk' (LocalizationCalculus.unit S A) (s • a') s
    rw [IsLocalizedModule.mk'_cancel]

/-- **A linear map of `S`-local modules is bijective if it is after `S⁻¹𝕜 ⊗ -`.** -/
theorem bijective_of_lTensor_bijective_gen {A B : Type*} [AddCommGroup A] [Module 𝕜 A]
    [AddCommGroup B] [Module 𝕜 B] (φ : A →ₗ[𝕜] B)
    (hA : LocalizationCalculus.IsLocal S A) (hB : LocalizationCalculus.IsLocal S B)
    (h : Function.Bijective (φ.lTensor (LocalizationCalculus.R S))) : Function.Bijective φ := by
  have hsq : ∀ a, LocalizationCalculus.unit S B (φ a) =
      φ.lTensor (LocalizationCalculus.R S) (LocalizationCalculus.unit S A a) := fun a => by
    simp [LocalizationCalculus.unit]
  have h2 : Function.Bijective (⇑(LocalizationCalculus.unit S B) ∘ ⇑φ) := by
    have : (⇑(LocalizationCalculus.unit S B) ∘ ⇑φ) =
        ⇑(φ.lTensor (LocalizationCalculus.R S)) ∘ ⇑(LocalizationCalculus.unit S A) :=
      funext hsq
    rw [this]
    exact h.comp (unit_bijective_of_isLocal hA)
  exact (Function.Bijective.of_comp_iff' (unit_bijective_of_isLocal hB) _).1 h2

end Local

/-- The `ℤ` form, for any (i.e. the unique) `ℤ`-module structure on `S⁻¹ℤ`. -/
theorem bijective_of_lTensor_bijective {S : Submonoid ℤ}
    [inst : Module ℤ (LocalizationCalculus.R S)]
    {A B : Type*} [AddCommGroup A] [AddCommGroup B] (φ : A →ₗ[ℤ] B)
    (hA : LocalizationCalculus.IsLocal S A) (hB : LocalizationCalculus.IsLocal S B)
    (h : Function.Bijective (φ.lTensor (LocalizationCalculus.R S))) : Function.Bijective φ := by
  obtain rfl : inst = (OreLocalization.instModuleOfIsScalarTower :
      Module ℤ (LocalizationCalculus.R S)) := Subsingleton.elim _ _
  exact bijective_of_lTensor_bijective_gen φ hA hB h


/-! ### The topological rational Whitehead theorem -/

section Top

/-- **Rational Whitehead theorem (spaces).** A based map `f : (X, x₀) → (Y, y₀)` of simply
connected spaces of pointed CW type whose higher homotopy groups at the base points are uniquely
divisible (`IsSLocalHigh` for the positive integers), inducing isomorphisms on homology with
coefficients `ULift (S⁻¹ℤ)`, is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_of_rational {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [SimplyConnectedSpace X] [SimplyConnectedSpace Y] (f : C(X, Y))
    (x₀ : X) (y₀ : Y) (hf : f x₀ = y₀) (hX : Telescope.HasPointedCWType X x₀)
    (hY : Telescope.HasPointedCWType Y y₀)
    (hXl : IsSLocalHigh LocalizationCalculus.Spositive x₀)
    (hYl : IsSLocalHigh LocalizationCalculus.Spositive y₀)
    (hH : ∀ n : ℕ, IsIso (((singularHomologyFunctor
      (ModuleCat.{u} (ULift.{u} (LocalizationCalculus.R LocalizationCalculus.Spositive))) n).obj
        (ModuleCat.of (ULift.{u} (LocalizationCalculus.R LocalizationCalculus.Spositive))
          (ULift.{u} (LocalizationCalculus.R LocalizationCalculus.Spositive)))).map
            (TopCat.ofHom f))) :
    f.IsWeakHomotopyEquivalence := by
  refine (ContinuousMap.isWeakHomotopyEquivalence_iff_forall_bijective x₀).2 fun n => ?_
  refine bijective_map_of_eq f hf ?_
  rcases n with _ | _ | k
  · have : Subsingleton (HomotopyGroup (Fin 0) X x₀) :=
      subsingleton_homotopyGroup_zero_of_pathConnected _
    have : Subsingleton (HomotopyGroup (Fin 0) Y y₀) :=
      subsingleton_homotopyGroup_zero_of_pathConnected _
    exact bijective_of_subsingleton _
  · have : Subsingleton (HomotopyGroup (Fin 1) X x₀) :=
      SphereDegreeGen.subsingleton_pi1_of_simplyConnected _
    have : Subsingleton (HomotopyGroup (Fin 1) Y y₀) :=
      SphereDegreeGen.subsingleton_pi1_of_simplyConnected _
    exact bijective_of_subsingleton _
  · have h := SimplyConnectedRComparison.bijective_lTensor_homotopyGroup
      LocalizationCalculus.Spositive f x₀ y₀ hf hX hY hH k
    have hA : LocalizationCalculus.IsLocal LocalizationCalculus.Spositive
        (Additive (HomotopyGroup (Fin (k + 2)) X x₀)) :=
      (isLocalMul_iff _ _).1 fun s hs => hXl s hs k
    have hB : LocalizationCalculus.IsLocal LocalizationCalculus.Spositive
        (Additive (HomotopyGroup (Fin (k + 2)) Y y₀)) :=
      (isLocalMul_iff _ _).1 fun s hs => hYl s hs k
    have hb := bijective_of_lTensor_bijective (S := LocalizationCalculus.Spositive)
      (MonoidHom.toAdditive (HomotopyGroup.mapHom (N := Fin (k + 2)) f hf)).toIntLinearMap hA hB h
    exact (Additive.toMul.bijective.comp hb).comp Additive.ofMul.bijective

end Top

/-! ### Coefficient change `ULift ℚ ⟶ ULift (S⁻¹ℤ)` -/

/-- Restriction of scalars along `ULift (S⁻¹ℤ) ≃+* ULift ℚ`. -/
abbrev ratCoeffFunctorInv : ModuleCat.{u} Qu.{u} ⥤ ModuleCat.{u} RS.{u} :=
  ModuleCat.restrictScalars ratRingEquiv.{u}.symm.toRingHom

/-- It sends `ULift ℚ` to `ULift (S⁻¹ℤ)`. -/
def ratCoeffIsoInv : ratCoeffFunctorInv.obj QMod.{u} ≅ ModuleCat.of RS.{u} RS.{u} :=
  LinearEquiv.toModuleIso
    (({ toFun := fun (x : Qu.{u}) => (ratRingEquiv.{u} x : RS)
        invFun := fun (x : RS) => ratRingEquiv.{u}.symm x
        map_add' := fun x y => map_add ratRingEquiv.{u} x y
        map_smul' := fun (r : RS) (x : Qu.{u}) => by
          change ratRingEquiv.{u} (ratRingEquiv.{u}.symm r * x) = r * ratRingEquiv.{u} x
          rw [map_mul, RingEquiv.apply_symm_apply]
        left_inv := fun x => ratRingEquiv.{u}.symm_apply_apply x
        right_inv := fun (x : RS) => ratRingEquiv.{u}.apply_symm_apply x } :
      (ratCoeffFunctorInv.obj QMod.{u} : ModuleCat RS.{u}) ≃ₗ[RS.{u}] RS.{u}))

instance (T : Type u) : Limits.PreservesColimitsOfShape (Discrete T) ratCoeffFunctorInv.{u} := by
  have : ratCoeffFunctorInv.{u}.IsEquivalence := inferInstance
  infer_instance

/-- A `Qu`-homology isomorphism is a `ULift (S⁻¹ℤ)`-homology isomorphism. -/
theorem isIso_homologyMap_RS {A B : SSet.{u}} {f : A ⟶ B} (hf : IsRatHomologyEquiv f) (n : ℕ) :
    IsIso (SSet.homologyMap f (ModuleCat.of RS.{u} RS.{u}) n) :=
  StrictLocalization.isIso_homologyMap_coeff ratCoeffFunctorInv.{u} ratCoeffIsoInv.{u} f n (hf n)

/-! ### The Kan form -/

section Kan

open StableAdams.GammaSpaceHomotopyTheory

variable {K L : SSet.{u}} [SSet.KanComplex K] [SSet.KanComplex L]

/-- Unique divisibility of `π_{k+2}(K, x)` gives `S`-locality of `|K|` at the realized vertex. -/
theorem isSLocalHigh_realPt (x : K _⦋0⦌) (h : ∀ k, UniquelyDivisible (KanCx.π K (k + 2) x)) :
    IsSLocalHigh LocalizationCalculus.Spositive (realPt K x) := by
  intro s hs k
  exact (h k).of_mulEquiv (realPiMulEquiv K x (k + 1)).symm s
    (ne_of_gt (show (0 : ℤ) < s from hs))

/-- The realization of a Kan complex with `π₀ = *` and `π₁(K, x) = 1` is simply connected. -/
theorem simplyConnectedSpace_realization (x : K _⦋0⦌) (h0 : Subsingleton K.π₀)
    (h1 : Subsingleton (KanCx.π K 1 x)) : SimplyConnectedSpace (SSet.toTop.obj K) := by
  have := pathConnectedSpace_realization x h0
  have hb : Subsingleton (HomotopyGroup (Fin 1) (SSet.toTop.obj K) (realPt K x)) :=
    (realPiMulEquiv K x 0).symm.injective.subsingleton
  exact SphereDegreeGen.simplyConnectedSpace_of_subsingleton_pi1 fun z =>
    PostnikovFibers.subsingleton_homotopyGroup_of_joined
      (PathConnectedSpace.joined (realPt K x) z) 1 hb

omit [SSet.KanComplex K] [SSet.KanComplex L] in
/-- The realization of a rational homology equivalence induces isomorphisms on singular homology
with coefficients `ULift (S⁻¹ℤ)`. -/
theorem isIso_singularHomology_realization {f : K ⟶ L} (hf : IsRatHomologyEquiv f) (n : ℕ) :
    IsIso (SSet.homologyMap (TopCat.toSSet.map (SSet.toTop.map f))
      (ModuleCat.of RS.{u} RS.{u}) n) := by
  have hu := sSetTopAdj.unit.naturality f
  have hK := isRatHomologyEquiv_of_isWeakEquivalence _ (KanQuillen.isWeakEquivalence_unit K)
  have hL := isRatHomologyEquiv_of_isWeakEquivalence _ (KanQuillen.isWeakEquivalence_unit L)
  have h : IsRatHomologyEquiv (sSetTopAdj.unit.app K ≫
      TopCat.toSSet.map (SSet.toTop.map f)) := by
    have e : sSetTopAdj.unit.app K ≫ TopCat.toSSet.map (SSet.toTop.map f) =
        f ≫ sSetTopAdj.unit.app L := hu.symm
    rw [e]
    exact isRatHomologyEquiv_comp hf hL
  exact isIso_homologyMap_RS (isRatHomologyEquiv_of_comp_right hK h) n

/-- **The rational Whitehead theorem for Kan complexes.** Let `f : K ⟶ L` be a map of Kan
complexes, `x₀` a vertex of `K`, both `K` and `L` connected, with `π₁(K, x₀)` and `π₁(L, f x₀)`
trivial and `π_{k+2}(K, x₀)`, `π_{k+2}(L, f x₀)` uniquely divisible for every `k`. If `f` is a
rational homology isomorphism, then `f` is a weak equivalence. -/
theorem isWeakEquivalence_of_isRatHomologyEquiv (f : K ⟶ L) (x₀ : K _⦋0⦌)
    (hK0 : Subsingleton K.π₀) (hL0 : Subsingleton L.π₀)
    (hK1 : Subsingleton (KanCx.π K 1 x₀)) (hL1 : Subsingleton (KanCx.π L 1 (f.app _ x₀)))
    (hK : ∀ k, UniquelyDivisible (KanCx.π K (k + 2) x₀))
    (hL : ∀ k, UniquelyDivisible (KanCx.π L (k + 2) (f.app _ x₀)))
    (hf : IsRatHomologyEquiv f) : SSetW.IsWeakEquivalence f := by
  have := simplyConnectedSpace_realization x₀ hK0 hK1
  have := simplyConnectedSpace_realization (f.app _ x₀) hL0 hL1
  have hw := isWeakHomotopyEquivalence_of_rational (SSet.toTop.map f).hom (realPt K x₀)
    (realPt L (f.app _ x₀)) (realMap_base f rfl)
    (CWCat.hasPointedCWType_of_cw inferInstance _) (CWCat.hasPointedCWType_of_cw inferInstance _)
    (isSLocalHigh_realPt x₀ hK) (isSLocalHigh_realPt (f.app _ x₀) hL)
    (fun n => isIso_singularHomology_realization hf n)
  exact isWeakHomotopyEquivalence_of_continuousMap hw

end Kan

end StableAdams.ArithmeticFractureSquare.BKCompleteness
