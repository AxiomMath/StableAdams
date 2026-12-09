module

public import StableAdams.Algebra.Homology.BarComplex.Homogeneous
import all Mathlib.CategoryTheory.Limits.HasLimits
import all TauCeti.AlgebraicTopology.Singular.Reduced
import all Mathlib.AlgebraicTopology.SingularSet
import all Mathlib.Analysis.InnerProductSpace.Reproducing
import all TauCeti.AlgebraicTopology.Singular.Relative
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
public import StableAdams.AlgebraicTopology.EilenbergMacLane.HomogeneousBarRealization
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.SingularUnit
public import TauCeti.AlgebraicTopology.Singular.Reduced
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The homogeneous bar complex computes the singular homology of `K A`

* `BMap f : B A ⟶ B A'` for a homomorphism `f : A →+ A'` (applying `f` to every entry),
  functorial (`BMap_id`, `BMap_comp`); the induced chain maps `HCMap R f` (`HCMap_gen`,
  `HCMap_comp`, `HCMap_id`);
* `inhomIso_naturality`: the chain isomorphism with the inhomogeneous group chains is natural for
  homomorphisms (Mathlib's `groupHomology.chainsMap`);
* `singComp R A : HC R A ⟶ C_*(Sing (K A); R)`, the characteristic-simplex chain map, is a
  quasi-isomorphism for every commutative ring `R` (`quasiIso_singComp`); `singHomIso` identifies
  `H_n(HC R A)` with Mathlib's singular homology `H_n(K A; R)` of the chosen
  `K A = L_o(B A)`;
* the augmentation `aug : [a_0] ↦ 1`, its induced map `homAug` on `H_0`, which corresponds to
  Mathlib's singular augmentation (`singHomIso_zero_hom_ε`); the augmented degree-zero homology
  `ker homAug` is the reduced singular homology `H̃_0(K A; R)` of `TauCeti`, positive degrees are
  `H̃_{n+1}`, and both degree-zero objects vanish (`K A` is path-connected).

The comparison with singular chains is the all-ring unit quasi-isomorphism
`SimplicialModel.quasiIso_chainComplexMap_unit` (characteristic simplices), which needs neither
normalized chains nor the cellular structure of `K A`.
-/

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology

universe u

namespace StableAdams.ArithmeticFractureSquare.HomogeneousBarChains

open StableAdams.ArithmeticFractureSquare.HomogeneousBar StableAdams.ArithmeticFractureSquare.Bar StableAdams.GammaSpaceHomotopyTheory.Models

set_option linter.unusedSectionVars false

/-! ### Functoriality in the group -/

section Map

variable {A A' A'' : Type u} [AddCommGroup A] [AddCommGroup A'] [AddCommGroup A'']

lemma diag_le_comap_compLeft (f : A →+ A') (k : Type) :
    diag A k ≤ (diag A' k).comap (LinearMap.compLeft f.toIntLinearMap k) := by
  intro x hx
  obtain ⟨a, ha⟩ := (mem_diag x).1 hx
  exact (mem_diag _).2 ⟨f a, fun i => by simp [LinearMap.compLeft, ha i]⟩

/-- The simplicial map `B A ⟶ B A'` of a homomorphism: apply it to every entry. -/
noncomputable def BMap (f : A →+ A') : B A ⟶ B A' where
  app n := TypeCat.ofHom fun z : (BM A).obj n =>
    (Submodule.mapQ _ _ (LinearMap.compLeft f.toIntLinearMap (Fin (n.unop.len + 1)))
      (diag_le_comap_compLeft f _) z : (BM A').obj n)
  naturality m n g := by
    ext z
    obtain ⟨x, rfl⟩ := quot_surjective m z
    rfl

lemma BMap_orb (f : A →+ A') {q : ℕ} (x : Fin (q + 1) → A) :
    (BMap f).app (op ⦋q⦌) (orb x) = orb (f ∘ x) := rfl

lemma BMap_quot (f : A →+ A') {n : SimplexCategoryᵒᵖ} (x : Fin (n.unop.len + 1) → A) :
    (BMap f).app n ((quot A).app n x) = (quot A').app n (f ∘ x) := rfl

theorem BMap_id : BMap (AddMonoidHom.id A) = 𝟙 (B A) := by
  ext n z
  obtain ⟨x, rfl⟩ := quot_surjective n z
  rfl

theorem BMap_comp (f : A →+ A') (g : A' →+ A'') :
    BMap (g.comp f) = BMap f ≫ BMap g := by
  ext n z
  obtain ⟨x, rfl⟩ := quot_surjective n z
  rfl

variable (R : Type u) [CommRing R]

/-- The chain map of the homogeneous bar complexes induced by a homomorphism. -/
noncomputable def HCMap (f : A →+ A') : HC R A ⟶ HC R A' :=
  (alternatingFaceMapComplex (ModuleCat.{u} R)).map (Functor.whiskerRight (BMap f) (ModuleCat.free R))

theorem HCMap_gen (f : A →+ A') {q : ℕ} (x : Fin (q + 1) → A) (r : R) :
    (HCMap R f).f q (gen R x r) = gen R (f ∘ x) r :=
  Finsupp.mapDomain_single

theorem HCMap_id : HCMap R (AddMonoidHom.id A) = 𝟙 (HC R A) := by
  rw [HCMap, BMap_id, Functor.whiskerRight_id', CategoryTheory.Functor.map_id]

theorem HCMap_comp (f : A →+ A') (g : A' →+ A'') :
    HCMap R (g.comp f) = HCMap R f ≫ HCMap R g := by
  rw [HCMap, HCMap, HCMap, BMap_comp, Functor.whiskerRight_comp, CategoryTheory.Functor.map_comp]

/-- Chain maps out of `HC R A` agree when they agree on all basis chains. -/
theorem HC_hom_ext {q : ℕ} {M : ModuleCat.{u} R} {φ ψ : (HC R A).X q ⟶ M}
    (h : ∀ (x : Fin (q + 1) → A) (r : R), φ (gen R x r) = ψ (gen R x r)) : φ = ψ := by
  refine ModuleCat.hom_ext (Finsupp.lhom_ext fun z r => ?_)
  obtain ⟨x, rfl⟩ := quot_surjective _ z
  exact h x r

/-- **Naturality of the inhomogeneous comparison** for homomorphisms `f : A →+ A'`. -/
theorem inhomIso_naturality (f : A →+ A') :
    HCMap R f ≫ (inhomIso R A').hom =
      (inhomIso R A).hom ≫
        groupHomology.chainsMap (AddMonoidHom.toMultiplicative f)
          (trivialRes R (AddMonoidHom.toMultiplicative f)) := by
  ext q : 1
  refine HC_hom_ext R fun x r => ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ModuleCat.comp_apply,
    ModuleCat.comp_apply, HCMap_gen, inhomIso_hom_gen, inhomIso_hom_gen,
    groupHomology.chainsMap_f_single]
  congr 1
  funext i
  simp [diffs, map_sub]

end Map

/-! ### Singular homology of `K A` -/

section Singular

variable (R : Type u) [CommRing R] (A : Type u) [AddCommGroup A]

/-- The unit `B A ⟶ Sing |B A| = Sing (K A)` of `sSetTopAdj`. -/
noncomputable def unitK : B A ⟶ TopCat.toSSet.obj (K A) :=
  sSetTopAdj.unit.app (B A) ≫ TopCat.toSSet.map (theta.inv.app (B A))

instance quasiIso_unitK : QuasiIso (SSet.chainComplexMap (unitK A) (ModuleCat.of R R)) := by
  have := SimplicialModel.quasiIso_chainComplexMap_unit R (B A)
  rw [show SSet.chainComplexMap (unitK A) (ModuleCat.of R R) =
    SSet.chainComplexMap (sSetTopAdj.unit.app (B A)) (ModuleCat.of R R) ≫
      SSet.chainComplexMap (TopCat.toSSet.map (theta.inv.app (B A))) (ModuleCat.of R R) from
    Functor.map_comp _ _ _]
  infer_instance

/-- **The characteristic-simplex chain map** `HC R A ⟶ C_*(Sing (K A); R)`: the orbit of a tuple
goes to the characteristic singular simplex of the corresponding simplex of `B A`. -/
noncomputable def singComp :
    HC R A ⟶ (TopCat.toSSet.obj (K A)).chainComplex (ModuleCat.of R R) :=
  (freeChainIso R (B A)).hom ≫ SSet.chainComplexMap (unitK A) (ModuleCat.of R R)

/-- `singComp` is a quasi-isomorphism, for every commutative ring `R`. -/
instance quasiIso_singComp : QuasiIso (singComp R A) := by
  unfold singComp
  infer_instance

variable {A}

theorem singComp_gen {q : ℕ} (x : Fin (q + 1) → A) (r : R) :
    (singComp R A).f q (gen R x r) =
      ((TopCat.toSSet.obj (K A)).ιChainComplex (R := ModuleCat.of R R)
        ((TopCat.toSSet.map (theta.inv.app (B A))).app _
          (SimplicialModel.characteristicSimplex (B A) (orb x)))).hom r := by
  rw [singComp, HomologicalComplex.comp_f, ModuleCat.comp_apply, freeChainIso_hom_single,
    ← ModuleCat.comp_apply]
  have h : (B A).ιChainComplex (R := ModuleCat.of R R) (orb x) ≫
      (SSet.chainComplexMap (unitK A) (ModuleCat.of R R)).f q =
      (TopCat.toSSet.obj (K A)).ιChainComplex ((TopCat.toSSet.map (theta.inv.app (B A))).app _
        (SimplicialModel.characteristicSimplex (B A) (orb x))) := by
    rw [SSet.ι_chainComplexMap_f, ← SimplicialModel.sSetTopAdj_unit_app_app_eq_characteristicSimplex]
    rfl
  exact congrArg (fun φ => ModuleCat.Hom.hom φ r) h

variable (A)

/-- **`H_n(R[A^{•+1}]_A) ≅ H_n(K A; R)`**, Mathlib's singular homology of the chosen
`K A = L_o(B A)`. -/
noncomputable def singHomIso (n : ℕ) :
    (HC R A).homology n ≅
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj (K A) :=
  haveI := (quasiIsoAt_iff_isIso_homologyMap (singComp R A) n).1 inferInstance
  (asIso (HomologicalComplex.homologyMap (singComp R A) n) :
    (HC R A).homology n ≅ ((TopCat.toSSet.obj (K A)).chainComplex (ModuleCat.of R R)).homology n)

theorem singHomIso_hom (n : ℕ) :
    (singHomIso R A n).hom = HomologicalComplex.homologyMap (singComp R A) n := rfl

variable {A}

variable (A)

/-- Group homology with trivial coefficients is the homology of the homogeneous complex. -/
noncomputable def groupHomologyIsoHC (n : ℕ) :
    groupHomology (trivRep R A) n ≅ (HC R A).homology n :=
  (HomologicalComplex.homologyMapIso (inhomIso R A) n).symm

/-- **`H_n(A; R) ≅ H_n(K A; R)`** through the homogeneous complex. -/
noncomputable def groupHomologyIsoSingK (n : ℕ) :
    groupHomology (trivRep R A) n ≅
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj (K A) :=
  groupHomologyIsoHC R A n ≪≫ singHomIso R A n

/-! ### The augmentation and reduced homology -/

/-- **The augmentation** `[a_0] ↦ 1`. -/
noncomputable def aug : (HC R A).X 0 ⟶ ModuleCat.of R R :=
  ModuleCat.ofHom (Finsupp.linearCombination R fun _ => (1 : R))

variable {A}

theorem aug_gen (x : Fin 1 → A) (r : R) : aug R A (gen R x r) = r := by
  change Finsupp.linearCombination R (fun _ => (1 : R)) (Finsupp.single _ r) = r
  simp

variable (A)

theorem d_aug : (HC R A).d 1 0 ≫ aug R A = 0 := by
  refine HC_hom_ext R fun x r => ?_
  rw [ModuleCat.comp_apply, HC_d_gen, map_sum]
  have h : ∀ i : Fin 2, aug R A ((-1 : ℤ) ^ (i : ℕ) • gen R (x ∘ i.succAbove) r) =
      (-1 : ℤ) ^ (i : ℕ) • r := fun i => by rw [map_zsmul, aug_gen]
  rw [Finset.sum_congr rfl fun i _ => h i]
  simp [Fin.sum_univ_two]

/-- The augmentation on `H_0`. -/
noncomputable def homAug : (HC R A).homology 0 ⟶ ModuleCat.of R R :=
  (HC R A).homologyι 0 ≫ (HC R A).descOpcycles (aug R A) 1 (by simp) (d_aug R A)

theorem homologyπ_homAug : (HC R A).homologyπ 0 ≫ homAug R A = (HC R A).iCycles 0 ≫ aug R A := by
  rw [homAug, HomologicalComplex.homology_π_ι_assoc, HomologicalComplex.p_descOpcycles]

/-- On a simplicial set, the degree-zero augmentation is induced by the chain-level codiagonal. -/
theorem SSet_homologyπ_homology₀ε (X : SSet.{u}) :
    (X.chainComplex (ModuleCat.of R R)).homologyπ 0 ≫ X.homology₀ε (ModuleCat.of R R) =
      (X.chainComplex (ModuleCat.of R R)).iCycles 0 ≫
        Sigma.desc fun _ => 𝟙 (ModuleCat.of R R) := by
  rw [← cancel_epi (X.chainComplex (ModuleCat.of R R)).cycles₀Iso.inv]
  refine SSet.chainComplex_hom_ext fun x => ?_
  have hx : X.ιChainComplex x ≫ (X.chainComplex (ModuleCat.of R R)).cycles₀Iso.inv =
      (X.chainComplex _).liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) := by
    apply (cancel_mono ((X.chainComplex (ModuleCat.of R R)).iCycles 0)).1
    simp
  rw [reassoc_of% hx, SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε]
  simp [SSet.ιChainComplex]

theorem singComp_f_zero_desc :
    (singComp R A).f 0 ≫ Sigma.desc (fun _ => 𝟙 (ModuleCat.of R R)) = aug R A := by
  refine HC_hom_ext R fun x r => ?_
  rw [ModuleCat.comp_apply, singComp_gen, ← ModuleCat.comp_apply, aug_gen]
  simp [SSet.ιChainComplex]

/-- **The augmentations correspond**: under `H_0(HC) ≅ H_0(K A; R)` the induced augmentation is
Mathlib's singular augmentation. -/
theorem singHomIso_zero_hom_ε :
    (singHomIso R A 0).hom ≫ (K A).singularHomology₀ε (ModuleCat.of R R) = homAug R A := by
  rw [← cancel_epi ((HC R A).homologyπ 0), homologyπ_homAug, singHomIso_hom]
  change (HC R A).homologyπ 0 ≫ HomologicalComplex.homologyMap (singComp R A) 0 ≫
    SSet.homology₀ε (TopCat.toSSet.obj (K A)) (ModuleCat.of R R) = _
  rw [HomologicalComplex.homologyπ_naturality_assoc]
  rw [SSet_homologyπ_homology₀ε, HomologicalComplex.cyclesMap_i_assoc, singComp_f_zero_desc]

/-- **Augmented degree-zero homology is reduced homology**: `ker(H_0(HC) → R) ≅ H̃_0(K A; R)`. -/
@[no_expose] noncomputable def redIsoZero :
    kernel (homAug R A) ≅ (TauCeti.reducedSingularHomologyFunctor (ModuleCat.of R R) 0).obj (K A) :=
  kernel.mapIso (homAug R A) ((K A).singularHomology₀ε (ModuleCat.of R R)) (singHomIso R A 0)
    (Iso.refl _) (by rw [Iso.refl_hom, Category.comp_id, singHomIso_zero_hom_ε])

/-- In positive degrees the augmentation does not intervene: `H_{n+1}(HC) ≅ H̃_{n+1}(K A; R)`. -/
@[no_expose] noncomputable def redIsoSucc (n : ℕ) :
    (HC R A).homology (n + 1) ≅
      (TauCeti.reducedSingularHomologyFunctor (ModuleCat.of R R) (n + 1)).obj (K A) :=
  singHomIso R A (n + 1)

/-- `K A` is path-connected, so the augmentation of `H_0(HC)` is an isomorphism. -/
instance isIso_homAug : IsIso (homAug R A) := by
  rw [← singHomIso_zero_hom_ε]
  infer_instance

/-- Hence the augmented (reduced) degree-zero homology vanishes. -/
theorem isZero_kernel_homAug : IsZero (kernel (homAug R A)) :=
  isZero_kernel_of_mono _

end Singular

end StableAdams.ArithmeticFractureSquare.HomogeneousBarChains
