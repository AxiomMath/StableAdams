module

public import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.TensorLatching
public import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.Basic
public import StableAdams.AlgebraicTopology.Completion.LinearCosimplicial.ReedyFibrancyComparison
import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.SimplicialSet
import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.Lifting
import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.TrivialClasses
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Lifting properties of the totalization

For a simplicial set `K` and a cosimplicial simplicial set `Z`, maps `K ⟶ Tot Z` correspond to
maps of cosimplicial simplicial sets `K ⊗ Δ[•] ⟶ Z` (`toTot`, `fromTot`, `toTot_fromTot`),
naturally in `K` and `Z`. Hence a lifting problem of `i : K ⟶ L` against `Tot q` is a lifting
problem of `i ▷ Δ[•]` against `q` (`hasLiftingProperty_tot`). Combined with the identification
of relative latching maps of `i ▷ Δ[•]` (`TensorLatching.lean`) and Reedy lifting:

* `tot_kanComplex_of_reedyFib`: `Tot Z` is a Kan complex when `Z ⟶ *` is a Reedy fibration;
* `tot_rlp_I_of_reedyTrivFib`, `tot_isWeakEquivalence_of_reedyTrivFib`: `Tot` of a Reedy trivial
  fibration is a trivial fibration, hence a weak equivalence;
* `tot_weakEquivalence_of_reedy`: `Tot` sends weak equivalences between Reedy fibrant objects to
  weak equivalences (Ken Brown's lemma in the Reedy model structure).
-/

open CategoryTheory Limits Opposite Simplicial MorphismProperty MonoidalCategory
  CartesianMonoidalCategory HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCoefficient

open StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.Reedy StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.SimplexReedy
  StableAdams.GammaSpaceHomotopyTheory.Diagonal SSet StableAdams.ArithmeticFractureSquare.Totalization

/-! ### The tensor–totalization correspondence -/

/-- The identity simplex of `Δ[k]` in degree `k`. -/
abbrev idSimp (k : SimplexCategoryᵒᵖ) : (SSet.stdSimplex.{u}.obj k.unop).obj k :=
  SSet.stdSimplex.objEquiv.symm (𝟙 k.unop)

/-- A map `K ⊗ Δ[•] ⟶ Z` gives `K ⟶ Tot Z`. -/
def toTot {K : SSet.{u}} {Z : CosimplicialObject SSet.{u}} (φ : tensorDelta K ⟶ Z) :
    K ⟶ Tot.obj Z where
  app r := TypeCat.ofHom fun σ => (tensorDeltaMap (yonedaEquiv.symm σ) ≫ φ : cyl.obj r.unop ⟶ Z)
  naturality r r' f := by
    refine TypeCat.homEquiv.injective (funext fun σ => ?_)
    change tensorDeltaMap (yonedaEquiv.symm (K.map f σ)) ≫ φ =
      cyl.map f.unop ≫ tensorDeltaMap (yonedaEquiv.symm σ) ≫ φ
    have e : yonedaEquiv.symm (K.map f σ) = SSet.stdSimplex.map f.unop ≫ yonedaEquiv.symm σ :=
      (yonedaEquiv_symm_naturality_left f.unop σ).symm
    rw [e, tensorDeltaMap_comp, Category.assoc]
    rfl

lemma toTot_app {K : SSet.{u}} {Z : CosimplicialObject SSet.{u}} (φ : tensorDelta K ⟶ Z)
    (r : SimplexCategoryᵒᵖ) (σ : K.obj r) :
    ((toTot φ).app r σ : cyl.obj r.unop ⟶ Z) = tensorDeltaMap (yonedaEquiv.symm σ) ≫ φ := rfl

/-- One component of `fromTot`. -/
def fromTotApp {K : SSet.{u}} {Z : CosimplicialObject SSet.{u}} (ψ : K ⟶ Tot.obj Z)
    (n : SimplexCategory) : K ⊗ SSet.stdSimplex.obj n ⟶ Z.obj n where
  app k := TypeCat.ofHom fun z =>
    (((ψ.app k z.1 : cyl.obj k.unop ⟶ Z)).app n).app k (idSimp k, z.2)
  naturality k k' θ := by
    refine TypeCat.homEquiv.injective (funext fun z => ?_)
    change (((ψ.app k' (K.map θ z.1) : cyl.obj k'.unop ⟶ Z)).app n).app k'
        (idSimp k', (SSet.stdSimplex.obj n).map θ z.2) =
      (Z.obj n).map θ ((((ψ.app k z.1 : cyl.obj k.unop ⟶ Z)).app n).app k (idSimp k, z.2))
    have hψ : ψ.app k' (K.map θ z.1) = (Tot.obj Z).map θ (ψ.app k z.1) :=
      congrArg (fun g => g z.1) (congrArg TypeCat.Hom.hom (ψ.naturality θ))
    rw [hψ]
    exact congrArg (fun g => g (idSimp k, z.2))
      (congrArg TypeCat.Hom.hom ((((ψ.app k z.1 : cyl.obj k.unop ⟶ Z)).app n).naturality θ))

/-- A map `K ⟶ Tot Z` gives `K ⊗ Δ[•] ⟶ Z`: `(σ, τ) ↦ (ψ σ)_n (ι_k, τ)`. -/
def fromTot {K : SSet.{u}} {Z : CosimplicialObject SSet.{u}} (ψ : K ⟶ Tot.obj Z) :
    tensorDelta K ⟶ Z where
  app n := fromTotApp ψ n
  naturality n m α := by
    ext k z
    exact congrArg (fun g => g (idSimp k, z.2))
      (congrArg TypeCat.Hom.hom (NatTrans.congr_app
        (((ψ.app k z.1 : cyl.obj k.unop ⟶ Z)).naturality α) k))

lemma fromTot_app_app {K : SSet.{u}} {Z : CosimplicialObject SSet.{u}} (ψ : K ⟶ Tot.obj Z)
    (n : SimplexCategory) (k : SimplexCategoryᵒᵖ) (z : (K ⊗ SSet.stdSimplex.obj n).obj k) :
    ((fromTot ψ).app n).app k z =
      (((ψ.app k z.1 : cyl.obj k.unop ⟶ Z)).app n).app k (idSimp k, z.2) := rfl

/-- `toTot ∘ fromTot = id`. -/
theorem toTot_fromTot {K : SSet.{u}} {Z : CosimplicialObject SSet.{u}} (ψ : K ⟶ Tot.obj Z) :
    toTot (fromTot ψ) = ψ := by
  ext r σ : 4
  refine NatTrans.ext (funext fun n => ?_)
  ext k z
  change (((ψ.app k (K.map (SSet.stdSimplex.objEquiv z.1).op σ) : cyl.obj k.unop ⟶ Z)).app
      n).app k (idSimp k, z.2) = (((ψ.app r σ : cyl.obj r.unop ⟶ Z)).app n).app k z
  have hψ : ψ.app k (K.map (SSet.stdSimplex.objEquiv z.1).op σ) =
      (Tot.obj Z).map (SSet.stdSimplex.objEquiv z.1).op (ψ.app r σ) :=
    ConcreteCategory.congr_hom (ψ.naturality (SSet.stdSimplex.objEquiv z.1).op) σ
  rw [hψ]
  change (((ψ.app r σ : cyl.obj r.unop ⟶ Z)).app n).app k
      ((SSet.stdSimplex.map (SSet.stdSimplex.objEquiv z.1)).app k (idSimp k), z.2) = _
  rw [← SSet.stdSimplex.objEquiv_symm_comp, Category.id_comp, Equiv.symm_apply_apply]
  rfl

lemma comp_toTot {K' K : SSet.{u}} {Z : CosimplicialObject SSet.{u}} (f : K' ⟶ K)
    (φ : tensorDelta K ⟶ Z) : f ≫ toTot φ = toTot (tensorDeltaMap f ≫ φ) := by
  ext r σ : 4
  change tensorDeltaMap (yonedaEquiv.symm (f.app r σ)) ≫ φ =
    tensorDeltaMap (yonedaEquiv.symm σ) ≫ tensorDeltaMap f ≫ φ
  rw [← yonedaEquiv_symm_comp, tensorDeltaMap_comp, Category.assoc]

lemma toTot_comp {K : SSet.{u}} {Z W : CosimplicialObject SSet.{u}} (φ : tensorDelta K ⟶ Z)
    (q : Z ⟶ W) : toTot φ ≫ Tot.map q = toTot (φ ≫ q) := by
  ext r σ : 4
  exact Category.assoc _ _ _

lemma fromTot_comp_left {K' K : SSet.{u}} {Z : CosimplicialObject SSet.{u}} (f : K' ⟶ K)
    (ψ : K ⟶ Tot.obj Z) : fromTot (f ≫ ψ) = tensorDeltaMap f ≫ fromTot ψ := by
  ext n k z
  rfl

lemma fromTot_comp_right {K : SSet.{u}} {Z W : CosimplicialObject SSet.{u}} (ψ : K ⟶ Tot.obj Z)
    (q : Z ⟶ W) : fromTot (ψ ≫ Tot.map q) = fromTot ψ ≫ q := by
  ext n k z
  rfl

/-- **Lifting problems against `Tot q` are lifting problems against `q`.** -/
theorem hasLiftingProperty_tot {K L : SSet.{u}} (i : K ⟶ L) {Z W : CosimplicialObject SSet.{u}}
    (q : Z ⟶ W) (h : HasLiftingProperty (tensorDeltaMap i) q) :
    HasLiftingProperty i (Tot.map q) := by
  refine ⟨fun {u v} sq => ?_⟩
  have sq' : CommSq (fromTot u) (tensorDeltaMap i) q (fromTot v) :=
    ⟨by rw [← fromTot_comp_right, sq.w, fromTot_comp_left]⟩
  exact ⟨⟨{ l := toTot sq'.lift
            fac_left := by rw [comp_toTot, sq'.fac_left, toTot_fromTot]
            fac_right := by rw [toTot_comp, sq'.fac_right, toTot_fromTot] }⟩⟩

open SSet.modelCategoryQuillen in
/-- A horn-filling criterion for Kan complexes. -/
lemma kanComplex_of_hornFilling (X : SSet.{u})
    (h : ∀ ⦃n : ℕ⦄ (k : Fin (n + 2)), HasLiftingProperty
      (Λ[n + 1, k] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι (terminal.from X)) :
    KanComplex X := by
  rw [KanComplex, isFibrant_iff, modelCategoryQuillen.fibration_iff]
  intro _ _ i hi
  simp only [J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨k⟩⟩ := hi
  exact h k

/-! ### Reedy lifting for `i ▷ Δ[•]` -/

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

/-- Horn inclusions tensored with `Δ[•]` lift against Reedy fibrations. -/
theorem hasLiftingProperty_tensorDelta_horn {n : ℕ} (k : Fin (n + 2))
    {Z W : CosimplicialObject SSet.{u}} (q : Z ⟶ W) (hq : reedyFib reedy SSet.{u} q) :
    HasLiftingProperty (tensorDeltaMap (Λ[n + 1, k] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι) q :=
  hasLiftingProperty_of_rel reedy _ q fun x => anodyne_relLatch_horn k x.len _ (hq x)

/-- Subcomplex inclusions tensored with `Δ[•]` lift against Reedy trivial fibrations. -/
theorem hasLiftingProperty_tensorDelta_subcomplex {L : SSet.{u}} (A : L.Subcomplex)
    {Z W : CosimplicialObject SSet.{u}} (q : Z ⟶ W)
    (hq : ∀ x, trivialFibrations SSet.{u} (relMatch reedy q x)) :
    HasLiftingProperty (tensorDeltaMap A.ι) q :=
  hasLiftingProperty_of_rel reedy _ q fun x => by
    obtain ⟨hf, hw⟩ := (mem_trivialFibrations_iff _).1 (hq x)
    have : Cofibration (relLatch reedy (tensorDeltaMap A.ι) x) :=
      (modelCategoryQuillen.cofibration_iff _).2 (mono_relLatch_tensorDeltaMap A x.len)
    infer_instance

/-! ### Kan property and trivial fibrations -/

/-- **`Tot Z` is a Kan complex when `Z` is Reedy fibrant.** -/
theorem tot_kanComplex_of_reedyFib (Z : CosimplicialObject SSet.{u})
    (hZ : reedyFib reedy SSet.{u} (terminal.from (Z : SimplexCategory ⥤ SSet.{u}))) :
    KanComplex (Tot.obj Z) := by
  refine kanComplex_of_hornFilling _ fun n k => ⟨fun {u v} sq => ?_⟩
  have := hasLiftingProperty_tensorDelta_horn k _ hZ
  have sq' : CommSq (fromTot u) (tensorDeltaMap (Λ[n + 1, k]).ι)
      (terminal.from (Z : SimplexCategory ⥤ SSet.{u})) (terminal.from _) :=
    ⟨terminal.hom_ext _ _⟩
  exact ⟨⟨{ l := toTot sq'.lift
            fac_left := by rw [comp_toTot, sq'.fac_left, toTot_fromTot]
            fac_right := terminal.hom_ext _ _ }⟩⟩

/-- **`Tot` of a Reedy trivial fibration is a trivial fibration** (lifting against all boundary
inclusions). -/
theorem tot_rlp_I_of_reedyTrivFib {Z W : CosimplicialObject SSet.{u}} (q : Z ⟶ W)
    (hq : ∀ x, trivialFibrations SSet.{u} (relMatch reedy q x)) :
    modelCategoryQuillen.I.rlp (Tot.map q) := by
  intro _ _ i hi
  obtain ⟨n⟩ := hi
  exact hasLiftingProperty_tot _ q (hasLiftingProperty_tensorDelta_subcomplex _ q hq)

theorem tot_isWeakEquivalence_of_reedyTrivFib {Z W : CosimplicialObject SSet.{u}} (q : Z ⟶ W)
    (hq : ∀ x, trivialFibrations SSet.{u} (relMatch reedy q x)) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (Tot.map q) :=
  (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.rlp_I_le_trivialFibrations _ (tot_rlp_I_of_reedyTrivFib q hq)).2

/-! ### Ken Brown's lemma for `Tot` -/

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.Diagonal.reedySSetModelCategory

/-- The underlying cosimplicial object of a Reedy diagram. -/
abbrev ofReedy (X : ReedyDiagram reedy SSet.{u}) : CosimplicialObject SSet.{u} := X

lemma tot_isWeakEquivalence_of_trivialFibration {X Y : ReedyDiagram reedy SSet.{u}} (q : X ⟶ Y)
    [Fibration q] [WeakEquivalence q] :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (Tot.map (q : ofReedy X ⟶ ofReedy Y)) := by
  refine tot_isWeakEquivalence_of_reedyTrivFib q ((reedyTrivFib_iff reedy q).1 ⟨?_, ?_⟩)
  · exact (HomotopicalAlgebra.fibration_iff q).1 inferInstance
  · exact (HomotopicalAlgebra.weakEquivalence_iff q).1 inferInstance

/-- **`Tot` preserves weak equivalences between Reedy fibrant objects.** -/
theorem tot_weakEquivalence_of_reedy {Z W : CosimplicialObject SSet.{u}} (f : Z ⟶ W)
    (hZ : IsFibrant (StableAdams.ArithmeticFractureSquare.CosimplicialReedyFibrancy.Reedy.toReedy Z))
    (hW : IsFibrant (StableAdams.ArithmeticFractureSquare.CosimplicialReedyFibrancy.Reedy.toReedy W))
    (hf : ∀ n, StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (f.app n)) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (Tot.map f) := by
  let f' : StableAdams.ArithmeticFractureSquare.CosimplicialReedyFibrancy.Reedy.toReedy Z ⟶
      StableAdams.ArithmeticFractureSquare.CosimplicialReedyFibrancy.Reedy.toReedy W := f
  have : WeakEquivalence f' := (reedySSet_weakEquivalence_iff f').2 hf
  let h : FibrantBrownFactorization f' := Nonempty.some inferInstance
  let i' : Z ⟶ ofReedy h.Z := h.i
  let r' : ofReedy h.Z ⟶ Z := h.r
  let p' : ofReedy h.Z ⟶ W := h.p
  have hp : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (Tot.map p') :=
    tot_isWeakEquivalence_of_trivialFibration h.p
  have hr : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (Tot.map r') :=
    tot_isWeakEquivalence_of_trivialFibration h.r
  have hir : i' ≫ r' = 𝟙 Z := h.i_r
  have hfac : i' ≫ p' = f := h.fac
  have hi : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (Tot.map i') := by
    refine StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_left hr ?_
    rw [← Tot.map_comp, hir, Tot.map_id]
    exact StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _
  rw [← hfac, Tot.map_comp]
  exact hi.comp hp

end StableAdams.ArithmeticFractureSquare.BKCoefficient
