module

public import StableAdams.AlgebraicTopology.GammaSpace.Graded.NormalizationSpecial
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.Basic
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag
import StableAdams.Topology.Homotopy.HomotopyPullback.HomotopyInvariance
import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Exactness.BinaryProduct
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.WeakEquivalence
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.FiniteProduct
import StableAdams.Tactic.Extensions

@[expose] public section


/-!
# Componentwise `𝒫_p` preserves weak equivalences and finite products

* `weq_completion_map`: `C_p` preserves every weak equivalence (vertex-free);
* `weq_pbU_map`, `weq_pU_map`: so does `𝒫_p`;
* `piSucc`, `piCmp`, **`weq_piCmp`**: an endofunctor of simplicial sets which preserves weak equivalences and binary
  products, and sends the point to a weakly contractible object, preserves finite degreewise products;
* `pU_point`, **`weq_pU_piCmp`**: `𝒫_p(∏ᵢ Xᵢ) → ∏ᵢ 𝒫_p Xᵢ` is a weak equivalence for every finite family.
-/

open CategoryTheory Simplicial StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.ArithmeticFracture
open MonoidalCategory CartesianMonoidalCategory StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ArithmeticFractureSquare.Totalization

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc

variable (p : ℕ) [Fact p.Prime]

/-- **`C_p` preserves every weak equivalence** (no base point: a source without vertices is empty). -/
theorem weq_completion_map {X Y : SSet.{u}} (f : X ⟶ Y) (hf : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence f) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((completionFunctor p).map f) := by
  by_cases hx : Nonempty (X _⦋0⦌)
  · exact ((StableAdams.ArithmeticFractureSquare.BKModP.bk_completion_mod_p_equivalences p).1 f hx.some (fun n =>
      (quasiIsoAt_iff_isIso_homologyMap _ n).1
        ((StableAdams.ArithmeticFractureSquare.SimplicialModel.quasiIso_chainComplexMap_of_weakEquivalence f hf
          (ModuleCat.of (Fp.{u} p) (Fp.{u} p))).quasiIsoAt n))).2
  · have : IsIso f := isIso_of_weq_noVtx f hf (not_nonempty_iff.1 hx)
    exact StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _

theorem cubical_of_weq {X Y : SSet.{u}} (f : X ⟶ Y) (hf : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence f) :
    IsCubicalWeakEquivalence (SSet.toTop.map f).hom :=
  StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_of_isWeakHomotopyEquivalence hf

/-- **`𝒫_p` preserves every weak equivalence.** -/
theorem weq_pbU_map {X Y : SSet.{u}} (f : X ⟶ Y) (hf : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence f) :
    IsCubicalWeakEquivalence ((pbUFunctor p).map f).hom := by
  rw [← hoPbFunctor_canonCospan_map]
  exact isCubicalWeakEquivalence_hoPbMap _ _ _ ((canonCospan p).r_square f) ((canonCospan p).l_square f) (cubical_of_weq _ (weq_ratCompletion f hf))
    (cubical_of_weq _ (weq_ratCompletion _ (weq_completion_map p f hf)))
    (cubical_of_weq _ (weq_completion_map p f hf))

theorem weq_pU_map {X Y : SSet.{u}} (f : X ⟶ Y) (hf : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence f) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((pUFunctor p).map f) :=
  StableAdams.ArithmeticFractureSquare.BKCompleteness.isWeakEquivalence_toSSet_map _
    (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isWeakHomotopyEquivalence_of_isCubicalWeakEquivalence (weq_pbU_map p f hf))

section Finite

open StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.GammaSpaceHomotopyTheory

/-- `∏_{i<n+1} X i → X 0 × ∏_{i<n} X (i+1)`. -/
def piSucc {n : ℕ} (X : Fin (n + 1) → SSet.{u}) : piSSet X ⟶ X 0 ⊗ piSSet (fun i : Fin n => X i.succ) :=
  lift (piSSetπ X 0) (piSSetLift fun i => piSSetπ X i.succ)

instance isIso_piSucc {n : ℕ} (X : Fin (n + 1) → SSet.{u}) : IsIso (piSucc X) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun K => (isIso_iff_bijective _).2 ⟨fun x y h => ?_, fun z => ?_⟩
  · have h0 : x 0 = y 0 := congrArg Prod.fst h
    have h1 : ∀ i : Fin n, x i.succ = y i.succ := fun i => congrFun (congrArg Prod.snd h) i
    funext i
    exact Fin.cases h0 h1 i
  · exact ⟨Fin.cases z.1 z.2, rfl⟩

/-- The finite product comparison `G(∏ X i) → ∏ G(X i)`. -/
def piCmp (G : SSet.{u} ⥤ SSet.{u}) {n : ℕ} (X : Fin n → SSet.{u}) :
    G.obj (piSSet X) ⟶ piSSet fun i => G.obj (X i) :=
  piSSetLift fun i => G.map (piSSetπ X i)

theorem piCmp_succ (G : SSet.{u} ⥤ SSet.{u}) {n : ℕ} (X : Fin (n + 1) → SSet.{u}) :
    piCmp G X ≫ piSucc (fun i => G.obj (X i)) =
      G.map (piSucc X) ≫ lift (G.map (fst _ _)) (G.map (snd _ _)) ≫
        (𝟙 _ ⊗ₘ piCmp G (fun i : Fin n => X i.succ)) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [piSucc, Category.assoc, lift_fst, tensorHom_fst, Category.comp_id, ← Functor.map_comp]
    rfl
  · simp only [piSucc, Category.assoc, lift_snd, tensorHom_snd]
    rw [← Category.assoc (lift _ _) (snd _ _), lift_snd, ← Category.assoc, ← Functor.map_comp, lift_snd]
    refine NatTrans.ext (funext fun K => ConcreteCategory.hom_ext _ _ fun x => funext fun i => ?_)
    change (G.map (piSSetπ X i.succ)).app K x =
      (G.map (piSSetπ (fun i : Fin n => X i.succ) i)).app K ((G.map (piSSetLift fun j : Fin n => piSSetπ X j.succ)).app K x)
    rw [← NatTrans.comp_app_apply, ← Functor.map_comp]
    rfl

/-- **Finite products from binary ones**: a functor preserving weak equivalences and binary products up to weak
equivalence, and sending the point to a weakly contractible simplicial set, preserves finite degreewise products
up to weak equivalence. -/
theorem weq_piCmp (G : SSet.{u} ⥤ SSet.{u})
    (hB : ∀ X Y : SSet.{u}, SSetW.IsWeakEquivalence (lift (G.map (fst X Y)) (G.map (snd X Y))))
    (h0 : ∀ X : Fin 0 → SSet.{u}, SSetW.IsWeakEquivalence (piCmp G X)) :
    ∀ (n : ℕ) (X : Fin n → SSet.{u}), SSetW.IsWeakEquivalence (piCmp G X) := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    intro X
    refine SSetW.IsWeakEquivalence.of_comp_left (SSetW.isWeakEquivalence_of_isIso (piSucc _)) ?_
    rw [piCmp_succ]
    exact (SSetW.isWeakEquivalence_of_isIso _).comp ((hB _ _).comp
      (StableAdams.SectionedFibrationClassification.ProdWeak.weq_tensorHom _ _ (SSetW.isWeakEquivalence_id _) (ih _)))

end Finite

section PFinite

open StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS

/-- **`𝒫_p` of a point is a point**: for a levelwise subsingleton `K` with a vertex, `𝒫_p K` is levelwise a
subsingleton with a vertex. -/
theorem pU_point (K : SSet.{u}) (h : LSub K) (v : K _⦋0⦌) :
    LSub ((pUFunctor p).obj K) ∧ ∀ k, Nonempty (((pUFunctor p).obj K).obj k) := by
  have hQ := ratCompletion_sub K h
  have hC : LSub ((completionFunctor p).obj K) := StableAdams.ArithmeticFractureSquare.ModP.Et.dsub_tot (R := Fp.{u} p) h
  have hQC := ratCompletion_sub _ hC
  have vC : ((completionFunctor p).obj K) _⦋0⦌ := (completionUnit p K).app _ v
  have : Subsingleton (SSet.toTop.obj (ratCompletionFunctor.obj K)) :=
    real_sub _ hQ ((ratCompletionUnit K).app _ v)
  have : Subsingleton (SSet.toTop.obj ((completionFunctor p).obj K)) := real_sub _ hC vC
  have : Subsingleton (SSet.toTop.obj (ratCompletionFunctor.obj ((completionFunctor p).obj K))) :=
    real_sub _ hQC ((ratCompletionUnit _).app _ vC)
  have hS : Subsingleton ((pbUFunctor p).obj K) := hoPb_sub _ _
  refine ⟨sing_sub _, fun k => ?_⟩
  let y₀ := realPt _ hQ ((ratCompletionUnit K).app _ v)
  let c₀ := realPt _ hC vC
  let z : (pbUFunctor p).obj K :=
    ⟨(c₀, ⟨(y₀, ContinuousMap.const _ (((canonCospan p).r.app K).hom y₀)), rfl⟩), Subsingleton.elim _ _⟩
  exact ⟨(TopCat.toSSetObjEquiv _ k).symm (ContinuousMap.const _ z)⟩

/-- **`𝒫_p` preserves finite products up to weak equivalence**: `𝒫_p(∏ᵢ Xᵢ) → ∏ᵢ 𝒫_p Xᵢ` is a weak equivalence for
every finite family of simplicial sets. -/
theorem weq_pU_piCmp (n : ℕ) (X : Fin n → SSet.{u}) : SSetW.IsWeakEquivalence (piCmp (pUFunctor p) X) := by
  refine weq_piCmp (pUFunctor p) (weq_pUPair p) (fun X => ?_) n X
  have hK : LSub (piSSet X) := fun k => ⟨fun a b => funext fun i => Fin.elim0 i⟩
  obtain ⟨h1, h2⟩ := pU_point p (piSSet X) hK (fun i => Fin.elim0 i)
  have hY : ∀ k, Subsingleton ((piSSet fun i => (pUFunctor p).obj (X i)).obj k) :=
    fun k => ⟨fun a b => funext fun i => Fin.elim0 i⟩
  have := isIso_of_subsingleton (piCmp (pUFunctor p) X) h1 hY h2
  exact SSetW.isWeakEquivalence_of_isIso _

end PFinite

end StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
