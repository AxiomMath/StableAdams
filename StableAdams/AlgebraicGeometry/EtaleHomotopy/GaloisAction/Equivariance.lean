module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.GaloisAction.ComplexPoints
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCover.CechTypeOver
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Galois equivariance of the uncompleted comparison from complex points

For `X = X_ℤ × Spec K` with `K` algebraically closed, a field automorphism `ρ` acts on
`EGal ⊗ X(K)` by `(e, s) ↦ (e ≫ Spec ρ, ρ · s)` and on the rigid Čech type through
`galRet ρ : X_ret ∘ ρ^* ⟶ X_ret`. The natural map `pointsToRet : EGal ⊗ X(K) ⟶ X_ret` of
`RC(X)`-diagrams intertwines them:

`pointsToRet_{ρ^* S} ≫ galRet ρ = (egalAct ρ ⊗ pointActSSet ρ) ≫ pointsToRet_S`.

Since the action on points is twisted by `ρ⁻¹` on the coefficient side, this is the
uncompleted form of the relation `ρ ∘ η = η ∘ ρ⁻¹`.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial MonoidalCategory

namespace StableAdams.EtaleHomotopyType

open StableAdams.AlgebraicPermutativeCategories

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω]

lemma ptIdx_comp_eq {T T' : Type u} (χ : discreteScheme k T ⟶ discreteScheme k T')
    {a b : Spec (.of Ω) ⟶ discreteScheme k T} (h : ptIdx Ω a = ptIdx Ω b) :
    ptIdx Ω (a ≫ χ) = ptIdx Ω (b ≫ χ) := by
  obtain ⟨e₁, t, rfl⟩ : ∃ e t, a = e ≫ Sigma.ι (fun _ : T => Spec (.of k)) t :=
    ⟨_, _, (ptSpec_ι a).symm⟩
  obtain ⟨e₂, t', rfl⟩ : ∃ e t, b = e ≫ Sigma.ι (fun _ : T => Spec (.of k)) t :=
    ⟨_, _, (ptSpec_ι b).symm⟩
  rw [ptIdx_comp_ι, ptIdx_comp_ι] at h
  subst h
  rw [Category.assoc, Category.assoc, ptIdx, ptIdx, Scheme.Hom.comp_apply e₁,
    Scheme.Hom.comp_apply e₂]
  exact summandIdx_eq_of_preconnected (Sigma.ι (fun _ : T => Spec (.of k)) t ≫ χ) _ _

variable (k Ω) in
/-- The map of tuple simplicial sets induced by a map of discrete simplicial schemes. -/
noncomputable def tupleMap {X Y : SSet.{u}} (χ : discreteSimplicial k X ⟶ discreteSimplicial k Y) :
    tupleSSet k Ω X ⟶ tupleSSet k Ω Y where
  app n := TypeCat.ofHom fun a => ⟨fun j => a.1 j ≫ χ.app n, fun i j => ptIdx_comp_eq _ (a.2 i j)⟩
  naturality {n m} α := by
    ext a
    apply Subtype.ext
    funext j
    change (a.1 (α.unop.toOrderHom j) ≫ (discreteFunctor k).map (X.map α)) ≫ χ.app m =
      (a.1 (α.unop.toOrderHom j) ≫ χ.app n) ≫ (discreteFunctor k).map (Y.map α)
    rw [Category.assoc, Category.assoc]
    congr 1
    exact χ.naturality α

lemma SimplicialRigidCover.retOver_app_π {X Y : SimplicialObject Scheme.{u}} (χ : Y ⟶ X)
    (A : SimplicialRigidCover Ω Y) (S : SimplicialRigidCover Ω X)
    (h : ∀ n : SimplexCategory, RigidCover.HomOver (χ.app (op n)) (A.cover n) (S.cover n))
    (n : ℕ) :
    ∃ g : widePullback (Y.obj (op ⦋n⦌)) (fun _ : Fin (n + 1) => (A.cover ⦋n⦌).total)
        (fun _ => (A.cover ⦋n⦌).totalMap) ⟶
      widePullback (X.obj (op ⦋n⦌)) (fun _ : Fin (n + 1) => (S.cover ⦋n⦌).total)
        (fun _ => (S.cover ⦋n⦌).totalMap),
      (SimplicialRigidCover.retOver χ A S h).app (op ⦋n⦌) = pi0.map g ∧
      ∀ j, g ≫ WidePullback.π _ j = WidePullback.π _ j ≫ (h ⦋n⦌).total := by
  refine ⟨_, rfl, fun j => ?_⟩
  simp [bisimplicialDiag, SimplicialRigidCover.arrowsOver]
  erw [WidePullback.lift_π]
  rfl

variable [IsAlgClosed k]

/-- Under `(X_k)_ret ≅ tuples`, the map induced over a map of discrete simplicial schemes is the
tuple map. -/
lemma retOver_discrete {X Y : SSet.{u}} (χ : discreteSimplicial k X ⟶ discreteSimplicial k Y)
    (A : SimplicialRigidCover Ω (discreteSimplicial k X))
    (B : SimplicialRigidCover Ω (discreteSimplicial k Y))
    (h : ∀ n : SimplexCategory, RigidCover.HomOver (χ.app (op n)) (A.cover n) (B.cover n)) :
    SimplicialRigidCover.retOver χ A B h ≫ (rigidCechType_discrete_iso_tupleSSet Y B).hom =
      (rigidCechType_discrete_iso_tupleSSet X A).hom ≫ tupleMap k Ω χ := by
  ext n : 2
  obtain ⟨n⟩ := n
  induction n using SimplexCategory.rec with | _ n => ?_
  obtain ⟨g, hg, hπ⟩ := SimplicialRigidCover.retOver_app_π χ A B h n
  ext c
  obtain ⟨w, rfl⟩ := _root_.ConnectedComponents.surjective_coe
    (α := DiscreteRigid.fiberPow (A.cover ⦋n⦌) n) c
  have e1 : ((SimplicialRigidCover.retOver χ A B h ≫
        (rigidCechType_discrete_iso_tupleSSet Y B).hom).app (op ⦋n⦌))
          (_root_.ConnectedComponents.mk w) =
      DiscreteRigid.pi0FiberPowEquiv (B.cover ⦋n⦌) n (_root_.ConnectedComponents.mk (g w)) := by
    rw [NatTrans.comp_app, hg]
    rfl
  refine e1.trans ?_
  apply Subtype.ext
  funext j
  change (DiscreteRigid.pi0FiberPowEquiv (B.cover ⦋n⦌) n
      (_root_.ConnectedComponents.mk (g w))).1 j =
    (DiscreteRigid.pi0FiberPowEquiv (A.cover ⦋n⦌) n (_root_.ConnectedComponents.mk w)).1 j ≫
      χ.app (op ⦋n⦌)
  rw [DiscreteRigid.pi0FiberPowEquiv_mk, DiscreteRigid.pi0FiberPowEquiv_mk]
  change DiscreteRigid.idx _ ((WidePullback.π (fun _ => (B.cover ⦋n⦌).totalMap) j) (g w)) =
    DiscreteRigid.idx _ ((WidePullback.π (fun _ => (A.cover ⦋n⦌).totalMap) j) w) ≫ _
  rw [← Scheme.Hom.comp_apply, hπ, Scheme.Hom.comp_apply, DiscreteRigid.idx_total]

section Galois

variable {K : Type u} [Field K] (XZ : SimplicialObject Scheme.{u})

variable (Ω) in
/-- The action of a field automorphism on `EGal`: postcomposition of geometric points of
`Spec K` with `Spec ρ`. -/
noncomputable def egalAct (ρ : Gal K) : egal K Ω ⟶ egal K Ω where
  app n := TypeCat.ofHom fun a => ⟨fun j => a.1 j ≫ galSpec ρ, fun _ _ => rfl⟩

lemma comp_discAct (ρ : Gal K) {n : SimplexCategoryᵒᵖ}
    (x : Spec (.of Ω) ⟶ (discreteSimplicial K
      (complexPoints K (baseChange K XZ) (baseChangeStr XZ))).obj n) :
    x ≫ (discAct XZ ρ).app n =
      (ptSpec x ≫ galSpec ρ) ≫ Sigma.ι (fun _ => Spec (.of K)) (pointAct XZ ρ (ptIdx Ω x)) := by
  conv_lhs => rw [← ptSpec_ι x]
  rw [Category.assoc]
  erw [Sigma.ι_desc]
  rw [Category.assoc]

/-- Under `tuples ≅ EGal ⊗ X(K)`, the tuple map of `discAct ρ` is the product action. -/
lemma tupleMap_discAct (ρ : Gal K) :
    tupleMap K Ω (discAct XZ ρ) ≫
        (tupleSSetIso (complexPoints K (baseChange K XZ) (baseChangeStr XZ))).hom =
      (tupleSSetIso (complexPoints K (baseChange K XZ) (baseChangeStr XZ))).hom ≫
        (egalAct Ω ρ ⊗ₘ pointActSSet XZ ρ) := by
  ext n a
  · apply Subtype.ext
    funext j
    change ptSpec (a.1 j ≫ (discAct XZ ρ).app n) = ptSpec (a.1 j) ≫ galSpec ρ
    rw [comp_discAct, ptSpec_comp_ι]
  · change ptIdx Ω (a.1 0 ≫ (discAct XZ ρ).app n) = pointAct XZ ρ (ptIdx Ω (a.1 0))
    rw [comp_discAct, ptIdx_comp_ι]

variable [IsAlgClosed K] [∀ n, IsLocallyNoetherian ((baseChange K XZ).obj (op n))]

end Galois

end StableAdams.EtaleHomotopyType
