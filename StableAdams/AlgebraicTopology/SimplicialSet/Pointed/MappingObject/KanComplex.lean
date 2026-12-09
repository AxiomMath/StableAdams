module

public import StableAdams.AlgebraicTopology.ModelCategory.Simplicial.MappingSpaceInvariance
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.MappingObject.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Simplicial
import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.FiberComparison
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Kan property and weak invariance of the pointed mapping object

For every pointed simplicial set `A`:

* `kanComplex_mapObj`: `M(A, K)` is a Kan complex for every Kan complex `K`;
* `isWeakEquivalence_mapObjMap`: a based weak equivalence `f : K ⟶ L` of Kan complexes induces a
  weak equivalence `M(A, f) : M(A, K) ⟶ M(A, L)`.

No finiteness or connectedness is assumed. The proof identifies `M(A, K)` with the fibre over
the constant map of the restriction `Map(A, K) ⟶ Map(*, K)` along the basepoint
(`isPullback_mapIncl`), which is a Kan fibration by SM7 for `SSet`, and compares fibres
(`isWeakEquivalence_of_fibre_squares`), using the weak invariance of the unpointed function
complexes (`PuncturedCellRetraction.SimplicialModelData.isWeakEquivalence_sHom_map`).
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory MonoidalClosed Opposite Simplicial
  SimplicialCategory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction

open PtSSet SSet SSet.modelCategoryQuillen

/-- The point simplicial set (every level `PUnit`). -/
def ptS : SSet.{u} := (Functor.const _).obj PUnit.{u + 1}

/-- `ptS` is terminal. -/
noncomputable def isTerminalPtS : IsTerminal ptS.{u} :=
  isTerminalOfUnique _ fun _ => (inferInstance : Unique PUnit.{u + 1})

variable (A : PtSSet.{u})

/-- The basepoint inclusion `* ⟶ A`. -/
def basept : ptS.{u} ⟶ toSSet.obj A where
  app k := TypeCat.ofHom fun _ => (A.obj k).point
  naturality k l θ := by ext; exact ((A.map θ).map_point).symm

instance mono_basept : Mono (basept A) := by
  rw [NatTrans.mono_iff_mono_app]
  intro k
  rw [CategoryTheory.mono_iff_injective]
  intro x y _
  rfl

/-- The inclusion of `M(A, K)` into the unpointed function complex `Map(A, K)`. -/
def mapIncl (K : PtSSet.{u}) :
    toSSet.obj (mapObj A K) ⟶ (ihom (toSSet.obj A)).obj (toSSet.obj K) where
  app m := TypeCat.ofHom fun φ =>
    { app := fun k α => TypeCat.ofHom (φ.app k α.unop).toFun
      naturality := fun {k l} θ α => by ext a; exact φ.nat θ α.unop a }
  naturality m m' ρ := rfl

/-- The constant map at the basepoint, as a vertex of `Map(*, K)`. -/
def constPt (K : PtSSet.{u}) : ptS.{u} ⟶ (ihom ptS.{u}).obj (toSSet.obj K) where
  app m := TypeCat.ofHom fun _ =>
    { app := fun k _ => TypeCat.ofHom fun _ => (K.obj k).point
      naturality := fun {k l} θ α => by ext; exact ((K.map θ).map_point).symm }
  naturality m m' ρ := rfl

lemma pre_app_app_app {a b κ : SSet.{u}} (i : b ⟶ a) (m : SimplexCategoryᵒᵖ)
    (x : ((ihom a).obj κ).obj m) (k : SimplexCategoryᵒᵖ) (α : m ⟶ k) :
    ((((pre i).app κ).app m x).app k α) = i.app k ≫ x.app k α := by
  simp [pre, conjugateEquiv]
  with_unfolding_all rfl

/-- **`M(A, K)` is the fibre over the constant map of the restriction along the basepoint.** -/
theorem isPullback_mapIncl (K : PtSSet.{u}) :
    IsPullback (mapIncl A K) (isTerminalPtS.from _) ((pre (basept A)).app (toSSet.obj K))
      (constPt K) := by
  have hw : mapIncl A K ≫ (pre (basept A)).app (toSSet.obj K) =
      isTerminalPtS.from _ ≫ constPt K := by
    ext m φ
    apply Functor.HomObj.ext
    funext k α
    ext p
    change ((((pre (basept A)).app (toSSet.obj K)).app m ((mapIncl A K).app m φ)).app k α) p = _
    rw [pre_app_app_app]
    exact (φ.app k α.unop).map_point
  refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw (fun s => ?_) ?_ ?_ ?_⟩⟩
  · exact
    { app := fun m => TypeCat.ofHom fun x =>
        ({ app := fun k α => ⟨fun a => (s.fst.app m x).app k (op α) a, by
              have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition m) x
              have h2 := ConcreteCategory.congr_hom (Functor.HomObj.congr_app h1 k (op α))
                PUnit.unit
              change ((((pre (basept A)).app (toSSet.obj K)).app m (s.fst.app m x)).app k
                (op α)) PUnit.unit = _ at h2
              rw [pre_app_app_app] at h2
              exact h2⟩
           nat := fun {k l} θ α a => by
              exact ConcreteCategory.congr_hom ((s.fst.app m x).naturality θ (op α)) a } :
          MapFam A K m.unop)
      naturality := fun m m' ρ => by
        ext x
        apply MapFam.ext
        funext k α
        apply Pointed.Hom.ext
        funext a
        have h := ConcreteCategory.congr_hom (s.fst.naturality ρ) x
        exact ConcreteCategory.congr_hom (Functor.HomObj.congr_app h k (op α)) a }
  · intro s
    ext m x
    apply Functor.HomObj.ext
    funext k α
    rfl
  · intro s
    exact isTerminalPtS.hom_ext _ _
  · intro s g hg _
    ext m x
    apply MapFam.ext
    funext k α
    apply Pointed.Hom.ext
    funext a
    change _ = (s.fst.app m x).app k (op α) a
    rw [← hg]
    rfl

attribute [local instance] KanQuillen.modelCategory

lemma cofibration_basept : Cofibration (basept A) :=
  (modelCategoryQuillen.cofibration_iff _).2 inferInstance

/-- The restriction `Map(A, K) ⟶ Map(*, K)` along the basepoint is a Kan fibration. -/
lemma fibration_pre_basept (K : PtSSet.{u}) [KanComplex (toSSet.obj K)] :
    Fibration ((pre (basept A)).app (toSSet.obj K)) := by
  have := cofibration_basept A
  have h := (SimplicialModelData.sm7_terminal SimplicialModelFunctionComplex.sSetSimplicialModelData (toSSet.obj K)
    (basept A)).1
  rw [SimplicialModelFunctionComplex.sHomFunctor_map_app] at h
  exact (modelCategoryQuillen.fibration_iff _).2 h

/-- **`M(A, K)` is a Kan complex** for every pointed `A` and every Kan complex `K`. -/
theorem kanComplex_mapObj (K : PtSSet.{u}) [KanComplex (toSSet.obj K)] :
    KanComplex (toSSet.obj (mapObj A K)) := by
  have := fibration_pre_basept A K
  have hr : J.rlp ((pre (basept A)).app (toSSet.obj K)) :=
    (modelCategoryQuillen.fibration_iff _).1 inferInstance
  have ht : J.rlp (isTerminalPtS.from (toSSet.obj (mapObj A K))) :=
    J.rlp.of_isPullback (isPullback_mapIncl A K) hr
  have hiso : IsIso (terminal.from (ptS.{u})) :=
    isIso_of_isTerminal isTerminalPtS.{u} terminalIsTerminal _
  rw [KanComplex, isFibrant_iff, modelCategoryQuillen.fibration_iff]
  have e : terminal.from (toSSet.obj (mapObj A K)) =
      isTerminalPtS.from _ ≫ terminal.from ptS.{u} := terminal.hom_ext _ _
  rw [e]
  exact @isKanFibration_comp_iso _ _ _ _ _ hiso ht

lemma isWeakEquivalence_ihom_map (P : SSet.{u}) {K L : SSet.{u}} [KanComplex K] [KanComplex L]
    (f : K ⟶ L) (hf : SSetW.IsWeakEquivalence f) : SSetW.IsWeakEquivalence ((ihom P).map f) := by
  have : WeakEquivalence f := (KanQuillen.weakEquivalence_iff f).2 hf
  have : IsCofibrant P := by
    rw [isCofibrant_iff, modelCategoryQuillen.cofibration_iff]; infer_instance
  have h := SimplicialModelData.isWeakEquivalence_sHom_map SimplicialModelFunctionComplex.sSetSimplicialModelData P f
  rw [SimplicialModelFunctionComplex.sHomFunctor_obj_map] at h
  exact h

/-- **`M(A, -)` preserves weak equivalences of Kan complexes**: for a based map `f : K ⟶ L`
of Kan complexes which is a Kan–Quillen weak equivalence, `M(A, f)` is a weak equivalence. -/
theorem isWeakEquivalence_mapObjMap {K L : PtSSet.{u}} [KanComplex (toSSet.obj K)]
    [KanComplex (toSSet.obj L)] (f : K ⟶ L) (hf : SSetW.IsWeakEquivalence (toSSet.map f)) :
    SSetW.IsWeakEquivalence (toSSet.map (mapObjMap (A := A) f)) := by
  have := fibration_pre_basept A K
  have := fibration_pre_basept A L
  have hc : constPt K ≫ (ihom ptS.{u}).map (toSSet.map f) = constPt L := by
    ext m x
    apply Functor.HomObj.ext
    funext k α
    ext p
    exact (f.app k).map_point
  have sq' := isPullback_mapIncl A L
  rw [← hc] at sq'
  refine isWeakEquivalence_of_fibre_squares _ _ ((ihom (toSSet.obj A)).map (toSSet.map f))
    ((ihom ptS.{u}).map (toSSet.map f)) ((pre (basept A)).naturality (toSSet.map f)).symm
    (isWeakEquivalence_ihom_map _ _ hf) (isWeakEquivalence_ihom_map _ _ hf) (constPt K)
    (isPullback_mapIncl A K) sq' (toSSet.map (mapObjMap f)) rfl (isTerminalPtS.hom_ext _ _)

end StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction
