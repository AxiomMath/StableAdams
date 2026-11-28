module

public import StableAdams.AlgebraicTopology.KTheory.ProjectionModel.BlockRangeBundle
public import StableAdams.AlgebraicTopology.KTheory.ProjectionModel.CycleClass
import Mathlib.Topology.VectorBundle.Constructions
import StableAdams.Topology.VectorBundle.Tautological.VectorBundle
import StableAdams.AlgebraicTopology.KTheory.ProjectionModel.MurrayVonNeumann
import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.Functoriality
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open Matrix Topology Bundle
open StableAdams.ConnectiveComplexKTheory.KGeom

namespace StableAdams.ProjectionKZeroComparison

variable {X : Type} [TopologicalSpace X] {n m N M : ℕ}

theorem append_add' (a a' : Fin N → ℂ) (b b' : Fin M → ℂ) :
    Fin.append (a + a') (b + b') = Fin.append a b + Fin.append a' b' := by
  funext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp

theorem append_smul' (c : ℂ) (a : Fin N → ℂ) (b : Fin M → ℂ) :
    Fin.append (c • a) (c • b) = c • Fin.append a b := by
  funext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp

section Presentations

variable {E₁ E₂ : X → Type}
  [∀ x, AddCommGroup (E₁ x)] [∀ x, Module ℂ (E₁ x)]
  [∀ x, AddCommGroup (E₂ x)] [∀ x, Module ℂ (E₂ x)]
  [TopologicalSpace (TotalSpace (Fin n → ℂ) E₁)]
  [TopologicalSpace (TotalSpace (Fin m → ℂ) E₂)]

attribute [local instance] sumTop

def blockPresentation {f : C(X, Grass n N)} {g : C(X, Grass m M)}
    (P : Presentation (E := E₁) f) (Q : Presentation (E := E₂) g) :
    Presentation (E := fun x ↦ E₁ x × E₂ x) (blockGrass f g) where
  Ψ := (fpHomeo.trans ((P.Ψ.prodCongr Q.Ψ).subtype fun vw ↦ by
    change vw.1.proj = vw.2.proj ↔ (P.Ψ vw.1).1.1 = (Q.Ψ vw.2).1.1
    rw [P.fst, Q.fst])).trans (blockRangeHomeo f g)
  fst v := P.fst ⟨v.1, v.2.1⟩
  add x v w := by
    change Fin.append (P.Ψ ⟨x, v.1 + w.1⟩).1.2 (Q.Ψ ⟨x, v.2 + w.2⟩).1.2 =
      Fin.append (P.Ψ ⟨x, v.1⟩).1.2 (Q.Ψ ⟨x, v.2⟩).1.2 +
        Fin.append (P.Ψ ⟨x, w.1⟩).1.2 (Q.Ψ ⟨x, w.2⟩).1.2
    rw [P.add, Q.add, append_add']
  smul x c v := by
    change Fin.append (P.Ψ ⟨x, c • v.1⟩).1.2 (Q.Ψ ⟨x, c • v.2⟩).1.2 =
      c • Fin.append (P.Ψ ⟨x, v.1⟩).1.2 (Q.Ψ ⟨x, v.2⟩).1.2
    rw [P.smul, Q.smul, append_smul']

end Presentations

theorem block_class_add [CompactSpace X]
    (f : C(X, Grass n N)) (g : C(X, Grass m M)) :
    (⟨n + m, ⟦ginfC (blockGrass f g)⟧⟩ : VectC X) =
      (⟨n, ⟦ginfC f⟧⟩ : VectC X) + ⟨m, ⟦ginfC g⟧⟩ := by
  let P := pullbackTautPres f
  let Q := pullbackTautPres g
  let gi : ∀ x, AddCommGroup (((⇑f *ᵖ (TautF n N)) x) × ((⇑g *ᵖ (TautF m M)) x)) := fun x ↦ inferInstance
  let mi : ∀ x, Module ℂ (((⇑f *ᵖ (TautF n N)) x) × ((⇑g *ᵖ (TautF m M)) x)) := fun x ↦ inferInstance
  let := sumTop n m (⇑f *ᵖ (TautF n N)) (⇑g *ᵖ (TautF m M))
  obtain ⟨L, h, R, hR⟩ := vclass_sum P Q
  exact (@vclass_eq X _ _ (n + m)
    (fun x ↦ ((⇑f *ᵖ (TautF n N)) x) × ((⇑g *ᵖ (TautF m M)) x))
    gi mi _ _ _ _ _
    (blockPresentation P Q) R).trans hR

local notation "PCycle" => StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.Cycle

theorem matrixFamily_add (c d : PCycle C(X, ℂ)) (x : X) :
    matrixFamily (c + d) x = bsum (matrixFamily c x) (matrixFamily d x) :=
  StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.blockSum_map (evaluation x) c.proj d.proj

theorem cycleClass_add [CompactSpace X] [PreconnectedSpace X]
    (x₀ : X) (c d : PCycle C(X, ℂ)) :
    cycleClass x₀ (c + d) = cycleClass x₀ c + cycleClass x₀ d := by
  let n := (matrixFamily c x₀).rank
  let m := (matrixFamily d x₀).rank
  let f := grassFamily x₀ c
  let g := grassFamily x₀ d
  have hr : ∀ x, (matrixFamily (c + d) x).rank = n + m := by
    intro x
    rw [matrixFamily_add]
    exact (gsum_mem (f x).2 (g x).2).2
  rw [cycleClass_eq_of_rank x₀ (c + d) (n + m) hr]
  have h : grassFamilyOfRank (c + d) (n + m) hr = blockGrass f g := by
    apply ContinuousMap.ext
    intro x
    exact Subtype.ext (matrixFamily_add c d x)
  rw [h]
  exact block_class_add f g

theorem cycleClass_zero [CompactSpace X] [PreconnectedSpace X] (x₀ : X) :
    cycleClass x₀ (0 : PCycle C(X, ℂ)) = 0 := by
  have hr : ∀ x, (matrixFamily (0 : PCycle C(X, ℂ)) x).rank = 0 := by
    intro x
    change (0 : Matrix (Fin 0) (Fin 0) ℂ).rank = 0
    exact Matrix.rank_zero
  rw [cycleClass_eq_of_rank x₀ 0 0 hr]
  have h : ginfC (grassFamilyOfRank (0 : PCycle C(X, ℂ)) 0 hr) = zeroC := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    funext i j
    change padG 0 0 ⟨0, IsStarProjection.zero _, Matrix.rank_zero⟩ i j = 0
    simp [padG]
  exact congrArg (Sigma.mk 0) (congrArg Quotient.mk'' h)

end StableAdams.ProjectionKZeroComparison
