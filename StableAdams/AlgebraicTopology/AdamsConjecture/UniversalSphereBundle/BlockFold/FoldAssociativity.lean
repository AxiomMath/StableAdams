module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FiberSequence.HomotopyFiber
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FatWedge.CollapseFiber
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Restriction of full-bar maps to blocks

`mem_sphSet_of_notMem`, `resX`, **`barRes`**: a fibrewise-equivariant map of full bars
`E_I^{univ} ⟶ E_J^{univ}` restricts to `E_I^T ⟶ E_J^{T'}` whenever it carries the coordinate
condition of `T` into that of `T'`.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.SectionedFibrationClassification StableAdams.PolarDeformationRetraction StableAdams.ConnectiveComplexKTheory

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

/-! ### Restriction of full-bar maps to blocks -/

theorem mem_sphSet_of_notMem {m : ℕ} {T' : Finset (Fin m)} {t' : Fin m} {k : ℕ} {v : SphT k}
    (h : t' ∉ T' → v = sphBase k) : v ∈ sphSet k (decide (t' ∈ T')) := by
  by_cases ht : t' ∈ T'
  · rw [decide_eq_true ht]; exact Set.mem_univ _
  · rw [decide_eq_false ht, h ht]; exact Set.mem_singleton _

section Res

variable {n m : ℕ} {I : Fin n → ℕ} {J : Fin m → ℕ} (F : FibX n I Finset.univ → FibX m J Finset.univ)
  {T : Finset (Fin n)} {T' : Finset (Fin m)}

theorem base_of_incl (hT : T ⊆ Finset.univ) (hP : ∀ x : FibX n I Finset.univ, (∀ t ∉ T, (x t).1 = sphBase (I t)) →
      ∀ t' ∉ T', (F x t').1 = sphBase (J t')) (x : FibX n I T) :
    ∀ t' ∉ T', (F (rigidInclX hT x) t').1 = sphBase (J t') :=
  hP _ fun t ht => val_eq_base_of_not_mem I ht (x t)

/-- The restricted fibre map. -/
def resX (hT : T ⊆ Finset.univ) (hP : ∀ x : FibX n I Finset.univ, (∀ t ∉ T, (x t).1 = sphBase (I t)) →
      ∀ t' ∉ T', (F x t').1 = sphBase (J t')) (x : FibX n I T) : FibX m J T' :=
  fun t' => ⟨(F (rigidInclX hT x) t').1, mem_sphSet_of_notMem (base_of_incl F hT hP x t')⟩

theorem continuous_resX (hF : Continuous F) (hT : T ⊆ Finset.univ)
    (hP : ∀ x : FibX n I Finset.univ, (∀ t ∉ T, (x t).1 = sphBase (I t)) → ∀ t' ∉ T', (F x t').1 = sphBase (J t')) :
    Continuous (resX F hT hP) :=
  continuous_pi fun t' => by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_apply t').subtype_val.comp (hF.comp (continuous_rigidInclX hT))

theorem barRes_equiv (pl : GLPlus n I →* GLPlus m J) (gr : (∀ t, MatrixUnits (I t)) →* ∀ t, MatrixUnits (J t))
    (hEq : ∀ p g, Prod.map F pl ((rigidGL n I Finset.univ).act p g) =
      (rigidGL m J Finset.univ).act (Prod.map F pl p) (gr.prodMap pl g))
    (hT : T ⊆ Finset.univ)
    (hP : ∀ x : FibX n I Finset.univ, (∀ t ∉ T, (x t).1 = sphBase (I t)) → ∀ t' ∉ T', (F x t').1 = sphBase (J t'))
    (p : FibX n I T × GLPlus n I) (g : (∀ t, MatrixUnits (I t)) × GLPlus n I) :
    Prod.map (resX F hT hP) pl ((rigidGL n I T).act p g) =
      (rigidGL m J T').act (Prod.map (resX F hT hP) pl p) (gr.prodMap pl g) := by
  refine Prod.ext (funext fun t' => Subtype.ext ?_) (map_mul _ _ _)
  have h := congrArg (fun q => (q.1 t').1) (hEq (rigidInclX hT p.1, p.2) g)
  exact h

/-- **The restriction of a full-bar map to blocks** `E_I^T ⟶ E_J^{T'}`. -/
abbrev barRes (hF : Continuous F) (pl : GLPlus n I →* GLPlus m J) (hpl : Continuous pl)
    (gr : (∀ t, MatrixUnits (I t)) →* ∀ t, MatrixUnits (J t)) (hgr : Continuous gr)
    (hEq : ∀ p g, Prod.map F pl ((rigidGL n I Finset.univ).act p g) =
      (rigidGL m J Finset.univ).act (Prod.map F pl p) (gr.prodMap pl g))
    (hT : T ⊆ Finset.univ)
    (hP : ∀ x : FibX n I Finset.univ, (∀ t ∉ T, (x t).1 = sphBase (I t)) → ∀ t' ∉ T', (F x t').1 = sphBase (J t')) :
    (rigidGL n I T).actionCat.singNerve ⟶ (rigidGL m J T').actionCat.singNerve :=
  actMap _ _ (Prod.map (resX F hT hP) pl) ((continuous_resX F hF hT hP).prodMap hpl) (gr.prodMap pl)
    (hgr.prodMap hpl) (barRes_equiv F pl gr hEq hT hP)

end Res

variable (I : Fin 3 → ℕ)

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
