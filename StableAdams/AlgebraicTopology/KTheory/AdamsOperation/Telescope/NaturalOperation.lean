module

public import StableAdams.AlgebraicTopology.KTheory.AdamsOperation.Telescope.SingularSelfMap
public import StableAdams.AlgebraicTopology.KTheory.VectorBundle.Naturality
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottMap.Singular
import StableAdams.AlgebraicTopology.KTheory.AdamsOperation.Telescope.Continuous
import StableAdams.AlgebraicTopology.KTheory.AdamsOperation.Telescope.SingularSelfMapOnClasses
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Continuous representatives of natural `K⁰`-operations

* **`opTop_cls`**: for every additive-or-not operation `op_X : K⁰(X) → K⁰(X)` natural in compact `X` (under the
  pullback `kpullS`), there is a continuous `Φc : T → T` with `[Φc ∘ F] = op [F]` on every compact preconnected nonempty
  family (stage representatives, `exists_strict_top` along the chain, `glueTel`);
* **`qTop_cls q`**: multiplication by `q` (`q • −`, natural since `kpullS` is additive).
-/

noncomputable section

open Matrix Set Topology StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom unitInterval
open StableAdams.ArithmeticFractureSquare.ClassicalAdams

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

/-! ### Natural operations -/

section NatOp

variable (op : ∀ (X : Type) [TopologicalSpace X] [CompactSpace X], KZeroS X → KZeroS X)
  (hop : ∀ (X Y : Type) [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [CompactSpace Y]
    (φ : C(Y, X)) (x : KZeroS X), op Y (kpullS φ x) = kpullS φ (op X x))

/-- The stage representative of a natural operation. -/
def opStage (a n N : ℕ) : C(Grass n N, Tel) :=
  Quotient.out (kzeroTelEquivS (op _ (kzeroTelEquivS.symm (⟦inclStage a n N⟧ : TCls (Grass n N)))))

theorem opStage_cls (a n N : ℕ) :
    kzeroTelEquivS.symm (⟦opStage op a n N⟧ : TCls (Grass n N)) =
      op _ (kzeroTelEquivS.symm (⟦inclStage a n N⟧ : TCls (Grass n N))) := by
  rw [opStage, Quotient.out_eq, Equiv.symm_apply_apply]

include hop in
theorem opStage_comp {X : Type} [TopologicalSpace X] [CompactSpace X] (a n N : ℕ) (g : C(X, Grass n N)) :
    kzeroTelEquivS.symm (⟦(opStage op a n N).comp g⟧ : TCls X) =
      op X (kzeroTelEquivS.symm (⟦(inclStage a n N).comp g⟧ : TCls X)) := by
  rw [kzero_symm_comp, opStage_cls, kzero_symm_comp, hop]

include hop in
theorem opStage_compat (d : ℤ) (k : ℕ) :
    ((opStage op (aT d (k + 1)) (nT d (k + 1)) (2 * (k + 1))).comp (eT d k).hom).Homotopic
      (opStage op (aT d k) (nT d k) (2 * k)) := by
  apply Quotient.exact (s := telSetoid _)
  apply kzeroTelEquivS.symm.injective
  rw [opStage_comp op hop, opStage_cls]
  congr 2
  change (⟦(ιT d (k + 1)).hom.comp (eT d k).hom⟧ : TCls (Grass (nT d k) (2 * k))) = ⟦(ιT d k).hom⟧
  rw [← TopCat.hom_comp, ιT_eT]

include hop in
/-- **A continuous representative of a natural operation on `T`.** -/
theorem opTop_cls : ∃ Φc : C(Tel, Tel), (∀ (d : ℤ) (k : ℕ),
    (Φc.comp (ιT d k).hom).Homotopic (opStage op (aT d k) (nT d k) (2 * k))) ∧
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [PreconnectedSpace X] [Nonempty X] (F : C(X, Tel)),
      kzeroTelEquivS.symm (⟦Φc.comp F⟧ : TCls X) = op X (kzeroTelEquivS.symm (⟦F⟧ : TCls X)) := by
  have hs := fun d : ℤ => exists_strict_top (fun k => (eT d k).hom) (chainHEP_eT d Tel)
    (fun k => opStage op (aT d k) (nT d k) (2 * k)) (opStage_compat op hop d)
  choose g hg hgh using hs
  have hΦ : ∀ (d : ℤ) (k : ℕ), ((glueTel g hg).comp (ιT d k).hom).Homotopic
      (opStage op (aT d k) (nT d k) (2 * k)) := fun d k => by
    rw [glueTel_ιT]
    exact (hgh d k).symm
  refine ⟨glueTel g hg, hΦ, fun X _ _ _ _ F => ?_⟩
  obtain ⟨d, k, τ, rfl⟩ := exists_chain_lift F
  have e : (⟦(glueTel g hg).comp ((inclStage (aT d k) (nT d k) (2 * k)).comp τ)⟧ : TCls X) =
      ⟦(opStage op (aT d k) (nT d k) (2 * k)).comp τ⟧ := by
    rw [← ContinuousMap.comp_assoc]
    exact Quotient.sound ((hΦ d k).comp (ContinuousMap.Homotopic.refl τ))
  rw [e, opStage_comp op hop]

end NatOp

/-! ### Multiplication by `q` -/

/-- **A continuous representative of multiplication by `q` on `T`.** -/
theorem qTop_cls (q : ℕ) : ∃ qc : C(Tel, Tel),
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [PreconnectedSpace X] [Nonempty X] (F : C(X, Tel)),
      kzeroTelEquivS.symm (⟦qc.comp F⟧ : TCls X) = q • kzeroTelEquivS.symm (⟦F⟧ : TCls X) := by
  obtain ⟨qc, -, h⟩ := opTop_cls (fun X _ _ x => q • x) (fun X Y _ _ _ _ φ x => (map_nsmul (kpullS φ) q x).symm)
  exact ⟨qc, h⟩

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable
