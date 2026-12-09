module

public import StableAdams.AlgebraicTopology.BarConstruction.SingularNerve.QuillenTheoremA.Projections
public import StableAdams.AlgebraicTopology.EilenbergMacLane.GroupCompletion.PositiveConeNerve
public import StableAdams.AlgebraicTopology.BarConstruction.SingularNerve.QuillenTheoremA.Acyclic
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.WeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rows of the two-sided construction: the projection to the `A`-strings

Fix the inner degree `j`. Over a `j`-simplex `τ` of the singular nerve of `A`, the row `p ↦ twoSided Φ_{p,j}` is the
nerve of the over-category of the family `Φ τ₀` in the discrete category `Fam B [j]` of `Δ^j`-families: a point is a
string of families `σ` with a family of arrows `σ_p → Φ τ₀`. That over-category has a terminal object.

* **`rowIso Φ j`**: `row_j (twoSided Φ) ≅ ∐_τ overBar (Φ τ₀)` (`overBar`);
* **`rowMap_vY_eq`**: under it, the row of `vY` is the projection of the disjoint union onto its index set;
* **`weak_rowMap_vY`**, **`quasiIso_rowMap_vY`**: every row of `vY` is a weak equivalence, hence an integral
  quasi-isomorphism;
* **`quasiIso_diag_vY`**: `diag (vY Φ) : diag (twoSided Φ) → sgn A` is an integral quasi-isomorphism (row theorem).
-/

noncomputable section

open CategoryTheory Simplicial Opposite StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA

namespace StableAdams.ConnectiveComplexKTheory.HomologicalFibre

variable {A B : ContArrowCat.{0}} (Φ : ContArrowFunctor A B)

/-- The family `Φ τ₀` of a family of `A`-strings. -/
def phiHead {j : ℕ} (τ : C(Tk (op ⦋j⦌), A.Level j)) : Fam B (op ⦋j⦌) :=
  ⟨⟨fun t => Φ.obMap ((τ t).obj 0 : A.Ob), Φ.continuous_obMap.comp ((ContArrowCat.continuous_obj 0).comp τ.continuous)⟩⟩

/-- The `σ`-part of a family of two-sided points. -/
def famSig {p j : ℕ} (f : C(Tk (op ⦋j⦌), WPt Φ p j)) : C(Tk (op ⦋j⦌), B.Level p) :=
  ⟨fun t => (f t).σ, (continuous_wσ _ _).comp f.continuous⟩

/-- The `τ`-part of a family of two-sided points. -/
def famTau {p j : ℕ} (f : C(Tk (op ⦋j⦌), WPt Φ p j)) : C(Tk (op ⦋j⦌), A.Level j) :=
  ⟨fun t => (f t).τ, (continuous_wτ _ _).comp f.continuous⟩

/-- The connecting family of arrows. -/
def famU {p j : ℕ} (f : C(Tk (op ⦋j⦌), WPt Φ p j)) :
    (toStr (famSig Φ f)).obj (Fin.last p) ⟶ phiHead Φ (famTau Φ f) :=
  ⟨⟨fun t => (f t).u, (continuous_wu _ _).comp f.continuous⟩, fun t => ⟨(f t).hs, (f t).ht⟩⟩

/-- The inverse: a family of points from a string of families over `Φ τ₀`. -/
def famPt {p j : ℕ} (τ : C(Tk (op ⦋j⦌), A.Level j)) (c : ComposableArrows (Fam B (op ⦋j⦌)) p)
    (v : c.obj (Fin.last p) ⟶ phiHead Φ τ) : C(Tk (op ⦋j⦌), WPt Φ p j) :=
  ⟨fun t => ⟨ofStrFun c t, τ t, v.1 t, (v.2 t).1, (v.2 t).2⟩,
    continuous_wpt (continuous_ofStrFun c) τ.continuous v.1.continuous⟩

/-- **The row of the two-sided construction is a disjoint union of over-category nerves.** -/
def rowIso (j : ℕ) :
    HZ.ConeBar.rowSSet (twoSided Φ) j ≅ sig (fun τ : C(Tk (op ⦋j⦌), A.Level j) => overBar (phiHead Φ τ)) where
  hom :=
    { app P := TypeCat.ofHom fun (f : C(Tk (op ⦋j⦌), WPt Φ P.unop.len j)) =>
        (⟨famTau Φ f, ⟨toStr (famSig Φ f), famU Φ f⟩⟩ :
          Σ τ : C(Tk (op ⦋j⦌), A.Level j), (overBar (phiHead Φ τ)).obj P)
      naturality _ _ _ := rfl }
  inv :=
    { app P := TypeCat.ofHom fun (x : Σ τ : C(Tk (op ⦋j⦌), A.Level j), (overBar (phiHead Φ τ)).obj P) =>
        (famPt Φ x.1 x.2.1 x.2.2 : C(Tk (op ⦋j⦌), WPt Φ P.unop.len j))
      naturality _ _ _ := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

theorem rowMap_vY_eq (j : ℕ) :
    HZ.ConeBar.rowMap (vY Φ) j = (rowIso Φ j).hom ≫ (sigMap (fun τ => toPt _) ≫ sigPt _) := rfl

/-- **Every row of the projection to the `A`-strings is a weak equivalence.** -/
theorem weak_rowMap_vY (j : ℕ) : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (HZ.ConeBar.rowMap (vY Φ) j) := by
  rw [rowMap_vY_eq]
  exact (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _).comp (sig_proj_weak _ fun τ => wcontr_overBar _)

theorem quasiIso_rowMap_vY (j : ℕ) : QuasiIso (SSet.chainComplexMap (HZ.ConeBar.rowMap (vY Φ) j) Zc) :=
  StableAdams.ArithmeticFractureSquare.SimplicialModel.quasiIso_chainComplexMap_of_weakEquivalence _ (weak_rowMap_vY Φ j) ℤ

/-- **The diagonal of the projection to the `A`-strings is an integral quasi-isomorphism.** -/
theorem quasiIso_diag_vY : QuasiIso (SSet.chainComplexMap (diagSSetMap (vY Φ)) Zc) :=
  HZ.ConeBar.quasiIso_diagSSetMap_rows _ fun j => quasiIso_rowMap_vY Φ j

end StableAdams.ConnectiveComplexKTheory.HomologicalFibre
