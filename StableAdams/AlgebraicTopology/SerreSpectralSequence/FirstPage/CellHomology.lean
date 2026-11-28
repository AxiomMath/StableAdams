module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.FirstPage.GradedHomology.CellDecomposition
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.FirstPage.SimplexTrivialization.Restriction
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.FirstPage.RelativeSimplexProduct.Homology
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SerreSpectralSequence.FirstPage.SimplexTrivialization.Homology
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The relative homology of a cell pair over a Kan fibration

For a Kan fibration `p : X ⟶ Y` and an `a`-simplex `σ` of `Y`, with `F = F_σ` the fibre of
`P_σ ⟶ Δ[a]` over the vertex `0`:

* `cellInclRel R p σ : N(F × Δ[a])/N(F × ∂Δ[a]) ⟶ N(P_σ)/N(P_{∂σ})`, induced by the
  trivialization map `incl : F × Δ[a] ⟶ P_σ` over `Δ[a]` and its restriction to the boundary
  pair, is a quasi-isomorphism (`quasiIso_inclRel`): the restrictions are inverse to `rp` up to
  the pair homotopies `pairHomotopyInclRp` and `pairHomotopyRpIncl`, hence simplicial-homology
  isomorphisms, hence normalized quasi-isomorphisms, and the relative five lemma applies;
* `swapRel R a F : N(Δ[a] × F)/N(∂Δ[a] × F) ⟶ N(F × Δ[a])/N(F × ∂Δ[a])`, induced by the swap, is
  a quasi-isomorphism (an isomorphism of pairs);
* `cellHomologyIso p R σ b : H_{a+b}(N(P_σ)/N(P_{∂σ})) ≅ H_b(N(p⁻¹(σ(0))))`, composed of the two
  quasi-isomorphisms, `relSimplexProdShuffleHomology` (the shuffle with the oriented top simplex
  `ι_a = [0, …, a]`), and the identification `F_σ ≅ p⁻¹(σ(0))`, `(x, t) ↦ x`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial
  HomotopicalAlgebra Opposite

universe u

namespace StableAdams.ArithmeticFractureSquare

namespace SimplicialModel

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialFiltration

variable (R : Type u) [CommRing R]

/-! ### The trivialization on normalized relative chains -/

section Trivialization

variable {P : SSet.{u}} {a : ℕ} (q : P ⟶ Δ[a]) [Fibration q] (C : (Δ[a] : SSet.{u}).Subcomplex)

lemma isIso_homologyMap_inclPair_left (n : ℕ) :
    IsIso (SSet.homologyMap (inclPair q C).left (ModuleCat.of R R) n) := by
  refine ⟨SSet.homologyMap (rpPair q C).left (ModuleCat.of R R) n, ?_, ?_⟩
  · rw [← SSet.homologyMap_comp]
    have h := (pairHomotopyInclRp q C).left.congr_homologyMap (ModuleCat.of R R) n
    exact h.symm.trans (SSet.homologyMap_id _ _ _)
  · rw [← SSet.homologyMap_comp]
    have h := (pairHomotopyRpIncl q C).left.congr_homologyMap (ModuleCat.of R R) n
    exact h.trans (SSet.homologyMap_id _ _ _)

/-- The restriction `F × C ⟶ q⁻¹ C` of `incl`. -/
noncomputable def inclBd : (fibProd q C : SSet.{u}) ⟶ (C.preimage q : SSet.{u}) :=
  restrictHom (incl q) _ _ (preimage_incl q C).ge

lemma inclBd_ι : inclBd q C ≫ (C.preimage q).ι = (fibProd q C).ι ≫ incl q := rfl

lemma isIso_homologyMap_inclBd (n : ℕ) :
    IsIso (SSet.homologyMap (inclBd q C) (ModuleCat.of R R) n) :=
  isIso_homologyMap_inclPair_left R q C n

/-- The comparison `N(F × Δ[a])/N(F × C) ⟶ N(P)/N(q⁻¹ C)` induced by `incl`. -/
noncomputable def inclRel :
    nRel R (fibProd q C).ι ⟶ nRel R (C.preimage q).ι :=
  (nPairMap (R := R) (fibProd q C).ι (C.preimage q).ι (inclBd q C) (incl q)
    (inclBd_ι q C)).τ₃

theorem quasiIso_inclRel : QuasiIso (inclRel R q C) :=
  quasiIso_nPairMap_τ₃ _ _ _ _ _
    (quasiIso_normalizedChainComplexMap R _ (isIso_homologyMap_inclBd R q C))
    (quasiIso_normalizedChainComplexMap R _ fun _ => inferInstance)

end Trivialization

/-! ### The swap `Δ[a] × F ≅ F × Δ[a]` on boundary pairs -/

section Swap

variable (a : ℕ) (F : SSet.{u})

/-- `F × ∂Δ[a] ⊆ F × Δ[a]`. -/
noncomputable abbrev fibBd : (F ⊗ Δ[a]).Subcomplex :=
  (∂Δ[a] : (Δ[a] : SSet.{u}).Subcomplex).preimage (snd F Δ[a])

/-- `∂Δ[a] × F ⟶ F × ∂Δ[a]`, `(t, x) ↦ (x, t)`. -/
noncomputable def swapBd : (∂Δ[a] : SSet.{u}) ⊗ F ⟶ (fibBd a F : SSet.{u}) :=
  Subcomplex.lift (prodBd a F ≫ (β_ (Δ[a] : SSet.{u}) F).hom) (by
    rintro n _ ⟨⟨t, x⟩, rfl⟩
    exact t.2)

/-- `F × ∂Δ[a] ⟶ ∂Δ[a] × F`. -/
noncomputable def swapBdInv : (fibBd a F : SSet.{u}) ⟶ (∂Δ[a] : SSet.{u}) ⊗ F :=
  lift (Subcomplex.lift ((fibBd a F).ι ≫ snd _ _) (by
    rintro n _ ⟨z, rfl⟩
    exact z.2)) ((fibBd a F).ι ≫ fst _ _)

instance isIso_swapBd : IsIso (swapBd a F) :=
  ⟨swapBdInv a F, by ext n ⟨t, x⟩ <;> rfl, by ext n ⟨⟨x, t⟩, ht⟩; rfl⟩

lemma swapBd_ι : swapBd a F ≫ (fibBd a F).ι = prodBd a F ≫ (β_ (Δ[a] : SSet.{u}) F).hom := rfl

/-- `N(Δ[a] × F)/N(∂Δ[a] × F) ⟶ N(F × Δ[a])/N(F × ∂Δ[a])`. -/
noncomputable def swapRel : relNormChains R a F ⟶ nRel R (fibBd a F).ι :=
  (nPairMap (R := R) (prodBd a F) (fibBd a F).ι (swapBd a F) (β_ (Δ[a] : SSet.{u}) F).hom
    (swapBd_ι a F)).τ₃

theorem quasiIso_swapRel : QuasiIso (swapRel R a F) :=
  quasiIso_nPairMap_τ₃ _ _ _ _ _ inferInstance inferInstance

end Swap

/-! ### The cell computation -/

variable {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p] {a : ℕ} (σ : Y _⦋a⦌)

/-- `N(F_σ × Δ[a])/N(F_σ × ∂Δ[a]) ⟶ N(P_σ)/N(P_{∂σ})`. -/
noncomputable abbrev cellInclRel : nRel R (fibBd a (fib (cellπ p σ) : SSet.{u})).ι ⟶ cellQ p R σ :=
  inclRel R (cellπ p σ) ∂Δ[a]

/-- The comparison `N(Δ[a] × F_σ)/N(∂Δ[a] × F_σ) ⟶ N(P_σ)/N(P_{∂σ})`: swap, then the
trivialization. -/
noncomputable def cellComparison :
    relNormChains R a (fib (cellπ p σ) : SSet.{u}) ⟶ cellQ p R σ :=
  swapRel R a _ ≫ cellInclRel R p σ

theorem quasiIso_cellComparison : QuasiIso (cellComparison R p σ) := by
  have := quasiIso_swapRel R a (fib (cellπ p σ) : SSet.{u})
  have := quasiIso_inclRel R (cellπ p σ) ∂Δ[a]
  exact quasiIso_comp _ _

/-- The identification of the normalized homology of `F_σ` with that of `p⁻¹(σ(0))`. -/
noncomputable def cellFibreHomologyIso (b : ℕ) :
    ((fib (cellπ p σ) : SSet.{u}).normalizedChainComplex (ModuleCat.of R R)).homology b ≅
      ((fibre p (vertex0 σ) : SSet.{u}).normalizedChainComplex (ModuleCat.of R R)).homology b :=
  (HomologicalComplex.homologyFunctor _ _ b).mapIso
    ((normalizedChainComplexFunctorObj (ModuleCat.of R R)).mapIso (cellFibreIso p σ))

/-- **The relative homology of a cell pair**:
`H_{a+b}(N(P_σ)/N(P_{∂σ})) ≅ H_b(N(p⁻¹(σ(0))))`. -/
noncomputable def cellHomologyIso (b : ℕ) :
    (cellQ p R σ).homology (a + b) ≅
      ((fibre p (vertex0 σ) : SSet.{u}).normalizedChainComplex (ModuleCat.of R R)).homology b :=
  (qisoHomologyIso _ (quasiIso_cellComparison R p σ) (a + b)).symm ≪≫
    relSimplexProdShuffleHomology R a _ b ≪≫ cellFibreHomologyIso R p σ b

end SimplicialModel

end StableAdams.ArithmeticFractureSquare
