module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.MayConstruction.MayMapActionNerve
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.ActionNerveQuasiProjective
import Mathlib.AlgebraicGeometry.QuasiAffine
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.QuasiProjective.FiniteSubsetAffine
import StableAdams.FieldTheory.IsAlgClosed.ComplexEmbedding
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.QuasiProjective.FixedDegreeModels
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The per-degree comparison hypotheses for the paper simplicial schemes

For a simplicial scheme `X` (the hypotheses of the finite-affine étale comparison):

* `PaperSchemeHyp Ω X`: every `X_n` is locally noetherian, every `X_p` is compact, every finite set
  of points of `X_p` lies in an affine open, and every residue field of `X_p` maps to `Ω`;
* `RigidCechField Ω`: `Ω` is algebraically closed and receives a ring map (not required to be
  `ℂ`-linear) from every residue field of every scheme locally of finite type over `Spec ℂ`.
  `rigidCechField_complex`: `ℂ` is such a field (`#κ(z) ≤ 𝔠` and `char κ(z) = 0`, then Steinitz);
* `paperSchemeHyp_of_goodOver`: any simplicial object of finite coproducts of paper pieces over
  `Spec ℂ` satisfies `PaperSchemeHyp Ω` for every `RigidCechField Ω`;
* `paperSchemeHyp_diag`: the diagonal of the action bisimplicial scheme
  `(s, r) ↦ O_{I,S}(s) × K_I^r` of every rigid fixed-index model of a system with paper factors, in
  particular `fixedDGL`, `fixedEN`, `fixedSN` (`paperSchemeHyp_DGL`, `paperSchemeHyp_EN`,
  `paperSchemeHyp_SN`), for every grading `I` (including rank zero) and every rigid subset `S`
  (including `∅`).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Cardinal Simplicial

namespace StableAdams.AlgebraicPermutativeCategories

/-- The per-degree hypotheses of the finite-affine étale comparison for a simplicial scheme. -/
def PaperSchemeHyp (Ω : Type) [Field Ω] (X : SimplicialObject Scheme.{0}) : Prop :=
  (∀ n : SimplexCategoryᵒᵖ, IsLocallyNoetherian (X.obj n)) ∧
  (∀ p : ℕ, CompactSpace (X.obj (op ⦋p⦌))) ∧
  (∀ p : ℕ, ∀ s : Finset (X.obj (op ⦋p⦌)), ∃ U : (X.obj (op ⦋p⦌)).Opens, IsAffineOpen U ∧ ∀ x ∈ s, x ∈ U) ∧
  (∀ p : ℕ, ∀ z : X.obj (op ⦋p⦌), Nonempty ((X.obj (op ⦋p⦌)).residueField z ⟶ CommRingCat.of Ω))

/-- The field premise of the rigid Čech étale type: `Ω` is algebraically closed and every residue
field of every scheme locally of finite type over `Spec ℂ` maps to `Ω` (no `ℂ`-linearity, no
naturality). -/
structure RigidCechField (Ω : Type) [Field Ω] : Prop where
  isAlgClosed : IsAlgClosed Ω
  residue : ∀ {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ)), LocallyOfFiniteType f →
    ∀ z : X, Nonempty (X.residueField z ⟶ CommRingCat.of Ω)

theorem rigidCechField_complex : RigidCechField ℂ where
  isAlgClosed := Complex.isAlgClosed
  residue f _ z := nonempty_residueField_hom_complex f z

/-! ### Simplicial objects of paper schemes -/

/-- **Per-degree hypotheses**: a simplicial object of finite coproducts of paper pieces over
`Spec ℂ`, read as a simplicial scheme. -/
theorem paperSchemeHyp_of_goodOver {Ω : Type} [Field Ω] (hΩ : RigidCechField Ω)
    (X : SimplicialObject (Over specC)) (hX : ∀ n, GoodOver (X.obj n)) :
    PaperSchemeHyp Ω (X ⋙ Over.forget specC) := by
  have hlft : ∀ n, LocallyOfFiniteType (X.obj n).hom := fun n => (hX n).locallyOfFiniteType
  refine ⟨fun n => ?_, fun p => ?_, fun p => (hX _).finAffine, fun p z => hΩ.residue _ (hlft _) z⟩
  · have := hlft n
    exact LocallyOfFiniteType.isLocallyNoetherian (X.obj n).hom
  · have : QuasiCompact (X.obj (op ⦋p⦌)).hom := (hX _).quasiCompact fun h => h.isPrincipalPiece.quasiCompact
    have := QuasiCompact.isCompact_preimage (f := (X.obj (op ⦋p⦌)).hom) _ isOpen_univ isCompact_univ
    exact ⟨by simpa using this⟩

namespace GradedPermCat

variable {P : GradedPermCat (Over specC)} {n : ℕ}

/-- The diagonal of the action bisimplicial scheme of the rigid model `O_{I,S}` with `K_I`. -/
noncomputable abbrev diagScheme (P : GradedPermCat (Over specC)) (I : Fin n → ℕ) (S : Finset (Fin n)) :
    SimplicialObject Scheme.{0} :=
  bisimplicialDiag.obj (actionBisimplicial (actSimp P I S)) ⋙ Over.forget specC

theorem paperSchemeHyp_diag {Ω : Type} [Field Ω] (hΩ : RigidCechField Ω) (hP : GoodFactors P)
    (I : Fin n → ℕ) (S : Finset (Fin n)) : PaperSchemeHyp Ω (diagScheme P I S) :=
  paperSchemeHyp_of_goodOver hΩ _ fun s => goodOver_nerve hP I s S s.unop.len

/-! ### The three systems, with `Ω = ℂ` -/

theorem paperSchemeHyp_DGL (I : Fin n → ℕ) (S : Finset (Fin n)) : PaperSchemeHyp ℂ (diagScheme fixedDGL I S) :=
  paperSchemeHyp_diag rigidCechField_complex goodFactors_DGL I S

theorem paperSchemeHyp_EN (I : Fin n → ℕ) (S : Finset (Fin n)) : PaperSchemeHyp ℂ (diagScheme fixedEN I S) :=
  paperSchemeHyp_diag rigidCechField_complex goodFactors_EN I S

theorem paperSchemeHyp_SN (I : Fin n → ℕ) (S : Finset (Fin n)) : PaperSchemeHyp ℂ (diagScheme fixedSN I S) :=
  paperSchemeHyp_diag rigidCechField_complex goodFactors_SN I S

instance (I : Fin n → ℕ) (S : Finset (Fin n)) (s : SimplexCategoryᵒᵖ) :
    IsLocallyNoetherian ((diagScheme fixedDGL I S).obj s) := (paperSchemeHyp_DGL I S).1 s
instance (I : Fin n → ℕ) (S : Finset (Fin n)) (s : SimplexCategoryᵒᵖ) :
    IsLocallyNoetherian ((diagScheme fixedEN I S).obj s) := (paperSchemeHyp_EN I S).1 s
instance (I : Fin n → ℕ) (S : Finset (Fin n)) (s : SimplexCategoryᵒᵖ) :
    IsLocallyNoetherian ((diagScheme fixedSN I S).obj s) := (paperSchemeHyp_SN I S).1 s
instance (I : Fin n → ℕ) (S : Finset (Fin n)) (p : ℕ) :
    CompactSpace ((diagScheme fixedDGL I S).obj (op ⦋p⦌)) := (paperSchemeHyp_DGL I S).2.1 p
instance (I : Fin n → ℕ) (S : Finset (Fin n)) (p : ℕ) :
    CompactSpace ((diagScheme fixedEN I S).obj (op ⦋p⦌)) := (paperSchemeHyp_EN I S).2.1 p
instance (I : Fin n → ℕ) (S : Finset (Fin n)) (p : ℕ) :
    CompactSpace ((diagScheme fixedSN I S).obj (op ⦋p⦌)) := (paperSchemeHyp_SN I S).2.1 p

end GradedPermCat

end StableAdams.AlgebraicPermutativeCategories
