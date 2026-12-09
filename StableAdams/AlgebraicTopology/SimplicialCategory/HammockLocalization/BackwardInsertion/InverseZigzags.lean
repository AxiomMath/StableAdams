module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.BackwardInsertion.ReadingInserted
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The two finite zigzags of the backward identity insertion

The inverse homotopies, for an
arbitrary functor into the hammock categories and any readings of its positive columns:

* `big1`, `big2`: for `G : 𝒞 ⥤ 𝒲_q(- +^i - +^j -)`, the zigzag `G ⟵ L ⟶ R ⋙ I` (`L` keeps the
  completed left prefix, the central `c` and the original right suffix; the components are the
  prefix trivial fibrations and `p`, resp. the tensor-completion legs and `c`);
* `sm1`, `sm2`, `sm3`: for `G : 𝒞 ⥤ 𝒲_q(- +^(i+j) -)` and the reading of the inserted hammocks,
  the zigzag `I ⋙ R ⟵ R_* ⟶ R_s ⟵ G` (the common strong prefix of the canonical and the
  section-preserving prefixes, and the sections `s_l`, legs `v_l`).
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory Opposite Simplicial
  MorphismProperty

universe v u v' u'

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Zig

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD
  StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Input StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Input.In StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Pref StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Chain
  StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Cons StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.NR StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Read StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.ReadIns

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M]
  (D : SimplicialModelData M) {q i j : ℕ} {X Y : McfS M} {𝒞 : Type u'} [Category.{v'} 𝒞]
  {r₁ r₂ : ℕ}

/-! ### The big side -/

section Big

variable {G : 𝒞 ⥤ BB q i j X Y} (ρ : RD G r₁ r₂)

/-- The intermediate functor `L`. -/
abbrev Lf : 𝒞 ⥤ BB q i j X Y := mkF (Lcd D (readG ρ) ρ.π₁ ρ.π₂).toDat

/-- The smaller-word functor of a functorial prefix. -/
abbrev Rf (P : FP D (readG ρ)) : 𝒞 ⥤ SS q i j X Y := mkF (Rcd D (readG ρ) ρ.π₁ ρ.π₂ P).toDat

/-- `L ⟶ G`. -/
def big1 : Lf D ρ ⟶ G := CD2.nat (LtoOd D (readG ρ) ρ.π₁ ρ.π₂) ≫ eqToHom (od_eq ρ)

/-- `L ⟶ R ⋙ I`. -/
def big2 : Lf D ρ ⟶ Rf D ρ (canonFP D (readG ρ)) ⋙ DegreewiseStandardLocalization.BwdIns.Iins q i j X Y :=
  CD2.nat (LtoIR D (readG ρ) ρ.π₁ ρ.π₂) ≫
    eqToHom (CD1.ins_eq (Rcd D (readG ρ) ρ.π₁ ρ.π₂ (canonFP D (readG ρ)))).symm

end Big

/-! ### The small side -/

section Small

variable (G : 𝒞 ⥤ SS q i j X Y) {J : SS q i j X Y ⥤ BB q i j X Y} (hJ : J = insQ q i j X Y)
  (ρ : RD (G ⋙ J) r₁ r₂)

/-- The section-preserving functorial prefix of the inserted hammocks. -/
abbrev splitP : FP D (readG ρ) := splitFP D (readG ρ) (ins_e' G hJ ρ) (ins_w' G hJ ρ)

/-- The functorial common strong prefix. -/
abbrev commonP : FP D (readG ρ) := commonFP (canonFP D (readG ρ)) (splitP D G hJ ρ)

/-- `R_* ⟶ I ⋙ R`. -/
def sm1 : Rf D ρ (commonP D G hJ ρ) ⟶ Rf D ρ (canonFP D (readG ρ)) :=
  CD1.nat (Rhom D (readG ρ) ρ.π₁ ρ.π₂ (commonC1 _ _))

/-- `R_* ⟶ R_s`. -/
def sm2 : Rf D ρ (commonP D G hJ ρ) ⟶ Rf D ρ (splitP D G hJ ρ) :=
  CD1.nat (Rhom D (readG ρ) ρ.π₁ ρ.π₂ (commonC2 _ _))

/-- `G ⟶ R_s`. -/
def sm3 : G ⟶ Rf D ρ (splitP D G hJ ρ) :=
  eqToHom (occ_eq' G hJ ρ).symm ≫ CD1.nat (OcToRs D (readG ρ) ρ.π₁ ρ.π₂ _ _)

end Small

end StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Zig
