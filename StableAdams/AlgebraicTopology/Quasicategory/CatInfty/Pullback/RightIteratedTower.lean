module

public import StableAdams.AlgebraicTopology.Quasicategory.CatInfty.Pullback.ConeLegEdge
public import StableAdams.AlgebraicTopology.Quasicategory.CatInfty.Pullback.IteratedCospan
public import StableAdams.AlgebraicTopology.Quasicategory.Slice.TerminalConeFamily
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Chains of cospans of quasicategories and right cone systems

* `Ch`: a chain `c : E₀ →a₀ S₀ ←b₀ E₁ →a₁ S₁ ←b₁ E₂ ⋯` of quasicategories; `c.shift` is its tail
  `E₁ →a₁ S₁ ←b₁ E₂ ⋯`.
* `RSys`: a right cone system, in the tail-first order of the right-iterated pullback
  `E₀ ×_{S₀} (E₁ ×_{S₁} (⋯ ×_{Sₙ₋₁} Eₙ))`. It consists, for every height `n` and chain `c`, of an
  apex `P n c` with a projection `g n c` to `E₀`, and of a cone over the cospan
  `cospanD a₀ (g n c.shift ≫ b₀)` whose left leg is the next projection `g (n + 1) c`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite MorphismProperty

namespace StableAdams.SectionedFibrationClassification

namespace IterPB6

universe u

open SSet QCat QCatEnr DerPB IterPB3 TermFam FunComplex OrdJoin ProductCone StableAdams.GammaSpaceHomotopyTheory PW SSet.modelCategoryQuillen HomotopicalAlgebra

/-- **A chain of quasicategories** `E₀ →a₀ S₀ ←b₀ E₁ →a₁ S₁ ←b₁ E₂ ⋯` (a chain of length `n` uses its
first `n` cospans). -/
structure Ch where
  /-- The objects `Eₖ`. -/
  E : ℕ → QCatObj.{u}
  /-- The objects `Sₖ`. -/
  S : ℕ → QCatObj.{u}
  /-- The arrows `aₖ : Eₖ → Sₖ`. -/
  a : ∀ k, E k ⟶ S k
  /-- The arrows `bₖ : Eₖ₊₁ → Sₖ`. -/
  b : ∀ k, E (k + 1) ⟶ S k

/-- The tail `E₁ →a₁ S₁ ←b₁ E₂ ⋯` of a chain. -/
abbrev Ch.shift (c : Ch.{u}) : Ch.{u} :=
  ⟨fun k => c.E (k + 1), fun k => c.S (k + 1), fun k => c.a (k + 1), fun k => c.b (k + 1)⟩

/-- **A right cone system**: for every height `n` and chain `c` an apex `P n c` with a projection to
`E₀`, and a cone of `𝒫` over `cospanD a₀ (g n c.shift ≫ b₀)` whose left leg is the next projection. -/
structure RSys where
  /-- The apex at height `n` of the chain `c`. -/
  P : ℕ → Ch.{u} → QCatObj.{u}
  /-- Its projection to `E₀`. -/
  g : ∀ n c, P n c ⟶ c.E 0
  /-- The cone adjoining `E₀` to the tail. -/
  x : ℕ → Ch.{u} → (Pfam CatInf.{u} Kc.{u} : SSet.{u + 1}) _⦋0⦌
  hx : ∀ n c, (pP CatInf.{u} Kc.{u}).app _ (x n c) = ptK (cospanD (c.a 0) (g n c.shift ≫ c.b 0))
  hleg : ∀ n c, SSet.yonedaEquiv.symm (x n c) ≫ (TermFam.Pfam CatInf.{u} Kc.{u}).ι ≫ restr (legEdge adm0) =
    pt (SSet.yonedaEquiv.symm (edgeOf (g (n + 1) c)).edge)
  hg0 : ∀ c, (edgeOf (g 0 c)).edge = (edgeOf (𝟙 (c.E 0))).edge

variable {I : Type (u + 1)} (σ : I → RSys.{u})

variable {σ}

variable (σ)

end IterPB6

end StableAdams.SectionedFibrationClassification
