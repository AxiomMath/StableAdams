module

public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Completion.ParameterSquare
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.SignedWord.HammockDiagram
import Aesop.Main
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Mixed-word completion categories: conventions

For the stipulated simplicial model
category `D : SimplicialModelFunctionComplex.SimplicialModelData M`, `C = M_cf` and a simplicial set `K` (in the
application `K = Δ[q]`), with the cotensor inputs of `SignedWordHammockDiagram.ParamSq`:

* `we_of_tc`, `we_of_tf`: trivial cofibrations and trivial fibrations are weak equivalences;
* `CotensorCompletion X` for a cotensor input `X = (p : V ↠ B, f : A ⊗ K → B)`: bifibrant `D`,
  trivial fibration `u : D → A`, `g : D ⊗ K → V` with `p g = f (u ⊗ 1)`; morphisms are ordinary
  maps of `D` commuting with both legs (`instance : Category`);
* for a simplicial category with a wide subcategory `W` and classes `TF, TC`:
  `Wq s X Y = Z_s(C_q, W_q; X, Y)` (the retained exact-word category, `SignedWordHammockDiagram.SignedWord.Ham`
  for the strict constant marking `W_q`), its marked-only variant `WqMarked`, and the full
  subcategory `Zq X Y ⊆ Wq (-+-) X Y` with left backward arrow a constant trivial fibration and
  right backward arrow a constant trivial cofibration;
* `ZigzagHomotopic`, `IsZigzagInverse`: inverses up to finite zigzags of actual `Δ[1]`
  cylinders, whose directions may alternate.

No model structure on `C_q`, no saturation and no enrichment of the replacement functors are
introduced.
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory Opposite Simplicial
  SimplicialCategory MorphismProperty

universe v u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.MixedConv

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ParamSq

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M]
  {D : SimplicialModelData M} {K : SSet.{v}}

omit [SimplicialCategory M] in
lemma we_of_tc {X Y : M} {f : X ⟶ Y} (hf : trivialCofibrations M f) : weakEquivalences M f :=
  ((mem_trivialCofibrations_iff f).1 hf).2.mem

omit [SimplicialCategory M] in
lemma we_of_tf {X Y : M} {f : X ⟶ Y} (hf : trivialFibrations M f) : weakEquivalences M f :=
  ((mem_trivialFibrations_iff f).1 hf).2.mem

/-! ### Cotensor completions -/

/-- A completion `(D, u : D ↠ A, g : D ⊗ K → V)` of a cotensor input `(p : V ↠ B, f)`. -/
structure CotensorCompletion (X : CotensorInput D K) where
  /-- the completing object -/
  obj : M
  hobj : cfProperty M obj
  /-- the trivial fibration `u : D → A` -/
  u : obj ⟶ X.A
  hu : trivialFibrations M u
  /-- the parameter map `g : D ⊗ K → V` -/
  g : tens D obj K ⟶ X.B'
  w : g ≫ X.p = tensMap D u K ≫ X.f

namespace CotensorCompletion

variable {X : CotensorInput D K}

/-- A morphism of completions: an ordinary map commuting with both legs. -/
@[ext]
structure Hom (E E' : CotensorCompletion X) where
  φ : E.obj ⟶ E'.obj
  hu : φ ≫ E'.u = E.u
  hg : tensMap D φ K ≫ E'.g = E.g

instance : Category (CotensorCompletion X) where
  Hom := Hom
  id E := ⟨𝟙 _, Category.id_comp _, by simp [tensMap]⟩
  comp φ ψ := ⟨φ.φ ≫ ψ.φ, by rw [Category.assoc, ψ.hu, φ.hu],
    by rw [tensMap, D.tensor.map_comp, NatTrans.comp_app, Category.assoc]
       exact (congrArg _ ψ.hg).trans φ.hg⟩

end CotensorCompletion

/-! ### Exact-word categories -/

section Words

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (W TF TC : MorphismProperty C)
  [W.IsMultiplicative] (q : ℕ)

/-- `𝒲_q(s; X, Y) = Z_s(C_q, W_q; X, Y)`: the retained exact-word category for the strict
constant marking `W_q`. -/
abbrev Wq (s : SWord) (X Y : Deg C q) : Type _ := Ham (DegreewiseHammockComparison.Hammock.Wq W q) s X Y

/-- The constant `q`-simplices of the arrows of a class. -/
def constIn (P : MorphismProperty C) : MorphismProperty (Deg C q) :=
  fun X Y g => ∃ f : unDeg X ⟶ unDeg Y, P f ∧ (degF q).map f = g

/-- The marked-only variant: positive columns are also constant ordinary weak maps. -/
def markedOnly (s : SWord) (X Y : Deg C q) : ObjectProperty (Wq W q s X Y) :=
  fun A => ∀ {i j : Vtx s} (e : i ⟶ j), DegreewiseHammockComparison.Hammock.Wq W q (A.G.map e)

/-- `𝒲_q(s; X, Y)` marked-only. -/
abbrev WqMarked (s : SWord) (X Y : Deg C q) : Type _ := (markedOnly W q s X Y).FullSubcategory

/-- The word `- + -`. -/
def mpm : SWord := ⟨3, ![false, true, false]⟩

/-- The left backward column of a `- + -` hammock. -/
def leftBwd {X Y : Deg C q} (A : Wq W q mpm X Y) :
    A.G.obj (⟨0, by decide⟩ : Fin mpm.n).succ ⟶ A.G.obj (⟨0, by decide⟩ : Fin mpm.n).castSucc :=
  A.G.map (bwdGen mpm ⟨0, by decide⟩ rfl)

/-- The right backward column of a `- + -` hammock. -/
def rightBwd {X Y : Deg C q} (A : Wq W q mpm X Y) :
    A.G.obj (⟨2, by decide⟩ : Fin mpm.n).succ ⟶ A.G.obj (⟨2, by decide⟩ : Fin mpm.n).castSucc :=
  A.G.map (bwdGen mpm ⟨2, by decide⟩ rfl)

/-- The roof condition: left backward arrow trivially fibrant, right one trivially cofibrant
(constant simplices). -/
def roofProp (X Y : Deg C q) : ObjectProperty (Wq W q mpm X Y) :=
  fun A => constIn q TF (leftBwd W q A) ∧ constIn q TC (rightBwd W q A)

/-- **`Z_q(X, Y)`**: the full subcategory of `𝒲_q(- + -; X, Y)` of roofs. -/
abbrev Zq (X Y : Deg C q) : Type _ := (roofProp W TF TC q X Y).FullSubcategory

end Words

/-! ### Finite zigzags of simplicial homotopies -/

/-- One actual `Δ[1]` cylinder from `f` to `g`. -/
def Cyl {X Y : SSet.{v}} (f g : X ⟶ Y) : Prop :=
  ∃ H : X ⊗ Δ[1] ⟶ Y, SSet.ι₀ ≫ H = f ∧ SSet.ι₁ ≫ H = g

/-- Joined by finitely many actual `Δ[1]` cylinders whose directions may alternate. -/
def ZigzagHomotopic {X Y : SSet.{v}} (f g : X ⟶ Y) : Prop := Relation.EqvGen Cyl f g

/-- An inverse up to finite zigzags of simplicial homotopies. -/
def IsZigzagInverse {X Y : SSet.{v}} (f : X ⟶ Y) (g : Y ⟶ X) : Prop :=
  ZigzagHomotopic (f ≫ g) (𝟙 X) ∧ ZigzagHomotopic (g ≫ f) (𝟙 Y)

end StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.MixedConv

end
