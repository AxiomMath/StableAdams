module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.WithBase
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.Pullback
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rigid maps into a rigid hypercovering with prescribed base

For a locally noetherian `X`, a rigid cover `B` of `X`, a map `g : Z ⟶ X` and a pointed rigid
hypercovering `T` of `Z`, every rigid cover map `T.A₀ ⟶ B` over `g` extends to a rigid map over `g`
from `T` to `RigidWithBase.withBase B` (`RigidHypercover.exists_mapOver_withBase`). This
generalizes `exists_mapOver_canonical`: the higher stages of `withBase B` are canonical, so only the
degree-`0` cover map has to be supplied.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial
open StableAdams.EtaleHomotopyType.TruncMatching StableAdams.EtaleHomotopyType.RigidStep StableAdams.EtaleHomotopyType.RigidInto

namespace StableAdams.EtaleHomotopyType

variable {Ω : Type u} [Field Ω] {X Z : Scheme.{u}} [IsLocallyNoetherian X] {g : Z ⟶ X}
  {T : RigidHypercover Ω Z} (hT : T.Pointed) (B : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω X)
  (hB₀ : StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver g T.A₀ B)

namespace RigidWithBaseTerminal

open RigidWithBase

/-- The co-stages into the tower of `withBase B`. -/
def cseq : (n : ℕ) → CoStage g T (seq B n).S :=
  Nat.rec (motive := fun n => CoStage g T (seq B n).S) (RigidPullbackHyper.base₀G B hB₀)
    fun n C =>
      haveI := isLocallyNoetherian_M (seq B n).S
      C.next (canLC (seq B n).S) (seq B n).hS hT (homOverCanonical _ _)

/-- The maps of truncations into `withBase B`. -/
def cχ (n : ℕ) : (SimplicialObject.truncation n).obj (Tg g T) ⟶
    (SimplicialObject.truncation n).obj (K B) :=
  (cseq hT B hB₀ n).χ ≫ eqToHom (pK B n)

lemma cχ_coherent (n : ℕ) :
    (SimplicialObject.Truncated.trunc (Over X) (n + 1) n (by omega)).map (cχ hT B hB₀ (n + 1)) =
      cχ hT B hB₀ n := by
  rw [cχ, cχ, Functor.map_comp, eqToHom_map]
  erw [trunc_χnext _ _ _ hT]
  erw [Category.assoc, eqToHom_trans]
  rfl

lemma cχ_marks (j : ℕ) (t : Spec (.of Ω) ⟶ (T.W.obj (op ⦋j⦌)).left) (ht : (T.decomp j).IsMark t) :
    ((withBase B).decomp j).IsMark (t ≫ ((cχ hT B hB₀ j).app (op ⟨⦋j⦌, le_rfl⟩)).left) := by
  rw [withBase_decomp]
  change ((sK B j).decomp j le_rfl).IsMark _
  unfold sK
  refine (Stage.isMark_transport (pK B j) (seq B j).S j le_rfl _).2 ?_
  have key : ∀ {A A' : Scheme.{u}} (a : A = A') (b : A' = A), eqToHom a ≫ eqToHom b = 𝟙 A :=
    fun a b => by subst a; simp
  rw [cχ, NatTrans.comp_app, eqToHom_app]
  simp only [Over.comp_left, Over.eqToHom_left]
  erw [Category.assoc, Category.assoc, key, Category.comp_id]
  exact (cseq hT B hB₀ j).marks j le_rfl t ht

end RigidWithBaseTerminal

include hT hB₀ in
/-- **Rigid maps into `withBase B`** over `g` from a pointed `T`, given a cover map `T.A₀ ⟶ B`. -/
theorem RigidHypercover.exists_mapOver_withBase :
    Nonempty (RigidHypercover.MapOver g T (RigidWithBase.withBase B)) :=
  ⟨RigidHypercover.MapOver.ofTower (RigidWithBaseTerminal.cχ hT B hB₀)
    (RigidWithBaseTerminal.cχ_coherent hT B hB₀) (RigidWithBaseTerminal.cχ_marks hT B hB₀)⟩

end StableAdams.EtaleHomotopyType
