module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RelativeLocalization.CoherentFreePair
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Dwyer–Kan free maps of simplicial categories with a fixed object set

Dwyer–Kan, *Simplicial localizations of categories*, §7.4–7.6: a map `V → B` of simplicial
categories with object set `O` is **free** when in every degree `q` the category `B_q` is free on
a set of generators `M_q ⊔ E_q`, with `V_q` the free subcategory on `M_q`, and the generators are
closed under the degeneracies of `B`. Both `V` and `B` are then free (cofibrant), and `V → B` is a
cofibration (a *strong cofibration*).

* `DKFree U`: this structure for a degreewise marking `U` of a simplicial category `C` (`U_q` the
  arrows of `V_q`), with the objects identified with `O` by a bijection `ob`; the degeneracy
  condition is the *equation of functors* `Φ_q ⋙ φ^* = letterMap ⋙ Φ_k`;
* **`rigFree i hs`**: `𝔖 i : 𝔖L → 𝔖K` is a free map for every monomorphism `i : L ⟶ K` bijective
  on vertices, with objects identified through the vertices of `K` (`rob`, `rob_bijective`);
* `vtxEquiv i hs : L_0 ≃ K_0`: the vertex bijection of such a monomorphism.
-/

open CategoryTheory Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.DwyerKanFreeMap

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.FF
 StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.RE

/-- **A Dwyer–Kan free map** `V → B` with fixed objects, presented by a degreewise marking `U`
(`U_q = V_q ⊆ B_q`) of a simplicial category `C = B`. -/
structure DKFree {C : Type u} [Category.{u} C] [SimplicialCategory C] (U : DegMarking C) where
  /-- the object set -/
  O : Type u
  /-- the objects of `C` indexed by `O` -/
  ob : O → C
  ob_bijective : Function.Bijective ob
  /-- the generators of `V_q` -/
  M : ℕ → O → O → Type u
  /-- the complementary generators of `B_q` -/
  E : ℕ → O → O → Type u
  /-- the free presentation of `B_q` -/
  Φ : ∀ q, Cf (M q) (E q) ⥤ Deg C q
  /-- its inverse -/
  Ψ : ∀ q, Deg C q ⥤ Cf (M q) (E q)
  Φ_obj : ∀ q (v : O), (Φ q).obj (vx v) = toDeg q (ob v)
  ΨΦ : ∀ q, Ψ q ⋙ Φ q = 𝟭 _
  ΦΨ : ∀ q, Φ q ⋙ Ψ q = 𝟭 _
  relΨ : ∀ q, U.U q ≤ (WM (M q) (E q)).inverseImage (Ψ q)
  relΦ : ∀ q, WM (M q) (E q) ≤ (U.U q).inverseImage (Φ q)
  /-- degeneracies on the generators of `V` -/
  dM : ∀ {k q : ℕ} (φ : ⦋k⦌ ⟶ ⦋q⦌), Epi φ → ∀ {a b : O}, M q a b → M k a b
  /-- degeneracies on the complementary generators -/
  dE : ∀ {k q : ℕ} (φ : ⦋k⦌ ⟶ ⦋q⦌), Epi φ → ∀ {a b : O}, E q a b → E k a b
  /-- **the generators are closed under degeneracies** -/
  degen : ∀ {k q : ℕ} (φ : ⦋k⦌ ⟶ ⦋q⦌) (hφ : Epi φ),
    Φ q ⋙ opF φ = letterMap (dM φ hφ) (dE φ hφ) ⋙ Φ k

/-! ### `𝔖 i` is a free map -/

open StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm StableAdams.GammaSpaceHomotopyTheory.RigidificationFreePair

variable {K L : SSet.{u}} (i : L ⟶ K)

/-- The object of `𝔖K` at a vertex. -/
abbrev rob (v : K _⦋0⦌) : RigS K := ForgetEnrichment.of SSet.{u} (Rig.mk v)

lemma rob_bijective : Function.Bijective (rob (K := K)) := by
  refine ⟨fun v w h => ?_, fun x => ⟨(ForgetEnrichment.to SSet.{u} x).as, rfl⟩⟩
  exact congrArg Rig.as h

/-- **`𝔖 i : 𝔖L → 𝔖K` is a Dwyer–Kan free map** for every monomorphism `i` bijective on vertices:
the normal beads in `L` generate `𝔖L_q`, the normal beads not in `L` complete them to a free basis
of `𝔖K_q`, and both families are closed under degeneracies. -/
def rigFree [Mono i] (hs : Function.Surjective (i.app (op ⦋0⦌))) : DKFree (markL i hs) where
  O := K _⦋0⦌
  ob := rob
  ob_bijective := rob_bijective
  M q := Mx i q
  E q := Ex i q
  Φ _ := phiF
  Ψ _ := psiF
  Φ_obj _ _ := rfl
  ΨΦ _ := psiF_phiF
  ΦΨ _ := phiF_psiF
  relΨ _ := psiF_rel
  relΦ _ := phiF_rel
  dM φ hφ := fun m => @mxOp K L i _ _ φ hφ _ _ m
  dE φ hφ := fun e => @exOp K L i _ _ φ hφ _ _ e
  degen φ hφ := @phiF_opF K L i _ _ φ hφ

/-- **The vertex bijection** of a monomorphism surjective on vertices. -/
def vtxEquiv [Mono i] (hs : Function.Surjective (i.app (op ⦋0⦌))) : L _⦋0⦌ ≃ K _⦋0⦌ :=
  Equiv.ofBijective (i.app (op ⦋0⦌))
    ⟨(mono_iff_injective _).1 (inferInstance : Mono (i.app (op ⦋0⦌))), hs⟩

end StableAdams.GammaSpaceHomotopyTheory.DwyerKanFreeMap
