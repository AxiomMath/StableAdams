module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.FoldPair.PairEdge
import StableAdams.AlgebraicTopology.Quasicategory.FullSubcategory.CocartesianFibration
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.PicardGammaSpace
open StableAdams.AlgebraicPermutativeCategories.PicardCore
open StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

universe u

noncomputable section

namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

private theorem full_edge_of_ends {K : SSet.{u}} (P : K _⦋0⦌ → Prop) {a b : K _⦋0⦌}
    (e : K.Edge a b) (ha : P a) (hb : P b) :
    e.edge ∈ (TermFam.full P).obj (op ⦋1⦌) := by
  have h := FullTransport.edge_mem_full P (SSet.yonedaEquiv.symm e.edge)
    (by rw [Equiv.apply_symm_apply, e.src_eq]; exact ha)
    (by rw [Equiv.apply_symm_apply, e.tgt_eq]; exact hb)
  simpa only [Equiv.apply_symm_apply] using h

def retainedCoreEdge {K : SSet.{u}} [K.Quasicategory] (P : K _⦋0⦌ → Prop)
    (a b : (TermFam.full P : SSet.{u}) _⦋0⦌) (e : K.Edge a.val b.val) (he : IsEquivEdge e) :
    (Core.core (TermFam.full P : SSet.{u}) : SSet.{u}).Edge (Core.cv a) (Core.cv b) := by
  let F := (TermFam.full P : SSet.{u})
  let s : F.Edge a b := SSet.Edge.mk
    ⟨e.edge, full_edge_of_ends P e ((TermFam.mem_full_zero_iff _).1 a.property)
      ((TermFam.mem_full_zero_iff _).1 b.property)⟩
    (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)
  have hs : IsEquivEdge s := (Core.isEquivEdge_mk'_iff s).2
    ((FullCore.equivEdge_iff (FullCore.isFull_full P) s.edge).2 ((Core.isEquivEdge_mk'_iff e).1 he))
  exact SSet.Edge.mk ⟨s.edge, Core.edge_mem_core s hs⟩ (Subtype.ext s.src_eq) (Subtype.ext s.tgt_eq)

private abbrev nativePairSSet (p : ℕ) := (specY (WJp p)).obj (CoCart.pt 2)
private abbrev nativePairSupport (p : ℕ) (D U V : CofSp) (v : (nativePairSSet p) _⦋0⦌) :=
  v = lvn p 2 (pairFam D U) ∨ v = lvn p 2 (pairFam D V)

abbrev nativePairFull (p : ℕ) (D U V : CofSp) := TermFam.full (nativePairSupport p D U V)
abbrev nativePairCore (p : ℕ) (D U V : CofSp) : SSet.{1} := Core.core (nativePairFull p D U V : SSet.{1})

def nativePairCoreSrc (p : ℕ) (D U V : CofSp) : (nativePairCore p D U V) _⦋0⦌ :=
  Core.cv ⟨lvn p 2 (pairFam D U), (TermFam.mem_full_zero_iff _).2 (Or.inl rfl)⟩

def nativePairCoreTgt (p : ℕ) (D U V : CofSp) : (nativePairCore p D U V) _⦋0⦌ :=
  Core.cv ⟨lvn p 2 (pairFam D V), (TermFam.mem_full_zero_iff _).2 (Or.inr rfl)⟩

def nativePairCoreEdge (p : ℕ) (D : CofSp) {U V : CofSp} (f : U ⟶ V)
    (hf : WCW (WJp p) f) :
    (nativePairCore p D U V).Edge (nativePairCoreSrc p D U V) (nativePairCoreTgt p D U V) :=
  retainedCoreEdge (nativePairSupport p D U V) _ _ (literalPairEdge p D f)
    (literalPairEdge_isEquiv p D f hf)

abbrev nativePairCoreInclusion (p : ℕ) (D U V : CofSp) :
    nativePairCore p D U V ⟶ nativePairSSet p :=
  (Core.core (nativePairFull p D U V : SSet.{1})).ι ≫ (nativePairFull p D U V).ι

theorem nativePairCore_vertex (p : ℕ) (D U V : CofSp)
    (x : (nativePairCore p D U V) _⦋0⦌) :
    (nativePairCoreInclusion p D U V).app _ x = lvn p 2 (pairFam D U) ∨
      (nativePairCoreInclusion p D U V).app _ x = lvn p 2 (pairFam D V) :=
  (TermFam.mem_full_zero_iff x.val.val).1 x.val.property

theorem nativePairCore_read (p : ℕ) (D : CofSp) {U V : CofSp} (f : U ⟶ V)
    (hf : WCW (WJp p) f) :
    (nativePairCoreInclusion p D U V).app (op ⦋1⦌) (nativePairCoreEdge p D f hf).edge =
      (literalPairEdge p D f).edge := rfl

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
