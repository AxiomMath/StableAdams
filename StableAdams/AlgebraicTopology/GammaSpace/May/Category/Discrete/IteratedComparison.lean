module

public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.Discrete.Basic
public import StableAdams.CategoryTheory.Monoidal.Permutative.SeparatingShuffle
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.GammaSpace.May.Category.Discrete.StandardObject

@[expose] public section

/-!
# May objects from singleton coordinates

For a May object `a` of a strict permutative category, splitting off the first singleton in increasing
order gives the arrows `γ_A : a_A ⟶ ⊗_{t ∈ A} a_{t}`, a composite of comparison arrows. They form a
May arrow `a ⟶ std (a_{·})`: the split of `A ∪ C` into the ordered blocks `A`, `C` is the comparison
`i_{A,C}` followed by `γ_A ⊗ γ_C`. The proof uses associativity to split off singletons and the
symmetry equation to reorder them.
-/

universe u

open Classical

namespace StableAdams.AlgebraicPermutativeCategories

open StrictPermCat

variable {𝒜 : StrictPermCat.{u}} {n : ℕ}

namespace MayOb

variable (a : MayOb 𝒜 n)

/-- The comparison arrow, totalized: the identity of the unit for overlapping subsets. -/
noncomputable def ii (S T : Finset (Fin n)) : 𝒜.Mor := if h : Disjoint S T then a.i S T h else 𝒜.ident 𝒜.unit

variable {a}

lemma ii_eq {S T : Finset (Fin n)} (h : Disjoint S T) : a.ii S T = a.i S T h := dite_eq_left_of_eq_true (eq_true h)

lemma src_ii {S T : Finset (Fin n)} (h : Disjoint S T) : 𝒜.src (a.ii S T) = a.a (S ∪ T) := by
  rw [ii_eq h, a.src_i]

lemma tgt_ii {S T : Finset (Fin n)} (h : Disjoint S T) : 𝒜.tgt (a.ii S T) = 𝒜.tensorOb (a.a S) (a.a T) := by
  rw [ii_eq h, a.tgt_i]

lemma iso_ii {S T : Finset (Fin n)} (h : Disjoint S T) : 𝒜.IsIsoMor (a.ii S T) := by
  rw [ii_eq h]; exact a.iso_i S T h

lemma ii_empty_right (S : Finset (Fin n)) : a.ii S ∅ = 𝒜.ident (a.a S) := by
  rw [ii_eq (Finset.disjoint_empty_right S), a.i_empty_right]

lemma coh_ii {R S T : Finset (Fin n)} (hRS : Disjoint R S) (hRT : Disjoint R T) (hST : Disjoint S T) :
    𝒜.cmp (a.ii (R ∪ S) T) (𝒜.tensorMor (a.ii R S) (𝒜.ident (a.a T))) =
      𝒜.cmp (a.ii R (S ∪ T)) (𝒜.tensorMor (𝒜.ident (a.a R)) (a.ii S T)) := by
  rw [ii_eq hRS, ii_eq hST, ii_eq (Finset.disjoint_union_left.mpr ⟨hRT, hST⟩),
    ii_eq (Finset.disjoint_union_right.mpr ⟨hRS, hRT⟩), cmp_eq, cmp_eq]
  exact a.coh R S T hRS hRT hST

lemma symm_ii {S T : Finset (Fin n)} (h : Disjoint S T) :
    𝒜.cmp (a.ii S T) (𝒜.sym (a.a S) (a.a T)) = a.ii T S := by
  rw [ii_eq h, ii_eq h.symm, cmp_eq]; exact a.symm_i S T h

variable (a)

/-- The singleton objects `a_{t}`. -/
abbrev sing : Fin n → 𝒜.Ob := fun t => a.a {t}

/-- Splitting off singletons along a list: `γ(t :: L) = i_{t,L} (1 ⊗ γ L)`. -/
noncomputable def γL : List (Fin n) → 𝒜.Mor
  | [] => 𝒜.ident 𝒜.unit
  | t :: L => 𝒜.cmp (a.ii {t} L.toFinset) (𝒜.tensorMor (𝒜.ident (a.a {t})) (γL L))

@[simp] lemma γL_nil : a.γL [] = 𝒜.ident 𝒜.unit := rfl

lemma γL_cons (t : Fin n) (L : List (Fin n)) :
    a.γL (t :: L) = 𝒜.cmp (a.ii {t} L.toFinset) (𝒜.tensorMor (𝒜.ident (a.a {t})) (a.γL L)) := rfl

lemma disjoint_cons {t : Fin n} {L : List (Fin n)} (h : (t :: L).Nodup) : Disjoint {t} L.toFinset :=
  Finset.disjoint_singleton_left.mpr (by simpa using (List.nodup_cons.mp h).1)

lemma src_tgt_γL : ∀ L : List (Fin n), L.Nodup →
    𝒜.src (a.γL L) = a.a L.toFinset ∧ 𝒜.tgt (a.γL L) = wT a.sing L ∧ 𝒜.IsIsoMor (a.γL L)
  | [], _ => ⟨by rw [γL_nil, 𝒜.src_ident, List.toFinset_nil, a.a_empty], 𝒜.tgt_ident _, isIso_ident _⟩
  | t :: L, h => by
    obtain ⟨h1, h2, h3⟩ := src_tgt_γL L (List.nodup_cons.mp h).2
    have d := disjoint_cons h
    have c : 𝒜.tgt (a.ii {t} L.toFinset) = 𝒜.src (𝒜.tensorMor (𝒜.ident (a.a {t})) (a.γL L)) := by
      rw [tgt_ii d, 𝒜.src_tensor, 𝒜.src_ident, h1]
    refine ⟨?_, ?_, ?_⟩
    · rw [γL_cons, src_cmp c, src_ii d, List.toFinset_cons, Finset.insert_eq]
    · rw [γL_cons, tgt_cmp c, 𝒜.tgt_tensor, 𝒜.tgt_ident, h2]; rfl
    · rw [γL_cons]
      exact (isIso_cmp (iso_ii d) (isIso_tensor (isIso_ident _) h3).1 c).1

/-- Object equalities for the splitting arrows. -/
syntax "obg" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| obg [$ts,*]) => `(tactic| simp (disch := first | assumption | obg [$ts,*]) only
      [StrictPermCat.src_tensor, StrictPermCat.tgt_tensor, StrictPermCat.src_sym, StrictPermCat.tgt_sym,
      ArrowCatP.src_ident, ArrowCatP.tgt_ident, StrictPermCat.tensorOb_assoc, StrictPermCat.src_cmp,
      StrictPermCat.tgt_cmp, StrictPermCat.src_sh, StrictPermCat.tgt_sh, StrictPermCat.wT_cons,
      MayOb.src_ii, MayOb.tgt_ii, $ts,*])

/-- The splitting arrows are natural for the block shuffles. -/
theorem γL_sh (p : Fin n → Bool) : ∀ L : List (Fin n), L.Nodup →
    𝒜.cmp (a.ii (L.filter p).toFinset (L.filter fun u => !p u).toFinset)
        (𝒜.tensorMor (a.γL (L.filter p)) (a.γL (L.filter fun u => !p u))) =
      𝒜.cmp (a.γL L) (sh a.sing p L)
  | [], _ => by
    simp only [List.filter_nil, List.toFinset_nil, γL_nil, sh]
    rw [ii_empty_right, a.a_empty, tensor_ident_ident, 𝒜.unit_tensorOb]
  | t :: L, hL => by
    have hL' := (List.nodup_cons.mp hL).2
    have ih := γL_sh p L hL'
    have htL := (List.nodup_cons.mp hL).1
    set F := L.filter p with hFdef
    set N := L.filter fun u => !p u with hNdef
    have hF : F.Nodup := hL'.filter _
    have hN : N.Nodup := hL'.filter _
    obtain ⟨sF, tF, iF⟩ := a.src_tgt_γL F hF
    obtain ⟨sN, tN, iN⟩ := a.src_tgt_γL N hN
    obtain ⟨sL, tL, iL⟩ := a.src_tgt_γL L hL'
    have hFN : F.toFinset ∪ N.toFinset = L.toFinset := by
      ext u; simp only [hFdef, hNdef, Finset.mem_union, List.mem_toFinset, List.mem_filter]
      cases p u <;> simp
    have d3 : Disjoint F.toFinset N.toFinset := by
      rw [Finset.disjoint_left]; intro u hu hu'
      simp only [hFdef, hNdef, List.mem_toFinset, List.mem_filter] at hu hu'
      rw [hu.2] at hu'; exact absurd hu'.2 (by decide)
    have d4 : Disjoint {t} L.toFinset := disjoint_cons hL
    have d1 : Disjoint {t} F.toFinset := d4.mono_right (by rw [← hFN]; exact Finset.subset_union_left)
    have d2 : Disjoint {t} N.toFinset := d4.mono_right (by rw [← hFN]; exact Finset.subset_union_right)
    have d5 : Disjoint ({t} ∪ F.toFinset) N.toFinset := Finset.disjoint_union_left.mpr ⟨d2, d3⟩
    have d6 : Disjoint {t} (F.toFinset ∪ N.toFinset) := Finset.disjoint_union_right.mpr ⟨d1, d2⟩
    have d7 : Disjoint F.toFinset ({t} ∪ N.toFinset) := Finset.disjoint_union_right.mpr ⟨d1.symm, d3⟩
    have d8 : Disjoint (F.toFinset ∪ {t}) N.toFinset := Finset.disjoint_union_left.mpr ⟨d3, d2⟩
    by_cases hp : p t = true
    · rw [List.filter_cons_of_pos (p := p) hp, List.filter_cons_of_neg (p := fun u => !p u) (by simp [hp]),
        sh_cons_pos _ p L hp, γL_cons, γL_cons, List.toFinset_cons, Finset.insert_eq, ← hFdef, ← hNdef]
      have s1 : 𝒜.tensorMor (𝒜.cmp (a.ii {t} F.toFinset) (𝒜.tensorMor (𝒜.ident (a.a {t})) (a.γL F))) (a.γL N) =
          𝒜.cmp (𝒜.tensorMor (a.ii {t} F.toFinset) (𝒜.ident (a.a N.toFinset)))
            (𝒜.tensorMor (𝒜.ident (a.a {t})) (𝒜.tensorMor (a.γL F) (a.γL N))) := by
        rw [← 𝒜.tensorMor_assoc, ← tensor_cmp (by obg [sF, tF, sN, tN, sL, tL, hFdef.symm, hNdef.symm]) (by obg [sF, tF, sN, tN, sL, tL, hFdef.symm, hNdef.symm]), ident_cmp _ sN.symm]
      rw [s1, ← cmp_assoc (by obg [sF, tF, sN, tN, sL, tL, hFdef.symm, hNdef.symm]) (by obg [sF, tF, sN, tN, sL, tL, hFdef.symm, hNdef.symm]), coh_ii d1 d2 d3,
        cmp_assoc (by obg [sF, tF, sN, tN, sL, tL, hFdef.symm, hNdef.symm]) (by obg [sF, tF, sN, tN, sL, tL, hFdef.symm, hNdef.symm]), tensor_ident_cmp _ (by obg [sF, tF, sN, tN, sL, tL, hFdef.symm, hNdef.symm]), ih, hFN,
        ← tensor_ident_cmp _ (by obg [sF, tF, sN, tN, sL, tL, hFdef.symm, hNdef.symm]), ← cmp_assoc (by obg [sF, tF, sN, tN, sL, tL, hFdef.symm, hNdef.symm]) (by obg [sF, tF, sN, tN, sL, tL, hFdef.symm, hNdef.symm])]
    · have hp' : p t = false := by simpa using hp
      rw [List.filter_cons_of_neg (p := p) (by simp [hp']), List.filter_cons_of_pos (p := fun u => !p u) (by simp [hp']),
        sh_cons_neg _ p L hp', γL_cons, γL_cons, List.toFinset_cons, Finset.insert_eq, ← hFdef, ← hNdef]
      have n1 : 𝒜.tensorMor (a.γL F) (𝒜.cmp (a.ii {t} N.toFinset) (𝒜.tensorMor (𝒜.ident (a.a {t})) (a.γL N))) =
          𝒜.cmp (𝒜.tensorMor (𝒜.ident (a.a F.toFinset)) (a.ii {t} N.toFinset))
            (𝒜.tensorMor (a.γL F) (𝒜.tensorMor (𝒜.ident (a.a {t})) (a.γL N))) := by
        rw [← tensor_cmp (by obg [sF, tF, sN, tN, sL, tL, hFdef.symm, hNdef.symm]) (by obg [sF, tF, sN, tN, sL, tL, hFdef.symm, hNdef.symm]), ident_cmp _ sF.symm]
      have n2 : 𝒜.cmp (a.ii F.toFinset ({t} ∪ N.toFinset)) (𝒜.tensorMor (𝒜.ident (a.a F.toFinset)) (a.ii {t} N.toFinset)) =
          𝒜.cmp (𝒜.cmp (a.ii {t} (F.toFinset ∪ N.toFinset)) (𝒜.tensorMor (𝒜.ident (a.a {t})) (a.ii F.toFinset N.toFinset)))
            (𝒜.tensorMor (𝒜.sym (a.a {t}) (a.a F.toFinset)) (𝒜.ident (a.a N.toFinset))) := by
        rw [← coh_ii d1.symm d3 d2, ← symm_ii d1, ← cmp_tensor_ident _ (by obg [sF, tF, sN, tN, sL, tL, hFdef.symm, hNdef.symm]),
          Finset.union_comm F.toFinset {t}, ← cmp_assoc (by obg [sF, tF, sN, tN, sL, tL, hFdef.symm, hNdef.symm]) (by obg [sF, tF, sN, tN, sL, tL, hFdef.symm, hNdef.symm]), coh_ii d1 d2 d3]
      have nat := sym_natural' (𝒜.ident (a.a {t})) (a.γL F)
      rw [𝒜.tgt_ident, 𝒜.src_ident, sF, tF] at nat
      have n3 : 𝒜.cmp (𝒜.tensorMor (𝒜.sym (a.a {t}) (a.a F.toFinset)) (𝒜.ident (a.a N.toFinset)))
            (𝒜.tensorMor (a.γL F) (𝒜.tensorMor (𝒜.ident (a.a {t})) (a.γL N))) =
          𝒜.cmp (𝒜.tensorMor (𝒜.ident (a.a {t})) (𝒜.tensorMor (a.γL F) (a.γL N)))
            (𝒜.tensorMor (𝒜.sym (a.a {t}) (wT a.sing F)) (𝒜.ident (wT a.sing N))) := by
        rw [← 𝒜.tensorMor_assoc, ← tensor_cmp (by obg [sF, tF, sN, tN, sL, tL, hFdef.symm, hNdef.symm]) (by obg [sF, tF, sN, tN, sL, tL, hFdef.symm, hNdef.symm]), ident_cmp _ sN.symm, ← nat]
        conv_lhs => rw [← cmp_ident (a.γL N) tN.symm]
        rw [tensor_cmp (by obg [sF, tF, sN, tN, sL, tL, hFdef.symm, hNdef.symm]) (by obg [sF, tF, sN, tN, sL, tL, hFdef.symm, hNdef.symm]), 𝒜.tensorMor_assoc]
      rw [n1, ← cmp_assoc (by obg [sF, tF, sN, tN, sL, tL, hFdef.symm, hNdef.symm]) (by obg [sF, tF, sN, tN, sL, tL, hFdef.symm, hNdef.symm]), n2,
        cmp_assoc (by obg [sF, tF, sN, tN, sL, tL, hFdef.symm, hNdef.symm]) (by obg [sF, tF, sN, tN, sL, tL, hFdef.symm, hNdef.symm]), n3, ← cmp_assoc (by obg [sF, tF, sN, tN, sL, tL, hFdef.symm, hNdef.symm]) (by obg [sF, tF, sN, tN, sL, tL, hFdef.symm, hNdef.symm]),
        cmp_assoc (f := a.ii {t} (F.toFinset ∪ N.toFinset)) (by obg [sF, tF, sN, tN, sL, tL, hFdef.symm, hNdef.symm]) (by obg [sF, tF, sN, tN, sL, tL, hFdef.symm, hNdef.symm]),
        tensor_ident_cmp _ (by obg [sF, tF, sN, tN, sL, tL, hFdef.symm, hNdef.symm]), ih, hFN, ← tensor_ident_cmp _ (by obg [sF, tF, sN, tN, sL, tL, hFdef.symm, hNdef.symm]),
        ← cmp_assoc (by obg [sF, tF, sN, tN, sL, tL, hFdef.symm, hNdef.symm]) (by obg [sF, tF, sN, tN, sL, tL, hFdef.symm, hNdef.symm]), cmp_assoc (by obg [sF, tF, sN, tN, sL, tL, hFdef.symm, hNdef.symm]) (by obg [sF, tF, sN, tN, sL, tL, hFdef.symm, hNdef.symm]),
        cmp_assoc (by obg [sF, tF, sN, tN, sL, tL, hFdef.symm, hNdef.symm]) (by obg [sF, tF, sN, tN, sL, tL, hFdef.symm, hNdef.symm])]

end MayOb

end StableAdams.AlgebraicPermutativeCategories
