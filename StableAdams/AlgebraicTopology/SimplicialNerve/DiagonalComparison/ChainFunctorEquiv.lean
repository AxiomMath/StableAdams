module

public import StableAdams.AlgebraicTopology.SimplicialNerve.DiagonalComparison.ChainFunctor
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialNerve.DiagonalComparison.FreeChainEnrichedFunctor

@[expose] public section

/-!
# `D(C)_n ≅ Fun_sSet(F[n], C)`

An enriched functor `G : F[n] → C` is determined by its objects and its values on the generating
`n`-simplices of the single-gap homs: every tuple is a concatenation of single-gap tuples, and a
single-gap tuple is a restriction of the generator. Hence `Φ` is a bijection with inverse `Ψ`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening Limits

namespace StableAdams.SectionedFibrationClassification

namespace FreeChain

universe v u

open SSet Binerve

variable {O : Type u} [EnrichedCategory SSet.{v} O] {n : ℕ}

/-- The object `x` of `F[n]`. -/
abbrev fc (x : Fin (n + 1)) : FC.{v} n := ULift.up x

/-- The constant tuple of identity simplices on `(i, j]`. -/
def constT (i j : Fin (n + 1)) (h : i ≤ j) : HomT.{v} i j (Opposite.op ⦋n⦌) :=
  ⟨fun _ => stdSimplex.objEquiv.symm (𝟙 ⦋n⦌), h⟩

/-- The generating tuple of the single gap `(r, r + 1]`: the identity simplex. -/
abbrev genT (r : Fin n) : HomT.{v} r.castSucc r.succ (Opposite.op ⦋n⦌) :=
  constT r.castSucc r.succ (Fin.castSucc_lt_succ).le

lemma G_map_concat (G : EnrichedFunctor SSet.{v} (FC.{v} n) O) {i k j : FC.{v} n} {U : SimplexCategoryᵒᵖ}
    (f : HomT.{v} i.down k.down U) (g : HomT.{v} k.down j.down U) :
    (G.map i j).app U (concat f g) =
      (eComp SSet.{v} (G.obj i) (G.obj k) (G.obj j)).app U ((G.map i k).app U f, (G.map k j).app U g) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (G.map_comp i k j) U)
    ((f, g) : (hom.{v} i.down k.down ⊗ hom.{v} k.down j.down : SSet.{v}).obj U)

lemma constT_concat (i k j : Fin (n + 1)) (h₁ : i ≤ k) (h₂ : k ≤ j) :
    constT.{v} i j (h₁.trans h₂) = concat (constT i k h₁) (constT k j h₂) := by
  refine homT_ext fun r => ?_
  by_cases h : r.1 ≤ k
  · rw [concat_left _ _ _ h]; rfl
  · rw [concat_right _ _ _ h]; rfl

/-- **`Ψ(G)`**: the chain of generator values of an enriched functor. -/
abbrev psi (G : EnrichedFunctor SSet.{v} (FC.{v} n) O) : ComposableArrows (Lvl O n) n where
  obj k := ⟨G.obj (fc k)⟩
  map {k l} f := (G.map (fc k) (fc l)).app (Opposite.op ⦋n⦌) (constT k l (leOfHom f))
  map_id k := by
    have ht : constT.{v} k k (leOfHom (𝟙 k)) = (ident.{v} k).app _ PUnit.unit :=
      homT_ext fun r => absurd (lt_of_lt_of_le r.2.1 r.2.2) (lt_irrefl _)
    rw [ht]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (G.map_id (fc k)) (Opposite.op ⦋n⦌)) PUnit.unit
  map_comp {k l m} f g := by
    rw [show leOfHom (f ≫ g) = (leOfHom f).trans (leOfHom g) from rfl, constT_concat k l m (leOfHom f) (leOfHom g)]
    exact G_map_concat G (i := fc k) (k := fc l) (j := fc m) _ _

lemma extT_genT (r : Fin n) : extT (genT.{v} r) r = stdSimplex.objEquiv.symm (𝟙 ⦋n⦌) :=
  extT_of _ r ⟨Fin.castSucc_lt_succ, le_rfl⟩

/-! ### Restriction of tuples -/

/-- The left part of a tuple. -/
def resL {i j : Fin (n + 1)} {U : SimplexCategoryᵒᵖ} (t : HomT.{v} i j U) (k : Fin (n + 1)) (hik : i ≤ k)
    (hkj : k ≤ j) : HomT.{v} i k U :=
  ⟨fun r => t.1 ⟨r.1, r.2.1, r.2.2.trans hkj⟩, hik⟩

/-- The right part of a tuple. -/
def resR {i j : Fin (n + 1)} {U : SimplexCategoryᵒᵖ} (t : HomT.{v} i j U) (k : Fin (n + 1)) (hik : i ≤ k)
    (hkj : k ≤ j) : HomT.{v} k j U :=
  ⟨fun r => t.1 ⟨r.1, lt_of_le_of_lt hik r.2.1, r.2.2⟩, hkj⟩

lemma concat_res {i j : Fin (n + 1)} {U : SimplexCategoryᵒᵖ} (t : HomT.{v} i j U) (k : Fin (n + 1)) (hik : i ≤ k)
    (hkj : k ≤ j) : concat (resL t k hik hkj) (resR t k hik hkj) = t := by
  refine homT_ext fun r => ?_
  by_cases h : r.1 ≤ k
  · rw [concat_left _ _ _ h]; rfl
  · rw [concat_right _ _ _ h]; rfl

/-- A single-gap tuple is the restriction of the generator. -/
lemma single_eq (r : Fin n) {p : ℕ} (t : HomT.{v} r.castSucc r.succ (Opposite.op ⦋p⦌)) :
    t = (hom.{v} r.castSucc r.succ).map (stdSimplex.objEquiv (t.1 ⟨r.succ, Fin.castSucc_lt_succ, le_rfl⟩)).op
      (genT r) := by
  refine homT_ext fun s => ?_
  have hs : s = ⟨r.succ, Fin.castSucc_lt_succ, le_rfl⟩ := Subtype.ext (le_antisymm s.2.2 (Fin.castSucc_lt_iff_succ_le.1 s.2.1))
  subst hs
  change _ = (Δ[n] : SSet.{v}).map _ (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))
  rw [stdSimplex.map_objEquiv_symm]
  change _ = stdSimplex.objEquiv.symm (stdSimplex.objEquiv _ ≫ 𝟙 ⦋n⦌)
  rw [Category.comp_id, Equiv.symm_apply_apply]

/-- **An enriched functor is computed by its generators**: `G = Φ(Ψ(G))` on every tuple. -/
lemma G_map_eq (G : EnrichedFunctor SSet.{v} (FC.{v} n) O) {p : ℕ} (i : Fin (n + 1)) :
    ∀ (d : ℕ) (j : Fin (n + 1)) (hj : j.val = i.val + d) (t : HomT.{v} i j (Opposite.op ⦋p⦌)),
      (G.map (fc i) (fc j)).app _ t = phiApp (psi G) t
  | 0, j, hj, t => by
    have hij : i = j := Fin.ext (by simp [hj])
    subst hij
    have ht : t = (ident.{v} i).app _ PUnit.unit :=
      homT_ext fun r => absurd (lt_of_lt_of_le r.2.1 r.2.2) (lt_irrefl _)
    subst ht
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app (G.map_id (fc i)) (Opposite.op ⦋p⦌)) PUnit.unit
    refine e.trans ?_
    exact (CategoryTheory.Functor.map_id (chain (psi G) _) _).symm
  | d + 1, j, hj, t => by
    obtain ⟨jv, hjv⟩ := j
    change jv = i.val + d + 1 at hj
    subst hj
    let r : Fin n := ⟨i.val + d, by omega⟩
    have hik : i ≤ r.castSucc := by change i.val ≤ i.val + d; omega
    have hkj : r.castSucc ≤ r.succ := (Fin.castSucc_lt_succ).le
    change HomT.{v} i r.succ _ at t
    change (G.map (fc i) (fc r.succ)).app _ t = phiApp (psi G) t
    have hs := single_eq (n := n) r (resR t r.castSucc hik hkj)
    have hnat := ConcreteCategory.congr_hom ((G.map (fc r.castSucc) (fc r.succ)).naturality
      (stdSimplex.objEquiv ((resR t r.castSucc hik hkj).1 ⟨r.succ, Fin.castSucc_lt_succ, le_rfl⟩)).op) (genT r)
    have hsingle : (G.map (fc r.castSucc) (fc r.succ)).app _ (resR t r.castSucc hik hkj) =
        (EnrichedCategory.Hom (V := SSet.{v}) (G.obj (fc r.castSucc)) (G.obj (fc r.succ))).map
          (stdSimplex.objEquiv ((resR t r.castSucc hik hkj).1 ⟨r.succ, Fin.castSucc_lt_succ, le_rfl⟩)).op
          ((G.map (fc r.castSucc) (fc r.succ)).app _ (genT r)) := by
      conv_lhs => rw [hs]
      exact hnat
    have h1 : (G.map (fc i) (fc r.succ)).app _ t =
        (eComp SSet.{v} (G.obj (fc i)) (G.obj (fc r.castSucc)) (G.obj (fc r.succ))).app _
          (phiApp (psi G) (resL t r.castSucc hik hkj),
            (EnrichedCategory.Hom (V := SSet.{v}) (G.obj (fc r.castSucc)) (G.obj (fc r.succ))).map
              (stdSimplex.objEquiv ((resR t r.castSucc hik hkj).1 ⟨r.succ, Fin.castSucc_lt_succ, le_rfl⟩)).op
              ((G.map (fc r.castSucc) (fc r.succ)).app _ (genT r))) := by
      conv_lhs => rw [← concat_res t r.castSucc hik hkj]
      rw [G_map_concat G (i := fc i) (k := fc r.castSucc) (j := fc r.succ), G_map_eq G i d r.castSucc rfl, hsingle]
    refine h1.trans ?_
    -- the chain side
    unfold phiApp
    change _ = (chain (psi G) t).map (homOfLE hik ≫ homOfLE hkj)
    rw [CategoryTheory.Functor.map_comp]
    have hL : (chain (psi G) t).map (homOfLE hik) = (chain (psi G) (resL t r.castSucc hik hkj)).map (homOfLE hik) := by
      refine mk_map_congr _ _ _ _ _ _ fun r' h1 h2 => ?_
      have h0 : i < r'.succ := lt_of_le_of_lt h1 r'.castSucc_lt_succ
      rw [extT_of _ r' ⟨h0, h2.trans hkj⟩, extT_of _ r' ⟨h0, h2⟩]
      rfl
    have hR : (chain (psi G) t).map (homOfLE hkj) = resA (psi G) (t.1 ⟨r.succ, lt_of_le_of_lt hik Fin.castSucc_lt_succ, le_rfl⟩) r := by
      change (chain (psi G) t).map' r.val (r.val + 1) (by omega) r.isLt = _
      unfold chain
      rw [ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ r.val r.isLt]
      change resA (psi G) (extT t r) r = _
      rw [extT_of _ r ⟨lt_of_le_of_lt hik Fin.castSucc_lt_succ, le_rfl⟩]
    rw [hL, hR]
    rfl

/-- **`ΦΨ = id`.** -/
theorem phi_psi (G : EnrichedFunctor SSet.{v} (FC.{v} n) O) : phi (psi G) = G := by
  refine EnrichedFunctor.ext SSet.{v} (fun _ => rfl) fun a b => ?_
  change (phi (psi G)).map a b ≫ 𝟙 _ = _
  rw [Category.comp_id]
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun t => ?_)
  obtain ⟨⟨p⟩⟩ := U
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  by_cases hab : a ≤ b
  · obtain ⟨d, hd⟩ : ∃ d, b.val = a.val + d := ⟨b.val - a.val, by have : a.val ≤ b.val := hab; omega⟩
    exact (G_map_eq G a d b hd t).symm
  · exact absurd t.2 hab

end FreeChain

end StableAdams.SectionedFibrationClassification
