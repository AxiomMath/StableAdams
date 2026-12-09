module

public import StableAdams.AlgebraicTopology.SimplicialModule.MappingSpace.HornRestrictionOnVertices
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Cylinder
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialModule.MappingSpace.HornModuleContractible
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Anodyne
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The horn restriction is degreewise surjective

**`hornRes_surjective`**: if `H_{n+1}(N N) = 0`, then `hornRes N n : hornMod N (n+1) ⟶ relMod N n`
is surjective in every simplicial degree.

Given an `r`-simplex `b` of `relMod N n`, its restriction to the vertex `0` of `Δ[r]` extends over
the horn (`hornRes_surjective_zero`) to `e₀`. On the anodyne subcomplex
`A = (Δ[r] ⊗ Λ[1,0]) ⊗ Δ[n+2] ∪ (Δ[r] ⊗ Δ[1]) ⊗ ∂Δ[n+2]` the family
`((γ, τ), α) ↦ b(contr(γ, τ), α - 1)` if `α` misses `0`, and `e₀(pt, α)` otherwise (`wFun`), is
natural (`contr` contracts `Δ[r]` to its vertex `0` at time `0`). It extends to all of
`(Δ[r] ⊗ Δ[1]) ⊗ Δ[n+2]` since `U N` is a Kan complex, and its value at time `1` is the
required horn-relative extension of `b`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.StageTwo

open StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.BKCompleteness
  StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence SSet
  StableAdams.GammaSpaceHomotopyTheory.KanQuillen

/-! ### Simplicial operators -/

/-- `k ↦ α(k) - 1` for `α` missing `0`. -/
def predHom {m : SimplexCategory} {p : ℕ} (α : m ⟶ ⦋p + 1⦌) (h : ∀ k, α.toOrderHom k ≠ 0) :
    m ⟶ ⦋p⦌ :=
  SimplexCategory.Hom.mk ⟨fun k => (α.toOrderHom k).pred (h k), fun a b hab => by
    rw [Fin.pred_le_pred_iff]; exact α.toOrderHom.monotone hab⟩

lemma predHom_comp_δ {m : SimplexCategory} {p : ℕ} (α : m ⟶ ⦋p + 1⦌)
    (h : ∀ k, α.toOrderHom k ≠ 0) : predHom α h ≫ SimplexCategory.δ 0 = α := by
  ext k : 3
  change (0 : Fin (p + 2)).succAbove ((α.toOrderHom k).pred (h k)) = α.toOrderHom k
  rw [Fin.succAbove_zero, Fin.succ_pred]

lemma predHom_δ {m : SimplexCategory} {p : ℕ} (β : m ⟶ ⦋p⦌)
    (h : ∀ k, (β ≫ SimplexCategory.δ 0).toOrderHom k ≠ 0) :
    predHom (β ≫ SimplexCategory.δ 0) h = β := by
  ext k : 3
  change ((0 : Fin (p + 2)).succAbove (β.toOrderHom k)).pred (h k) = β.toOrderHom k
  simp only [Fin.succAbove_zero, Fin.pred_succ]

/-- The contraction `k ↦ 0 if τ k = 0, else γ k`. -/
def contrFun {m : SimplexCategory} {p : ℕ} (γ : m ⟶ ⦋p⦌) (τ : m ⟶ ⦋1⦌) : m ⟶ ⦋p⦌ :=
  SimplexCategory.Hom.mk ⟨fun k => if τ.toOrderHom k = 0 then 0 else γ.toOrderHom k,
    fun a b h => by
      dsimp only
      split_ifs with ha hb hb
      · exact le_rfl
      · exact Fin.zero_le _
      · exfalso
        have := τ.toOrderHom.monotone h
        rw [hb] at this
        exact ha (le_antisymm this (Fin.zero_le _))
      · exact γ.toOrderHom.monotone h⟩

/-- **The contraction** `Δ[p] ⊗ Δ[1] ⟶ Δ[p]` onto the vertex `0`. -/
def contrS (p : ℕ) : (Δ[p] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[p] where
  app _ := TypeCat.ofHom fun x => SSet.stdSimplex.objEquiv.symm
    (contrFun (SSet.stdSimplex.objEquiv x.1) (SSet.stdSimplex.objEquiv x.2))
  naturality _ _ _ := rfl

/-! ### Relative families vanish on non-surjective simplices -/

variable {R : Type u} [CommRing R] (N : SimplicialObject (ModuleCat.{u} R))

/-- A family in `relMod N n` vanishes on every simplex of `Δ[n+1]` missing a vertex. -/
theorem rel_vanish (n : ℕ) {r : SimplexCategoryᵒᵖ} (g : (relMod N n).obj r) {m : SimplexCategoryᵒᵖ}
    (y : (SSet.stdSimplex.obj r.unop ⊗ Δ[n + 1]).obj m) (i : Fin (n + 2))
    (hmiss : ∀ k, (SSet.stdSimplex.objEquiv y.2).toOrderHom k ≠ i) : g.1.1 m y = 0 := by
  obtain ⟨θ', hθ⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' _ i hmiss
  have hmem := (mem_faceVanishS N g.1).1 g.2 i trivial
  have h := congrArg (fun h : (mapMod Δ[n] N).obj r => h.1 m (y.1, SSet.stdSimplex.objEquiv.symm θ'))
    hmem
  have hy : y = (SSet.stdSimplex.obj r.unop ◁ SSet.stdSimplex.map (SimplexCategory.δ i)).app m
      (y.1, SSet.stdSimplex.objEquiv.symm θ') := by
    refine Prod.ext rfl ?_
    apply SSet.stdSimplex.objEquiv.injective
    change SSet.stdSimplex.objEquiv y.2 = SSet.stdSimplex.objEquiv
      ((SSet.stdSimplex.{u}.map (SimplexCategory.δ i)).app m (SSet.stdSimplex.objEquiv.symm θ'))
    rw [hθ]
    rfl
  rw [hy]
  exact h

/-! ### The glued family on the anodyne subcomplex -/

variable (n r : ℕ) (b : (relMod N n).obj (op ⦋r⦌)) (e₀ : (hornMod N (n + 1)).obj (op ⦋0⦌))

/-- The glued family on `(Δ[r] ⊗ Δ[1]) ⊗ Δ[n+2]`. -/
def wFun (m : SimplexCategoryᵒᵖ) (x : (((Δ[r] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[n + 2]).obj m) : N.obj m :=
  if h : ∀ k, (SSet.stdSimplex.objEquiv x.2).toOrderHom k ≠ 0 then
    b.1.1 m ((contrS r).app m x.1,
      SSet.stdSimplex.objEquiv.symm (predHom (SSet.stdSimplex.objEquiv x.2) h))
  else e₀.1.1 m (horn0Pt m, x.2)

/-- The glued family vanishes when `α` misses a vertex `i ≠ 0`. -/
lemma wFun_eq_zero (m : SimplexCategoryᵒᵖ) (x : (((Δ[r] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[n + 2]).obj m)
    (i : Fin (n + 3)) (hi : i ≠ 0) (hmiss : ∀ k, (SSet.stdSimplex.objEquiv x.2).toOrderHom k ≠ i) :
    wFun N n r b e₀ m x = 0 := by
  unfold wFun
  split_ifs with h
  · obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hi
    refine rel_vanish N n b _ j fun k hk => hmiss k ?_
    change ((SSet.stdSimplex.objEquiv x.2).toOrderHom k).pred (h k) = j at hk
    rw [← hk, Fin.succ_pred]
  · exact horn_vanish N (n + 1) e₀ _ i hi hmiss

/-! ### Membership in the boundary and in `Λ[1, 0]` -/

omit [CommRing R] in
lemma mem_boundary_of_miss {p : ℕ} {m : SimplexCategoryᵒᵖ} (s : (Δ[p] : SSet.{u}).obj m)
    (i : Fin (p + 1)) (h : ∀ k, (SSet.stdSimplex.objEquiv s).toOrderHom k ≠ i) :
    s ∈ (∂Δ[p] : (Δ[p] : SSet.{u}).Subcomplex).obj m := by
  intro hs
  obtain ⟨k, hk⟩ := hs i
  exact h k hk

omit [CommRing R] in
lemma eq_zero_of_mem_hornOneZero {m : SimplexCategoryᵒᵖ} (s : (Δ[1] : SSet.{u}).obj m)
    (hs : s ∈ (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).obj m) (k) :
    (SSet.stdSimplex.objEquiv s).toOrderHom k = 0 := by
  induction m using Opposite.rec with
  | op m =>
  obtain ⟨d⟩ := m
  obtain ⟨j, hj, hjs⟩ := (mem_horn_iff_notMem_range s 0).1 hs
  have hj1 : j = 1 := by revert hj; fin_cases j <;> simp
  subst hj1
  have : (SSet.stdSimplex.objEquiv s).toOrderHom k ≠ 1 := fun h => hjs ⟨k, h⟩
  revert this
  generalize (SSet.stdSimplex.objEquiv s).toOrderHom k = t
  fin_cases t <;> simp

/-- The anodyne subcomplex `A = (Δ[r] ⊗ Λ[1,0]) ⊗ Δ[n+2] ∪ (Δ[r] ⊗ Δ[1]) ⊗ ∂Δ[n+2]`. -/
abbrev extSub : ((((Δ[r] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[n + 2])).Subcomplex :=
  (endSub (Δ[r] : SSet.{u}) 0).unionProd (∂Δ[n + 2] : (Δ[n + 2] : SSet.{u}).Subcomplex)

lemma anodyne_extSub : anodyneExtensions (extSub n r).ι :=
  anodyneExtensions_unionProd_ι' _ _ (anodyneExtensions_endSub _ 0)

variable (he₀ : ∀ (m : SimplexCategoryᵒᵖ) (β : m.unop ⟶ ⦋n + 1⦌),
  e₀.1.1 m (horn0Pt m, SSet.stdSimplex.objEquiv.symm (β ≫ SimplexCategory.δ 0)) =
    b.1.1 m (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⦋r⦌ 0),
      SSet.stdSimplex.objEquiv.symm β))
include he₀

/-- **Naturality of the glued family on the anodyne subcomplex.** -/
theorem wFun_natural {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m')
    (x : (((Δ[r] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[n + 2]).obj m) (hx : x ∈ (extSub n r).obj m) :
    wFun N n r b e₀ m' ((((Δ[r] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[n + 2]).map θ x) =
      (N.map θ).hom (wFun N n r b e₀ m x) := by
  set α := SSet.stdSimplex.objEquiv x.2 with hα
  have hαθ : SSet.stdSimplex.objEquiv ((((Δ[r] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[n + 2]).map θ x).2 =
      θ.unop ≫ α := rfl
  by_cases hm : ∃ i : Fin (n + 3), i ≠ 0 ∧ ∀ k, α.toOrderHom k ≠ i
  · obtain ⟨i, hi, hk⟩ := hm
    rw [wFun_eq_zero N n r b e₀ m x i hi hk, map_zero]
    exact wFun_eq_zero N n r b e₀ m' _ i hi (fun k => by rw [hαθ]; exact hk _)
  push Not at hm
  by_cases h : ∀ k, α.toOrderHom k ≠ 0
  · have h' : ∀ k, (SSet.stdSimplex.objEquiv
        ((((Δ[r] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[n + 2]).map θ x).2).toOrderHom k ≠ 0 := fun k => by
      rw [hαθ]; exact h _
    unfold wFun
    rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h')]
    have harg : ((contrS r).app m' ((((Δ[r] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[n + 2]).map θ x).1,
        SSet.stdSimplex.objEquiv.symm (predHom _ h')) =
        (SSet.stdSimplex.obj ⦋r⦌ ⊗ Δ[n + 1]).map θ ((contrS r).app m x.1,
          SSet.stdSimplex.objEquiv.symm (predHom _ h)) := rfl
    rw [harg]
    exact b.1.2 θ _
  push Not at h
  -- `α` hits every vertex: surjective, so `x.1 ∈ Δ[r] ⊗ Λ[1,0]`
  have hsurj : Function.Surjective α.toOrderHom := fun j => by
    by_cases hj : j = 0
    · subst hj; exact h
    · exact hm j hj
  have hx1 : x.1 ∈ (endSub (Δ[r] : SSet.{u}) 0).obj m := by
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hx with hb | he
    · exact absurd hsurj hb
    · exact he
  have hτ : ∀ k, (SSet.stdSimplex.objEquiv x.1.2).toOrderHom k = 0 :=
    eq_zero_of_mem_hornOneZero _ ((mem_endSub_iff 0 x.1).1 hx1)
  have hn : e₀.1.1 m' (horn0Pt m', SSet.stdSimplex.objEquiv.symm (θ.unop ≫ α)) =
      (N.map θ).hom (e₀.1.1 m (horn0Pt m, x.2)) :=
    (congrArg (e₀.1.1 m') (Prod.ext (horn0Pt_eq _).symm rfl)).trans (e₀.1.2 θ (horn0Pt m, x.2))
  by_cases h' : ∀ k, (SSet.stdSimplex.objEquiv
      ((((Δ[r] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[n + 2]).map θ x).2).toOrderHom k ≠ 0
  · unfold wFun
    rw [dite_eq_left_of_eq_true (eq_true h'), dite_eq_right_of_eq_false (eq_false (by push Not; exact h)), ← hn]
    have hfac := predHom_comp_δ _ h'
    have he := he₀ m' (predHom _ h')
    rw [hfac] at he
    have he' : e₀.1.1 m' (horn0Pt m', SSet.stdSimplex.objEquiv.symm (θ.unop ≫ α)) =
        b.1.1 m' (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const m'.unop ⦋r⦌ 0),
          SSet.stdSimplex.objEquiv.symm (predHom _ h')) := he
    rw [he']
    refine congrArg (b.1.1 m') (Prod.ext ?_ rfl)
    apply SSet.stdSimplex.objEquiv.injective
    ext k : 3
    change (if (θ.unop ≫ SSet.stdSimplex.objEquiv x.1.2).toOrderHom k = 0 then 0 else _) = _
    have hz : (θ.unop ≫ SSet.stdSimplex.objEquiv x.1.2).toOrderHom k = 0 := hτ _
    rw [ite_eq_left_of_eq_true _ _ (eq_true hz)]
    rfl
  · unfold wFun
    rw [dite_eq_right_of_eq_false (eq_false h'), dite_eq_right_of_eq_false (eq_false (by push Not; exact h)), ← hn]
    rfl

omit he₀ in
lemma hornRes_eq_of (b' : (relMod N n).obj (op ⦋0⦌))
    (hb' : b' = ((relMod N n).map (SimplexCategory.const ⦋0⦌ ⦋r⦌ 0).op).hom b)
    (he : ((hornRes N n).app (op ⦋0⦌)).hom e₀ = b') (m : SimplexCategoryᵒᵖ)
    (β : m.unop ⟶ ⦋n + 1⦌) :
    e₀.1.1 m (horn0Pt m, SSet.stdSimplex.objEquiv.symm (β ≫ SimplexCategory.δ 0)) =
      b.1.1 m (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⦋r⦌ 0),
        SSet.stdSimplex.objEquiv.symm β) := by
  subst hb'
  have h := congrArg (fun z : (relMod N n).obj (op ⦋0⦌) => z.1.1 m
    (horn0Pt m, SSet.stdSimplex.objEquiv.symm β)) he
  refine h.trans (congrArg (b.1.1 m) (Prod.ext ?_ rfl))
  apply SSet.stdSimplex.objEquiv.injective
  rfl

end StableAdams.ArithmeticFractureSquare.BKCompleteness.StageTwo

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.StageTwo

open StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.BKCompleteness
  StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence SSet
  StableAdams.GammaSpaceHomotopyTheory.KanQuillen

variable {R : Type u} [CommRing R] (N : SimplicialObject (ModuleCat.{u} R))

/-- **The horn restriction is degreewise surjective** when `H_{n+1}(N N) = 0`. -/
theorem hornRes_surjective (n : ℕ) (hN : Subsingleton ((moore N).homology (n + 1)))
    (r' : SimplexCategoryᵒᵖ) : Function.Surjective ((hornRes N n).app r').hom := by
  induction r' using Opposite.rec with
  | op r' =>
  obtain ⟨r⟩ := r'
  intro b
  let b0 := ((relMod N n).map (SimplexCategory.const ⦋0⦌ ⦋r⦌ 0).op).hom b
  obtain ⟨e₀, he⟩ := hornRes_surjective_zero N n hN b0
  have he₀ := hornRes_eq_of N n r b e₀ b0 rfl he
  let W : ((extSub n r : (((Δ[r] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[n + 2]).Subcomplex) : SSet.{u}) ⟶
      SimplicialModel.U N :=
    { app := fun m => TypeCat.ofHom fun a => wFun N n r b e₀ m a.1
      naturality := fun m m' θ => by
        ext a
        exact wFun_natural N n r b e₀ he₀ θ a.1 a.2 }
  obtain ⟨G, hG⟩ := exists_ext (anodyne_extSub n r) W
  have hGv : ∀ (m : SimplexCategoryᵒᵖ) (x : (((Δ[r] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[n + 2]).obj m)
      (hx : x ∈ (extSub n r).obj m), G.app m x = wFun N n r b e₀ m x := fun m x hx =>
    congrArg (fun f => f.app m ⟨x, hx⟩) hG
  -- the family at time `1`
  let F : (mapMod Δ[n + 1 + 1] N).obj (op ⦋r⦌) :=
    ⟨fun m y => G.app m ((y.1, cst m 1), y.2), fun m m' θ y => by
      change G.app m' (((SSet.stdSimplex.obj ⦋r⦌).map θ y.1, cst m' 1), (Δ[n + 2] : SSet.{u}).map θ y.2)
        = _
      rw [← map_cst θ 1]
      exact congrArg (fun f => f ((y.1, cst m 1), y.2)) (G.naturality θ)⟩
  have hF : F ∈
      faceVanishS N (n + 1) (fun i => i ≠ 0) (op ⦋r⦌) := by
    rw [mem_faceVanishS]
    intro i hi
    apply Subtype.ext
    funext m y
    change G.app m ((y.1, cst m 1), (SSet.stdSimplex.map (SimplexCategory.δ i)).app m y.2) = 0
    have hmiss : ∀ k, (SSet.stdSimplex.objEquiv
        ((SSet.stdSimplex.{u}.map (SimplexCategory.δ i)).app m y.2)).toOrderHom k ≠ i :=
      fun k => Fin.succAbove_ne _ _
    exact (hGv m _ ((Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inl (mem_boundary_of_miss _ i hmiss)))).trans (wFun_eq_zero N n r b e₀ m _ i hi hmiss)
  refine ⟨⟨F, hF⟩, ?_⟩
  apply Subtype.ext
  change ((faceRes N (n + 1) 0).app (op ⦋r⦌)).hom F = b.1
  apply Subtype.ext
  funext m y
  change G.app m ((y.1, cst m 1), (SSet.stdSimplex.map (SimplexCategory.δ 0)).app m y.2) = b.1.1 m y
  have hmiss : ∀ k, (SSet.stdSimplex.objEquiv
      ((SSet.stdSimplex.{u}.map (SimplexCategory.δ 0)).app m y.2)).toOrderHom k ≠ 0 :=
    fun k => by
      change (0 : Fin (n + 3)).succAbove ((SSet.stdSimplex.objEquiv y.2).toOrderHom k) ≠ 0
      exact Fin.succAbove_ne _ _
  refine (hGv m _ ((Subcomplex.mem_unionProd_iff _ _ _).2
    (Or.inl (mem_boundary_of_miss _ 0 hmiss)))).trans ?_
  unfold wFun
  rw [dite_eq_left_of_eq_true (eq_true hmiss)]
  refine congrArg (b.1.1 m) (Prod.ext ?_ ?_)
  · apply SSet.stdSimplex.objEquiv.injective
    ext k : 3
    change (if (SSet.stdSimplex.objEquiv (cst.{u} m 1)).toOrderHom k = 0 then 0 else _) = _
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by
      rw [Equiv.apply_symm_apply]; exact one_ne_zero))]
    rfl
  · apply SSet.stdSimplex.objEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact predHom_δ _ hmiss

end StableAdams.ArithmeticFractureSquare.BKCompleteness.StageTwo
