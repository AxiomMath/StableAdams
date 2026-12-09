module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCover.Simplicial
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Simplicial rigid covers refining a cover in one degree

Let `X_•` be a simplicial scheme with locally Noetherian terms. For a rigid separated cover `A`
of `X_n`, the simplicial rigid cover `R_n A` has as degree-`k` cover the common refinement of the
pullbacks `X(γ)^* A` along all `γ : [n] ⟶ [k]` (finitely many). Its degree-`n` cover refines `A`.
Since maps of rigid covers over a fixed base map are unique, all identities are automatic.

With the degreewise refinement of étale coverings, every jointly surjective étale family of
`X_n`, for any finite set of degrees `n`, is refined in those degrees by a single simplicial rigid
cover. This is the simplicial form of the cofinality of rigid covers among étale coverings.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

open StableAdams.AlgebraicPermutativeCategories

variable {Ω : Type u} [Field Ω]

namespace RigidCover

variable {Y Z : Scheme.{u}} [IsLocallyNoetherian Y]

/-- Every rigid cover maps to the canonical cover, over any base map. -/
noncomputable def toCanonical (f : Z ⟶ Y) (W : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω Z) :
    StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver f W (StableAdams.AlgebraicPermutativeCategories.RigidCover.canonical (Ω := Ω)) where
  a z := StableAdams.AlgebraicPermutativeCategories.RigidCover.compNbhdLift (𝟙 Y) (z ≫ f) (z ≫ f) (Category.comp_id _)
    ((W.nbhd z).p ≫ f) (W.nbhd z).u (by rw [SepEtaleNbhd.fac_assoc])
  w z := by
    rw [← StableAdams.AlgebraicPermutativeCategories.RigidCover.compNbhdι_p, StableAdams.AlgebraicPermutativeCategories.RigidCover.compNbhdLift_fac_assoc,
      Category.comp_id]
  pt z := StableAdams.AlgebraicPermutativeCategories.RigidCover.pt_compNbhdLift _ _ _ _ _ _ _

/-- Maps into the common refinement `B ∩ C` are pairs of maps. -/
noncomputable def liftInter {f : Z ⟶ Y} {W : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω Z}
    {B C : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω Y}
    (φ : StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver f W B) (ψ : StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver f W C) :
    StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver f W (StableAdams.AlgebraicPermutativeCategories.RigidCover.inter B C) where
  a z := StableAdams.AlgebraicPermutativeCategories.RigidCover.compNbhdLift _ _ _ (by rw [pullback.lift_fst_assoc, StableAdams.AlgebraicPermutativeCategories.SepEtaleNbhd.fac])
    (pullback.lift (φ.a z) (ψ.a z) (by rw [φ.w, ψ.w]))
    (W.nbhd z).u (by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, φ.pt]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ψ.pt])
  w z := by
    rw [← StableAdams.AlgebraicPermutativeCategories.RigidCover.compNbhdι_p, StableAdams.AlgebraicPermutativeCategories.RigidCover.compNbhdLift_fac_assoc,
      pullback.lift_fst_assoc, φ.w]
  pt z := StableAdams.AlgebraicPermutativeCategories.RigidCover.pt_compNbhdLift _ _ _ _ _ _ _

/-- The common refinement of a finite list of rigid covers. -/
noncomputable def meet (L : List (StableAdams.AlgebraicPermutativeCategories.RigidCover Ω Y)) : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω Y :=
  L.foldr StableAdams.AlgebraicPermutativeCategories.RigidCover.inter StableAdams.AlgebraicPermutativeCategories.RigidCover.canonical

/-- The meet refines each member. -/
lemma meet_proj (L : List (StableAdams.AlgebraicPermutativeCategories.RigidCover Ω Y)) (B : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω Y)
    (h : B ∈ L) : Nonempty (meet L ⟶ B) := by
  induction L with
  | nil => exact absurd h List.not_mem_nil
  | cons C L ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨StableAdams.AlgebraicPermutativeCategories.RigidCover.interFst _ _⟩
    · obtain ⟨g⟩ := ih h
      exact ⟨StableAdams.AlgebraicPermutativeCategories.RigidCover.interSnd _ (meet L) ≫ g⟩

/-- Maps into every member give a map into the meet. -/
lemma meet_lift {f : Z ⟶ Y} {W : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω Z}
    (L : List (StableAdams.AlgebraicPermutativeCategories.RigidCover Ω Y))
    (h : ∀ B ∈ L, Nonempty (StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver f W B)) :
    Nonempty (StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver f W (meet L)) := by
  induction L with
  | nil => exact ⟨toCanonical f W⟩
  | cons C L ih =>
    obtain ⟨φ⟩ := h C (List.mem_cons_self ..)
    obtain ⟨ψ⟩ := ih fun B hB => h B (List.mem_cons_of_mem _ hB)
    exact ⟨liftInter (C := meet L) φ ψ⟩

end RigidCover

namespace SimplicialRigidCover

variable {X : SimplicialObject Scheme.{u}} [∀ n, IsLocallyNoetherian (X.obj (op n))]

/-- An enumeration of the finitely many simplicial operators `n ⟶ k`. -/
noncomputable def homList (n k : SimplexCategory) : List (n ⟶ k) :=
  (@Finset.univ _ (Fintype.ofFinite (n ⟶ k))).toList

lemma mem_homList {n k : SimplexCategory} (γ : n ⟶ k) : γ ∈ homList n k := by
  rw [homList, Finset.mem_toList]
  exact @Finset.mem_univ _ (Fintype.ofFinite (n ⟶ k)) γ

variable (Ω) in
/-- The degree-`k` cover of `R_n A`: the common refinement of the pullbacks of `A` along all
`X(γ) : X_k ⟶ X_n`, `γ : [n] ⟶ [k]`. -/
noncomputable def coverOf {n : SimplexCategory} (A : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω (X.obj (op n)))
    (k : SimplexCategory) : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω (X.obj (op k)) :=
  RigidCover.meet (Y := X.obj (op k)) ((homList n k).map fun γ =>
    StableAdams.AlgebraicPermutativeCategories.RigidCover.pullbackCover (X.map γ.op) A)

lemma coverOf_proj {n : SimplexCategory} (A : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω (X.obj (op n)))
    {k : SimplexCategory} (γ : n ⟶ k) :
    Nonempty (StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver (X.map γ.op) (coverOf Ω A k) A) := by
  obtain ⟨p⟩ := RigidCover.meet_proj (Ω := Ω) (Y := X.obj (op k)) _ _ (List.mem_map.mpr ⟨γ, mem_homList γ, rfl⟩)
  exact ⟨((StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver.ofHom p).comp
    (StableAdams.AlgebraicPermutativeCategories.RigidCover.pullbackπ (X.map γ.op) A)).congr (Category.id_comp _)⟩

/-- **The simplicial rigid cover `R_n A`** generated by a rigid cover `A` of `X_n`. -/
noncomputable def ofDegree {n : SimplexCategory} (A : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω (X.obj (op n))) :
    SimplicialRigidCover Ω X where
  cover := coverOf Ω A
  str {m k} α := Classical.choice (RigidCover.meet_lift (Ω := Ω) (Y := X.obj (op m)) _ fun B hB => by
    obtain ⟨γ, -, rfl⟩ := List.mem_map.mp hB
    obtain ⟨ψ⟩ := coverOf_proj A (γ ≫ α)
    exact ⟨StableAdams.AlgebraicPermutativeCategories.RigidCover.pullbackLift (X.map γ.op)
      (ψ.congr (by rw [op_comp, X.map_comp]))⟩)

/-- The degree-`n` cover of `R_n A` refines `A`. -/
lemma ofDegree_cover_refines {n : SimplexCategory}
    (A : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω (X.obj (op n))) :
    Nonempty ((ofDegree A).cover n ⟶ A) := by
  obtain ⟨ψ⟩ := coverOf_proj A (𝟙 n)
  exact ⟨StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver.toHom (ψ.congr (by rw [op_id, X.map_id]))⟩

end SimplicialRigidCover

end StableAdams.EtaleHomotopyType
