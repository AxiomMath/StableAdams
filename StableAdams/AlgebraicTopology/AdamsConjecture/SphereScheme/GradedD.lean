module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.ConeProduct.Coherence
public import StableAdams.CategoryTheory.Extensive.SplitPointed.SmashQuotientAssociator
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The graded family `D^n` with the convention `D^0 = B`
-/

universe v u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial

namespace StableAdams.AlgebraicPermutativeCategories

section fib

variable {C : Type u} [Category.{v} C] [HasPullbacks C] {B : C}

/-- A simplicial object over the constant simplicial object `B` (generic support). -/
structure SimpOver (B : C) where
  /-- The simplicial object. -/
  X : SimplicialObject C
  /-- Its structure map. -/
  str : X ⟶ (Functor.const SimplexCategoryᵒᵖ).obj B

namespace SimpOver

/-- Morphisms over `B`. -/
@[ext]
structure Hom (K L : SimpOver B) where
  /-- The underlying map. -/
  f : K.X ⟶ L.X
  w : f ≫ L.str = K.str := by cat_disch

end SimpOver

end fib

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable {B : Scheme.{0}}

lemma cpQ_str (i j : ℕ) (s : SimplexCategory) :
    (smashQ (σD B i s) (σD B j s) ≫ coneProdApp s) ≫ splitStr (σD B (i + j) s) =
      prodToBase (σD B i s) (σD B j s) := by
  rw [Category.assoc]
  erw [(cpSH (B := B) i j s).comm]
  exact smashQ_str _ _

/-- Degreewise associativity of the fiber-product cone product
`τ̃ : D^i ×_B D^j ⟶ D^{i+j}`, under the fiber-product associator and the canonical coordinate
identification. -/
theorem coneProdFib_assoc_app (i j k : ℕ) (s : SimplexCategory) :
    pullback.map _ _ _ _ (smashQ (σD B i s) (σD B j s) ≫ coneProdApp s) (𝟙 _) (𝟙 B)
        (by rw [Category.comp_id, cpQ_str]) (by rw [Category.comp_id, Category.id_comp]) ≫
        smashQ (σD B (i + j) s) (σD B k s) ≫ coneProdApp s =
      fibAssocC (σD B i s) (σD B j s) (σD B k s) ≫
        pullback.map _ _ _ _ (𝟙 _) (smashQ (σD B j s) (σD B k s) ≫ coneProdApp s) (𝟙 B)
          (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, cpQ_str]) ≫
        smashQ (σD B i s) (σD B (j + k) s) ≫ coneProdApp s ≫
          permApp (finCongr (Nat.add_assoc i j k)) s := by
  have L1 : pullback.map _ _ _ _ (smashQ (σD B i s) (σD B j s) ≫ coneProdApp s) (𝟙 _) (𝟙 B)
        (by rw [Category.comp_id, cpQ_str]) (by rw [Category.comp_id, Category.id_comp]) =
      quotL (σD B i s) (σD B j s) (σD B k s) ≫
        splitProdMap (cpSH i j s) (SplitHom.id (σD B k s)) := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, splitProdMap_fst, quotL, pbMap_fst_assoc, cpSH_hom]
    · rw [pullback.lift_snd, Category.assoc, splitProdMap_snd, quotL, pbMap_snd_assoc]; rfl
  have R1 : pullback.map _ _ _ _ (𝟙 _) (smashQ (σD B j s) (σD B k s) ≫ coneProdApp s) (𝟙 B)
        (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, cpQ_str]) =
      quotR (σD B i s) (σD B j s) (σD B k s) ≫
        splitProdMap (SplitHom.id (σD B i s)) (cpSH j k s) := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, splitProdMap_fst, quotR, pbMap_fst_assoc]; rfl
    · rw [pullback.lift_snd, Category.assoc, splitProdMap_snd, quotR, pbMap_snd_assoc, cpSH_hom]
  rw [L1, R1, Category.assoc, ← reassoc_of% (smashQ_smashMap (cpSH (B := B) i j s)
      (SplitHom.id (σD B k s))), Category.assoc,
    ← reassoc_of% (smashQ_smashMap (SplitHom.id (σD B i s)) (cpSH (B := B) j k s)),
    coneProd_assoc_app, ← smashAssoc_eq_map, reassoc_of% (quot_assoc (σD B i s) (σD B j s)
      (σD B k s))]

/-- Degreewise block symmetry of the fiber-product cone product. -/
theorem coneProdFib_braid_app (i j : ℕ) (s : SimplexCategory) :
    braidC (splitStr (σD B i s)) (splitStr (σD B j s)) ≫ smashQ (σD B j s) (σD B i s) ≫
        coneProdApp (i := j) (j := i) s =
      smashQ (σD B i s) (σD B j s) ≫ coneProdApp s ≫
        permApp (finAddFlip : Fin (j + i) ≃ Fin (i + j)) s := by
  rw [← reassoc_of% (quot_braid (σD B i s) (σD B j s)), smashBraid, coneProd_braid_app]

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

namespace SimpOver

variable {C : Type u} [Category.{v} C] [HasPullbacks C] {B : C}

/-- The unit `B` over itself (rank-zero convention `D^0 = B`). -/
def unit (B : C) : SimpOver B := ⟨(Functor.const SimplexCategoryᵒᵖ).obj B, 𝟙 _⟩

variable (K L M : SimpOver B)

end SimpOver

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable (B : Scheme.{0})

/-- `D^n` as a simplicial object over `B`. -/
noncomputable def Dover (n : ℕ) : SimpOver B :=
  ⟨(sphereSplitD B n).toSimplicial, (sphereSplitD B n).str⟩

/-- Graded convention: the graded family
`D^•` with `D^0 = B` and `D^n` the explicit cone model for `n > 0`. -/
noncomputable def gradedD (n : ℕ) : SimpOver B :=
  match n with
  | 0 => SimpOver.unit B
  | n + 1 => Dover B (n + 1)

lemma gradedD_zero : gradedD B 0 = SimpOver.unit B := rfl

lemma gradedD_succ (n : ℕ) : gradedD B (n + 1) = Dover B (n + 1) := rfl

end StableAdams.AlgebraicPermutativeCategories
