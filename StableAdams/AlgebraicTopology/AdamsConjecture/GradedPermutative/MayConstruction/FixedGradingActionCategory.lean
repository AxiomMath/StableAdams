module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.MayConstruction.FixedGradingArrow
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The fixed-grading May category is the action category of `K_I` on `O_I`
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

namespace StableAdams.AlgebraicPermutativeCategories

open StrictPermCat

lemma MayHom.α_single_of_eq {𝒜 : StrictPermCat} {n : ℕ} {a b : MayOb 𝒜 n} {f : MayHom a b} {g : SingLab a b}
    (h : f = MayHom.ofLab g) (u : Fin n) : f.α {u} = g.1 u := by
  subst h; exact congrFun (congrArg Subtype.val (MayHom.toLab_ofLab g)) u

lemma mayCat_comp_hom_α {𝒜 : StrictPermCat} {n : ℕ} (f g : MayMor 𝒜 n) (h : (mayCat 𝒜 n).tgt f = (mayCat 𝒜 n).src g)
    (S : Finset (Fin n)) : ((mayCat 𝒜 n).comp f g h).hom.α S = 𝒜.cmp (f.hom.α S) (g.hom.α S) := by
  rw [cmp_eq (by rw [f.hom.tgt_α, g.hom.src_α]; exact congrArg (fun b => b.a S) h)]
  show 𝒜.comp (f.hom.α S) ((MayHom.castL h g.hom).α S) _ = _
  simp only [MayHom.castL_α]

lemma MayHom.α_eq_of_single {𝒜 : StrictPermCat} {n : ℕ} {a b a' b' : MayOb 𝒜 n} (f : MayHom a b)
    (g : MayHom a' b') (ha : a = a') (hb : b = b') (h : ∀ t, f.α {t} = g.α {t}) : f.α = g.α := by
  subst ha hb; exact congrArg MayHom.α (MayHom.eq_of_single h)

namespace GradedPermCat

variable {B : Scheme.{0}} {P : GradedPermCat (Over B)} {s : SimplexCategoryᵒᵖ} {T : Over B} {n : ℕ}
  {I : Fin n → ℕ}

/-- Composition of rank-`r` arrows multiplies their labels. -/
lemma comp_rkM {r : ℕ} {z z' : T ⟶ P.Ms s r} (h : tgtW (rkM r z) = srcW (rkM r z')) :
    compW (rkM r z) (rkM r z') h = rkM r (lift (z ≫ fst _ _) ((z ≫ snd _ _) * (z' ≫ snd _ _))) := by
  have hz : z ≫ (P.act r s).act = z' ≫ fst _ _ := rkO_injective ((tgt_rkM z).symm.trans (h.trans (src_rkM z')))
  apply Subtype.ext
  show pullback.lift (z.left ≫ P.ιM s r) (z'.left ≫ P.ιM s r) _ ≫ P.compT s = _
  rw [← pairO_ιC (h := hz), Category.assoc, pairO_compT]

/-- The singleton labels of the arrow of a map into `O_I × K_I`. -/
lemma fixedMorEquiv_symm_lab (p : T ⟶ P.OI I s ⊗ P.KI I) (u : Fin n) :
    ((fixedMorEquiv P s T I).symm p).1.hom.α {u} =
      rkM (I u) (lift (yOf (p ≫ fst _ _) u) (((p ≫ snd _ _) ≫ fst _ _) ≫ finπ _ u)) :=
  MayHom.α_single_of_eq rfl u

/-! ### Identities and composition -/

/-- The identity arrow at the May object of `o` is the arrow of `(o, 1)`. -/
theorem fixedMorEquiv_symm_one (o : T ⟶ P.OI I s) :
    ((fixedMorEquiv P s T I).symm (lift o 1)).1 = (mayCat (P.PC s T) n).ident ((fixedObEquiv P s T I).symm o).1 := by
  have hsrc : ((fixedMorEquiv P s T I).symm (lift o 1)).1.src = ((fixedObEquiv P s T I).symm o).1 := by
    rw [fixedMorEquiv_symm_src, lift_fst]
  have htgt : ((fixedMorEquiv P s T I).symm (lift o 1)).1.tgt = ((fixedObEquiv P s T I).symm o).1 := by
    rw [fixedMorEquiv_symm_tgt]
    exact congrArg (fun q => ((fixedObEquiv P s T I).symm q).1) ((P.actIS I s Finset.univ).act_one o)
  refine MayMor.ext' n hsrc htgt (MayHom.α_eq_of_single _ _ hsrc htgt fun u => ?_)
  rw [fixedMorEquiv_symm_lab]
  show _ = identW (((fixedObEquiv P s T I).symm o).1.a {u})
  rw [fixedOb_sing, ident_rkO, lift_fst, lift_snd]
  congr 2
  simp

/-- The composite of the arrows of `(o, k)` and `(o k, k')` is the arrow of `(o, k k')`. -/
theorem fixedMorEquiv_symm_mul (o : T ⟶ P.OI I s) (k k' : T ⟶ P.KI I)
    (h : (mayCat (P.PC s T) n).tgt ((fixedMorEquiv P s T I).symm (lift o k)).1 =
      (mayCat (P.PC s T) n).src ((fixedMorEquiv P s T I).symm (lift (lift o k ≫ P.actMap I s Finset.univ) k')).1) :
    (mayCat (P.PC s T) n).comp ((fixedMorEquiv P s T I).symm (lift o k)).1
        ((fixedMorEquiv P s T I).symm (lift (lift o k ≫ P.actMap I s Finset.univ) k')).1 h =
      ((fixedMorEquiv P s T I).symm (lift o (k * k'))).1 := by
  have hsrc : ((mayCat (P.PC s T) n).comp ((fixedMorEquiv P s T I).symm (lift o k)).1
      ((fixedMorEquiv P s T I).symm (lift (lift o k ≫ P.actMap I s Finset.univ) k')).1 h).src =
      ((fixedMorEquiv P s T I).symm (lift o (k * k'))).1.src := by
    rw [mayCat_comp_src, fixedMorEquiv_symm_src, fixedMorEquiv_symm_src, lift_fst, lift_fst]
  have htgt : ((mayCat (P.PC s T) n).comp ((fixedMorEquiv P s T I).symm (lift o k)).1
      ((fixedMorEquiv P s T I).symm (lift (lift o k ≫ P.actMap I s Finset.univ) k')).1 h).tgt =
      ((fixedMorEquiv P s T I).symm (lift o (k * k'))).1.tgt := by
    rw [mayCat_comp_tgt, fixedMorEquiv_symm_tgt, fixedMorEquiv_symm_tgt]
    exact congrArg (fun q => ((fixedObEquiv P s T I).symm q).1) ((P.actIS I s Finset.univ).act_mul o k k')
  refine MayMor.ext' n hsrc htgt (MayHom.α_eq_of_single _ _ hsrc htgt fun u => ?_)
  rw [mayCat_comp_hom_α, fixedMorEquiv_symm_lab, fixedMorEquiv_symm_lab, fixedMorEquiv_symm_lab]
  have hc : tgtW (rkM (I u) (lift (yOf (lift o k ≫ fst _ _) u) (((lift o k ≫ snd _ _) ≫ fst _ _) ≫ finπ _ u))) =
      srcW (rkM (I u) (lift (yOf (lift (lift o k ≫ P.actMap I s Finset.univ) k' ≫ fst _ _) u)
        (((lift (lift o k ≫ P.actMap I s Finset.univ) k' ≫ snd _ _) ≫ fst _ _) ≫ finπ _ u))) := by
    rw [tgt_rkM, src_rkM, lift_fst, lift_fst, lift_snd, lift_fst, yOf_act, Category.assoc]
  refine (cmp_eq (𝒜 := P.PC s T) hc).trans ((comp_rkM hc).trans ?_)
  congr 2
  · rw [lift_fst, lift_fst, lift_fst]
  · have e : (k * k') ≫ fst _ _ ≫ finπ _ u = (k ≫ fst _ _ ≫ finπ _ u) * (k' ≫ fst _ _ ≫ finπ _ u) := by
      rw [← Category.assoc, MonObj.mul_comp, mul_finπ, Category.assoc, Category.assoc]
    simp only [lift_snd, Category.assoc, e]

/-! ### Naturality in the test object -/

variable {T' : Over B} (v : T' ⟶ T)

variable (P s I) in
/-- Base change of fixed-grading arrows. -/
noncomputable def FixedMor.map (f : FixedMor P s T I) : FixedMor P s T' I :=
  ⟨MayMor.map n (P.bc s v) f.1, fun u => by
    obtain ⟨y, hy⟩ := f.2 u
    exact ⟨v ≫ y, by rw [← bc_rkO, ← hy]; rfl⟩⟩

/-- Representability of arrows: the
identification of fixed-grading arrows with maps into `O_I × K_I` is natural in the test object. -/
theorem fixedMorEquiv_symm_comp (p : T ⟶ P.OI I s ⊗ P.KI I) :
    (fixedMorEquiv P s T' I).symm (v ≫ p) = FixedMor.map P s I v ((fixedMorEquiv P s T I).symm p) := by
  apply Subtype.ext
  have hsrc : ((fixedMorEquiv P s T' I).symm (v ≫ p)).1.src =
      (((fixedMorEquiv P s T I).symm p).1.src).map n (P.bc s v) := by
    rw [fixedMorEquiv_symm_src, fixedMorEquiv_symm_src, Category.assoc, fixedObEquiv_symm_comp]; rfl
  have htgt : ((fixedMorEquiv P s T' I).symm (v ≫ p)).1.tgt =
      (((fixedMorEquiv P s T I).symm p).1.tgt).map n (P.bc s v) := by
    rw [fixedMorEquiv_symm_tgt, fixedMorEquiv_symm_tgt, Category.assoc, fixedObEquiv_symm_comp]; rfl
  refine MayMor.ext' n hsrc htgt (MayHom.α_eq_of_single _ _ hsrc htgt fun u => ?_)
  show _ = (P.bc s v).map (((fixedMorEquiv P s T I).symm p).1.hom.α {u})
  rw [fixedMorEquiv_symm_lab, fixedMorEquiv_symm_lab, bc_rkM, comp_lift]
  congr 2

theorem fixedMorEquiv_comp (f : FixedMor P s T I) :
    fixedMorEquiv P s T' I (FixedMor.map P s I v f) = v ≫ fixedMorEquiv P s T I f := by
  rw [← Equiv.eq_symm_apply, fixedMorEquiv_symm_comp, Equiv.symm_apply_apply]

end GradedPermCat

end StableAdams.AlgebraicPermutativeCategories
