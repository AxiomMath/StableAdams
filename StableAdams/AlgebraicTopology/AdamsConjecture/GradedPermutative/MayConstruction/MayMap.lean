module

public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.Discrete.Reindex
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.MayConstruction.FixedGradingActionCategory
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.MayConstruction.FixedGradingSimplicial
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.RigidSection.Subcategory
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The fixed-grading May maps `F_d` and `H_d`
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

namespace StableAdams.AlgebraicPermutativeCategories

open StrictPermCat

namespace GradedPermCat

variable {B : Scheme.{0}} {P : GradedPermCat (Over B)} {s : SimplexCategoryᵒᵖ} {T T' : Over B} {m n : ℕ}
  {I : Fin m → ℕ}

/-! ### The objects `a_A` of a fixed-grading May object -/

/-- The full comparison coordinate at `A`: `c_A`, and `1` when `A` has fewer than two elements. -/
noncomputable def cFull (o : T ⟶ P.OI I s) (A : Finset (Fin m)) : T ⟶ P.G (lr I (sl A)) :=
  if h : 2 ≤ A.card then cOf o ⟨A, h⟩ ≫ eqToHom (congrArg P.G (lr_sl I A).symm) else 1

/-- The object `a_A = w_A c_A` of the May object of `o`, as a map `T ⟶ X^{μ_I(A)}`. -/
noncomputable def objPt (o : T ⟶ P.OI I s) (A : Finset (Fin m)) : T ⟶ P.Xs s (muI I A) :=
  (lift (rkW (yOf o) (sl A)) (cFull o A) ≫ (P.act (lr I (sl A)) s).act) ≫
    eqToHom (congrArg (fun r => P.Xs s r) (lr_sl I A))

lemma fixedOb_a (o : T ⟶ P.OI I s) (A : Finset (Fin m)) :
    ((fixedObEquiv P s T I).symm o).1.a A = rkO (muI I A) (objPt o A) := by
  rw [fixedObEquiv_symm_val, objPt, ← rkO_cast (lr_sl I A)]
  show (P.PC s T).tgt (extE (rkX (yOf o)) (cArr o) A) = _
  unfold extE
  split_ifs with h
  · rw [cArr_val, cFull, dite_eq_left h]
    exact tgt_rkM _
  · rw [cFull, dite_eq_right h, (P.PC s T).tgt_ident, wT_rkW, (P.act _ s).act_one]

lemma FixedOb.a_rank (a : FixedOb P s T I) (A : Finset (Fin m)) :
    ∃ y : T ⟶ P.Xs s (muI I A), a.1.a A = rkO (muI I A) y := by
  refine ⟨objPt (fixedObEquiv P s T I a) A, ?_⟩
  conv_lhs => rw [← (fixedObEquiv P s T I).symm_apply_apply a]
  exact fixedOb_a _ A

/-! ### Reindexing fixed-grading data -/

/-- The image grading `J = d(I)`, `J_s = μ_I(d⁻¹ s)`. -/
def imgGrading (I : Fin m → ℕ) (d : PtMap m n) : Fin n → ℕ := fun u => muI I (d.pre {u})

variable (d : PtMap m n)

variable (P s T I) in
/-- Reindexing a fixed-grading May object along `d^*`. -/
noncomputable def gammaFixedOb (a : FixedOb P s T I) : FixedOb P s T (imgGrading I d) :=
  ⟨a.1.reindex d, fun u => a.a_rank (d.pre {u})⟩

variable (P s T I) in
/-- Reindexing a fixed-grading arrow along `d^*`. -/
noncomputable def gammaFixedMor (f : FixedMor P s T I) : FixedMor P s T (imgGrading I d) :=
  ⟨MayMor.reindex d f.1, fun u => FixedOb.a_rank ⟨f.1.src, f.2⟩ (d.pre {u})⟩

lemma gammaFixedOb_map (v : T' ⟶ T) (a : FixedOb P s T I) :
    gammaFixedOb P s T' I d (FixedOb.map P s I v a) = FixedOb.map P s (imgGrading I d) v (gammaFixedOb P s T I d a) :=
  Subtype.ext (MayOb.map_reindex _ _ _).symm

lemma gammaFixedMor_map (v : T' ⟶ T) (f : FixedMor P s T I) :
    gammaFixedMor P s T' I d (FixedMor.map P s I v f) = FixedMor.map P s (imgGrading I d) v (gammaFixedMor P s T I d f) :=
  Subtype.ext (MayMor.map_reindex _ _ _).symm

/-! ### The representing morphisms -/

variable (P s I) in
/-- The object map `F_d : O_I ⟶ O_J`. -/
noncomputable def Fd : P.OI I s ⟶ P.OI (imgGrading I d) s :=
  fixedObEquiv P s _ _ (gammaFixedOb P s _ I d ((fixedObEquiv P s (P.OI I s) I).symm (𝟙 _)))

variable (P s I) in
/-- The arrow map
`Φ_d : O_I × K_I ⟶ O_J × K_J`. -/
noncomputable def Φd : P.OI I s ⊗ P.KI I ⟶ P.OI (imgGrading I d) s ⊗ P.KI (imgGrading I d) :=
  fixedMorEquiv P s _ _ (gammaFixedMor P s _ I d ((fixedMorEquiv P s (P.OI I s ⊗ P.KI I) I).symm (𝟙 _)))

variable (P s I) in
/-- The arrow-label map
`H_d : O_I × K_I ⟶ K_J`. -/
noncomputable def Hd : P.OI I s ⊗ P.KI I ⟶ P.KI (imgGrading I d) := Φd P s I d ≫ snd _ _

/-- `F_d` represents reindexing of fixed-grading May objects. -/
theorem fixedObEquiv_gamma (o : T ⟶ P.OI I s) :
    fixedObEquiv P s T _ (gammaFixedOb P s T I d ((fixedObEquiv P s T I).symm o)) = o ≫ Fd P s I d := by
  have : (fixedObEquiv P s T I).symm o = FixedOb.map P s I o ((fixedObEquiv P s (P.OI I s) I).symm (𝟙 _)) := by
    rw [← fixedObEquiv_symm_comp, Category.comp_id]
  rw [this, gammaFixedOb_map, fixedObEquiv_comp, Fd]

/-- `Φ_d` represents reindexing of fixed-grading arrows. -/
theorem fixedMorEquiv_gamma (p : T ⟶ P.OI I s ⊗ P.KI I) :
    fixedMorEquiv P s T _ (gammaFixedMor P s T I d ((fixedMorEquiv P s T I).symm p)) = p ≫ Φd P s I d := by
  have : (fixedMorEquiv P s T I).symm p =
      FixedMor.map P s I p ((fixedMorEquiv P s (P.OI I s ⊗ P.KI I) I).symm (𝟙 _)) := by
    rw [← fixedMorEquiv_symm_comp, Category.comp_id]
  rw [this, gammaFixedMor_map, fixedMorEquiv_comp, Φd]

lemma gammaFixedMor_symm (p : T ⟶ P.OI I s ⊗ P.KI I) :
    gammaFixedMor P s T I d ((fixedMorEquiv P s T I).symm p) = (fixedMorEquiv P s T _).symm (p ≫ Φd P s I d) := by
  rw [← fixedMorEquiv_gamma, Equiv.symm_apply_apply]

lemma gammaFixedOb_symm (o : T ⟶ P.OI I s) :
    gammaFixedOb P s T I d ((fixedObEquiv P s T I).symm o) = (fixedObEquiv P s T _).symm (o ≫ Fd P s I d) := by
  rw [← fixedObEquiv_gamma, Equiv.symm_apply_apply]

lemma Φd_fst (p : T ⟶ P.OI I s ⊗ P.KI I) : (p ≫ Φd P s I d) ≫ fst _ _ = (p ≫ fst _ _) ≫ Fd P s I d := by
  apply (fixedObEquiv P s T _).symm.injective
  rw [← fixedMorEquiv_gamma d p, fixedMorEquiv_fst]
  refine ((fixedObEquiv P s T _).symm_apply_apply _).trans ?_
  rw [← gammaFixedOb_symm]
  rfl

lemma Φd_act (p : T ⟶ P.OI I s ⊗ P.KI I) :
    (p ≫ Φd P s I d) ≫ P.actMap (imgGrading I d) s Finset.univ = (p ≫ P.actMap I s Finset.univ) ≫ Fd P s I d := by
  apply (fixedObEquiv P s T _).symm.injective
  apply Subtype.ext
  rw [← gammaFixedOb_symm, ← fixedMorEquiv_symm_tgt, ← gammaFixedMor_symm]
  show (MayMor.reindex d _).tgt = _
  rw [MayMor.reindex_tgt, fixedMorEquiv_symm_tgt]
  rfl

/-- `Φ_d` lies over `F_d`. -/
theorem Φd_fst_eq : Φd P s I d ≫ fst _ _ = fst _ _ ≫ Fd P s I d := by
  simpa using Φd_fst d (𝟙 (P.OI I s ⊗ P.KI I))

/-- The target equation
`F_d(o g) = F_d(o) H_d(o, g)`. -/
theorem Fd_act : lift (fst _ _ ≫ Fd P s I d) (Hd P s I d) ≫ P.actMap (imgGrading I d) s Finset.univ =
    P.actMap I s Finset.univ ≫ Fd P s I d := by
  have e : lift (fst _ _ ≫ Fd P s I d) (Hd P s I d) = Φd P s I d := by
    rw [← Φd_fst_eq]; exact lift_fst_snd_comp _
  rw [e]; simpa using Φd_act d (𝟙 (P.OI I s ⊗ P.KI I))

lemma lift_Φd (o : T ⟶ P.OI I s) (k : T ⟶ P.KI I) :
    lift o k ≫ Φd P s I d = lift (o ≫ Fd P s I d) (lift o k ≫ Hd P s I d) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst, Φd_fst, lift_fst]
  · rw [lift_snd, Hd, Category.assoc]

/-- `H_d(o, 1) = 1`. -/
theorem Hd_one (o : T ⟶ P.OI I s) : lift o 1 ≫ Hd P s I d = 1 := by
  have h : gammaFixedMor P s T I d ((fixedMorEquiv P s T I).symm (lift o 1)) =
      (fixedMorEquiv P s T _).symm (lift (o ≫ Fd P s I d) 1) := by
    apply Subtype.ext
    show MayMor.reindex d _ = _
    rw [fixedMorEquiv_symm_one, fixedMorEquiv_symm_one, MayMor.reindex_ident, ← gammaFixedOb_symm]
    rfl
  have := congrArg (fixedMorEquiv P s T _) h
  rw [fixedMorEquiv_gamma, Equiv.apply_symm_apply] at this
  rw [Hd, ← Category.assoc, this, lift_snd]

/-- The cocycle equation
`H_d(o, g h) = H_d(o, g) H_d(o g, h)`. -/
theorem Hd_mul (o : T ⟶ P.OI I s) (k k' : T ⟶ P.KI I) :
    lift o (k * k') ≫ Hd P s I d =
      (lift o k ≫ Hd P s I d) * (lift (lift o k ≫ P.actMap I s Finset.univ) k' ≫ Hd P s I d) := by
  set o' := o ≫ Fd P s I d
  set H1 := lift o k ≫ Hd P s I d
  set H2 := lift (lift o k ≫ P.actMap I s Finset.univ) k' ≫ Hd P s I d
  have e1 := lift_Φd d o k
  have e2 := lift_Φd d (lift o k ≫ P.actMap I s Finset.univ) k'
  have ea : (lift o k ≫ P.actMap I s Finset.univ) ≫ Fd P s I d = lift o' H1 ≫ P.actMap (imgGrading I d) s Finset.univ := by
    rw [← Φd_act, e1]
  rw [ea] at e2
  have h0 : (mayCat (P.PC s T) m).tgt ((fixedMorEquiv P s T I).symm (lift o k)).1 =
      (mayCat (P.PC s T) m).src ((fixedMorEquiv P s T I).symm (lift (lift o k ≫ P.actMap I s Finset.univ) k')).1 := by
    rw [mayCat_tgt, mayCat_src, fixedMorEquiv_symm_tgt, fixedMorEquiv_symm_src, lift_fst]
  have hm := fixedMorEquiv_symm_mul o k k' h0
  have h1' : (fixedMorEquiv P s T _).symm (lift o' H1) =
      gammaFixedMor P s T I d ((fixedMorEquiv P s T I).symm (lift o k)) := by rw [gammaFixedMor_symm, e1]
  have h2' : (fixedMorEquiv P s T _).symm (lift (lift o' H1 ≫ P.actMap (imgGrading I d) s Finset.univ) H2) =
      gammaFixedMor P s T I d ((fixedMorEquiv P s T I).symm (lift (lift o k ≫ P.actMap I s Finset.univ) k')) := by
    rw [gammaFixedMor_symm, e2]
  have h0' : (mayCat (P.PC s T) n).tgt ((fixedMorEquiv P s T _).symm (lift o' H1)).1 =
      (mayCat (P.PC s T) n).src ((fixedMorEquiv P s T _).symm
        (lift (lift o' H1 ≫ P.actMap (imgGrading I d) s Finset.univ) H2)).1 := by
    rw [mayCat_tgt, mayCat_src, fixedMorEquiv_symm_tgt, fixedMorEquiv_symm_src, lift_fst]
  have hm' := fixedMorEquiv_symm_mul o' H1 H2 h0'
  have key : gammaFixedMor P s T I d ((fixedMorEquiv P s T I).symm (lift o (k * k'))) =
      (fixedMorEquiv P s T _).symm (lift o' (H1 * H2)) := by
    apply Subtype.ext
    show MayMor.reindex d ((fixedMorEquiv P s T I).symm (lift o (k * k'))).1 = _
    rw [← hm', ← hm, MayMor.reindex_comp]
    exact mayCat_comp_eq _ _ (congrArg Subtype.val h1'.symm) (congrArg Subtype.val h2'.symm)
  have := congrArg (fixedMorEquiv P s T _) key
  rw [fixedMorEquiv_gamma, Equiv.apply_symm_apply] at this
  rw [Hd, ← Category.assoc, this, lift_snd]

/-- The ordered-fiber formula for the
singleton coordinates, `F_d(x, c)_s = x_d(s) c_{A_s}` with `A_s = d⁻¹(s)`. -/
theorem Fd_sing (o : T ⟶ P.OI I s) (u : Fin n) : yOf (o ≫ Fd P s I d) u = objPt o (d.pre {u}) := by
  have h1 := fixedOb_sing (o ≫ Fd P s I d) u
  rw [← gammaFixedOb_symm] at h1
  have h2 := fixedOb_a o (d.pre {u})
  exact rkO_injective (h1.symm.trans h2)

lemma gammaFixedOb_simp {s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') (a : FixedOb P s T I) :
    gammaFixedOb P s' T I d (FixedOb.simp I α a) = FixedOb.simp (imgGrading I d) α (gammaFixedOb P s T I d a) :=
  Subtype.ext (MayOb.map_reindex _ _ _).symm

/-- `F_d` is simplicial. -/
theorem Fd_simp {s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') :
    Fd P s I d ≫ P.OISmap (imgGrading I d) Finset.univ α = P.OISmap I Finset.univ α ≫ Fd P s' I d := by
  rw [← fixedObEquiv_gamma, ← Category.id_comp (P.OISmap I Finset.univ α), fixedObEquiv_symm_simp,
    gammaFixedOb_simp, fixedObEquiv_simp, Fd]

end GradedPermCat

end StableAdams.AlgebraicPermutativeCategories
