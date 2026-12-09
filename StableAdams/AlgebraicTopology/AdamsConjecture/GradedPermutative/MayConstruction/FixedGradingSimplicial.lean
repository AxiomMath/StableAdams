module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.MayConstruction.Simplicial
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.MayConstruction.FixedGradingArrow
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.MayConstruction.FixedGradingActionCategory
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Simplicial operators and the trivial grading
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

namespace StableAdams.AlgebraicPermutativeCategories

open StrictPermCat

namespace GradedPermCat

variable {B : Scheme.{0}} {P : GradedPermCat (Over B)} {s s' : SimplexCategoryᵒᵖ} {T : Over B} {n : ℕ}
  {I : Fin n → ℕ} (α : s ⟶ s')

lemma simp_rkO {r : ℕ} (y : T ⟶ P.Xs s r) : (P.simpT T α).obj (rkO r y) = rkO r (y ≫ (P.X r).map α) :=
  Subtype.ext (by
    show (y.left ≫ P.ιO s r) ≫ P.TOmap α = (y ≫ (P.X r).map α).left ≫ P.ιO s' r
    rw [Category.assoc, ι_TOmap, Over.comp_left, Category.assoc])

lemma simp_rkM {r : ℕ} (z : T ⟶ P.Ms s r) : (P.simpT T α).map (rkM r z) = rkM r (z ≫ P.msMap α r) :=
  Subtype.ext (by
    show (z.left ≫ P.ιM s r) ≫ P.TMmap α = (z ≫ P.msMap α r).left ≫ P.ιM s' r
    rw [Category.assoc, ι_TMmap, Over.comp_left, Category.assoc])

lemma lift_msMap {r : ℕ} (y : T ⟶ P.Xs s r) (g : T ⟶ P.G r) :
    lift y g ≫ P.msMap α r = lift (y ≫ (P.X r).map α) g := by
  simp [msMap]

lemma rkW_simp (y : ∀ u, T ⟶ P.Xs s (I u)) :
    ∀ L : List (Fin n), rkW (fun u => y u ≫ (P.X (I u)).map α) L = rkW y L ≫ (P.X (lr I L)).map α
  | [] => by
    show toUnit T ≫ P.pt 0 s' = (toUnit T ≫ P.pt 0 s) ≫ (P.X 0).map α
    rw [Category.assoc, P.pt_natural]
  | u :: L => by
    show lift (y u ≫ (P.X (I u)).map α) (rkW (fun u => y u ≫ (P.X (I u)).map α) L) ≫ P.tX (I u) (lr I L) s' =
      (lift (y u) (rkW y L) ≫ P.tX (I u) (lr I L) s) ≫ (P.X (I u + lr I L)).map α
    rw [rkW_simp y L]
    exact P.tX_natural _ _ α _ _

lemma castX_map {a b : Fin n} (e : a = b) :
    P.castX I s e ≫ (P.X (I b)).map α = (P.X (I a)).map α ≫ P.castX I s' e := by
  subst e; simp

lemma xc_cast_simp (o : T ⟶ P.OI I s) (j : Fin Finset.univ.card) {u : Fin n} (e : sEnum Finset.univ j = u) :
    (o ≫ P.OISmap I Finset.univ α) ≫ P.xc I s' Finset.univ j ≫ P.castX I s' e =
      (o ≫ P.xc I s Finset.univ j ≫ P.castX I s e) ≫ (P.X (I u)).map α := by
  subst e
  simp only [castX, eqToHom_refl, Category.comp_id]
  rw [Category.assoc o, P.OISmap_xc I Finset.univ α j, Category.assoc o]

lemma yOf_simp (o : T ⟶ P.OI I s) (u : Fin n) :
    yOf (o ≫ P.OISmap I Finset.univ α) u = yOf o u ≫ (P.X (I u)).map α :=
  xc_cast_simp α o _ _

lemma cOf_simp (o : T ⟶ P.OI I s) (A : CompSub n) : cOf (o ≫ P.OISmap I Finset.univ α) A = cOf o A := by
  show (o ≫ P.OISmap I Finset.univ α) ≫ P.cc I s' Finset.univ ≫ _ = o ≫ P.cc I s Finset.univ ≫ _
  rw [Category.assoc o, ← Category.assoc (P.OISmap I Finset.univ α), OISmap_cc]

variable (I) in
/-- The simplicial operator on fixed-grading May objects. -/
noncomputable def FixedOb.simp (a : FixedOb P s T I) : FixedOb P s' T I :=
  ⟨a.1.map n (P.simpT T α), fun u => by
    obtain ⟨y, hy⟩ := a.2 u
    exact ⟨y ≫ (P.X (I u)).map α, by rw [← simp_rkO, ← hy]; rfl⟩⟩

/-- The identification of
fixed-grading May objects with maps into `O_I` is simplicial. -/
theorem fixedObEquiv_symm_simp (o : T ⟶ P.OI I s) :
    (fixedObEquiv P s' T I).symm (o ≫ P.OISmap I Finset.univ α) = FixedOb.simp I α ((fixedObEquiv P s T I).symm o) := by
  apply Subtype.ext
  show _ = MayOb.map n (P.simpT T α) ((fixedObEquiv P s T I).symm o).1
  rw [fixedObEquiv_symm_val, fixedObEquiv_symm_val, MayCoord.toOb_map]
  congr 1
  have hy : yOf (o ≫ P.OISmap I Finset.univ α) = fun u => yOf o u ≫ (P.X (I u)).map α :=
    funext fun u => yOf_simp α o u
  refine MayCoord.ext' (funext fun u => ?_) (funext fun A => ?_)
  · show rkO (I u) (yOf (o ≫ P.OISmap I Finset.univ α) u) = (P.simpT T α).obj (rkO (I u) (yOf o u))
    rw [simp_rkO, hy]
  · show extE (rkX (yOf (o ≫ P.OISmap I Finset.univ α))) (cArr (o ≫ P.OISmap I Finset.univ α)) A =
      (P.simpT T α).map (extE (rkX (yOf o)) (cArr o) A)
    unfold extE
    split_ifs with h
    · rw [cArr_val, cArr_val, simp_rkM, lift_msMap, cOf_simp, hy, rkW_simp]
    · rw [(P.simpT T α).map_ident, (P.simpT T α).obj_wT, hy]
      congr 2
      funext u
      exact (simp_rkO α _).symm

theorem fixedObEquiv_simp (a : FixedOb P s T I) :
    fixedObEquiv P s' T I (FixedOb.simp I α a) = fixedObEquiv P s T I a ≫ P.OISmap I Finset.univ α := by
  rw [← Equiv.eq_symm_apply, fixedObEquiv_symm_simp, Equiv.symm_apply_apply]

variable (I) in
/-- The simplicial operator on fixed-grading arrows. -/
noncomputable def FixedMor.simp (f : FixedMor P s T I) : FixedMor P s' T I :=
  ⟨MayMor.map n (P.simpT T α) f.1, fun u => by
    obtain ⟨y, hy⟩ := f.2 u
    exact ⟨y ≫ (P.X (I u)).map α, by rw [← simp_rkO, ← hy]; rfl⟩⟩

/-- The simplicial operator `O_I × K_I ⟶ O_{I}' × K_I` on arrow coordinates. -/
noncomputable abbrev OIKmap : P.OI I s ⊗ P.KI I ⟶ P.OI I s' ⊗ P.KI I :=
  lift (fst _ _ ≫ P.OISmap I Finset.univ α) (snd _ _)

/-- The identification of
fixed-grading arrows with maps into `O_I × K_I` is simplicial. -/
theorem fixedMorEquiv_symm_simp (p : T ⟶ P.OI I s ⊗ P.KI I) :
    (fixedMorEquiv P s' T I).symm (p ≫ OIKmap α) = FixedMor.simp I α ((fixedMorEquiv P s T I).symm p) := by
  apply Subtype.ext
  have e1 : (p ≫ OIKmap α) ≫ fst _ _ = (p ≫ fst _ _) ≫ P.OISmap I Finset.univ α := by
    rw [Category.assoc, lift_fst, Category.assoc]
  have e2 : (p ≫ OIKmap α) ≫ snd _ _ = p ≫ snd _ _ := by rw [Category.assoc, lift_snd]
  have hsrc : ((fixedMorEquiv P s' T I).symm (p ≫ OIKmap α)).1.src =
      (((fixedMorEquiv P s T I).symm p).1.src).map n (P.simpT T α) := by
    rw [fixedMorEquiv_symm_src, fixedMorEquiv_symm_src, e1, fixedObEquiv_symm_simp]; rfl
  have htgt : ((fixedMorEquiv P s' T I).symm (p ≫ OIKmap α)).1.tgt =
      (((fixedMorEquiv P s T I).symm p).1.tgt).map n (P.simpT T α) := by
    have ea : (p ≫ OIKmap α) ≫ P.actMap I s' Finset.univ = (p ≫ P.actMap I s Finset.univ) ≫ P.OISmap I Finset.univ α :=
      calc (p ≫ OIKmap α) ≫ P.actMap I s' Finset.univ
          = lift ((p ≫ fst _ _) ≫ P.OISmap I Finset.univ α) (p ≫ snd _ _) ≫ P.actMap I s' Finset.univ := by
            rw [← e1, ← e2, lift_fst_snd_comp]
        _ = (lift (p ≫ fst _ _) (p ≫ snd _ _) ≫ P.actMap I s Finset.univ) ≫ P.OISmap I Finset.univ α :=
            P.actIS_natural I Finset.univ α (p ≫ fst _ _) (p ≫ snd _ _)
        _ = (p ≫ P.actMap I s Finset.univ) ≫ P.OISmap I Finset.univ α := by rw [lift_fst_snd_comp]
    rw [fixedMorEquiv_symm_tgt, fixedMorEquiv_symm_tgt, ea, fixedObEquiv_symm_simp]
    rfl
  refine MayMor.ext' n hsrc htgt (MayHom.α_eq_of_single _ _ hsrc htgt fun u => ?_)
  show _ = (P.simpT T α).map (((fixedMorEquiv P s T I).symm p).1.hom.α {u})
  rw [fixedMorEquiv_symm_lab, fixedMorEquiv_symm_lab, simp_rkM, lift_msMap, e1, e2, yOf_simp]

/-! ### The trivial grading -/

noncomputable def isTerminal_tensor {X Y : Over B} (hX : IsTerminal X) (hY : IsTerminal Y) : IsTerminal (X ⊗ Y) :=
  IsTerminal.ofUniqueHom (fun Z => lift (hX.from Z) (hY.from Z))
    (fun Z f => CartesianMonoidalCategory.hom_ext _ _ (hX.hom_ext _ _) (hY.hom_ext _ _))

noncomputable def isTerminal_finProd : ∀ {m : ℕ} (f : Fin m → Over B), (∀ k, IsTerminal (f k)) → IsTerminal (finProd m f)
  | 0, _, _ => isTerminalTensorUnit
  | _ + 1, f, h => isTerminal_tensor (h 0) (isTerminal_finProd (fun k => f k.succ) fun k => h k.succ)

noncomputable def isTerminal_G_muI_zero (A : Finset (Fin n)) : IsTerminal (P.G (muI (fun _ => 0) A)) :=
  IsTerminal.ofIso P.G_zero (eqToIso (congrArg P.G (by simp [muI])))

variable (P s) in
/-- At `I = 0` the object schemes
`O_{I,S}` are the base. -/
noncomputable def isTerminal_OIS_zero (S : Finset (Fin n)) : IsTerminal (P.OIS (fun _ : Fin n => 0) s S) :=
  isTerminal_tensor (isTerminal_finProd _ fun _ => P.X_zero s)
    (isTerminal_finProd _ fun _ => isTerminal_G_muI_zero _)

variable (P) in
/-- At `I = 0` the label group
`K_I` is the base. -/
noncomputable def isTerminal_KI_zero : IsTerminal (P.KI (fun _ : Fin n => 0)) :=
  isTerminal_tensor (isTerminal_finProd _ fun _ => P.G_zero)
    (isTerminal_finProd _ fun _ => isTerminal_G_muI_zero _)

end GradedPermCat

end StableAdams.AlgebraicPermutativeCategories
