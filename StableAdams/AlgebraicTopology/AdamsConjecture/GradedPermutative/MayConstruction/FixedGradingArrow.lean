module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.MayConstruction.FixedGradingObject
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Fixed-grading May arrows are the points of `O_I × K_I`
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

namespace StableAdams.AlgebraicPermutativeCategories

open StrictPermCat

namespace GradedPermCat

variable {B : Scheme.{0}} {P : GradedPermCat (Over B)} {s : SimplexCategoryᵒᵖ} {T : Over B} {n : ℕ}
  {I : Fin n → ℕ}

lemma fixedOb_sing (o : T ⟶ P.OI I s) (u : Fin n) :
    ((fixedObEquiv P s T I).symm o).1.a {u} = rkO (I u) (yOf o u) :=
  congrFun (MayCoord.toOb_sing _) u

variable (P s T I) in
/-- Arrows of `𝒜(n)` over `T` whose source has fixed grading `I`. -/
def FixedMor : Type :=
  {f : MayMor (P.PC s T) n // ∀ u, ∃ y : T ⟶ P.Xs s (I u), f.src.a {u} = rkO (I u) y}

/-- A fixed-grading arrow is its source, its target and the arrow between them. -/
def fixedMorSigma : FixedMor P s T I ≃ Σ a : FixedOb P s T I, Σ b : MayOb (P.PC s T) n, MayHom a.1 b where
  toFun f := ⟨⟨f.1.src, f.2⟩, f.1.tgt, f.1.hom⟩
  invFun p := ⟨⟨p.1.1, p.2.1, p.2.2⟩, p.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The singleton labels out of the May object of a map into `O_I`. -/
noncomputable def labEquiv (o : T ⟶ P.OI I s) :
    (∀ u, {f : (P.PC s T).Mor // (P.PC s T).src f = ((fixedObEquiv P s T I).symm o).1.a {u}}) ≃
      (∀ u, T ⟶ P.G (I u)) :=
  Equiv.piCongrRight fun u =>
    (Equiv.subtypeEquivRight fun f => by rw [fixedOb_sing]; exact Iff.rfl).trans (arrFrom _ (yOf o u))

/-- The singleton coordinates of the target: `x_t g_t`. -/
noncomputable abbrev yAct (o : T ⟶ P.OI I s) (g : ∀ u, T ⟶ P.G (I u)) : ∀ u, T ⟶ P.Xs s (I u) :=
  fun u => lift (yOf o u) (g u) ≫ (P.act (I u) s).act

lemma tgt_labEquiv_symm (o : T ⟶ P.OI I s) (g : ∀ u, T ⟶ P.G (I u)) :
    (fun u => (P.PC s T).tgt ((labEquiv o).symm g u).1) = rkX (yAct o g) :=
  funext fun u => tgt_rkM _

/-- The comparison coordinates of the target, as the labels `h_A = c_A⁻¹ d_A`. -/
noncomputable def tgtCoordEquiv (o : T ⟶ P.OI I s) (g : ∀ u, T ⟶ P.G (I u)) :
    (∀ A : BigSub n, {f : (P.PC s T).Mor //
      (P.PC s T).src f = wT (fun u => (P.PC s T).tgt ((labEquiv o).symm g u).1) (sl A.1)}) ≃
      (∀ A : CompSub n, T ⟶ P.G (muI I A.1)) :=
  (Equiv.piCongrRight fun A => Equiv.subtypeEquivRight fun f => by rw [tgt_labEquiv_symm]).trans <|
    (compEquiv (yAct o g)).trans (Equiv.piCongrRight fun A => Equiv.mulLeft (cOf o A)⁻¹)

/-- Maps into a binary product. -/
noncomputable def prodHomEquiv (X Y : Over B) : (T ⟶ X ⊗ Y) ≃ (T ⟶ X) × (T ⟶ Y) where
  toFun f := (f ≫ fst _ _, f ≫ snd _ _)
  invFun p := lift p.1 p.2
  left_inv f := lift_fst_snd_comp f
  right_inv p := by simp

/-- Maps into `G^I = ∏ₜ G_{i_t}`. -/
noncomputable def GIEquiv : (T ⟶ P.GI I) ≃ (∀ u, T ⟶ P.G (I u)) where
  toFun k u := k ≫ finπ _ u
  invFun g := finLift _ g
  left_inv k := finProd_ext _ fun u => finLift_π _ _ _
  right_inv g := funext fun u => finLift_π _ _ _

/-- Maps into `H_I = ∏_{|A| ≥ 2} G_{μ_I(A)}`. -/
noncomputable def HIEquiv : (T ⟶ P.HI I) ≃ (∀ A : CompSub n, T ⟶ P.G (muI I A.1)) where
  toFun k A := k ≫ finπ _ ((compEnum n).symm A) ≫
    eqToHom (congrArg (fun A : CompSub n => P.G (muI I A.1)) ((compEnum n).apply_symm_apply A))
  invFun c := finLift _ fun k => c (compEnum n k)
  left_inv k := finProd_ext _ fun j => by
    dsimp only
    rw [finLift_π]
    exact congrArg (k ≫ ·) (finπ_eqToHom (fun k => P.G (muI I (compEnum n k).1)) ((compEnum n).symm_apply_apply j))
  right_inv c := funext fun A => by
    dsimp only
    rw [finLift_π_assoc]
    exact castG_dep ((compEnum n).apply_symm_apply A) c

variable (P s T I) in
/-- Fixed-grading arrows over `T` are
exactly the maps `T ⟶ O_I × K_I`. -/
noncomputable def fixedMorEquiv : FixedMor P s T I ≃ (T ⟶ P.OI I s ⊗ P.KI I) :=
  fixedMorSigma.trans <|
  (Equiv.sigmaCongrRight fun (a : FixedOb P s T I) => Equiv.sigmaCongrRight fun (b : MayOb (P.PC s T) n) =>
    mayHomEquivLab a.1 b).trans <|
  (Equiv.sigmaCongrRight fun (a : FixedOb P s T I) => labTgtEquiv a.1).trans <|
  (Equiv.sigmaCongrRight fun _ => Equiv.sigmaCongrRight fun _ =>
    obWithSingEquiv (fun f => P.isIso_pointW f) _).trans <|
  (Equiv.sigmaCongrLeft' (fixedObEquiv P s T I)).trans <|
  (Equiv.sigmaCongrRight fun o => Equiv.sigmaCongrLeft' (labEquiv o)).trans <|
  (Equiv.sigmaCongrRight fun o => Equiv.sigmaCongrRight fun g => tgtCoordEquiv o g).trans <|
  (Equiv.sigmaCongrRight fun _ => Equiv.sigmaEquivProd _ _).trans <|
  (Equiv.sigmaEquivProd _ _).trans <|
  (Equiv.prodCongr (Equiv.refl _)
    ((Equiv.prodCongr GIEquiv.symm HIEquiv.symm).trans (prodHomEquiv _ _).symm)).trans
  (prodHomEquiv _ _).symm

/-- The source of the arrow of a map `p : T ⟶ O_I × K_I` is the May object of `p ≫ fst`. -/
theorem fixedMorEquiv_symm_src (p : T ⟶ P.OI I s ⊗ P.KI I) :
    ((fixedMorEquiv P s T I).symm p).1.src = ((fixedObEquiv P s T I).symm (p ≫ fst _ _)).1 := rfl

/-! ### The target is the action -/

lemma actX_cast {a b : Fin n} (e : a = b) (x : T ⟶ P.Xs s (I a)) (g : T ⟶ P.G (I a)) :
    (lift x g ≫ (P.act (I a) s).act) ≫ P.castX I s e =
      lift (x ≫ P.castX I s e) (g ≫ eqToHom (congrArg (fun t => P.G (I t)) e)) ≫ (P.act (I b) s).act := by
  subst e; simp

lemma finπ_eqToHom' {m : ℕ} (F : Fin m → Over B) {j k : Fin m} (e : j = k) {X : Over B} (x : X ⟶ finProd m F) :
    (x ≫ finπ F j) ≫ eqToHom (congrArg F e) = x ≫ finπ F k := by
  subst e; simp

lemma yOf_act (o : T ⟶ P.OI I s) (k : T ⟶ P.KI I) (u : Fin n) :
    yOf (lift o k ≫ P.actMap I s Finset.univ) u = lift (yOf o u) (k ≫ P.gc I u) ≫ (P.act (I u) s).act := by
  show (lift o k ≫ P.actMap I s Finset.univ) ≫ P.xc I s Finset.univ (idx (Finset.mem_univ u)) ≫
    P.castX I s (sEnum_idx _) = _
  have := P.actMap_xc I o k (idx (Finset.mem_univ u))
  rw [Category.assoc, ← Category.assoc (P.actMap I s Finset.univ), ← Category.assoc (lift o k), this,
    actX_cast]
  congr 2
  simp only [gc]
  rw [← Category.assoc k]
  exact finπ_eqToHom' (fun t => P.G (I t)) (sEnum_idx (Finset.mem_univ u)) _ |>.trans (Category.assoc _ _ _)

lemma mul_eqToHom_G {A A' : CompSub n} (e : A = A') (a b : T ⟶ P.G (muI I A.1)) :
    (a * b) ≫ eqToHom (congrArg (fun A : CompSub n => P.G (muI I A.1)) e) =
      (a ≫ eqToHom (congrArg (fun A : CompSub n => P.G (muI I A.1)) e)) *
        (b ≫ eqToHom (congrArg (fun A : CompSub n => P.G (muI I A.1)) e)) := by
  subst e; simp

lemma cOf_act (o : T ⟶ P.OI I s) (k : T ⟶ P.KI I) (A : CompSub n) :
    cOf (lift o k ≫ P.actMap I s Finset.univ) A = cOf o A * HIEquiv (k ≫ P.hc I) A := by
  show (lift o k ≫ P.actMap I s Finset.univ) ≫ P.cc I s Finset.univ ≫ finπ _ _ ≫ eqToHom _ =
    (o ≫ P.cc I s Finset.univ ≫ finπ _ _ ≫ eqToHom _) * ((k ≫ P.hc I) ≫ finπ _ _ ≫ eqToHom _)
  rw [Category.assoc, actMap_cc_assoc, ← Category.assoc, mul_finπ, mul_eqToHom_G ((compEnum n).apply_symm_apply A)]
  simp only [Category.assoc]

/-- The target of the arrow of a map
`p : T ⟶ O_I × K_I` is the May object of the right action `p ≫ act`,
`(x_t, c_A)(g_t, h_A) = (x_t g_t, c_A h_A)`. -/
theorem fixedMorEquiv_symm_tgt (p : T ⟶ P.OI I s ⊗ P.KI I) :
    ((fixedMorEquiv P s T I).symm p).1.tgt = ((fixedObEquiv P s T I).symm (p ≫ P.actMap I s Finset.univ)).1 := by
  set o := p ≫ fst _ _ with ho
  set k := p ≫ snd _ _ with hk
  have hq : p ≫ P.actMap I s Finset.univ = lift o k ≫ P.actMap I s Finset.univ := by
    rw [ho, hk, lift_fst_snd_comp]
  rw [hq, fixedObEquiv_symm_val]
  set g : ∀ u, T ⟶ P.G (I u) := GIEquiv (k ≫ fst _ _) with hg
  set h : ∀ A : CompSub n, T ⟶ P.G (muI I A.1) := HIEquiv (k ≫ snd _ _) with hh
  show ((obWithSingEquiv (fun f => P.isIso_pointW f) _).symm ((tgtCoordEquiv o g).symm h)).1 = _
  rw [obWithSingEquiv_symm_val]
  have hy : yAct o g = yOf (lift o k ≫ P.actMap I s Finset.univ) := funext fun u => by
    rw [yOf_act]; rfl
  have hx := (tgt_labEquiv_symm o g).trans (congrArg rkX hy)
  congr 1
  refine MayCoord.ext' hx (funext fun A => ?_)
  show extE _ ((tgtCoordEquiv o g).symm h) A = extE _ (cArr (lift o k ≫ P.actMap I s Finset.univ)) A
  unfold extE
  split_ifs with hA
  · rw [cArr_val]
    show rkM (lr I (sl A)) (lift (rkW (yAct o g) (sl A)) (((Equiv.mulLeft (cOf o ⟨A, hA⟩)⁻¹).symm (h ⟨A, hA⟩)) ≫
      eqToHom (congrArg P.G (lr_sl I A).symm))) = _
    rw [Equiv.mulLeft_symm_apply, inv_inv, cOf_act, hy]
  · rw [hx]

end GradedPermCat

end StableAdams.AlgebraicPermutativeCategories
