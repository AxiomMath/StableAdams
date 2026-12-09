module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.DegreewiseInvariance.CoefficientFamily
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Base cases of degreewise hammock invariance

For `degreewise-hammock-relative-homotopy-invariance`, the words of length `≤ 1`:

* the empty word: `Z_∅(x, y)` has at most one object (none unless `x = y`) and only identity
  arrows, so the entrywise map is an isomorphism of nerves when the object map is bijective
  (`weak_empty`);
* one positive letter: `Z_+(x, y)` is discrete on `C(x, y)` (its endpoint verticals are
  identities), so `diag N Z_+(C_•, U_•; x, y) ≅ C(x, y)` (`colP`), and the fixed-word map is the
  hom-map `C(x, y) → D(F x, F y)` (`weak_plus`);
* one negative letter: `Z_-(x, y)` is discrete on `U(y, x)`; the fixed-word map is the marked
  hom-map (`weak_minus`).
-/

open CategoryTheory Limits Opposite Simplicial

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockInvariance.HamInv

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.HSplit
  StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.HamEnd StableAdams.GammaSpaceHomotopyTheory.Bisimplicial

/-- The one-letter words. -/
abbrev wP : SWord := ⟨1, fun _ => true⟩
abbrev wM : SWord := ⟨1, fun _ => false⟩

lemma fin1_eq (p : Fin 1) : p = 0 := Subsingleton.elim _ _

section Generic

variable {C : Type*} [Category C] {W : MorphismProperty C} [W.IsMultiplicative]

lemma eqToHom_mem {a b : C} (h : a = b) : W (eqToHom h) := by subst h; exact W.id_mem _

/-! #### One positive letter -/

section Plus

variable {x y : C}

/-- The column of a one-letter positive hammock. -/
def colP (A : Ham W wP x y) : x ⟶ y :=
  eqToHom A.src.symm ≫ A.G.map (fwdGen wP 0 rfl) ≫ eqToHom A.tgt

lemma obP0 (p : Fin wP.n) : (fun i : Fin 2 => if i.val = 0 then x else y) p.castSucc = x := by
  rw [fin1_eq p]; rfl

lemma obP1 (p : Fin wP.n) : y = (fun i : Fin 2 => if i.val = 0 then x else y) p.succ := by
  rw [fin1_eq p]; rfl

/-- The one-letter positive hammock with column `f`. -/
def mkP (f : x ⟶ y) : Ham W wP x y where
  G := mkPre (fun i : Fin 2 => if i.val = 0 then x else y)
    (fun p _ => eqToHom (obP0 p) ≫ f ≫ eqToHom (obP1 p)) (fun _ h => absurd h (by simp [wP]))
  src := rfl
  tgt := rfl
  bwd e he := absurd he (by simp [sign, wP])

lemma colP_mkP (f : x ⟶ y) : colP (W := W) (mkP f) = f := by
  simp only [colP, mkP]
  erw [mkPre_map_fwd]
  show eqToHom (rfl : x = x) ≫ (eqToHom (rfl : x = x) ≫ f ≫ eqToHom (rfl : y = y)) ≫
    eqToHom (rfl : y = y) = f
  simp

lemma mkP_colP (A : Ham W wP x y) : mkP (colP A) = A := by
  apply Ham.ext
  refine pre_ext (fun i => ?_) (fun p h => ?_) (fun p h => absurd h (by simp [wP]))
  · change (if i.val = 0 then x else y) = A.G.obj i
    rcases i with ⟨_ | _ | i, hi⟩
    · exact A.src.symm
    · exact A.tgt.symm
    · simp at hi
  · obtain rfl := fin1_eq p
    refine (mkPre_map_fwd (C := C) (w := wP) (fun i : Fin 2 => if i.val = 0 then x else y)
      (fun p _ => eqToHom (obP0 p) ≫ colP A ≫ eqToHom (obP1 p))
      (fun _ h => absurd h (by simp)) 0 h).trans ?_
    simp only [colP, Category.assoc, eqToHom_trans_assoc]
    erw [eqToHom_trans]
    rfl

lemma conj_eq_of_sq {a b a' b' c d : C} (f : a ⟶ b) (g : a' ⟶ b') (ha : a = a') (hb : b = b')
    (h : f ≫ eqToHom hb = eqToHom ha ≫ g) (p : c = a) (q : b = d) (p' : c = a') (q' : b' = d) :
    eqToHom p ≫ f ≫ eqToHom q = eqToHom p' ≫ g ≫ eqToHom q' := by
  subst ha hb
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at h
  subst h
  rfl

lemma colP_eq_of_hom {A B : Ham W wP x y} (f : A ⟶ B) : colP A = colP B := by
  have hn := (f : HamHom A B).nat (fwdGen wP 0 rfl)
  have h0 := (f : HamHom A B).src
  have h1 := (f : HamHom A B).tgt
  change _ ≫ (f : HamHom A B).v (toV (Fin.last 1)) = (f : HamHom A B).v (toV 0) ≫ _ at hn
  rw [h0, h1] at hn
  exact conj_eq_of_sq _ _ _ _ hn _ _ _ _

lemma eq_of_hom_P {A B : Ham W wP x y} (f : A ⟶ B) : A = B := by
  rw [← mkP_colP A, ← mkP_colP B, colP_eq_of_hom f]

instance (A B : Ham W wP x y) : Subsingleton (A ⟶ B) := by
  constructor
  intro f g
  ext i
  rcases i with ⟨_ | _ | i, hi⟩
  · exact (f : HamHom A B).src.trans (g : HamHom A B).src.symm
  · exact (f : HamHom A B).tgt.trans (g : HamHom A B).tgt.symm
  · simp at hi

lemma colP_relMap {D : Type*} [Category D] {V : MorphismProperty D} [V.IsMultiplicative]
    (G : C ⥤ D) (hG : W ≤ V.inverseImage G) (A : Ham W wP x y) :
    colP ((relMap V G hG wP x y).obj A) = G.map (colP A) := by
  simp only [colP, Functor.map_comp]
  erw [eqToHom_map, eqToHom_map]
  rfl

lemma chain_const_P {n : ℕ} (c : ComposableArrows (Ham W wP x y) n) (i : Fin (n + 1)) :
    c.obj i = c.obj 0 :=
  (eq_of_hom_P (c.map (homOfLE (Fin.zero_le i)))).symm

lemma chain_ext_P {n : ℕ} {c c' : ComposableArrows (Ham W wP x y) n} (h : c.obj 0 = c'.obj 0) :
    c = c' :=
  CategoryTheory.Functor.ext (fun i => (chain_const_P c i).trans (h.trans (chain_const_P c' i).symm))
    fun _ _ _ => Subsingleton.elim _ _

end Plus

/-! #### One negative letter -/

section Minus

variable {x y : C}

/-- The (backward) column of a one-letter negative hammock. -/
def colM (A : Ham W wM x y) : y ⟶ x :=
  eqToHom A.tgt.symm ≫ A.G.map (bwdGen wM 0 rfl) ≫ eqToHom A.src

lemma colM_mem (A : Ham W wM x y) : W (colM A) :=
  W.comp_mem _ _ (eqToHom_mem _) (W.comp_mem _ _ (A.bwd _ rfl) (eqToHom_mem _))

lemma obM0 (p : Fin wM.n) : x = (fun i : Fin 2 => if i.val = 0 then x else y) p.castSucc := by
  rw [fin1_eq p]; rfl

lemma obM1 (p : Fin wM.n) : (fun i : Fin 2 => if i.val = 0 then x else y) p.succ = y := by
  rw [fin1_eq p]; rfl

/-- The one-letter negative hammock with column `g`. -/
def mkM (g : y ⟶ x) (hg : W g) : Ham W wM x y where
  G := mkPre (fun i : Fin 2 => if i.val = 0 then x else y) (fun _ h => absurd h (by simp))
    (fun p _ => eqToHom (obM1 p) ≫ g ≫ eqToHom (obM0 p))
  src := rfl
  tgt := rfl
  bwd e he := by
    obtain ⟨p, ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩⟩ := e
    · exact absurd h (by simp)
    · change W ((mkPre _ _ _).map (bwdGen wM p h))
      rw [mkPre_map_bwd]
      exact W.comp_mem _ _ (eqToHom_mem _) (W.comp_mem _ _ hg (eqToHom_mem _))

lemma colM_mkM (g : y ⟶ x) (hg : W g) : colM (mkM g hg) = g := by
  simp only [colM, mkM]
  erw [mkPre_map_bwd]
  show eqToHom (rfl : y = y) ≫ (eqToHom (rfl : y = y) ≫ g ≫ eqToHom (rfl : x = x)) ≫
    eqToHom (rfl : x = x) = g
  simp

lemma mkM_colM (A : Ham W wM x y) : mkM (colM A) (colM_mem A) = A := by
  apply Ham.ext
  refine pre_ext (fun i => ?_) (fun p h => absurd h (by simp)) (fun p h => ?_)
  · change (if i.val = 0 then x else y) = A.G.obj i
    rcases i with ⟨_ | _ | i, hi⟩
    · exact A.src.symm
    · exact A.tgt.symm
    · simp at hi
  · obtain rfl := fin1_eq p
    refine (mkPre_map_bwd (C := C) (w := wM) (fun i : Fin 2 => if i.val = 0 then x else y)
      (fun _ h => absurd h (by simp))
      (fun p _ => eqToHom (obM1 p) ≫ colM A ≫ eqToHom (obM0 p)) 0 h).trans ?_
    simp only [colM, Category.assoc, eqToHom_trans_assoc]
    erw [eqToHom_trans]
    rfl

lemma colM_eq_of_hom {A B : Ham W wM x y} (f : A ⟶ B) : colM A = colM B := by
  have hn := (f : HamHom A B).nat (bwdGen wM 0 rfl)
  have h0 := (f : HamHom A B).src
  have h1 := (f : HamHom A B).tgt
  change _ ≫ (f : HamHom A B).v (toV 0) = (f : HamHom A B).v (toV (Fin.last 1)) ≫ _ at hn
  rw [h0, h1] at hn
  exact conj_eq_of_sq _ _ _ _ hn _ _ _ _

lemma eq_of_hom_M {A B : Ham W wM x y} (f : A ⟶ B) : A = B := by
  rw [← mkM_colM A, ← mkM_colM B]
  congr 1
  exact colM_eq_of_hom f

instance (A B : Ham W wM x y) : Subsingleton (A ⟶ B) := by
  constructor
  intro f g
  ext i
  rcases i with ⟨_ | _ | i, hi⟩
  · exact (f : HamHom A B).src.trans (g : HamHom A B).src.symm
  · exact (f : HamHom A B).tgt.trans (g : HamHom A B).tgt.symm
  · simp at hi

lemma colM_relMap {D : Type*} [Category D] {V : MorphismProperty D} [V.IsMultiplicative]
    (G : C ⥤ D) (hG : W ≤ V.inverseImage G) (A : Ham W wM x y) :
    colM ((relMap V G hG wM x y).obj A) = G.map (colM A) := by
  simp only [colM, Functor.map_comp]
  erw [eqToHom_map, eqToHom_map]
  rfl

lemma chain_const_M {n : ℕ} (c : ComposableArrows (Ham W wM x y) n) (i : Fin (n + 1)) :
    c.obj i = c.obj 0 :=
  (eq_of_hom_M (c.map (homOfLE (Fin.zero_le i)))).symm

lemma chain_ext_M {n : ℕ} {c c' : ComposableArrows (Ham W wM x y) n} (h : c.obj 0 = c'.obj 0) :
    c = c' :=
  CategoryTheory.Functor.ext (fun i => (chain_const_M c i).trans (h.trans (chain_const_M c' i).symm))
    fun _ _ _ => Subsingleton.elim _ _

end Minus

/-! #### The empty word -/

/-- The empty word. -/
abbrev wE : SWord := ⟨0, Fin.elim0⟩

section Empty

variable {x y : C}

lemma vtxE (i : Vtx wE) : i = toV 0 := Subsingleton.elim (α := Fin 1) _ _

lemma hamE_eq (A B : Ham W wE x y) : A = B := by
  apply Ham.ext
  refine pre_ext (fun i => ?_) (fun p => p.elim0) (fun p => p.elim0)
  rw [vtxE i]
  exact A.src.trans B.src.symm

lemma hamE_obj_eq (A : Ham W wE x y) : x = y := A.src.symm.trans A.tgt

instance (A B : Ham W wE x y) : Subsingleton (A ⟶ B) := by
  constructor
  intro f g
  ext i
  rw [vtxE i]
  exact (f : HamHom A B).src.trans (g : HamHom A B).src.symm

/-- The unique hammock of the empty word at `x`. -/
def mkE (x : C) : Ham W wE x x where
  G := mkPre (fun _ => x) (fun p => p.elim0) (fun p => p.elim0)
  src := rfl
  tgt := rfl
  bwd e _ := e.p.elim0

variable {D : Type*} [Category D] {V : MorphismProperty D} [V.IsMultiplicative]
  (G : C ⥤ D) (hG : W ≤ V.inverseImage G)

lemma relMapE_bijective (hinj : Function.Injective G.obj) :
    Function.Bijective (relMap V G hG wE x y).obj := by
  refine ⟨fun A B _ => hamE_eq A B, fun B => ?_⟩
  obtain rfl : x = y := hinj (hamE_obj_eq B)
  exact ⟨mkE x, hamE_eq _ _⟩

instance relMapE_faithful : (relMap V G hG wE x y).Faithful where
  map_injective _ := Subsingleton.elim _ _

instance relMapE_full : (relMap V G hG wE x y).Full where
  map_surjective {A B} _ := by
    obtain rfl := hamE_eq A B
    exact ⟨𝟙 A, Subsingleton.elim _ _⟩

end Empty

end Generic

/-! ### The bisimplicial base cases -/

section Bis

open SimplicialCategory

variable {C : Type u} [Category.{u} C] [SimplicialCategory C]
  {D : Type u} [Category.{u} D] [SimplicialCategory D]
  {M : DegMarking C} {M' : DegMarking D} (F : RelSF M M')

/-- **Base case: the empty word.** -/
theorem weak_empty (hinj : Function.Injective F.obj) (x y : C) :
    SSetW.IsWeakEquivalence (diag.map (degAMap F wE x y)) := by
  have : ∀ k, IsIso ((degAMap F wE x y).app k) := fun k =>
    @isIso_nerveMap_of_bijective _ _ _ _ _ (relMapE_bijective (degF F _) (degF_rel F _) hinj)
      (relMapE_full _ _) (relMapE_faithful _ _)
  have : IsIso (degAMap F wE x y) := NatIso.isIso_of_isIso_app _
  exact SSetW.isWeakEquivalence_of_isIso _

variable (M) in
/-- The column map `diag N Z_+(C_•, U_•; x, y) ⟶ C(x, y)`. -/
def colMapP (x y : C) : diag.obj (degA M wP x y) ⟶ sHom x y where
  app n := TypeCat.ofHom fun (c : ComposableArrows (Ham (M.U n.unop.len) wP (toDeg n.unop.len x)
    (toDeg n.unop.len y)) n.unop.len) => (colP (c.obj 0) : (sHom x y).obj n)
  naturality n m θ := by
    ext (c : ComposableArrows (Ham (M.U n.unop.len) wP (toDeg n.unop.len x)
      (toDeg n.unop.len y)) n.unop.len)
    obtain ⟨j, hj⟩ : ∃ j, (((diag.obj (degA M wP x y)).map θ c : ComposableArrows (Ham
        (M.U m.unop.len) wP (toDeg m.unop.len x) (toDeg m.unop.len y)) m.unop.len)).obj 0 =
        (relMap (M.U m.unop.len) (opF θ.unop) (M.compat θ.unop) wP (toDeg _ x) (toDeg _ y)).obj
          (c.obj j) := ⟨_, rfl⟩
    change colP (((diag.obj (degA M wP x y)).map θ c : ComposableArrows (Ham
        (M.U m.unop.len) wP (toDeg m.unop.len x) (toDeg m.unop.len y)) m.unop.len).obj 0) =
      (opF θ.unop).map (colP (c.obj 0))
    rw [hj]
    exact (colP_relMap (opF θ.unop) (M.compat θ.unop) (c.obj j)).trans
      (congrArg (opF θ.unop).map (congrArg colP (chain_const_P c j)))

instance isIso_colMapP (x y : C) : IsIso (colMapP M x y) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ (colMapP M x y) fun n => ?_
  rw [isIso_iff_bijective]
  refine ⟨fun c c' h => ?_, fun f => ⟨(Functor.const _).obj (mkP (W := M.U n.unop.len)
    (x := toDeg n.unop.len x) (y := toDeg n.unop.len y) f), colP_mkP (W := M.U n.unop.len)
      (x := toDeg n.unop.len x) (y := toDeg n.unop.len y) f⟩⟩
  change colP ((c : ComposableArrows (Ham (M.U n.unop.len) wP (toDeg n.unop.len x)
    (toDeg n.unop.len y)) n.unop.len).obj 0) = colP ((c' : ComposableArrows (Ham (M.U n.unop.len)
      wP (toDeg n.unop.len x) (toDeg n.unop.len y)) n.unop.len).obj 0) at h
  exact chain_ext_P (by rw [← mkP_colP (c.obj 0), ← mkP_colP (c'.obj 0), h])

lemma colMapP_sq (x y : C) :
    colMapP M x y ≫ F.hom x y =
      diag.map (degAMap F wP x y) ≫ colMapP M' (F.obj x) (F.obj y) := by
  ext n (c : ComposableArrows (Ham (M.U n.unop.len) wP (toDeg n.unop.len x)
      (toDeg n.unop.len y)) n.unop.len)
  exact (colP_relMap (degF F n.unop.len) (degF_rel F _) (c.obj 0)).symm

/-- **Base case: one positive letter.** -/
theorem weak_plus (x y : C) (h : SSetW.IsWeakEquivalence (F.hom x y)) :
    SSetW.IsWeakEquivalence (diag.map (degAMap F wP x y)) := by
  have e : diag.map (degAMap F wP x y) =
      colMapP M x y ≫ F.hom x y ≫ inv (colMapP M' (F.obj x) (F.obj y)) := by
    rw [← Category.assoc, colMapP_sq, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [e]
  exact (SSetW.isWeakEquivalence_of_isIso _).comp (h.comp (SSetW.isWeakEquivalence_of_isIso _))

variable (M) in
/-- The column map `diag N Z_-(C_•, U_•; x, y) ⟶ U(y, x)`. -/
def colMapM (x y : C) : diag.obj (degA M wM x y) ⟶ mHom M id y x where
  app n := TypeCat.ofHom fun (c : ComposableArrows (Ham (M.U n.unop.len) wM (toDeg n.unop.len x)
    (toDeg n.unop.len y)) n.unop.len) => (⟨colM (c.obj 0), colM_mem _⟩ : (mHom M id y x).obj n)
  naturality n m θ := by
    ext (c : ComposableArrows (Ham (M.U n.unop.len) wM (toDeg n.unop.len x)
      (toDeg n.unop.len y)) n.unop.len)
    apply Subtype.ext
    obtain ⟨j, hj⟩ : ∃ j, (((diag.obj (degA M wM x y)).map θ c : ComposableArrows (Ham
        (M.U m.unop.len) wM (toDeg m.unop.len x) (toDeg m.unop.len y)) m.unop.len)).obj 0 =
        (relMap (M.U m.unop.len) (opF θ.unop) (M.compat θ.unop) wM (toDeg _ x) (toDeg _ y)).obj
          (c.obj j) := ⟨_, rfl⟩
    change colM (((diag.obj (degA M wM x y)).map θ c : ComposableArrows (Ham
        (M.U m.unop.len) wM (toDeg m.unop.len x) (toDeg m.unop.len y)) m.unop.len).obj 0) =
      (opF θ.unop).map (colM (c.obj 0))
    rw [hj]
    exact (colM_relMap (opF θ.unop) (M.compat θ.unop) (c.obj j)).trans
      (congrArg (opF θ.unop).map (congrArg colM (chain_const_M c j)))

instance isIso_colMapM (x y : C) : IsIso (colMapM M x y) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ (colMapM M x y) fun n => ?_
  rw [isIso_iff_bijective]
  refine ⟨fun c c' h => ?_, fun g => ⟨(Functor.const _).obj (mkM g.1 g.2),
    Subtype.ext (colM_mkM g.1 g.2)⟩⟩
  have h' := congrArg Subtype.val h
  change colM ((c : ComposableArrows (Ham (M.U n.unop.len) wM (toDeg n.unop.len x)
    (toDeg n.unop.len y)) n.unop.len).obj 0) = colM ((c' : ComposableArrows (Ham (M.U n.unop.len)
      wM (toDeg n.unop.len x) (toDeg n.unop.len y)) n.unop.len).obj 0) at h'
  refine chain_ext_M ?_
  rw [← mkM_colM (c.obj 0), ← mkM_colM (c'.obj 0)]
  congr 1

lemma colMapM_sq (x y : C) :
    colMapM M x y ≫ (markedSFun F).app y x =
      diag.map (degAMap F wM x y) ≫ colMapM M' (F.obj x) (F.obj y) := by
  ext n (c : ComposableArrows (Ham (M.U n.unop.len) wM (toDeg n.unop.len x)
      (toDeg n.unop.len y)) n.unop.len)
  exact Subtype.ext (colM_relMap (degF F n.unop.len) (degF_rel F _) (c.obj 0)).symm

/-- **Base case: one negative letter.** -/
theorem weak_minus (x y : C) (h : SSetW.IsWeakEquivalence ((markedSFun F).app y x)) :
    SSetW.IsWeakEquivalence (diag.map (degAMap F wM x y)) := by
  have hc : SSetW.IsWeakEquivalence (colMapM M x y ≫ (markedSFun F).app y x) :=
    (SSetW.isWeakEquivalence_of_isIso _).comp h
  rw [colMapM_sq] at hc
  exact SSetW.IsWeakEquivalence.of_comp_left
    (@SSetW.isWeakEquivalence_of_isIso _ _ (colMapM M' (F.obj x) (F.obj y)) (isIso_colMapM (M := M') _ _)) hc

end Bis

end StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockInvariance.HamInv
