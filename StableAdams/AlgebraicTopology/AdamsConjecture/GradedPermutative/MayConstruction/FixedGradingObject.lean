module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ActionCategory.FixedRankPoints
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.MayConstruction.RepresentingScheme
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.MayConstruction.FixedGradingModel
public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.Discrete.CoordinateNaturality
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Fixed-grading May objects are the points of `O_I`
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

namespace StableAdams.AlgebraicPermutativeCategories

open StrictPermCat

namespace GradedPermCat

variable {B : Scheme.{0}} {P : GradedPermCat (Over B)} {s : SimplexCategoryᵒᵖ} {T : Over B} {n : ℕ}
  (I : Fin n → ℕ)

/-- The rank of the ordered tensor of a list of singletons. -/
abbrev lr (L : List (Fin n)) : ℕ := (L.map I).sum

lemma lr_sl (A : Finset (Fin n)) : lr I (sl A) = muI I A := by
  rw [lr, ← List.sum_toFinset _ (sl_nodup A), sl_toFinset]; rfl

variable {I}

/-- The ordered product `T ⟶ X^{lr L}` of singleton coordinates along a list. -/
noncomputable def rkW (y : ∀ u, T ⟶ P.Xs s (I u)) : (L : List (Fin n)) → (T ⟶ P.Xs s (lr I L))
  | [] => toUnit T ≫ P.pt 0 s
  | u :: L => lift (y u) (rkW y L) ≫ P.tX (I u) (lr I L) s

/-- The singleton objects of rank `i_u` given by coordinates. -/
noncomputable abbrev rkX (y : ∀ u, T ⟶ P.Xs s (I u)) : Fin n → (P.PC s T).Ob := fun u => rkO (I u) (y u)

/-- The ordered tensor of rank-`i_u` singletons is the rank-`lr L` point of their ordered product. -/
lemma wT_rkW (y : ∀ u, T ⟶ P.Xs s (I u)) :
    ∀ L : List (Fin n), wT (rkX y) L = rkO (lr I L) (rkW y L)
  | [] => unitW_rk
  | u :: L => by
    show (P.PC s T).tensorOb (rkO (I u) (y u)) (wT (rkX y) L) = _
    rw [wT_rkW y L]
    exact tensObW_rk _ _

variable (P s T I) in
/-- Fixed-grading May objects of `𝒜(n)` over `T`: singleton objects of rank `i_t`. -/
def FixedOb : Type :=
  {a : MayOb (P.PC s T) n // ∀ u, ∃ y : T ⟶ P.Xs s (I u), a.a {u} = rkO (I u) y}

/-- Fixed-rank singleton objects are their coordinates. -/
noncomputable def singEquiv :
    {x : Fin n → (P.PC s T).Ob // ∀ u, ∃ y : T ⟶ P.Xs s (I u), x u = rkO (I u) y} ≃ (∀ u, T ⟶ P.Xs s (I u)) where
  toFun x u := (x.2 u).choose
  invFun y := ⟨fun u => rkO (I u) (y u), fun u => ⟨y u, rfl⟩⟩
  left_inv x := Subtype.ext (funext fun u => ((x.2 u).choose_spec).symm)
  right_inv y := funext fun u => (rkO_injective ((⟨y u, rfl⟩ : ∃ y', rkO (I u) (y u) = rkO (I u) y').choose_spec)).symm

/-- Transport of a map into `G` along an equality of ranks. -/
def castGr {a b : ℕ} (h : a = b) : (T ⟶ P.G a) ≃ (T ⟶ P.G b) where
  toFun g := g ≫ eqToHom (congrArg P.G h)
  invFun g := g ≫ eqToHom (congrArg P.G h.symm)
  left_inv g := by simp
  right_inv g := by simp

/-- The comparison arrows out of ordered tensors of fixed-rank singletons are their group labels. -/
noncomputable def compEquiv (y : ∀ u, T ⟶ P.Xs s (I u)) :
    (∀ A : BigSub n, {f : (P.PC s T).Mor // (P.PC s T).src f = wT (rkX y) (sl A.1)}) ≃
      (∀ A : CompSub n, T ⟶ P.G (muI I A.1)) :=
  Equiv.piCongrRight fun A =>
    ((Equiv.subtypeEquivRight fun f => by rw [wT_rkW]; exact Iff.rfl).trans (arrFrom _ (rkW y (sl A.1)))).trans
      (castGr (lr_sl I A.1))

lemma finπ_eqToHom {m : ℕ} (F : Fin m → Over B) {j k : Fin m} (e : j = k) :
    finπ F j ≫ eqToHom (congrArg F e) = finπ F k := by
  subst e; simp

lemma castX_dep {a b : Fin n} (e : a = b) (y : ∀ u, T ⟶ P.Xs s (I u)) : y a ≫ P.castX I s e = y b := by
  subst e; simp

lemma castG_dep {a b : CompSub n} (e : a = b) (c : ∀ A : CompSub n, T ⟶ P.G (muI I A.1)) :
    c a ≫ eqToHom (congrArg (fun A : CompSub n => P.G (muI I A.1)) e) = c b := by
  subst e; simp

/-- Maps into `O_I` are the singleton and comparison coordinates. -/
noncomputable def OIEquiv : ((∀ u, T ⟶ P.Xs s (I u)) × (∀ A : CompSub n, T ⟶ P.G (muI I A.1))) ≃ (T ⟶ P.OI I s) where
  toFun p := lift (finLift _ fun k => p.1 (sEnum Finset.univ k)) (finLift _ fun k => p.2 (compEnum n k))
  invFun o := (fun u => o ≫ P.xc I s Finset.univ (idx (Finset.mem_univ u)) ≫ P.castX I s (sEnum_idx _),
    fun A => o ≫ P.cc I s Finset.univ ≫ finπ _ ((compEnum n).symm A) ≫
      eqToHom (congrArg (fun A : CompSub n => P.G (muI I A.1)) ((compEnum n).apply_symm_apply A)))
  left_inv p := by
    obtain ⟨y, c⟩ := p
    refine Prod.ext (funext fun u => ?_) (funext fun A => ?_)
    · show lift _ _ ≫ (fst _ _ ≫ finπ _ _) ≫ _ = y u
      rw [Category.assoc, lift_fst_assoc, finLift_π_assoc, castX_dep]
    · show lift _ _ ≫ snd _ _ ≫ _ = c A
      rw [lift_snd_assoc, finLift_π_assoc]
      exact castG_dep ((compEnum n).apply_symm_apply A) c
  right_inv o := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst]
      refine finProd_ext _ fun k => ?_
      rw [finLift_π]
      exact (congrArg (o ≫ ·) (P.xc_cast I s (idx_sEnum Finset.univ k))).trans (Category.assoc _ _ _).symm
    · rw [lift_snd]
      refine finProd_ext _ fun k => ?_
      rw [finLift_π]
      have := finπ_eqToHom (fun k => P.G (muI I (compEnum n k).1)) ((compEnum n).symm_apply_apply k)
      exact (congrArg (fun q => o ≫ snd _ _ ≫ q) this).trans (Category.assoc _ _ _).symm

/-- Sigma types with a condition on the first component. -/
def subtypeSigmaEquiv {α : Type*} {Φ : α → Type*} (R : α → Prop) :
    {p : Σ x, Φ x // R p.1} ≃ Σ x : {x // R x}, Φ x.1 where
  toFun p := ⟨⟨p.1.1, p.2⟩, p.1.2⟩
  invFun q := ⟨⟨q.1.1, q.2⟩, q.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (P s T I) in
/-- Fixed-grading May objects over
`T` are exactly the maps `T ⟶ O_I`. -/
noncomputable def fixedObEquiv : FixedOb P s T I ≃ (T ⟶ P.OI I s) :=
  (Equiv.subtypeEquiv (mayObEquivCoord (𝒜 := P.PC s T) (n := n)) fun _ => Iff.rfl).trans <|
  (Equiv.subtypeEquiv (coordSplit fun f => P.isIso_pointW f) fun _ => Iff.rfl).trans <|
  (subtypeSigmaEquiv _).trans <|
  (Equiv.sigmaCongrLeft' singEquiv).trans <|
  (Equiv.sigmaCongrRight fun y => compEquiv y).trans <|
  (Equiv.sigmaEquivProd _ _).trans OIEquiv

/-- The singleton coordinates of a map into `O_I`. -/
noncomputable abbrev yOf (o : T ⟶ P.OI I s) : ∀ u, T ⟶ P.Xs s (I u) := (OIEquiv.symm o).1

/-- The comparison coordinates of a map into `O_I`. -/
noncomputable abbrev cOf (o : T ⟶ P.OI I s) : ∀ A : CompSub n, T ⟶ P.G (muI I A.1) := (OIEquiv.symm o).2

/-- The comparison arrow `c_A : w_A ⟶ a_A` of the May object of a map into `O_I`. -/
noncomputable abbrev cArr (o : T ⟶ P.OI I s) (A : BigSub n) :
    {f : (P.PC s T).Mor // (P.PC s T).src f = wT (rkX (yOf o)) (sl A.1)} :=
  (compEquiv (yOf o)).symm (cOf o) A

lemma cArr_val (o : T ⟶ P.OI I s) (A : BigSub n) :
    (cArr o A).1 = rkM (lr I (sl A.1)) (lift (rkW (yOf o) (sl A.1))
      (cOf o A ≫ eqToHom (congrArg P.G (lr_sl I A.1).symm))) := rfl

/-- The May object of a map into `O_I`. -/
lemma fixedObEquiv_symm_val (o : T ⟶ P.OI I s) :
    ((fixedObEquiv P s T I).symm o).1 = MayCoord.toOb ((coordSplit fun f => P.isIso_pointW f).symm
      ⟨rkX (yOf o), cArr o⟩) := rfl

/-! ### Naturality in the test object -/

variable {T' : Over B} (v : T' ⟶ T)

lemma bc_rkO {r : ℕ} (y : T ⟶ P.Xs s r) : (P.bc s v).obj (rkO r y) = rkO r (v ≫ y) :=
  Subtype.ext (by
    show v.left ≫ y.left ≫ P.ιO s r = (v ≫ y).left ≫ P.ιO s r
    rw [Over.comp_left, Category.assoc])

lemma bc_rkM {r : ℕ} (z : T ⟶ P.Ms s r) : (P.bc s v).map (rkM r z) = rkM r (v ≫ z) :=
  Subtype.ext (by
    show v.left ≫ z.left ≫ P.ιM s r = (v ≫ z).left ≫ P.ιM s r
    rw [Over.comp_left, Category.assoc])

lemma rkW_comp (y : ∀ u, T ⟶ P.Xs s (I u)) : ∀ L : List (Fin n), rkW (fun u => v ≫ y u) L = v ≫ rkW y L
  | [] => by
    show toUnit T' ≫ P.pt 0 s = v ≫ toUnit T ≫ P.pt 0 s
    rw [← Category.assoc, toUnit_unique (v ≫ toUnit T) (toUnit T')]
  | u :: L => by
    show lift (v ≫ y u) (rkW (fun u => v ≫ y u) L) ≫ _ = v ≫ lift (y u) (rkW y L) ≫ _
    rw [rkW_comp y L]
    exact (congrArg (· ≫ P.tX (I u) (lr I L) s) (comp_lift v (y u) (rkW y L))).symm.trans (Category.assoc _ _ _)

lemma OIEquiv_symm_comp (o : T ⟶ P.OI I s) :
    OIEquiv.symm (v ≫ o) = (fun u => v ≫ yOf o u, fun A => v ≫ cOf o A) := by
  simp only [yOf, cOf, OIEquiv, Equiv.coe_fn_symm_mk, Category.assoc]

variable (P s I) in
/-- Base change of fixed-grading May objects. -/
noncomputable def FixedOb.map (a : FixedOb P s T I) : FixedOb P s T' I :=
  ⟨a.1.map n (P.bc s v), fun u => by
    obtain ⟨y, hy⟩ := a.2 u
    exact ⟨v ≫ y, by rw [← bc_rkO, ← hy]; rfl⟩⟩

/-- Representability: the
identification of fixed-grading May objects with maps into `O_I` is natural in the test object. -/
theorem fixedObEquiv_symm_comp (o : T ⟶ P.OI I s) :
    (fixedObEquiv P s T' I).symm (v ≫ o) = FixedOb.map P s I v ((fixedObEquiv P s T I).symm o) := by
  apply Subtype.ext
  show _ = MayOb.map n (P.bc s v) ((fixedObEquiv P s T I).symm o).1
  rw [fixedObEquiv_symm_val, fixedObEquiv_symm_val, MayCoord.toOb_map]
  congr 1
  have hy : yOf (v ≫ o) = fun u => v ≫ yOf o u := by rw [yOf, OIEquiv_symm_comp]
  have hc : ∀ A, cOf (v ≫ o) A = v ≫ cOf o A := fun A => by rw [cOf, OIEquiv_symm_comp]
  refine MayCoord.ext' (funext fun u => ?_) (funext fun A => ?_)
  · show rkO (I u) (yOf (v ≫ o) u) = (P.bc s v).obj (rkO (I u) (yOf o u))
    rw [bc_rkO, hy]
  · show extE (rkX (yOf (v ≫ o))) (cArr (v ≫ o)) A = (P.bc s v).map (extE (rkX (yOf o)) (cArr o) A)
    unfold extE
    split_ifs with h
    · rw [cArr_val, cArr_val, bc_rkM, comp_lift, hc, Category.assoc, hy, rkW_comp]
    · rw [(P.bc s v).map_ident, (P.bc s v).obj_wT, hy]
      congr 2

theorem fixedObEquiv_comp (a : FixedOb P s T I) :
    fixedObEquiv P s T' I (FixedOb.map P s I v a) = v ≫ fixedObEquiv P s T I a := by
  rw [← Equiv.eq_symm_apply, fixedObEquiv_symm_comp, Equiv.symm_apply_apply]

end GradedPermCat

end StableAdams.AlgebraicPermutativeCategories
