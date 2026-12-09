module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.FreeCategory.CutWordIso
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.Embedding
import Batteries.Tactic.Lint.Basic
import Batteries.Tactic.Lint.Misc
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.GCD

@[expose] public section

/-!
# Blocks are hammocks of `W = Path(M)`

The literal generating-subquiver
inclusion `ι : Path(M) ⥤ Path(M ⊔ E)` is faithful, injective on objects and has image the arrows
of `W`. Hence (`SignedWordHammockColimit.HEmb`) `H(ι) : H(W, W)(b, a) ⟶ H(C, W)(b, a)` (all arrows of `Path(M)`
marked) is a monomorphism whose image is the simplicial set `SW b a` of reduced words all of
whose columns lie in `W` (`blkIso : H(W, W)(b, a) ≅ SW b a`).
-/

open CategoryTheory Quiver

universe w u

namespace StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.FF

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.HEmb

variable {V : Type u} (M E : V → V → Type w)

/-- The vertex type with arrows `M`. -/
@[nolint unusedArguments]
def MQ (_M : V → V → Type w) : Type u := V

instance : Quiver (MQ M) where
  Hom a b := M a b

/-- `W = Path(M)` as a category. -/
abbrev Wf : Type u := Paths (MQ M)

/-- The generating-subquiver inclusion. -/
def ιq : MQ M ⥤q MEQ M E where
  obj a := (a : V)
  map m := mA m

/-- **The literal inclusion `Path(M) ⥤ Path(M ⊔ E)`.** -/
def ιF : Wf M ⥤ Cf M E := Paths.lift (ιq M E ⋙q Paths.of (MEQ M E))

variable {M E}

lemma ιF_obj (a : Wf M) : (ιF M E).obj a = (a : V) := rfl

lemma ιF_map {a : Wf M} : ∀ {b : Wf M} (p : a ⟶ b),
    ((ιF M E).map p : @Quiver.Path (MEQ M E) _ a b) = (ιq M E).mapPath p
  | _, Path.nil => rfl
  | _, Path.cons p m =>
    (Paths.lift_cons _ p m).trans
      ((congrArg (fun t => @Path.comp (MEQ M E) _ _ _ _ t (mA (M := M) (E := E) m).toPath) (ιF_map p)).trans
      (Path.comp_toPath_eq_cons _ _))

lemma isM_mapPath {a : MQ M} : ∀ {b : MQ M} (p : Path a b), IsM ((ιq M E).mapPath p)
  | _, Path.nil => rfl
  | _, Path.cons p m => isM_mapPath p

lemma ιF_isM {a b : Wf M} (p : a ⟶ b) : (WM M E) ((ιF M E).map p) := by
  change IsM ((ιF M E).map p)
  rw [ιF_map]; exact isM_mapPath p

lemma exists_toM {a : MEQ M E} : ∀ {b : MEQ M E} (p : Path a b), IsM p →
    ∃ p₀ : @Quiver.Path (MQ M) _ a b, (ιq M E).mapPath p₀ = p
  | _, Path.nil, _ => ⟨Path.nil, rfl⟩
  | _, Path.cons p x, h => by
    rcases hom_cases x with ⟨m, rfl⟩ | ⟨e, rfl⟩
    · obtain ⟨p₀, rfl⟩ := exists_toM p h
      exact ⟨p₀.cons m, rfl⟩
    · exact absurd h (not_isM_cons_e _ _)

instance : (ιF M E).Faithful where
  map_injective {a b} p p' h := by
    have h' : (ιq M E).mapPath p = (ιq M E).mapPath p' := by rw [← ιF_map, ← ιF_map]; exact h
    exact mapPath_injective (ιq M E) (fun _ _ h => h) (fun m m' h => Sum.inl_injective h) p p' h'

lemma ιF_obj_injective : Function.Injective (ιF M E).obj := fun _ _ h => h

lemma exists_ιF_map {a b : Wf M} (f : (ιF M E).obj a ⟶ (ιF M E).obj b) (hf : IsMc f) :
    ∃ f₀ : a ⟶ b, (ιF M E).map f₀ = f := by
  obtain ⟨p₀, hp⟩ := exists_toM (f : @Quiver.Path (MEQ M E) _ a b) hf
  exact ⟨p₀, (ιF_map p₀).trans hp⟩

lemma hF_top : (⊤ : MorphismProperty (Wf M)) ≤ (WM M E).inverseImage (ιF M E) :=
  fun _ _ f _ => ιF_isM f

end StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.FF

namespace StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.FF

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.HEmb

variable {V : Type u} {M E : V → V → Type w}

/-! ### The simplicial set of `W` words -/

variable (M E) in
/-- **Reduced words all of whose columns lie in `W`.** -/
noncomputable def SW (b a : V) : SSet where
  obj n := {w : RWord (WM M E) n.unop.len (vx b) (vx a) // AllWP w.1}
  map {n m} f := TypeCat.ofHom fun w =>
    ⟨RWord.restrict f.unop w.1, allWP_norm _ (EW.allWP_restrict f.unop _ w.2)⟩
  map_id n := by
    ext w
    exact congrArg Subtype.val (RWord.restrict_id (q := n.unop.len) w.1)
  map_comp f g := by
    ext w
    exact congrArg Subtype.val (RWord.restrict_comp (W := WM M E) g.unop f.unop w.1)

lemma allWP_of_allIn {q : ℕ} {F : Ch M E q} : ∀ {G : Ch M E q} (p : Path F G),
    AllIn (fun _ => True) (fun e => IsWCol e) p → AllWP p
  | _, Path.nil, _ => trivial
  | _, Path.cons p c, h => ⟨allWP_of_allIn p h.1, h.2.1⟩

lemma allIn_of_allWP {q : ℕ} {F : Ch M E q} : ∀ {G : Ch M E q} (p : Path F G),
    AllWP p → AllIn (fun _ => True) (fun e => IsWCol e) p
  | _, Path.nil, _ => trivial
  | _, Path.cons p c, h => ⟨allIn_of_allWP p h.1, h.2, trivial⟩

lemma isWCol_colMap {q : ℕ} {c d : VChain (⊤ : MorphismProperty (Wf M)) q} (e : Column c d) :
    IsWCol (colMap (ιF M E) hF_top e) := by
  cases e with
  | fwd α => exact fun j => ιF_isM (α.app j)
  | bwd β hβ => trivial

/-- `H(W, W)(b, a) ⟶ SW b a`: the action of the inclusion. -/
noncomputable def blkHom (b a : V) :
    hom (⊤ : MorphismProperty (Wf M)) (b : Wf M) (a : Wf M) ⟶ SW M E b a where
  app n := TypeCat.ofHom fun w => ⟨RWord.map (ιF M E) hF_top w, allWP_of_allIn _
    (allIn_RWord_map (ιF M E) hF_top ιF_obj_injective (fun _ => True) (fun e => IsWCol e)
      (fun _ => trivial) (fun e => isWCol_colMap e) w)⟩
  naturality n m f := by
    ext w
    exact Subtype.ext (RWord.map_restrict (ιF M E) hF_top f.unop w).symm

/-! ### Lifting chains and columns along the inclusion -/

/-- The lift of a chain of `W` arrows. -/
noncomputable def liftChain {q : ℕ} (c : Ch M E q) : VChain (⊤ : MorphismProperty (Wf M)) q where
  F :=
    { obj := fun i => (c.F.obj i : V)
      map := fun h => (exists_ιF_map (c.F.map h) (c.mem h)).choose
      map_id := fun i => (ιF M E).map_injective
        ((exists_ιF_map (c.F.map (𝟙 i)) (c.mem (𝟙 i))).choose_spec.trans
        ((c.F.map_id i).trans ((ιF M E).map_id _).symm))
      map_comp := fun f g => (ιF M E).map_injective
        ((exists_ιF_map (c.F.map (f ≫ g)) (c.mem _)).choose_spec.trans
        ((c.F.map_comp f g).trans ((congrArg₂ (· ≫ ·)
          (exists_ιF_map (c.F.map f) (c.mem f)).choose_spec.symm
          (exists_ιF_map (c.F.map g) (c.mem g)).choose_spec.symm).trans
          ((ιF M E).map_comp _ _).symm))) }
  mem _ := trivial

lemma chainMap_liftChain {q : ℕ} (c : Ch M E q) : chainMap (ιF M E) hF_top (liftChain c) = c :=
  VChain.ext (CategoryTheory.Functor.hext (fun _ => rfl) (fun _ _ h =>
    heq_of_eq (exists_ιF_map (c.F.map h) (c.mem h)).choose_spec))

lemma exists_colMap {q : ℕ} {c d : VChain (⊤ : MorphismProperty (Wf M)) q}
    (e : Column (chainMap (ιF M E) hF_top c) (chainMap (ιF M E) hF_top d)) (he : IsWCol e) :
    ∃ e₀ : Column c d, colMap (ιF M E) hF_top e₀ = e := by
  cases e with
  | fwd α =>
    let α₀ : c.F ⟶ d.F :=
      { app := fun j => (exists_ιF_map (α.app j) (he j)).choose
        naturality := fun i j h => (ιF M E).map_injective
          (((ιF M E).map_comp _ _).trans ((congrArg₂ (· ≫ ·) rfl
            (exists_ιF_map (α.app j) (he j)).choose_spec).trans ((α.naturality h).trans
            ((congrArg₂ (· ≫ ·) (exists_ιF_map (α.app i) (he i)).choose_spec.symm rfl).trans
            ((ιF M E).map_comp _ _).symm)))) }
    refine ⟨Column.fwd α₀, ?_⟩
    change Column.fwd (Functor.whiskerRight α₀ (ιF M E)) = Column.fwd α
    congr 1; ext j; exact (exists_ιF_map (α.app j) (he j)).choose_spec
  | bwd β hβ =>
    let β₀ : d.F ⟶ c.F :=
      { app := fun j => (exists_ιF_map (β.app j) (hβ j)).choose
        naturality := fun i j h => (ιF M E).map_injective
          (((ιF M E).map_comp _ _).trans ((congrArg₂ (· ≫ ·) rfl
            (exists_ιF_map (β.app j) (hβ j)).choose_spec).trans ((β.naturality h).trans
            ((congrArg₂ (· ≫ ·) (exists_ιF_map (β.app i) (hβ i)).choose_spec.symm rfl).trans
            ((ιF M E).map_comp _ _).symm)))) }
    refine ⟨Column.bwd β₀ (fun _ => trivial), ?_⟩
    change Column.bwd (Functor.whiskerRight β₀ (ιF M E)) _ = Column.bwd β hβ
    have : Functor.whiskerRight β₀ (ιF M E) = β := by
      ext j; exact (exists_ιF_map (β.app j) (hβ j)).choose_spec
    have key : ∀ (γ : (chainMap (ιF M E) hF_top d).F ⟶ (chainMap (ιF M E) hF_top c).F) h1 h2,
        γ = β → (Column.bwd γ h1 : Column _ _) = Column.bwd β h2 := by
      rintro γ h1 h2 rfl; rfl
    exact key _ _ _ this

lemma blkHom_bijective (b a : V) (n : SimplexCategoryᵒᵖ) :
    Function.Bijective ((blkHom (M := M) (E := E) b a).app n) := by
  constructor
  · intro w w' h
    exact RWord.map_injective (ιF M E) hF_top ιF_obj_injective w w' (congrArg Subtype.val h)
  · intro w
    obtain ⟨w₀, hw₀⟩ := exists_RWord_map_eq (ιF M E) hF_top ιF_obj_injective (fun _ => True)
      (fun e => IsWCol e) (fun c _ => ⟨liftChain c, chainMap_liftChain c⟩)
      (fun e he => exists_colMap e he) w.1 (allIn_of_allWP _ w.2)
    exact ⟨w₀, Subtype.ext hw₀⟩

instance (b a : V) : IsIso (blkHom (M := M) (E := E) b a) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun n => ?_
  exact (isIso_iff_bijective _).2 (blkHom_bijective b a n)

/-- **`H(W, W)(b, a)` is the simplicial set of reduced `W` words of `C`.** -/
noncomputable def blkIso (b a : V) :
    hom (⊤ : MorphismProperty (Wf M)) (b : Wf M) (a : Wf M) ≅ SW M E b a :=
  asIso (blkHom b a)

end StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.FF
