module

public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.Discrete.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.Tensor

@[expose] public section

/-!
# The arrow-presented forward May category versus the `StableAdams.SectionedFibrationClassification` May category

`StableAdams.AlgebraicPermutativeCategories` (`MayOb`, `MayMor`) presents the forward May category `𝒜(n)` of a strict
permutative category `𝒜` (arrow presentation, `StrictPermCat`) with subsets `S ⊆ Fin n` (the nonzero
parts) and arrow-level comparison data; `StableAdams.SectionedFibrationClassification.May` presents it for a
`PermCat` with pointed subsets `RigidSubset (Fin (n + 1)) 0` and categorical comparison morphisms.
Nothing identifies them by name. Here:

* `toPC 𝒜`: the same strict permutative category as a StableAdams.SectionedFibrationClassification `PermCat` (the fields coincide);
* `up`/`down`: `S ↦ {0} ∪ succ(S)` and its inverse (`down_up`, `up_down`), with `∅ ↦ ⊥`
  (`up_empty`, `down_bot`), `⊔ ↦ ∪` (`down_sup`) and `Disj` giving disjointness (`disjoint_down`);
* **`toMayObj : MayOb 𝒜 n → MayObj (toPC 𝒜) (Fin (n + 1)) 0`**, with
  `toMayObj_ob` (`a_{down T}` at `T`) and **`cmpVal_toMayObj`** (the comparison arrows are literally
  the arrows `i_{S,T}`);
* `toHom` on May arrows (components `toApp`, `toHom_app_val`), and
  **`toMor : MayMor 𝒜 n → MayArr (toPC 𝒜) (Fin (n + 1)) 0`**, keeping both endpoint objects.
-/

noncomputable section

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset

universe u

namespace StableAdams.ConnectiveComplexKTheory.AlgebraMay

/-! ### The permutative category -/

/-- A `StrictPermCat` as a StableAdams.SectionedFibrationClassification permutative category (same fields). -/
def toPC (𝒜 : StableAdams.AlgebraicPermutativeCategories.StrictPermCat.{u}) : PermCat.{u} where
  Ob := 𝒜.Ob
  Mor := 𝒜.Mor
  src := 𝒜.src
  tgt := 𝒜.tgt
  ident := 𝒜.ident
  comp := 𝒜.comp
  src_ident := 𝒜.src_ident
  tgt_ident := 𝒜.tgt_ident
  src_comp := 𝒜.src_comp
  tgt_comp := 𝒜.tgt_comp
  ident_comp := 𝒜.ident_comp
  comp_ident := 𝒜.comp_ident
  assoc := 𝒜.assoc
  unit := 𝒜.unit
  tensorOb := 𝒜.tensorOb
  tensorMor := 𝒜.tensorMor
  src_tensor := 𝒜.src_tensor
  tgt_tensor := 𝒜.tgt_tensor
  tensor_ident := 𝒜.tensor_ident
  tensor_comp := 𝒜.tensor_comp
  tensorOb_assoc := 𝒜.tensorOb_assoc
  tensorMor_assoc := 𝒜.tensorMor_assoc
  unit_tensorOb := 𝒜.unit_tensorOb
  tensorOb_unit := 𝒜.tensorOb_unit
  unit_tensorMor := 𝒜.unit_tensorMor
  tensorMor_unit := 𝒜.tensorMor_unit
  sym := 𝒜.sym
  src_sym := 𝒜.src_sym
  tgt_sym := 𝒜.tgt_sym
  sym_natural := 𝒜.sym_natural
  sym_unit_left := 𝒜.sym_unit_left
  sym_unit_right := 𝒜.sym_unit_right
  sym_sym := 𝒜.sym_sym
  hexagon := 𝒜.hexagon

/-! ### Subsets -/

variable {n : ℕ}

/-- `S ↦ {0} ∪ succ(S)`. -/
def up (S : Finset (Fin n)) : RigidSubset (Fin (n + 1)) 0 :=
  ⟨insert 0 (S.map (Fin.succEmb n)), Finset.mem_insert_self _ _⟩

/-- The nonzero part, shifted down. -/
def down (T : RigidSubset (Fin (n + 1)) 0) : Finset (Fin n) :=
  Finset.univ.filter fun i => i.succ ∈ T.carrier

theorem mem_down {T : RigidSubset (Fin (n + 1)) 0} {i : Fin n} : i ∈ down T ↔ i.succ ∈ T.carrier := by
  simp [down]

theorem succ_mem_up {S : Finset (Fin n)} {i : Fin n} : i.succ ∈ (up S).carrier ↔ i ∈ S := by
  simp [up, Fin.succ_ne_zero]

theorem down_up (S : Finset (Fin n)) : down (up S) = S := by
  ext i; rw [mem_down, succ_mem_up]

theorem up_down (T : RigidSubset (Fin (n + 1)) 0) : up (down T) = T := by
  refine RigidSubset.ext (Finset.ext fun x => ?_)
  cases x using Fin.cases with
  | zero => exact ⟨fun _ => T.base_mem, fun _ => Finset.mem_insert_self _ _⟩
  | succ i => rw [succ_mem_up, mem_down]

theorem up_empty : up (∅ : Finset (Fin n)) = ⊥ := RigidSubset.ext (by simp [up])

theorem down_bot : down (⊥ : RigidSubset (Fin (n + 1)) 0) = ∅ := by
  rw [← up_empty, down_up]

theorem down_sup (S T : RigidSubset (Fin (n + 1)) 0) : down (S ⊔ T) = down S ∪ down T := by
  ext i; rw [mem_down, sup_carrier, Finset.mem_union, Finset.mem_union, mem_down, mem_down]

theorem disjoint_down {S T : RigidSubset (Fin (n + 1)) 0} (h : Disj S T) : Disjoint (down S) (down T) :=
  Finset.disjoint_left.2 fun i hS hT => Fin.succ_ne_zero i ((disj_iff.1 h) _ (mem_down.1 hS) (mem_down.1 hT))

/-! ### Isomorphisms in the arrow presentation -/

variable {𝒜 : StableAdams.AlgebraicPermutativeCategories.StrictPermCat.{u}}

theorem isIso_of_isIsoMor {a b : (toPC 𝒜).Obj} (f : a ⟶ b)
    (hf : 𝒜.IsIsoMor (f : ArrowCat.Hom _ a b).val) : IsIso f := by
  obtain ⟨g, h₁, h₂, e₁, e₂⟩ := hf
  have hgs : 𝒜.src g = b := h₁.symm.trans (f : ArrowCat.Hom _ a b).tgt_eq
  have hgt : 𝒜.tgt g = a := h₂.trans (f : ArrowCat.Hom _ a b).src_eq
  exact ⟨⟨(⟨g, hgs, hgt⟩ : ArrowCat.Hom _ b a),
    ArrowCat.hom_ext (e₁.trans (congrArg 𝒜.ident (f : ArrowCat.Hom _ a b).src_eq)),
    ArrowCat.hom_ext (e₂.trans (congrArg 𝒜.ident hgs))⟩⟩

theorem val_eqToHom_comp {A : ArrowCat.{u}} {a a' b : A.Obj} (h : a = a') (f : a' ⟶ b) :
    ((eqToHom h ≫ f : a ⟶ b) : ArrowCat.Hom A a b).val = (f : ArrowCat.Hom A a' b).val := by
  subst h; rw [eqToHom_refl, Category.id_comp]

/-! ### Objects -/

namespace AlgOb

open StableAdams.AlgebraicPermutativeCategories

variable (a : MayOb 𝒜 n)

theorem i_congr {S S' T T' : Finset (Fin n)} (hS : S = S') (hT : T = T') (h : Disjoint S T)
    (h' : Disjoint S' T') : a.i S T h = a.i S' T' h' := by
  subst hS hT; rfl

end AlgOb

open StableAdams.AlgebraicPermutativeCategories

/-- **A `MayOb` as a StableAdams.SectionedFibrationClassification May object**: `ob T = a_{down T}`, comparisons `i`. -/
def toMayObj (a : MayOb 𝒜 n) : MayObj (toPC 𝒜) (Fin (n + 1)) 0 where
  ob T := a.a (down T)
  ob_bot := (congrArg a.a down_bot).trans a.a_empty
  cmp S T h := (⟨a.i (down S) (down T) (disjoint_down h),
    (a.src_i _ _ _).trans (congrArg a.a (down_sup S T).symm), a.tgt_i _ _ _⟩ : ArrowCat.Hom _ _ _)
  isIso_cmp S T h := isIso_of_isIsoMor _ (a.iso_i _ _ _)
  cmp_bot_left T h := ArrowCat.hom_ext (by
    refine Eq.trans ?_ (ArrowCat.eqToHom_val (A := (toPC 𝒜).toArrowCat) _).symm
    exact ((AlgOb.i_congr a down_bot rfl _ (Finset.disjoint_empty_left _)).trans (a.i_empty_left _)).trans
      (congrArg (fun S => 𝒜.ident (a.a (down S))) (bot_sup T).symm))
  cmp_bot_right S h := ArrowCat.hom_ext (by
    refine Eq.trans ?_ (ArrowCat.eqToHom_val (A := (toPC 𝒜).toArrowCat) _).symm
    exact ((AlgOb.i_congr a rfl down_bot _ (Finset.disjoint_empty_right _)).trans (a.i_empty_right _)).trans
      (congrArg (fun T => 𝒜.ident (a.a (down T))) (sup_bot S).symm))
  cmp_assoc R S T hRS hST h₁ h₂ := ArrowCat.hom_ext (by
    have dRS := disjoint_down hRS
    have dST := disjoint_down hST
    have dRT : Disjoint (down R) (down T) := by
      have := disjoint_down h₁
      rw [down_sup] at this
      exact (Finset.disjoint_union_left.1 this).1
    refine (ArrowCat.comp_congr (toPC 𝒜).toArrowCat
      (AlgOb.i_congr a (down_sup R S) rfl _ (Finset.disjoint_union_left.mpr ⟨dRT, dST⟩)) rfl _).trans ?_
    refine ((a.coh _ _ _ dRS dRT dST).trans ?_)
    refine (ArrowCat.comp_congr (toPC 𝒜).toArrowCat
      (AlgOb.i_congr a rfl (down_sup S T).symm _ (disjoint_down h₂)) rfl _).trans ?_
    refine Eq.trans ?_ (val_eqToHom_comp (A := (toPC 𝒜).toArrowCat) _ _).symm
    exact ArrowCat.comp_congr (toPC 𝒜).toArrowCat rfl
      (ArrowCat.comp_ident' (toPC 𝒜).toArrowCat _
        (𝒜.tensorOb (a.a (down R)) (𝒜.tensorOb (a.a (down S)) (a.a (down T)))) _).symm _)
  cmp_sym S T h h' := ArrowCat.hom_ext (by
    refine (a.symm_i _ _ _).trans ?_
    exact (val_eqToHom_comp (A := (toPC 𝒜).toArrowCat) (congrArg (fun T => a.a (down T)) (sup_comm S T))
      (⟨a.i (down T) (down S) (disjoint_down h'),
        (a.src_i _ _ _).trans (congrArg a.a (down_sup T S).symm), a.tgt_i _ _ _⟩ : ArrowCat.Hom _ _ _)).symm)

theorem toMayObj_ob (a : MayOb 𝒜 n) (T : RigidSubset (Fin (n + 1)) 0) :
    (toMayObj a).ob T = a.a (down T) := rfl

/-- **The comparison arrows are literally the arrows `i_{S,T}`.** -/
theorem cmpVal_toMayObj (a : MayOb 𝒜 n) (S T : RigidSubset (Fin (n + 1)) 0) (h : Disj S T) :
    (toMayObj a).cmpVal S T h = a.i (down S) (down T) (disjoint_down h) := rfl

/-! ### Arrows -/

/-- The components of `toHom`. -/
def toApp {a b : MayOb 𝒜 n} (f : MayHom a b) (S : RigidSubset (Fin (n + 1)) 0) :
    (toMayObj a).ob S ⟶ (toMayObj b).ob S :=
  (⟨f.α (down S), f.src_α _, f.tgt_α _⟩ : ArrowCat.Hom _ _ _)

theorem toApp_bot {a b : MayOb 𝒜 n} (f : MayHom a b) :
    toApp f ⊥ = eqToHom ((toMayObj a).ob_bot.trans (toMayObj b).ob_bot.symm) :=
  ArrowCat.hom_ext (Eq.trans (((congrArg f.α down_bot).trans f.α_empty).trans
    (congrArg 𝒜.ident (toMayObj a).ob_bot.symm)) (ArrowCat.eqToHom_val (A := (toPC 𝒜).toArrowCat) _).symm)

open MonoidalCategory in
theorem toApp_nat {a b : MayOb 𝒜 n} (f : MayHom a b) (S T : RigidSubset (Fin (n + 1)) 0) (h : Disj S T) :
    (toMayObj a).cmp S T h ≫ (toApp f S ⊗ₘ toApp f T) = toApp f (S ⊔ T) ≫ (toMayObj b).cmp S T h :=
  ArrowCat.hom_ext ((f.nat _ _ (disjoint_down h)).trans
    (ArrowCat.comp_congr (toPC 𝒜).toArrowCat (congrArg f.α (down_sup S T).symm) rfl _))

/-- A `MayHom` as a StableAdams.SectionedFibrationClassification May arrow: `α_T = α_{down T}`. -/
def toHom {a b : MayOb 𝒜 n} (f : MayHom a b) : toMayObj a ⟶ toMayObj b :=
  (⟨toApp f, toApp_bot f, toApp_nat f⟩ : MayObj.Hom (toMayObj a) (toMayObj b))

theorem toHom_app_val {a b : MayOb 𝒜 n} (f : MayHom a b) (S : RigidSubset (Fin (n + 1)) 0) :
    (((toHom f : MayObj.Hom _ _).app S : _ ⟶ _) : ArrowCat.Hom _ _ _).val = f.α (down S) := rfl

/-- A `MayMor` as a StableAdams.SectionedFibrationClassification total May arrow (both endpoints kept). -/
def toMor (f : MayMor 𝒜 n) : MayArr (toPC 𝒜) (Fin (n + 1)) 0 :=
  ⟨toMayObj f.src, toMayObj f.tgt, toHom f.hom⟩

end StableAdams.ConnectiveComplexKTheory.AlgebraMay
