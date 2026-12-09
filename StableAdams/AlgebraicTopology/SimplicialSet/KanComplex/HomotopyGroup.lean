module

public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup.Relations
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Simplicial homotopy groups of Kan complexes

For a Kan complex `X` with vertex `x`, `π n X x` is the quotient of `X.PtSimplex n x` (maps
`Δ[n] ⟶ X` sending `∂Δ[n]` to `x`) by the equivalence relation `RelStruct₀`; it is functorial in
pointed maps, and for `n ≥ 1` it is a group (multiplication through `MulStruct · · · (Fin.last _)`),
with `mapπ` a group homomorphism.

Adapted from `TopCatModelCategory/SSet/HomotopyGroup.lean` in J. Riou's `topcat-model-category`,
revision `6c0c356`. Riou presents `π` as the quotient by simplicial homotopies
relative to the boundary; here the presentation is by `RelStruct₀`. (The two agree for Kan complexes
by Riou's `RelStruct₀.homotopy`/`Homotopy.relStruct₀`.)
-/

open CategoryTheory Simplicial

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace KanCx

open SSet SSet.PtSimplex

variable {X Y Z : SSet.{u}} {n : ℕ} {x : X _⦋0⦌}

/-- The pushforward of a pointed simplex along a pointed map. -/
def push (f : X ⟶ Y) {y : Y _⦋0⦌} (h : f.app _ x = y) (p : X.PtSimplex n x) : Y.PtSimplex n y :=
  p.comp (RelativeMorphism.ofSimplex₀ f x y h) (comp_const _ _)

@[simp] lemma push_map (f : X ⟶ Y) {y : Y _⦋0⦌} (h : f.app _ x = y) (p : X.PtSimplex n x) :
    (push f h p).map = p.map ≫ f := rfl

lemma const_comp_eq (f : X ⟶ Y) {y : Y _⦋0⦌} (h : f.app _ x = y) {A : SSet.{u}} :
    (SSet.const x : A ⟶ X) ≫ f = SSet.const y := by
  rw [const_comp, h]

/-- The pushforward of a `RelStruct`. -/
def RelStruct.push (f : X ⟶ Y) {y : Y _⦋0⦌} (h : f.app _ x = y) {p q : X.PtSimplex n x}
    {i : Fin (n + 1)} (r : RelStruct p q i) : RelStruct (push f h p) (push f h q) i where
  map := r.map ≫ f
  δ_castSucc_map := by rw [← Category.assoc, r.δ_castSucc_map]; rfl
  δ_succ_map := by rw [← Category.assoc, r.δ_succ_map]; rfl
  δ_map_of_lt j hj := by rw [← Category.assoc, r.δ_map_of_lt j hj, const_comp_eq f h]
  δ_map_of_gt j hj := by rw [← Category.assoc, r.δ_map_of_gt j hj, const_comp_eq f h]

/-- The pushforward of a `MulStruct`. -/
def MulStruct.push (f : X ⟶ Y) {y : Y _⦋0⦌} (h : f.app _ x = y) {p q r : X.PtSimplex n x}
    {i : Fin n} (m : MulStruct p q r i) : MulStruct (push f h p) (push f h q) (push f h r) i where
  map := m.map ≫ f
  δ_castSucc_castSucc_map := by rw [← Category.assoc, m.δ_castSucc_castSucc_map]; rfl
  δ_succ_castSucc_map := by rw [← Category.assoc, m.δ_succ_castSucc_map]; rfl
  δ_succ_succ_map := by rw [← Category.assoc, m.δ_succ_succ_map]; rfl
  δ_map_of_lt j hj := by rw [← Category.assoc, m.δ_map_of_lt j hj, const_comp_eq f h]
  δ_map_of_gt j hj := by rw [← Category.assoc, m.δ_map_of_gt j hj, const_comp_eq f h]

lemma push_const (f : X ⟶ Y) {y : Y _⦋0⦌} (h : f.app _ x = y) :
    push f h (RelativeMorphism.const : X.PtSimplex n x) = RelativeMorphism.const := by
  ext : 1
  exact const_comp_eq f h

lemma push_comp (f : X ⟶ Y) (g : Y ⟶ Z) {y : Y _⦋0⦌} {z : Z _⦋0⦌} (h : f.app _ x = y)
    (h' : g.app _ y = z) (p : X.PtSimplex n x) :
    push g h' (push f h p) = push (f ≫ g) (by rw [comp_app, ConcreteCategory.comp_apply, h, h']) p :=
  rfl

lemma push_id (p : X.PtSimplex n x) : push (𝟙 X) rfl p = p := by
  ext : 1
  exact Category.comp_id _

section Pi

variable (X) [KanComplex X]

variable (n x) in
/-- The `RelStruct₀` equivalence relation. -/
def relSetoid : Setoid (X.PtSimplex n x) where
  r p q := Nonempty (RelStruct₀ p q)
  iseqv := ⟨fun p => ⟨RelStruct.refl p 0⟩, fun ⟨h⟩ => ⟨Rel.symm h⟩,
    fun ⟨h⟩ ⟨h'⟩ => ⟨Rel.trans h h'⟩⟩

variable (n x) in
/-- **The `n`-th simplicial homotopy group** of a Kan complex at a vertex. -/
def π : Type u := Quotient (relSetoid X n x)

variable {X}

/-- The class of a pointed simplex. -/
def π.mk (p : X.PtSimplex n x) : π X n x := Quotient.mk _ p

lemma π.mk_surjective : Function.Surjective (π.mk : X.PtSimplex n x → π X n x) :=
  Quotient.mk_surjective

lemma π.mk_eq_mk_iff {p q : X.PtSimplex n x} : π.mk p = π.mk q ↔ Nonempty (RelStruct₀ p q) :=
  Quotient.eq

instance : One (π X n x) := ⟨π.mk RelativeMorphism.const⟩

lemma π.one_def : (1 : π X n x) = π.mk RelativeMorphism.const := rfl

end Pi

section Map

variable [KanComplex X] [KanComplex Y] [KanComplex Z]

/-- The map induced on homotopy groups by a pointed map of Kan complexes. -/
def mapπ (f : X ⟶ Y) {y : Y _⦋0⦌} (h : f.app _ x = y) : π X n x → π Y n y :=
  Quotient.map (push f h) fun _ _ ⟨r⟩ => ⟨RelStruct.push f h r⟩

@[simp] lemma mapπ_mk (f : X ⟶ Y) {y : Y _⦋0⦌} (h : f.app _ x = y) (p : X.PtSimplex n x) :
    mapπ f h (π.mk p) = π.mk (push f h p) := rfl

lemma mapπ_comp (f : X ⟶ Y) (g : Y ⟶ Z) {y : Y _⦋0⦌} {z : Z _⦋0⦌} (h : f.app _ x = y)
    (h' : g.app _ y = z) (a : π X n x) :
    mapπ g h' (mapπ f h a) =
      mapπ (f ≫ g) (by rw [comp_app, ConcreteCategory.comp_apply, h, h']) a := by
  obtain ⟨p, rfl⟩ := π.mk_surjective a
  rfl

lemma mapπ_id (a : π X n x) : mapπ (𝟙 X) rfl a = a := by
  obtain ⟨p, rfl⟩ := π.mk_surjective a
  rw [mapπ_mk, push_id]

lemma mapπ_one (f : X ⟶ Y) {y : Y _⦋0⦌} (h : f.app _ x = y) :
    mapπ f h (1 : π X n x) = 1 := by
  rw [π.one_def, mapπ_mk, push_const]
  rfl

end Map

/-! ### The group structure -/

section Group

variable [KanComplex X]

/-- A chosen product. -/
noncomputable def mul' (p q : X.PtSimplex (n + 1) x) (i : Fin (n + 1)) : X.PtSimplex (n + 1) x :=
  (Mul.nonempty p q i).choose

noncomputable def mulStruct (p q : X.PtSimplex (n + 1) x) (i : Fin (n + 1)) :
    MulStruct p q (mul' p q i) i :=
  (Mul.nonempty p q i).choose_spec.some

/-- Multiplication on `π (n + 1)` in direction `i`. -/
noncomputable def mulAt (i : Fin (n + 1)) (a b : π X (n + 1) x) : π X (n + 1) x :=
  Quotient.lift₂ (s₁ := relSetoid X (n + 1) x) (s₂ := relSetoid X (n + 1) x)
    (fun p q => π.mk (mul' p q i)) (fun p q p' q' hp hq =>
    π.mk_eq_mk_iff.2 ⟨Mul.unique (mulStruct p q i) (mulStruct p' q' i) hp.some hq.some⟩) a b

lemma mulAt_eq_of_mulStruct {p q r : X.PtSimplex (n + 1) x} {i : Fin (n + 1)}
    (h : MulStruct p q r i) : mulAt i (π.mk p) (π.mk q) = π.mk r :=
  π.mk_eq_mk_iff.2 ⟨Mul.unique (mulStruct p q i) h (RelStruct.refl p 0) (RelStruct.refl q 0)⟩

lemma mulAt_assoc (i : Fin (n + 1)) (a b c : π X (n + 1) x) :
    mulAt i (mulAt i a b) c = mulAt i a (mulAt i b c) := by
  obtain ⟨p₁, rfl⟩ := π.mk_surjective a
  obtain ⟨p₂, rfl⟩ := π.mk_surjective b
  obtain ⟨p₃, rfl⟩ := π.mk_surjective c
  exact mulAt_eq_of_mulStruct (MulStruct.assoc (mulStruct p₁ p₂ i) (mulStruct p₂ p₃ i)
    (mulStruct p₁ (mul' p₂ p₃ i) i))

lemma one_mulAt (i : Fin (n + 1)) (a : π X (n + 1) x) : mulAt i 1 a = a := by
  obtain ⟨p, rfl⟩ := π.mk_surjective a
  exact mulAt_eq_of_mulStruct (MulStruct.oneMul p i)

lemma mulAt_one (i : Fin (n + 1)) (a : π X (n + 1) x) : mulAt i a 1 = a := by
  obtain ⟨p, rfl⟩ := π.mk_surjective a
  exact mulAt_eq_of_mulStruct (MulStruct.mulOne p i)

lemma exists_left_inverse (i : Fin (n + 1)) (a : π X (n + 1) x) : ∃ b, mulAt i b a = 1 := by
  obtain ⟨p, rfl⟩ := π.mk_surjective a
  obtain ⟨q, ⟨h⟩⟩ := Mul.exists_left_inverse p i
  exact ⟨_, mulAt_eq_of_mulStruct h⟩

noncomputable instance : Group (π X (n + 1) x) where
  mul := mulAt (Fin.last _)
  mul_assoc := mulAt_assoc _
  one_mul := one_mulAt _
  mul_one := mulAt_one _
  inv a := (exists_left_inverse (Fin.last _) a).choose
  inv_mul_cancel a := (exists_left_inverse (Fin.last _) a).choose_spec

lemma mul_def (a b : π X (n + 1) x) : a * b = mulAt (Fin.last _) a b := rfl

variable [KanComplex Y]

lemma mapπ_mulAt (f : X ⟶ Y) {y : Y _⦋0⦌} (h : f.app _ x = y) (i : Fin (n + 1))
    (a b : π X (n + 1) x) : mapπ f h (mulAt i a b) = mulAt i (mapπ f h a) (mapπ f h b) := by
  obtain ⟨p, rfl⟩ := π.mk_surjective a
  obtain ⟨q, rfl⟩ := π.mk_surjective b
  exact (mulAt_eq_of_mulStruct (MulStruct.push f h (mulStruct p q i))).symm

/-- `mapπ` as a group homomorphism. -/
noncomputable def mapπHom (f : X ⟶ Y) {y : Y _⦋0⦌} (h : f.app _ x = y) :
    π X (n + 1) x →* π Y (n + 1) y where
  toFun := mapπ f h
  map_one' := mapπ_one f h
  map_mul' := mapπ_mulAt f h _

end Group

end KanCx

end StableAdams.GammaSpaceHomotopyTheory
