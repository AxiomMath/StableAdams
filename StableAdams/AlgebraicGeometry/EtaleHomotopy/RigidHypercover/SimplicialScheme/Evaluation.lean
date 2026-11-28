module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.PullbackFunctor
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.SimplicialScheme.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Evaluation `HRRₚ(X_•) ⥤ HRRₚ(X_n)` is initial

For a simplicial scheme `X_•` with locally noetherian terms and `n : SimplexCategory`, the
evaluation functor `SimplicialRigidHypercover.eval Ω X n : HRRₚ(X_•) ⥤ HRRₚ(X_n)` is initial
(`SimplicialRigidHypercover.eval_initial`). Given `R ∈ HRRₚ(X_n)`, the pointed rigid
hypercovering `extend n R` of `X_•` has in degree `m` the rigid meet of the rigid pullbacks
`X(γ)^*R` over all `γ : [n] ⟶ [m]` (`RigidHypercover.listMeet`); its horizontal maps come from
the universal properties of rigid pullbacks and meets, and its degree-`n` term maps to `R`
through `γ = 𝟙`. For a finite family of degrees `d : ι → SimplexCategory` and
`R i ∈ HRRₚ(X_{d i})`, `extendFAt d R m` is the rigid meet of the rigid pullbacks `X(γ)^*(R i)`
over all `i` and all `γ : [d i] ⟶ [m]`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

variable {Ω : Type u} [Field Ω]

namespace RigidHypercover

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

/-- The iterated rigid meet of a list of pointed rigid hypercoverings (the canonical one for the
empty list). -/
def listMeet (L : List (PointedRigidHypercover Ω X)) : PointedRigidHypercover Ω X :=
  L.foldr (fun R M => ⟨RigidCofiltered.refinement R.property M.property,
    RigidCofiltered.refinement_pointed _ _⟩)
    ⟨RigidExistence.rigidHypercover Ω X, RigidExistence.rigidHypercover_pointed⟩

/-- **The universal property of the iterated meet** over a base map. -/
theorem nonempty_mapOver_listMeet {Z : Scheme.{u}} {g : Z ⟶ X} {T : RigidHypercover Ω Z}
    (hT : T.Pointed) (L : List (PointedRigidHypercover Ω X)) :
    Nonempty (MapOver g T (listMeet L).obj) ↔ ∀ R ∈ L, Nonempty (MapOver g T R.obj) := by
  induction L with
  | nil =>
    exact ⟨fun _ R hR => absurd hR (List.not_mem_nil), fun _ =>
      RigidHypercover.exists_mapOver_canonical g hT⟩
  | cons R L ih =>
    constructor
    · rintro ⟨φ⟩ R' hR'
      rcases List.mem_cons.1 hR' with rfl | hR'
      · exact ⟨(φ.comp (MapOver.ofHom (RigidCofiltered.toFst R'.property
          (listMeet L).property))).congr (Category.comp_id _)⟩
      · exact ih.1 ⟨(φ.comp (MapOver.ofHom (RigidCofiltered.toSnd R.property
          (listMeet L).property))).congr (Category.comp_id _)⟩ R' hR'
    · intro h
      obtain ⟨φR⟩ := h R List.mem_cons_self
      obtain ⟨φL⟩ := ih.2 fun R' hR' => h R' (List.mem_cons_of_mem _ hR')
      exact RigidHypercover.exists_mapOver_refinement hT R.property (listMeet L).property φR φL

end RigidHypercover

namespace SimplicialRigidHypercover

instance finite_hom (a b : SimplexCategory) : Finite (a ⟶ b) :=
  Finite.of_injective (fun γ : a ⟶ b => (γ.toOrderHom : Fin (a.len + 1) → Fin (b.len + 1)))
    (fun γ γ' h => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ h))

/-- A list of all maps `a ⟶ b` of `SimplexCategory`. -/
def homList (a b : SimplexCategory) : List (a ⟶ b) :=
  (Fintype.ofFinite (a ⟶ b)).elems.toList

lemma mem_homList {a b : SimplexCategory} (γ : a ⟶ b) : γ ∈ homList a b := by
  letI := Fintype.ofFinite (a ⟶ b)
  exact Finset.mem_toList.2 (Finset.mem_univ γ)

variable {X : SimplicialObject Scheme.{u}} [∀ n, IsLocallyNoetherian (X.obj n)]

section extend

variable (n : SimplexCategory) (R : PointedRigidHypercover Ω (X.obj (op n)))

/-- The rigid pullback of `R` along `X(γ) : X_m ⟶ X_n`. -/
abbrev pbAt {m : SimplexCategory} (γ : n ⟶ m) : PointedRigidHypercover Ω (X.obj (op m)) :=
  (PointedRigidHypercover.pullbackFunctor Ω (X.map γ.op)).obj R

/-- The degree-`m` term of `extend n R`: the meet of the `X(γ)^*R`, `γ : [n] ⟶ [m]`. -/
abbrev extendAt (m : SimplexCategory) : PointedRigidHypercover Ω (X.obj (op m)) :=
  RigidHypercover.listMeet ((homList n m).map (pbAt n R))

/-- The projection of `extendAt m` to `X(γ)^*R` composed with the projection to `R`, a rigid map
over `X(γ)`. -/
lemma nonempty_toR {m : SimplexCategory} (γ : n ⟶ m) :
    Nonempty (RigidHypercover.MapOver (X.map γ.op) (extendAt n R m).obj R.obj) := by
  obtain ⟨ψ⟩ := (RigidHypercover.nonempty_mapOver_listMeet (extendAt n R m).property _).1
    ⟨RigidHypercover.MapOver.id _⟩ _ (List.mem_map_of_mem (mem_homList γ))
  exact ⟨(ψ.comp (RigidHypercover.pullbackπ (X.map γ.op) R.property)).congr (Category.id_comp _)⟩

/-- **The extension of `R ∈ HRRₚ(X_n)` to a pointed rigid hypercovering of `X_•`.** -/
def extend : SimplicialRigidHypercover Ω X where
  hc m := (extendAt n R m).obj
  pointed m := (extendAt n R m).property
  str {m m'} α := ((RigidHypercover.nonempty_mapOver_listMeet (extendAt n R m').property _).2
    (fun R' hR' => by
      obtain ⟨γ, -, rfl⟩ := List.mem_map.1 hR'
      obtain ⟨φ⟩ := nonempty_toR n R (γ ≫ α)
      exact RigidHypercover.exists_mapOver_pullback (X.map γ.op) R.property
        (extendAt n R m').property (φ.congr (by rw [op_comp, X.map_comp])))).some

/-- The degree-`n` term of `extend n R` maps to `R`. -/
def extendHom : (extend n R).hc n ⟶ R.obj :=
  RigidHypercover.MapOver.toHom ((nonempty_toR n R (𝟙 n)).some.congr (by simp))

end extend

variable (Ω X) in
/-- **Evaluation at a degree**, `HRRₚ(X_•) ⥤ HRRₚ(X_n)`. -/
def eval (n : SimplexCategory) :
    SimplicialRigidHypercover Ω X ⥤ PointedRigidHypercover Ω (X.obj (op n)) where
  obj S := ⟨S.hc n, S.pointed n⟩
  map f := ObjectProperty.homMk (f.c n)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- **Evaluation `HRRₚ(X_•) ⥤ HRRₚ(X_n)` is initial** for every simplicial scheme with locally
noetherian terms. -/
theorem eval_initial (n : SimplexCategory) : (eval Ω X n).Initial :=
  Functor.initial_of_exists_of_isCofiltered _
    (fun R => ⟨extend n R, ⟨ObjectProperty.homMk (extendHom n R)⟩⟩)
    (fun _ _ => ⟨_, 𝟙 _, Subsingleton.elim _ _⟩)

section family

variable {ι : Type} [Fintype ι] (d : ι → SimplexCategory)
  (R : ∀ i, PointedRigidHypercover Ω (X.obj (op (d i))))

/-- The rigid meet of all `X(γ)^*R_i`, for `i : ι` and `γ : [d i] ⟶ [m]`. -/
abbrev extendFAt (m : SimplexCategory) : PointedRigidHypercover Ω (X.obj (op m)) :=
  RigidHypercover.listMeet ((Finset.univ : Finset ι).toList.flatMap
    (fun i => (homList (d i) m).map (pbAt (d i) (R i))))

end family

end SimplicialRigidHypercover

end StableAdams.EtaleHomotopyType
