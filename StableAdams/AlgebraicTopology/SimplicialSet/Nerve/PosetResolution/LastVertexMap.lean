module

public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.PosetResolution.CategoryOfSimplices
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The last-vertex map `λ_S : N C(S) ⟶ S`

On a chain `σ₀ --α₀₁--> ⋯ --α_{p-1,p}--> σ_p` of the simplex-occurrence category `C(S)`
(`StableAdams.ArithmeticFractureSquare.SimplexOccurrence.Occ S`), with `dim σᵢ = nᵢ`, the last-vertex map takes the value
`β^* σ_p`, where `β : [p] ⟶ [n_p]`, `β(i) = α_{ip}(nᵢ)`.

This file constructs `lastVertex S`, proves the formula, naturality in `S`, and the restriction
to the full subcategories `C(A)` of a simplicial subset `A ⊆ S`, including intersections and the
empty subset.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace StableAdams.ArithmeticFractureSquare

namespace LastVertex

open SimplexOccurrence

variable {S : SSet.{u}}

/-! ### Coordinates of occurrences -/

/-- The dimension `[n]` of an occurrence `(n, σ)`. -/
abbrev dim (X : Occ S) : SimplexCategory := X.unop.1.unop

/-- The simplex `σ` of an occurrence `(n, σ)`. -/
abbrev smp (X : Occ S) : S.obj (op (dim X)) := X.unop.2

/-- The ordinal map `α : [m] ⟶ [n]` underlying a morphism of occurrences. -/
abbrev ord {X Y : Occ S} (f : X ⟶ Y) : dim X ⟶ dim Y := f.unop.1.unop

lemma map_ord_smp {X Y : Occ S} (f : X ⟶ Y) : S.map (ord f).op (smp Y) = smp X := f.unop.2

@[simp] lemma ord_id (X : Occ S) : ord (𝟙 X) = 𝟙 (dim X) := rfl

@[simp] lemma ord_comp {X Y Z : Occ S} (f : X ⟶ Y) (g : Y ⟶ Z) : ord (f ≫ g) = ord f ≫ ord g :=
  rfl

lemma ord_injective {X Y : Occ S} {f g : X ⟶ Y} (h : ord f = ord g) : f = g :=
  Quiver.Hom.unop_inj (Functor.Elements.Hom.ext (Quiver.Hom.unop_inj h))

/-- The occurrence morphism with prescribed ordinal map. -/
def occHom (X Y : Occ S) (α : dim X ⟶ dim Y) (h : S.map α.op (smp Y) = smp X) : X ⟶ Y :=
  Quiver.Hom.op (⟨α.op, h⟩ : Y.unop ⟶ X.unop)

@[simp] lemma ord_occHom (X Y : Occ S) (α : dim X ⟶ dim Y) (h : S.map α.op (smp Y) = smp X) :
    ord (occHom X Y α h) = α := rfl

/-! ### Chains -/

section Chains

variable {p : ℕ}

lemma chain_map_comp (x : Fin (p + 1) ⥤ Occ S) {i j k : Fin (p + 1)} (hij : i ≤ j) (hjk : j ≤ k)
    (hik : i ≤ k) : x.map (homOfLE hik) = x.map (homOfLE hij) ≫ x.map (homOfLE hjk) := by
  rw [← Functor.map_comp]
  rfl

lemma chain_map_eq (x : Fin (p + 1) ⥤ Occ S) {i j : Fin (p + 1)} (g : i ⟶ j) :
    x.map g = x.map (homOfLE (leOfHom g)) := rfl

/-- `b(i) = α_{ip}(nᵢ)`: the image of the last vertex of `σᵢ` in `σ_p`. -/
def bvert (x : Fin (p + 1) ⥤ Occ S) (i : Fin (p + 1)) :
    Fin ((dim (x.obj (Fin.last p))).len + 1) :=
  (ord (x.map (homOfLE (Fin.le_last i)))).toOrderHom (Fin.last _)

lemma bvert_eq (x : Fin (p + 1) ⥤ Occ S) {i j : Fin (p + 1)} (hij : i ≤ j) :
    bvert x i = (ord (x.map (homOfLE (Fin.le_last j)))).toOrderHom
      ((ord (x.map (homOfLE hij))).toOrderHom (Fin.last _)) := by
  unfold bvert
  rw [chain_map_comp x hij (Fin.le_last j) (Fin.le_last i)]
  rfl

lemma bvert_mono (x : Fin (p + 1) ⥤ Occ S) : Monotone (bvert x) := by
  intro i j hij
  rw [bvert_eq x hij]
  exact (ord (x.map (homOfLE (Fin.le_last j)))).toOrderHom.monotone (Fin.le_last _)

/-- `β : [p] ⟶ [n_p]`, `β(i) = α_{ip}(nᵢ)`. -/
def beta (x : Fin (p + 1) ⥤ Occ S) : ⦋p⦌ ⟶ dim (x.obj (Fin.last p)) :=
  SimplexCategory.Hom.mk ⟨bvert x, bvert_mono x⟩

@[simp] lemma beta_apply (x : Fin (p + 1) ⥤ Occ S) (i : Fin (p + 1)) :
    (beta x).toOrderHom i = (ord (x.map (homOfLE (Fin.le_last i)))).toOrderHom (Fin.last _) :=
  rfl

/-- The value of the last-vertex map on a chain: `β^* σ_p`. -/
def lastValue (x : Fin (p + 1) ⥤ Occ S) : S.obj (op ⦋p⦌) :=
  S.map (beta x).op (smp (x.obj (Fin.last p)))

end Chains

/-- Transport of a face of `smp X` along a morphism `h : X ⟶ Y`: if `γ ≫ α_h = g ≫ γ'`, then
`γ^* σ_X = g^* γ'^* σ_Y`. -/
lemma map_smp_of_comp {n n' : SimplexCategory} {X Y : Occ S} (h : X ⟶ Y) (γ : n ⟶ dim X)
    (γ' : n' ⟶ dim Y) (g : n ⟶ n') (e : γ ≫ ord h = g ≫ γ') :
    S.map γ.op (smp X) = S.map g.op (S.map γ'.op (smp Y)) :=
  calc S.map γ.op (smp X)
      = S.map γ.op (S.map (ord h).op (smp Y)) := congrArg (S.map γ.op) (map_ord_smp h).symm
    _ = S.map ((ord h).op ≫ γ.op) (smp Y) := (Functor.map_comp_apply S _ _ _).symm
    _ = S.map (γ ≫ ord h).op (smp Y) := rfl
    _ = S.map (g ≫ γ').op (smp Y) := by rw [e]
    _ = S.map (γ'.op ≫ g.op) (smp Y) := rfl
    _ = S.map g.op (S.map γ'.op (smp Y)) := Functor.map_comp_apply S _ _ _

lemma lastValue_map {m n : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌) (x : (nerve (Occ S)).obj (op ⦋n⦌)) :
    lastValue (p := m) ((nerve (Occ S)).map g.op x) = S.map g.op (lastValue x) := by
  let y : Fin (m + 1) ⥤ Occ S := (nerve (Occ S)).map g.op x
  let k : Fin (n + 1) := g.toOrderHom (Fin.last _)
  have hk : k ≤ Fin.last n := Fin.le_last _
  refine map_smp_of_comp (S := S) (X := y.obj (Fin.last m)) (x.map (homOfLE hk)) (beta y)
    (beta x) g ?_
  apply SimplexCategory.Hom.ext
  refine OrderHom.ext _ _ (funext fun i => ?_)
  change (ord (x.map (homOfLE hk))).toOrderHom
      ((ord (x.map (homOfLE (g.toOrderHom.monotone (Fin.le_last i))))).toOrderHom (Fin.last _)) =
    (ord (x.map (homOfLE (Fin.le_last (g.toOrderHom i))))).toOrderHom (Fin.last _)
  rw [chain_map_comp x (g.toOrderHom.monotone (Fin.le_last i)) hk (Fin.le_last _)]
  rfl

variable (S) in
/-- **The last-vertex map** `λ_S : N C(S) ⟶ S`. -/
def lastVertex : nerve (Occ S) ⟶ S where
  app n := ↾fun x => lastValue (p := n.unop.len) x
  naturality n m g := by
    ext x
    obtain ⟨n⟩ := n
    obtain ⟨m⟩ := m
    induction n using SimplexCategory.rec with | _ n => ?_
    induction m using SimplexCategory.rec with | _ m => ?_
    exact lastValue_map g.unop x

/-- **The formula**: on a chain `x` with last object `σ_p`, `λ_S(x) = β^* σ_p`, where
`β(i) = α_{ip}(nᵢ)`. -/
theorem lastVertex_app (p : ℕ) (x : (nerve (Occ S)).obj (op ⦋p⦌)) :
    (lastVertex S).app (op ⦋p⦌) x = S.map (beta x).op (smp (x.obj (Fin.last p))) := rfl

theorem beta_toOrderHom_apply (p : ℕ) (x : (nerve (Occ S)).obj (op ⦋p⦌)) (i : Fin (p + 1)) :
    (beta x).toOrderHom i = (ord (x.map (homOfLE (Fin.le_last i)))).toOrderHom (Fin.last _) :=
  rfl

/-! ### Naturality in `S` -/

/-- The functor `C(S) ⥤ C(S')` induced by `f : S ⟶ S'`: `(n, σ) ↦ (n, f σ)`. -/
abbrev occMap {S' : SSet.{u}} (f : S ⟶ S') : Occ S ⥤ Occ S' :=
  (CategoryOfElements.map f).op

@[simp] lemma ord_occMap {S' : SSet.{u}} (f : S ⟶ S') {X Y : Occ S} (g : X ⟶ Y) :
    ord ((occMap f).map g) = ord g := rfl

/-! ### Simplicial subsets -/

section Subcomplex

variable (A : S.Subcomplex)

/-- The inclusion `C(A) ⥤ C(S)` of the full subcategory of occurrences lying in `A`. -/
abbrev occIncl : OccIn A ⥤ Occ S := ObjectProperty.ι _

/-- The comparison `C(A) ⥤ C(A)` from the full subcategory `OccIn A ⊆ C(S)` to the occurrence
category of the simplicial set `A`. -/
def occInToOcc : OccIn A ⥤ Occ (A : SSet.{u}) where
  obj X := mk (A : SSet.{u}) (dim X.obj) ⟨smp X.obj, X.property⟩
  map {X Y} g := occHom _ _ (ord (X := X.obj) (Y := Y.obj) g.hom) (Subtype.ext (map_ord_smp g.hom))

/-- The inverse comparison `C(A) ⥤ OccIn A`. -/
def occToOccIn : Occ (A : SSet.{u}) ⥤ OccIn A where
  obj X := ⟨mk S (dim X) (smp X).1, (smp X).2⟩
  map {X Y} g := ObjectProperty.homMk (occHom _ _ (ord (X := X) (Y := Y) g) (congrArg Subtype.val (map_ord_smp g)))

/-- `OccIn A` and the occurrence category of `A` are isomorphic categories. -/
lemma occInToOcc_comp_occToOccIn : occInToOcc A ⋙ occToOccIn A = 𝟭 _ := rfl

lemma occToOccIn_comp_occInToOcc : occToOccIn A ⋙ occInToOcc A = 𝟭 _ := rfl

/-- The last-vertex map of `C(S)` restricted to the full subcategory `C(A)`, landing in `A`. -/
def lastVertexIn : nerve (OccIn A) ⟶ (A : SSet.{u}) where
  app n := ↾fun x => ⟨(lastVertex S).app n ((nerveMap (occIncl A)).app n x), by
    obtain ⟨n⟩ := n
    induction n using SimplexCategory.rec with | _ n => ?_
    exact A.map (beta _).op ((x.obj (Fin.last n)).property)⟩
  naturality n m g := by
    ext x
    apply Subtype.ext
    exact NatTrans.naturality_apply (nerveMap (occIncl A) ≫ lastVertex S) g x

/-- **Restriction**: `λ_S` restricted along `N(C(A) ⊆ C(S))` lands in `A`. -/
theorem lastVertexIn_comp_ι : lastVertexIn A ≫ A.ι = nerveMap (occIncl A) ≫ lastVertex S := rfl

/-- **The formula restricts exactly to `λ_A`**: under the identification of `C(A)` with the
occurrence category of the simplicial set `A`, the restriction is the last-vertex map of `A`. -/
theorem lastVertexIn_eq : lastVertexIn A = nerveMap (occInToOcc A) ≫ lastVertex (A : SSet.{u}) :=
  rfl

theorem nerveMap_occToOccIn_comp_lastVertexIn :
    nerveMap (occToOccIn A) ≫ lastVertexIn A = lastVertex (A : SSet.{u}) := rfl

/-- The literal intersection: `C(A₀ ⊓ A₁)` is the full subcategory on occurrences lying in both. -/
theorem mem_occIn_inf_iff (A₀ A₁ : S.Subcomplex) (X : Occ S) :
    X.unop.2 ∈ (A₀ ⊓ A₁).obj X.unop.1 ↔ X.unop.2 ∈ A₀.obj X.unop.1 ∧ X.unop.2 ∈ A₁.obj X.unop.1 :=
  Iff.rfl

/-- The empty subset: `C(∅)` has no objects. -/
instance isEmpty_occIn_bot : IsEmpty (OccIn (⊥ : S.Subcomplex)) :=
  ⟨fun X => X.property.elim⟩

end Subcomplex

end LastVertex

end StableAdams.ArithmeticFractureSquare
