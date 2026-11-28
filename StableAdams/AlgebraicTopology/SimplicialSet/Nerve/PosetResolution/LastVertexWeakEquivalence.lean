module

public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.PosetResolution.LastVertexMap
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.Diagonal
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.NatTransZigzag
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalHomotopyInvariance
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Basic
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The last-vertex map is a weak equivalence

The bisimplicial set `B` has, in outer degree `q`, the nerve of the category `D_q` of pairs
`(σ, θ : [q] → dim σ)`; a `p`-simplex of `B_q` is a chain `σ₀ → ⋯ → σ_p` of `C(S)` with compatible
`θᵢ = α_{0i} θ₀`, i.e. `B_{p,q} = ∐_{chains} Hom_Δ([q],[n₀])`.

* `v : B ⟶ c(S)`, `(σ, θ) ↦ θ^* σ`, is a weak equivalence in each outer degree `q`: `D_q` retracts
  onto the discrete set `S_q` and the retraction functor admits a natural transformation to the
  identity (the objects `(x, 1)` are initial in their components).
* `u : B ⟶ c(N C(S))` (forget `θ`) is a weak equivalence in each inner degree `p`: the inclusion of
  the cone points `θᵢ ≡ α_{0i}(n₀)` is a section, and the flag homotopy contracts onto it.
* Diagonals are weak by the diagonal invariance theorem, and the flag homotopy
  (`a(i) = θ_p(i)` when `ε(i) = 0`, `b(i) = α_{ip}(nᵢ)` otherwise) connects `diag v` with
  `λ_S ∘ diag u`; cylinder invariance and two-out-of-three give that `λ_S` is weak.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

namespace StableAdams.ArithmeticFractureSquare

namespace LastVertex

open SimplexOccurrence SimplicialModel StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Bisimplicial SSet

variable {S : SSet.{u}}

/-! ### Flag mixing of monotone maps -/

/-- `j ↦ a j` if `ε j = 0`, else `b j`; monotone when `a ≤ b` pointwise. -/
def flagMix {n m : ℕ} (ε : Fin (n + 1) →o Fin 2) (a b : Fin (n + 1) →o Fin (m + 1))
    (hab : ∀ j, a j ≤ b j) : Fin (n + 1) →o Fin (m + 1) where
  toFun j := if ε j = 0 then a j else b j
  monotone' := by
    intro j j' hjj'
    by_cases h : ε j = 0 <;> by_cases h' : ε j' = 0
    · simp only [h, h', ite_true]; exact a.monotone hjj'
    · simp only [h, h', ite_true, ite_false]; exact (hab j).trans (b.monotone hjj')
    · exfalso
      have := ε.monotone hjj'
      rw [h'] at this
      exact h (Fin.le_zero_iff.1 this)
    · simp only [h, h', ite_false]; exact b.monotone hjj'

lemma flagMix_apply {n m : ℕ} (ε : Fin (n + 1) →o Fin 2) (a b : Fin (n + 1) →o Fin (m + 1))
    (hab : ∀ j, a j ≤ b j) (j : Fin (n + 1)) :
    flagMix ε a b hab j = if ε j = 0 then a j else b j := rfl

lemma flagMix_of_eq_zero {n m : ℕ} {ε : Fin (n + 1) →o Fin 2} {a b : Fin (n + 1) →o Fin (m + 1)}
    {hab : ∀ j, a j ≤ b j} {j : Fin (n + 1)} (h : ε j = 0) : flagMix ε a b hab j = a j := by
  simp [flagMix_apply, h]

lemma flagMix_of_ne_zero {n m : ℕ} {ε : Fin (n + 1) →o Fin 2} {a b : Fin (n + 1) →o Fin (m + 1)}
    {hab : ∀ j, a j ≤ b j} {j : Fin (n + 1)} (h : ε j ≠ 0) : flagMix ε a b hab j = b j := by
  simp [flagMix_apply, h]

/-- `flagMix` with constant second map `b ≡ v`. -/
def flagConst {n m : ℕ} (ε : Fin (n + 1) →o Fin 2) (a : Fin (n + 1) →o Fin (m + 1))
    (v : Fin (m + 1)) (hav : ∀ j, a j ≤ v) : Fin (n + 1) →o Fin (m + 1) :=
  flagMix ε a (OrderHom.const _ v) hav

lemma flagConst_of_eq_zero {n m : ℕ} {ε : Fin (n + 1) →o Fin 2} {a : Fin (n + 1) →o Fin (m + 1)}
    {v : Fin (m + 1)} {hav : ∀ j, a j ≤ v} {j : Fin (n + 1)} (h : ε j = 0) :
    flagConst ε a v hav j = a j :=
  flagMix_of_eq_zero h

lemma flagConst_of_ne_zero {n m : ℕ} {ε : Fin (n + 1) →o Fin 2} {a : Fin (n + 1) →o Fin (m + 1)}
    {v : Fin (m + 1)} {hav : ∀ j, a j ≤ v} {j : Fin (n + 1)} (h : ε j ≠ 0) :
    flagConst ε a v hav j = v :=
  flagMix_of_ne_zero h

/-- A monotone map of `Fin`'s as a morphism of `SimplexCategory`. -/
abbrev hmk {a b : SimplexCategory} (f : Fin (a.len + 1) →o Fin (b.len + 1)) : a ⟶ b :=
  SimplexCategory.Hom.mk f

/-! ### The categories `D_q` -/

variable (S) in
/-- Objects of `D_q`: an occurrence `σ` together with `θ : [q] → dim σ`. -/
structure DObj (q : SimplexCategory) where
  /-- The occurrence. -/
  x : Occ S
  /-- The ordinal map `θ : [q] → dim σ`. -/
  θ : Fin (q.len + 1) →o Fin ((dim x).len + 1)

/-- Morphisms of `D_q`: occurrence morphisms `f` with `α_f θ = θ'`. -/
@[ext]
structure DHom {q : SimplexCategory} (a b : DObj S q) where
  /-- The underlying occurrence morphism. -/
  f : a.x ⟶ b.x
  w : (ord f).toOrderHom.comp a.θ = b.θ

instance (q : SimplexCategory) : Category (DObj S q) where
  Hom := DHom
  id a := ⟨𝟙 a.x, rfl⟩
  comp {a b c} g h := ⟨g.f ≫ h.f, by
    change (ord h.f).toOrderHom.comp ((ord g.f).toOrderHom.comp a.θ) = c.θ
    rw [g.w, h.w]⟩
  id_comp _ := DHom.ext (Category.id_comp _)
  comp_id _ := DHom.ext (Category.comp_id _)
  assoc _ _ _ := DHom.ext (Category.assoc _ _ _)

section D

variable {q : SimplexCategory}

@[ext]
lemma DObj.hom_ext {a b : DObj S q} {g h : a ⟶ b} (e : g.f = h.f) : g = h := DHom.ext e

@[simp] lemma DObj.id_f (a : DObj S q) : (𝟙 a : a ⟶ a).f = 𝟙 a.x := rfl

@[simp] lemma DObj.comp_f {a b c : DObj S q} (g : a ⟶ b) (h : b ⟶ c) : (g ≫ h).f = g.f ≫ h.f :=
  rfl

lemma DObj.hom_w {a b : DObj S q} (g : a ⟶ b) (j : Fin (q.len + 1)) :
    (ord g.f).toOrderHom (a.θ j) = b.θ j := congrArg (fun φ => φ j) g.w

/-- The value `θ^* σ ∈ S_q` of an object of `D_q`. -/
def val (a : DObj S q) : S.obj (op q) := S.map (hmk a.θ).op (smp a.x)

lemma val_eq_of_hom {a b : DObj S q} (g : a ⟶ b) : val a = val b := by
  unfold val
  refine (map_smp_of_comp (S := S) g.f (hmk a.θ) (hmk b.θ) (𝟙 q) ?_).trans ?_
  · exact SimplexCategory.Hom.ext _ _ g.w
  · rw [op_id, Functor.map_id_apply S]

/-- The forgetful functor `D_q ⥤ C(S)`. -/
@[simps]
def forget (q : SimplexCategory) : DObj S q ⥤ Occ S where
  obj a := a.x
  map g := g.f

/-- Restriction `D_q ⥤ D_{q'}` along `ε : [q'] ⟶ [q]`, `θ ↦ θ ε`. -/
@[simps]
def pull {q q' : SimplexCategory} (ε : q' ⟶ q) : DObj S q ⥤ DObj S q' where
  obj a := ⟨a.x, a.θ.comp ε.toOrderHom⟩
  map {a b} g := ⟨g.f, by
    change ((ord g.f).toOrderHom.comp a.θ).comp ε.toOrderHom = b.θ.comp ε.toOrderHom
    rw [g.w]⟩

/-- The pure object `(y, 1)` of `D_q` for `y ∈ S_q`. -/
def pureObj (y : S.obj (op q)) : DObj S q := ⟨mk S q y, OrderHom.id⟩

/-- `(y, 1)` is initial in its component: morphisms out of it are unique. -/
instance subsingleton_hom_pure (y : S.obj (op q)) (b : DObj S q) :
    Subsingleton (pureObj y ⟶ b) := by
  refine ⟨fun g h => DObj.hom_ext (ord_injective (SimplexCategory.Hom.ext _ _ ?_))⟩
  exact OrderHom.ext _ _ (funext fun j => congrArg (fun φ => φ j) (g.w.trans h.w.symm))

lemma val_pure (y : S.obj (op q)) : val (pureObj y) = y := by
  change S.map (hmk OrderHom.id).op y = y
  exact Functor.map_id_apply S _ _ |>.trans rfl

/-- The retraction `(σ, θ) ↦ (θ^* σ, 1)`. -/
def retr (q : SimplexCategory) : DObj S q ⥤ DObj S q where
  obj a := pureObj (val a)
  map {a b} g := ⟨occHom _ _ (𝟙 q) (by
    change S.map (𝟙 q).op (val b) = val a
    rw [op_id, Functor.map_id_apply S, val_eq_of_hom g]), rfl⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The transformation `retr ⟶ 𝟭` given by `θ : (θ^*σ, 1) ⟶ (σ, θ)`. -/
def retrToId (q : SimplexCategory) : retr (S := S) q ⟶ 𝟭 _ where
  app a := ⟨occHom (pureObj (val a)).x a.x (hmk a.θ) rfl, rfl⟩
  naturality _ _ _ := Subsingleton.elim (h := subsingleton_hom_pure _ _) _ _

end D

/-! ### The bisimplicial set `B` and its augmentations -/

variable (S) in
/-- The bisimplicial set `B`: outer degree `q` is the nerve of `D_q`. -/
def bis : BisSet.{u} where
  obj q := nerve (DObj S q.unop)
  map ε := nerveMap (pull ε.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

variable (S) in
/-- The bisimplicial set `c(S)`, constant in the inner direction. -/
abbrev constS : BisSet.{u} := S ⋙ Functor.const SimplexCategoryᵒᵖ

variable (S) in
/-- The bisimplicial set `c(N C(S))`, constant in the outer direction. -/
abbrev constN : BisSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj (nerve (Occ S))

variable (S) in
/-- `v : B ⟶ c(S)`, `(σ_•, θ_•) ↦ θ_p^* σ_p`. -/
def augV : bis S ⟶ constS S where
  app q :=
    { app p := ↾fun c => val (S := S) (q := q.unop)
        ((c : ComposableArrows (DObj S q.unop) p.unop.len).obj (Fin.last _))
      naturality p p' δ := by
        ext c
        exact (val_eq_of_hom (c.map (homOfLE (Fin.le_last _)))) }
  naturality q q' ε := by
    ext p c
    let c' : ComposableArrows (DObj S q.unop) p.unop.len := c
    change S.map (hmk ((c'.obj (Fin.last _)).θ.comp ε.unop.toOrderHom)).op
        (smp (c'.obj (Fin.last _)).x) =
      S.map ε (S.map (hmk (c'.obj (Fin.last _)).θ).op (smp (c'.obj (Fin.last _)).x))
    rw [← Functor.map_comp_apply]
    rfl

variable (S) in
/-- `u : B ⟶ c(N C(S))`, forgetting `θ`. -/
def augU : bis S ⟶ constN S where
  app q := nerveMap (forget q.unop)
  naturality _ _ _ := rfl

variable (S) in
/-- `diag c(S) ≅ S`. -/
def diagConstS : diag.obj (constS S) ≅ S :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intro _ _ _; rfl)

variable (S) in
/-- `diag c(N C(S)) ≅ N C(S)`. -/
def diagConstN : diag.obj (constN S) ≅ nerve (Occ S) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intro _ _ _; rfl)

/-! ### A retraction criterion -/

/-- If `s ≫ f = 𝟙` and `f ≫ s` is a weak equivalence, `f` is a weak equivalence. -/
theorem isWeakEquivalence_of_section {X Y : SSet.{u}} (f : X ⟶ Y) (s : Y ⟶ X)
    (hs : s ≫ f = 𝟙 Y) (h : SSetW.IsWeakEquivalence (f ≫ s)) : SSetW.IsWeakEquivalence f := by
  have hr : RetractArrow f (f ≫ s) :=
    { i := Arrow.homMk' (𝟙 _) s (by simp)
      r := Arrow.homMk' (𝟙 _) f (by simp [hs])
      retract := Arrow.hom_ext _ _ (by simp) (by simp [hs]) }
  exact MorphismProperty.of_retract (P := SSetW.weakEquivalences) hr h

/-! ### `v` is a weak equivalence in each outer degree -/

section OuterV

variable (q : SimplexCategoryᵒᵖ)

/-- The section `S_q ⟶ N D_q`, `y ↦` the constant chain at `(y, 1)`. -/
def secV : (constS S).obj q ⟶ (bis S).obj q where
  app _ := ↾fun y => (Functor.const _).obj (pureObj (S := S) (q := q.unop) y)
  naturality _ _ _ := rfl

lemma secV_augV : secV (S := S) q ≫ (augV S).app q = 𝟙 _ := by
  ext p y
  change val (pureObj (S := S) (q := q.unop) y) = y
  exact val_pure (S := S) y

lemma augV_secV : (augV S).app q ≫ secV q = nerveMap (retr (S := S) q.unop) := by
  ext p c
  refine CategoryTheory.Functor.ext (fun i => ?_)
    (h_map := fun i j g => Subsingleton.elim (h := subsingleton_hom_pure _ _) _ _)
  change pureObj _ = pureObj _
  rw [val_eq_of_hom (c.map (homOfLE (Fin.le_last i)))]
  rfl

theorem isWeakEquivalence_augV_app : SSetW.IsWeakEquivalence ((augV S).app q) := by
  refine isWeakEquivalence_of_section _ (secV q) (secV_augV q) ?_
  rw [augV_secV]
  exact (isWeakEquivalence_nerveMap_iff (retrToId (S := S) q.unop)).2
    (SSetW.isWeakEquivalence_id _)

end OuterV

/-! ### `u` is a weak equivalence in each inner degree -/

section InnerU

variable {P : ℕ} {q : SimplexCategory}

/-- A chain of `D_q` from a chain of `C(S)` and compatible `θᵢ`. -/
@[simps]
def lift (q : SimplexCategory) (x : Fin (P + 1) ⥤ Occ S)
    (θ : ∀ i, Fin (q.len + 1) →o Fin ((dim (x.obj i)).len + 1))
    (hθ : ∀ i j (g : i ⟶ j), (ord (x.map g)).toOrderHom.comp (θ i) = θ j) :
    Fin (P + 1) ⥤ DObj S q where
  obj i := ⟨x.obj i, θ i⟩
  map {i j} g := ⟨x.map g, hθ i j g⟩
  map_id _ := DObj.hom_ext (x.map_id _)
  map_comp _ _ := DObj.hom_ext (x.map_comp _ _)

lemma lift_congr (x : Fin (P + 1) ⥤ Occ S)
    (θ θ' : ∀ i, Fin (q.len + 1) →o Fin ((dim (x.obj i)).len + 1))
    (hθ : ∀ i j (g : i ⟶ j), (ord (x.map g)).toOrderHom.comp (θ i) = θ j)
    (hθ' : ∀ i j (g : i ⟶ j), (ord (x.map g)).toOrderHom.comp (θ' i) = θ' j) (h : θ = θ') :
    lift q x θ hθ = lift q x θ' hθ' := by
  subst h; rfl

lemma lift_eta (c : Fin (P + 1) ⥤ DObj S q) :
    lift q (c ⋙ forget q) (fun i => (c.obj i).θ) (fun _ _ g => (c.map g).w) = c := rfl

/-- `b₀(i) = α_{0i}(n₀)`. -/
def bvert0 (x : Fin (P + 1) ⥤ Occ S) (i : Fin (P + 1)) : Fin ((dim (x.obj i)).len + 1) :=
  (ord (x.map (homOfLE (Fin.zero_le i)))).toOrderHom (Fin.last _)

lemma ord_bvert0 (x : Fin (P + 1) ⥤ Occ S) {i j : Fin (P + 1)} (g : i ⟶ j) :
    (ord (x.map g)).toOrderHom (bvert0 x i) = bvert0 x j := by
  unfold bvert0
  rw [chain_map_comp x (Fin.zero_le i) (leOfHom g) (Fin.zero_le j)]
  rfl

lemma θ_le_bvert0 (c : Fin (P + 1) ⥤ DObj S q) (i : Fin (P + 1)) (j : Fin (q.len + 1)) :
    (c.obj i).θ j ≤ bvert0 (c ⋙ forget q) i := by
  rw [← DObj.hom_w (c.map (homOfLE (Fin.zero_le i))) j]
  exact (ord (c.map (homOfLE (Fin.zero_le i))).f).toOrderHom.monotone (Fin.le_last _)

/-- The cone point: `θᵢ ≡ α_{0i}(n₀)`. -/
def coneLift (q : SimplexCategory) (x : Fin (P + 1) ⥤ Occ S) : Fin (P + 1) ⥤ DObj S q :=
  lift q x (fun i => OrderHom.const _ (bvert0 x i))
    (fun _ _ g => OrderHom.ext _ _ (funext fun _ => ord_bvert0 x g))

/-- `b₀(i) = α_{0i}(n₀)` for a chain of `D_q`. -/
def bvertD (c : Fin (P + 1) ⥤ DObj S q) (i : Fin (P + 1)) : Fin ((dim (c.obj i).x).len + 1) :=
  (ord (c.map (homOfLE (Fin.zero_le i))).f).toOrderHom (Fin.last _)

lemma θ_le_bvertD (c : Fin (P + 1) ⥤ DObj S q) (i : Fin (P + 1)) (j : Fin (q.len + 1)) :
    (c.obj i).θ j ≤ bvertD c i :=
  θ_le_bvert0 c i j

lemma flag_compat (c : Fin (P + 1) ⥤ DObj S q) (ε : Fin (q.len + 1) →o Fin 2) {i j : Fin (P + 1)}
    (g : i ⟶ j) (k : Fin (q.len + 1)) :
    (ord (c.map g).f).toOrderHom
        (flagConst ε (c.obj i).θ (bvertD c i) (θ_le_bvertD c i) k) =
      flagConst ε (c.obj j).θ (bvertD c j) (θ_le_bvertD c j) k := by
  by_cases h : ε k = 0
  · rw [flagConst_of_eq_zero h, flagConst_of_eq_zero h]
    exact DObj.hom_w (c.map g) k
  · rw [flagConst_of_ne_zero h, flagConst_of_ne_zero h]
    exact ord_bvert0 (c ⋙ forget q) g

/-- The flag contraction of a chain of `D_q` onto its cone point. -/
def flagLift (c : Fin (P + 1) ⥤ DObj S q) (ε : Fin (q.len + 1) →o Fin 2) :
    Fin (P + 1) ⥤ DObj S q :=
  lift q (c ⋙ forget q)
    (fun i => flagConst ε (c.obj i).θ (bvertD c i) (θ_le_bvertD c i))
    (fun i j g => by
      refine OrderHom.ext _ _ (funext fun k => ?_)
      exact flag_compat c ε g k)

variable (p : SimplexCategoryᵒᵖ)

/-- The section of `u` in inner degree `p`. -/
def secU : ((flipFunctor _ _ _).obj (constN S)).obj p ⟶ ((flipFunctor _ _ _).obj (bis S)).obj p where
  app q := ↾fun x => coneLift (P := p.unop.len) q.unop x
  naturality _ _ _ := rfl

lemma secU_augU : secU (S := S) p ≫ ((flipFunctor _ _ _).map (augU S)).app p = 𝟙 _ := rfl

/-- The flag homotopy contracting `B_{p,•}` onto the cone points. -/
def homotU : ((flipFunctor _ _ _).obj (bis S)).obj p ⊗ Δ[1] ⟶
    ((flipFunctor _ _ _).obj (bis S)).obj p where
  app q := ↾fun z => flagLift (P := p.unop.len) (q := q.unop) z.1
    (stdSimplex.objEquiv z.2).toOrderHom
  naturality _ _ _ := rfl

lemma ι₀_homotU : ι₀ ≫ homotU (S := S) p = 𝟙 _ := by
  ext q c
  refine (lift_congr _ _ _ _ _ ?_).trans (lift_eta c)
  funext i
  refine OrderHom.ext _ _ (funext fun k => ?_)
  exact flagConst_of_eq_zero rfl

lemma ι₁_homotU :
    ι₁ ≫ homotU (S := S) p = ((flipFunctor _ _ _).map (augU S)).app p ≫ secU p := by
  ext q c
  refine lift_congr _ _ _ _ _ ?_
  funext i
  refine OrderHom.ext _ _ (funext fun k => ?_)
  exact flagConst_of_ne_zero (show (1 : Fin 2) ≠ 0 by decide)

theorem isWeakEquivalence_augU_app :
    SSetW.IsWeakEquivalence (((flipFunctor _ _ _).map (augU S)).app p) := by
  refine isWeakEquivalence_of_section _ (secU p) (secU_augU p) ?_
  rw [← ι₁_homotU, ← weakEquivalence_iff_of_homotopy, ι₀_homotU]
  exact SSetW.isWeakEquivalence_id _

end InnerU

/-! ### The flag homotopy between `diag v` and `λ_S ∘ diag u` -/

section Flag

variable {P : ℕ}

lemma dchain_map_comp {q : SimplexCategory} (c : Fin (P + 1) ⥤ DObj S q) {i j k : Fin (P + 1)}
    (hij : i ≤ j) (hjk : j ≤ k) (hik : i ≤ k) :
    (c.map (homOfLE hik)).f = (c.map (homOfLE hij)).f ≫ (c.map (homOfLE hjk)).f := by
  rw [← DObj.comp_f, ← Functor.map_comp]
  rfl

lemma θ_le_beta (c : Fin (P + 1) ⥤ DObj S ⦋P⦌) (j : Fin (P + 1)) :
    (c.obj (Fin.last P)).θ j ≤ (beta (c ⋙ forget _)).toOrderHom j := by
  rw [← DObj.hom_w (c.map (homOfLE (Fin.le_last j))) j]
  exact (ord (c.map (homOfLE (Fin.le_last j))).f).toOrderHom.monotone (Fin.le_last _)

/-- The value of the flag homotopy on a diagonal simplex and a flag `ε : [P] → [1]`. -/
def flagValue (c : Fin (P + 1) ⥤ DObj S ⦋P⦌) (ε : Fin (P + 1) →o Fin 2) : S.obj (op ⦋P⦌) :=
  S.map (hmk (flagMix ε (c.obj (Fin.last P)).θ
    (beta (c ⋙ forget _)).toOrderHom (θ_le_beta c))).op (smp (c.obj (Fin.last P)).x)

lemma flagValue_map {m n : ℕ} (δ : ⦋m⦌ ⟶ ⦋n⦌)
    (c : (diag.obj (bis S)).obj (op ⦋n⦌)) (ε : Fin (n + 1) →o Fin 2) :
    flagValue (P := m) ((diag.obj (bis S)).map δ.op c) (ε.comp δ.toOrderHom) =
      S.map δ.op (flagValue (P := n) c ε) := by
  let c₀ : Fin (n + 1) ⥤ DObj S ⦋n⦌ := c
  let c' : Fin (m + 1) ⥤ DObj S ⦋m⦌ := (diag.obj (bis S)).map δ.op c
  let k : Fin (n + 1) := δ.toOrderHom (Fin.last _)
  have hk : k ≤ Fin.last n := Fin.le_last _
  refine map_smp_of_comp (S := S) (X := (c'.obj (Fin.last m)).x) (c₀.map (homOfLE hk)).f _ _ δ ?_
  apply SimplexCategory.Hom.ext
  refine OrderHom.ext _ _ (funext fun i => ?_)
  change (ord (c₀.map (homOfLE hk)).f).toOrderHom (flagMix (ε.comp δ.toOrderHom)
      ((c₀.obj k).θ.comp δ.toOrderHom) (beta (c' ⋙ forget _)).toOrderHom (θ_le_beta c') i) =
    flagMix ε (c₀.obj (Fin.last n)).θ (beta (c₀ ⋙ forget _)).toOrderHom (θ_le_beta c₀)
      (δ.toOrderHom i)
  have hδ : δ.toOrderHom i ≤ k := δ.toOrderHom.monotone (Fin.le_last i)
  by_cases hε : ε (δ.toOrderHom i) = 0
  · refine (congrArg (ord (c₀.map (homOfLE hk)).f).toOrderHom
      (flagMix_of_eq_zero (ε := ε.comp δ.toOrderHom) (a := (c₀.obj k).θ.comp δ.toOrderHom)
        (b := (beta (c' ⋙ forget _)).toOrderHom) (hab := θ_le_beta c') (j := i) hε)).trans ?_
    refine Eq.trans ?_ (flagMix_of_eq_zero hε).symm
    exact DObj.hom_w (c₀.map (homOfLE hk)) _
  · refine (congrArg (ord (c₀.map (homOfLE hk)).f).toOrderHom
      (flagMix_of_ne_zero (ε := ε.comp δ.toOrderHom) (a := (c₀.obj k).θ.comp δ.toOrderHom)
        (b := (beta (c' ⋙ forget _)).toOrderHom) (hab := θ_le_beta c') (j := i) hε)).trans ?_
    refine Eq.trans ?_ (flagMix_of_ne_zero hε).symm
    change (ord (c₀.map (homOfLE hk)).f).toOrderHom
        ((ord (c₀.map (homOfLE hδ)).f).toOrderHom (Fin.last _)) =
      (ord (c₀.map (homOfLE (Fin.le_last (δ.toOrderHom i)))).f).toOrderHom (Fin.last _)
    rw [dchain_map_comp c₀ hδ hk (Fin.le_last _)]
    rfl

variable (S) in
/-- **The flag homotopy** `diag B ⊗ Δ[1] ⟶ S`: on a diagonal simplex `c` and a flag `ε`, the
face `γ^* σ_p` with `γ(i) = θ_p(i)` if `ε(i) = 0` and `γ(i) = α_{ip}(nᵢ)` otherwise. -/
def homotD : diag.obj (bis S) ⊗ Δ[1] ⟶ S where
  app p := ↾fun z => flagValue (P := p.unop.len) z.1 (stdSimplex.objEquiv z.2).toOrderHom
  naturality p p' δ := by
    ext z
    obtain ⟨p⟩ := p
    obtain ⟨p'⟩ := p'
    induction p using SimplexCategory.rec with | _ n => ?_
    induction p' using SimplexCategory.rec with | _ m => ?_
    exact flagValue_map δ.unop z.1 (stdSimplex.objEquiv z.2).toOrderHom

theorem ι₀_homotD : ι₀ ≫ homotD S = diag.map (augV S) ≫ (diagConstS S).hom := by
  ext p c
  let c₀ : Fin (p.unop.len + 1) ⥤ DObj S p.unop := c
  change S.map (hmk (flagMix _ _ _ _)).op (smp (c₀.obj (Fin.last _)).x) =
    S.map (hmk (c₀.obj (Fin.last _)).θ).op (smp (c₀.obj (Fin.last _)).x)
  congr 3

theorem ι₁_homotD :
    ι₁ ≫ homotD S = (diag.map (augU S) ≫ (diagConstN S).hom) ≫ lastVertex S := by
  ext p c
  let c₀ : Fin (p.unop.len + 1) ⥤ DObj S p.unop := c
  change S.map (hmk (flagMix _ _ _ _)).op (smp (c₀.obj (Fin.last _)).x) =
    S.map (hmk (beta (c₀ ⋙ forget _)).toOrderHom).op (smp (c₀.obj (Fin.last _)).x)
  congr 3

end Flag

/-! ### The weak equivalence -/

/-- **`λ_S : N C(S) ⟶ S` is a weak equivalence.** -/
theorem isWeakEquivalence_lastVertex (S : SSet.{u}) :
    SSetW.IsWeakEquivalence (lastVertex S) := by
  have hv : SSetW.IsWeakEquivalence (diag.map (augV S) ≫ (diagConstS S).hom) :=
    (Diagonal.diag_weakEquivalence_of_levelwise (augV S) isWeakEquivalence_augV_app).comp
      (SSetW.isWeakEquivalence_of_isIso _)
  have hu : SSetW.IsWeakEquivalence (diag.map (augU S) ≫ (diagConstN S).hom) :=
    (Diagonal.diag_weakEquivalence_of_levelwise_inner (augU S) isWeakEquivalence_augU_app).comp
      (SSetW.isWeakEquivalence_of_isIso _)
  have h := (weakEquivalence_iff_of_homotopy_of_eq (homotD S) (ι₀_homotD (S := S))
    (ι₁_homotD (S := S))).1 hv
  exact SSetW.IsWeakEquivalence.of_comp_right hu h

end LastVertex

end StableAdams.ArithmeticFractureSquare
