module

public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Completion.ParameterSimplex
public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Completion.MixedWord
import Mathlib.CategoryTheory.Sites.LocalSite
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Completion.CotensorSquareCategory
import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Completion.TensorSquareCategory
import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Completion.NerveZigzag
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Restricting the ends of parameterized roofs

For the stipulated
simplicial model data `D` on `M`, `C = M_cf`, `K = Δ[q]` and bifibrant `X`, `Y`.

* `URoof D q X Y`: unrestricted roofs `X ←a U →f V ←b Y` with `a`, `b` ordinary weak maps of
  bifibrant objects and `f ∈ Map(U, V)_q`; arrows are pairs of ordinary weak maps `α : U → U'`,
  `β : V → V'` with `α a' = a`, `b β = b'` and `f β = α f'` in `C_q` (constant simplices);
* `restricted`: the left leg a trivial fibration and the right leg a trivial cofibration; its
  full subcategory `RRoof`, with inclusion `incl`;
* `Dfun`: factor `a = p ∘ i` (trivial cofibration, then trivial fibration) and tensor-complete
  `(i, f)` to `g : U₁ ⊗ K → V₁`, `k : V → V₁`; the roof `X ←p U₁ →g V₁ ←kb Y`;
* `R0`: factor the right leg as `h ∘ j` and cotensor-complete the middle simplex across `h`;
  applied after `Dfun` it gives the restricted roof `X ←pu U₂ →g' V₂ ←j Y` (`Rres`);
* `τ₁ : 𝟭 ⟶ Dfun` (components `i, k`) and `τ₂ : Rres ⋙ incl ⟶ Dfun` (components `u, h`); `Dfun`
  preserves restricted roofs (`Dobj_restricted`);
* `isZigzagInverse_incl`: the nerve of the inclusion has the inverse `N Rres` up to finite zigzags
  of simplicial homotopies (`1 → D ← ι R` on all roofs and `1 → D ← R ι` on restricted ones).
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite Simplicial
  SimplicialCategory

universe v u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.REnd

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ParamSq StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.DT
  StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.NZ

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M]
  (D : SimplicialModelData M) (q : ℕ)

/-- Constant `q`-simplices. -/
abbrev dq {A B : M} (g : A ⟶ B) : toDeg q A ⟶ toDeg q B := (degF (C := M) q).map g

lemma dq_comp {A B E : M} (g : A ⟶ B) (h : B ⟶ E) : dq q (g ≫ h) = dq q g ≫ dq q h :=
  (degF (C := M) q).map_comp g h

lemma dq_id (A : M) : dq q (𝟙 A) = 𝟙 _ := (degF (C := M) q).map_id A

/-- A `q`-simplex as an arrow of `C_q`. -/
abbrev asDeg {A B : M} (s : (sHom A B).obj (op ⦋q⦌)) : toDeg q A ⟶ toDeg q B := s

variable (X Y : M)

/-- Unrestricted roofs `X ←a U →f V ←b Y` of bifibrant objects with weak legs. -/
structure URoof where
  U : M
  V : M
  hU : cfProperty M U
  hV : cfProperty M V
  a : U ⟶ X
  ha : weakEquivalences M a
  f : (sHom U V).obj (op ⦋q⦌)
  b : Y ⟶ V
  hb : weakEquivalences M b

variable {q X Y}

/-- Arrows of roofs: ordinary weak vertical maps, commuting with both legs and the parameter. -/
@[ext]
structure URoof.Hom (R R' : URoof q X Y) where
  α : R.U ⟶ R'.U
  β : R.V ⟶ R'.V
  hα : weakEquivalences M α
  hβ : weakEquivalences M β
  wa : α ≫ R'.a = R.a
  wb : R.b ≫ β = R'.b
  wf : asDeg q R.f ≫ dq q β = dq q α ≫ asDeg q R'.f

instance : Category (URoof q X Y) where
  Hom := URoof.Hom
  id R := ⟨𝟙 _, 𝟙 _, (weakEquivalences M).id_mem _, (weakEquivalences M).id_mem _,
    Category.id_comp _, Category.comp_id _, by rw [dq_id, dq_id, Category.comp_id, Category.id_comp]⟩
  comp {R R' R''} m m' := ⟨m.α ≫ m'.α, m.β ≫ m'.β,
    (weakEquivalences M).comp_mem _ _ m.hα m'.hα, (weakEquivalences M).comp_mem _ _ m.hβ m'.hβ,
    by rw [Category.assoc, m'.wa, m.wa], by rw [← Category.assoc, m.wb, m'.wb], by
      rw [dq_comp, dq_comp, ← Category.assoc, m.wf, Category.assoc, m'.wf, Category.assoc]⟩
  id_comp _ := URoof.Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id _ := URoof.Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := URoof.Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

@[simp] lemma URoof.id_α (R : URoof q X Y) : URoof.Hom.α (𝟙 R) = 𝟙 _ := rfl
@[simp] lemma URoof.id_β (R : URoof q X Y) : URoof.Hom.β (𝟙 R) = 𝟙 _ := rfl
@[simp] lemma URoof.comp_α {R R' R'' : URoof q X Y} (m : R ⟶ R') (m' : R' ⟶ R'') :
    URoof.Hom.α (m ≫ m') = m.α ≫ m'.α := rfl
@[simp] lemma URoof.comp_β {R R' R'' : URoof q X Y} (m : R ⟶ R') (m' : R' ⟶ R'') :
    URoof.Hom.β (m ≫ m') = m.β ≫ m'.β := rfl

@[ext] lemma URoof.hom_ext {R R' : URoof q X Y} {m m' : R ⟶ R'} (h1 : m.α = m'.α)
    (h2 : m.β = m'.β) : m = m' := URoof.Hom.ext h1 h2

variable (q X Y) in
/-- Restricted roofs: trivially fibrant left leg, trivially cofibrant right leg. -/
def restricted : ObjectProperty (URoof q X Y) :=
  fun R => trivialFibrations M R.a ∧ trivialCofibrations M R.b

variable (q X Y) in
/-- `Z_q(X, Y)`, restricted roofs. -/
abbrev RRoof := (restricted q X Y).FullSubcategory

variable (q X Y) in
/-- The full inclusion of restricted roofs. -/
abbrev incl : RRoof q X Y ⥤ URoof q X Y := (restricted q X Y).ι

/-! ### The completion `D` -/

/-- The chosen factorization of the left leg. -/
abbrev fa (R : URoof q X Y) := D.factTrivCof.factorizationData R.a

lemma fa_p_trivFib (R : URoof q X Y) : trivialFibrations M (fa D R).p :=
  (mem_trivialFibrations_iff _).2 ⟨(fibration_iff _).2 (fa D R).hp,
    ⟨(weakEquivalences M).of_precomp _ _ (ReducedFreeAlgebraMonad.MixedConv.we_of_tc (fa D R).hi)
      (by rw [(fa D R).fac]; exact R.ha)⟩⟩

lemma fa_Z_cf (hX : cfProperty M X) (R : URoof q X Y) : cfProperty M (fa D R).Z := by
  have : IsCofibrant R.U := R.hU.1
  have : IsFibrant X := hX.2
  have : Cofibration (fa D R).i := ((mem_trivialCofibrations_iff _).1 (fa D R).hi).1
  have : Fibration (fa D R).p := (fibration_iff _).2 (fa D R).hp
  exact ⟨isCofibrant_of_cofibration (fa D R).i, isFibrant_of_fibration (fa D R).p⟩

lemma ofT_injective {U V : M} : Function.Injective (ofT D q (U := U) (V := V)) := fun g g' h => by
  rw [← toT_ofT D q g, h, toT_ofT]

/-- The relation `f β = α f'` in tensor form. -/
lemma toT_sq {U U' V V' : M} (f : (sHom U V).obj (op ⦋q⦌)) (f' : (sHom U' V').obj (op ⦋q⦌))
    (α : U ⟶ U') (β : V ⟶ V') (w : asDeg q f ≫ dq q β = dq q α ≫ asDeg q f') :
    toT D q f ≫ β = tensMap D α Δ[q] ≫ toT D q f' := by
  apply ofT_injective D
  have w' : asDeg q (ofT D q (toT D q f)) ≫ dq q β =
      dq q α ≫ asDeg q (ofT D q (toT D q f')) := by
    rw [ofT_toT, ofT_toT]; exact w
  exact (ofT_comp D q _ β).trans (w'.trans (ofT_tensMap_comp D q α _).symm)

/-- The relation `f β = α f'` from tensor form. -/
lemma sq_ofT {U U' V V' : M} (g : tens D U Δ[q] ⟶ V) (g' : tens D U' Δ[q] ⟶ V') (α : U ⟶ U')
    (β : V ⟶ V') (w : g ≫ β = tensMap D α Δ[q] ≫ g') :
    asDeg q (ofT D q g) ≫ dq q β = dq q α ≫ asDeg q (ofT D q g') :=
  ((ofT_comp D q g β).symm.trans (congrArg (ofT D q) w)).trans (ofT_tensMap_comp D q α g')

variable (hX : cfProperty M X) (hY : cfProperty M Y)

/-- The tensor input `(i : U ↪ U₁, f : U ⊗ K → V)`. -/
def tin (R : URoof q X Y) : TensorInput D Δ[q] where
  A := R.U
  A' := (fa D R).Z
  B := R.V
  hA := R.hU
  hA' := fa_Z_cf D hX R
  hB := R.hV
  i := (fa D R).i
  hi := (fa D R).hi
  f := toT D q R.f

/-- `D R = (X ←p U₁ →g V₁ ←kb Y)`. -/
def Dobj (R : URoof q X Y) : URoof q X Y where
  U := (fa D R).Z
  V := (tin D hX R).B' D Δ[q]
  hU := fa_Z_cf D hX R
  hV := (tensorCompletion (tin D hX R)).1
  a := (fa D R).p
  ha := ReducedFreeAlgebraMonad.MixedConv.we_of_tf (fa_p_trivFib D R)
  f := ofT D q ((tin D hX R).g D Δ[q])
  b := R.b ≫ (tin D hX R).v D Δ[q]
  hb := (weakEquivalences M).comp_mem _ _ R.hb
    (ReducedFreeAlgebraMonad.MixedConv.we_of_tc (tensorCompletion (tin D hX R)).2.1)

/-- The arrow map of left legs. -/
abbrev amap {R R' : URoof q X Y} (m : R ⟶ R') :
    CategoryTheory.Arrow.mk R.a ⟶ CategoryTheory.Arrow.mk R'.a :=
  Arrow.homMk' m.α (𝟙 X) (by rw [Category.comp_id]; exact m.wa)

/-- The induced map of factorizations `U₁ → U₁'`. -/
abbrev zmap {R R' : URoof q X Y} (m : R ⟶ R') : (fa D R).Z ⟶ (fa D R').Z :=
  D.factTrivCof.mapZ (amap m)

lemma zmap_weak {R R' : URoof q X Y} (m : R ⟶ R') : weakEquivalences M (zmap D m) := by
  have h : (fa D R).i ≫ zmap D m = m.α ≫ (fa D R').i := D.factTrivCof.i_mapZ (amap m)
  refine (weakEquivalences M).of_precomp _ _ (ReducedFreeAlgebraMonad.MixedConv.we_of_tc (fa D R).hi) ?_
  rw [h]
  exact (weakEquivalences M).comp_mem _ _ m.hα (ReducedFreeAlgebraMonad.MixedConv.we_of_tc (fa D R').hi)

lemma zmap_id (R : URoof q X Y) : zmap D (𝟙 R) = 𝟙 _ :=
  (congrArg D.factTrivCof.mapZ (by ext <;> rfl : amap (𝟙 R) = 𝟙 _)).trans
    (D.factTrivCof.mapZ_id _)

lemma zmap_comp {R R' R'' : URoof q X Y} (m : R ⟶ R') (m' : R' ⟶ R'') :
    zmap D (m ≫ m') = zmap D m ≫ zmap D m' :=
  (congrArg D.factTrivCof.mapZ (by ext <;> simp : amap (m ≫ m') = amap m ≫ amap m')).trans
    (D.factTrivCof.mapZ_comp _ _)

/-- The induced map of tensor inputs. -/
def tinHom {R R' : URoof q X Y} (m : R ⟶ R') : (tin D hX R).Hom (tin D hX R') where
  αA := m.α
  αA' := zmap D m
  αB := m.β
  wA := m.hα
  wA' := zmap_weak D m
  wB := m.hβ
  sq_i := D.factTrivCof.i_mapZ (amap m)
  sq_f := toT_sq D R.f R'.f m.α m.β m.wf

lemma tinHom_id (R : URoof q X Y) : tinHom D hX (𝟙 R) = TensorInput.Hom.id _ :=
  Compl.TensorInput.Hom.ext'' rfl (by exact zmap_id D R) rfl

lemma tinHom_comp {R R' R'' : URoof q X Y} (m : R ⟶ R') (m' : R' ⟶ R'') :
    tinHom D hX (m ≫ m') = (tinHom D hX m).comp (tinHom D hX m') :=
  Compl.TensorInput.Hom.ext'' rfl (by exact zmap_comp D m m') rfl

lemma D_wa {R R' : URoof q X Y} (m : R ⟶ R') : zmap D m ≫ (fa D R').p = (fa D R).p := by
  have h := D.factTrivCof.mapZ_p (amap m)
  change zmap D m ≫ (fa D R').p = (fa D R).p ≫ 𝟙 X at h
  rw [Category.comp_id] at h
  exact h

lemma D_wb {R R' : URoof q X Y} (m : R ⟶ R') :
    (R.b ≫ (tin D hX R).v D Δ[q]) ≫ tensorCompletionMap (tinHom D hX m) =
      R'.b ≫ (tin D hX R').v D Δ[q] := by
  calc (R.b ≫ (tin D hX R).v D Δ[q]) ≫ tensorCompletionMap (tinHom D hX m)
      = R.b ≫ ((tin D hX R).v D Δ[q] ≫ tensorCompletionMap (tinHom D hX m)) :=
        Category.assoc _ _ _
    _ = R.b ≫ (m.β ≫ (tin D hX R').v D Δ[q]) :=
        congrArg (R.b ≫ ·) (tensorCompletionMap_spec (tinHom D hX m)).2.1
    _ = (R.b ≫ m.β) ≫ (tin D hX R').v D Δ[q] := (Category.assoc _ _ _).symm
    _ = R'.b ≫ (tin D hX R').v D Δ[q] := congrArg (· ≫ _) m.wb

/-- **The completion functor** `D`. -/
def Dfun : URoof q X Y ⥤ URoof q X Y where
  obj := Dobj D hX
  map {R R'} m :=
    { α := zmap D m
      β := tensorCompletionMap (tinHom D hX m)
      hα := zmap_weak D m
      hβ := (tensorCompletionMap_spec (tinHom D hX m)).1
      wa := D_wa D m
      wb := D_wb D hX m
      wf := sq_ofT D _ _ _ _ (tensorCompletionMap_spec (tinHom D hX m)).2.2 }
  map_id R := URoof.hom_ext (zmap_id D R) (by
    change tensorCompletionMap (tinHom D hX (𝟙 R)) = 𝟙 _
    rw [tinHom_id, tensorCompletionMap_id])
  map_comp m m' := URoof.hom_ext (zmap_comp D m m') (by
    change tensorCompletionMap (tinHom D hX (m ≫ m')) = _
    rw [tinHom_comp, tensorCompletionMap_comp]; rfl)

lemma τ₁_wf (R : URoof q X Y) :
    asDeg q R.f ≫ dq q ((tin D hX R).v D Δ[q]) =
      dq q (fa D R).i ≫ asDeg q (ofT D q ((tin D hX R).g D Δ[q])) := by
  have h := sq_ofT D (toT D q R.f) ((tin D hX R).g D Δ[q]) (fa D R).i
    ((tin D hX R).v D Δ[q]) (tensorCompletion (tin D hX R)).2.2
  rw [ofT_toT] at h
  exact h

/-- `τ₁ : 𝟭 ⟶ D`, components `(i, k)`. -/
def τ₁ : 𝟭 (URoof q X Y) ⟶ Dfun D hX where
  app R :=
    { α := (fa D R).i
      β := (tin D hX R).v D Δ[q]
      hα := ReducedFreeAlgebraMonad.MixedConv.we_of_tc (fa D R).hi
      hβ := ReducedFreeAlgebraMonad.MixedConv.we_of_tc (tensorCompletion (tin D hX R)).2.1
      wa := (fa D R).fac
      wb := rfl
      wf := τ₁_wf D hX R }
  naturality R R' m := URoof.hom_ext (D.factTrivCof.i_mapZ (amap m)).symm
    (tensorCompletionMap_spec (tinHom D hX m)).2.1.symm

/-! ### The restriction `R` -/

/-- The chosen factorization of the right leg. -/
abbrev fb (E : URoof q X Y) := D.factTrivCof.factorizationData E.b

lemma fb_p_trivFib (E : URoof q X Y) : trivialFibrations M (fb D E).p :=
  (mem_trivialFibrations_iff _).2 ⟨(fibration_iff _).2 (fb D E).hp,
    ⟨(weakEquivalences M).of_precomp _ _ (ReducedFreeAlgebraMonad.MixedConv.we_of_tc (fb D E).hi)
      (by rw [(fb D E).fac]; exact E.hb)⟩⟩

include hY in
lemma fb_Z_cf (E : URoof q X Y) : cfProperty M (fb D E).Z := by
  have : IsCofibrant Y := hY.1
  have : IsFibrant E.V := E.hV.2
  have : Cofibration (fb D E).i := ((mem_trivialCofibrations_iff _).1 (fb D E).hi).1
  have : Fibration (fb D E).p := (fibration_iff _).2 (fb D E).hp
  exact ⟨isCofibrant_of_cofibration (fb D E).i, isFibrant_of_fibration (fb D E).p⟩

/-- The cotensor input `(h : V₂ ↠ V, f : U ⊗ K → V)`. -/
def cin (E : URoof q X Y) : CotensorInput D Δ[q] where
  A := E.U
  B := E.V
  B' := (fb D E).Z
  hA := E.hU
  hB := E.hV
  hB' := fb_Z_cf D hY E
  p := (fb D E).p
  hp := fb_p_trivFib D E
  f := toT D q E.f

/-- `R₀ E = (X ←ua U₂ →g' V₂ ←j Y)`. -/
def R0obj (E : URoof q X Y) : URoof q X Y where
  U := (cin D hY E).A' D Δ[q]
  V := (fb D E).Z
  hU := (cotensorCompletion (cin D hY E)).1
  hV := fb_Z_cf D hY E
  a := (cin D hY E).u D Δ[q] ≫ E.a
  ha := (weakEquivalences M).comp_mem _ _
    (ReducedFreeAlgebraMonad.MixedConv.we_of_tf (cotensorCompletion (cin D hY E)).2.1) E.ha
  f := ofT D q ((cin D hY E).g D Δ[q])
  b := (fb D E).i
  hb := ReducedFreeAlgebraMonad.MixedConv.we_of_tc (fb D E).hi

/-- The arrow map of right legs. -/
abbrev bmap {E E' : URoof q X Y} (n : E ⟶ E') :
    CategoryTheory.Arrow.mk E.b ⟶ CategoryTheory.Arrow.mk E'.b :=
  Arrow.homMk' (𝟙 Y) n.β (by rw [Category.id_comp]; exact n.wb.symm)

/-- The induced map `V₂ → V₂'`. -/
abbrev z2 {E E' : URoof q X Y} (n : E ⟶ E') : (fb D E).Z ⟶ (fb D E').Z :=
  D.factTrivCof.mapZ (bmap n)

lemma i_z2 {E E' : URoof q X Y} (n : E ⟶ E') : (fb D E).i ≫ z2 D n = (fb D E').i := by
  have h := D.factTrivCof.i_mapZ (bmap n)
  change (fb D E).i ≫ z2 D n = 𝟙 Y ≫ (fb D E').i at h
  rw [Category.id_comp] at h
  exact h

lemma z2_weak {E E' : URoof q X Y} (n : E ⟶ E') : weakEquivalences M (z2 D n) := by
  refine (weakEquivalences M).of_precomp _ _ (ReducedFreeAlgebraMonad.MixedConv.we_of_tc (fb D E).hi) ?_
  rw [i_z2]
  exact ReducedFreeAlgebraMonad.MixedConv.we_of_tc (fb D E').hi

lemma z2_id (E : URoof q X Y) : z2 D (𝟙 E) = 𝟙 _ :=
  (congrArg D.factTrivCof.mapZ (by ext <;> rfl : bmap (𝟙 E) = 𝟙 _)).trans
    (D.factTrivCof.mapZ_id _)

lemma z2_comp {E E' E'' : URoof q X Y} (n : E ⟶ E') (n' : E' ⟶ E'') :
    z2 D (n ≫ n') = z2 D n ≫ z2 D n' :=
  (congrArg D.factTrivCof.mapZ (by ext <;> simp : bmap (n ≫ n') = bmap n ≫ bmap n')).trans
    (D.factTrivCof.mapZ_comp _ _)

/-- The induced map of cotensor inputs. -/
def cinHom {E E' : URoof q X Y} (n : E ⟶ E') : (cin D hY E).Hom (cin D hY E') where
  αA := n.α
  αB := n.β
  αB' := z2 D n
  wA := n.hα
  wB := n.hβ
  wB' := z2_weak D n
  sq_p := (D.factTrivCof.mapZ_p (bmap n)).symm
  sq_f := toT_sq D E.f E'.f n.α n.β n.wf

lemma cinHom_id (E : URoof q X Y) : cinHom D hY (𝟙 E) = CotensorInput.Hom.id _ :=
  Compl.CotensorInput.Hom.ext'' rfl rfl (by exact z2_id D E)

lemma cinHom_comp {E E' E'' : URoof q X Y} (n : E ⟶ E') (n' : E' ⟶ E'') :
    cinHom D hY (n ≫ n') = (cinHom D hY n).comp (cinHom D hY n') :=
  Compl.CotensorInput.Hom.ext'' rfl rfl (by exact z2_comp D n n')

lemma R0_wa {E E' : URoof q X Y} (n : E ⟶ E') :
    cotensorCompletionMap (cinHom D hY n) ≫ ((cin D hY E').u D Δ[q] ≫ E'.a) =
      (cin D hY E).u D Δ[q] ≫ E.a :=
  calc cotensorCompletionMap (cinHom D hY n) ≫ ((cin D hY E').u D Δ[q] ≫ E'.a)
      = (cotensorCompletionMap (cinHom D hY n) ≫ (cin D hY E').u D Δ[q]) ≫ E'.a :=
        (Category.assoc _ _ _).symm
    _ = ((cin D hY E).u D Δ[q] ≫ n.α) ≫ E'.a :=
        congrArg (· ≫ E'.a) (cotensorCompletionMap_spec (cinHom D hY n)).2.1
    _ = (cin D hY E).u D Δ[q] ≫ E.a := (Category.assoc _ _ _).trans (congrArg _ n.wa)

/-- **The restriction functor** `R₀` (factor the right leg, cotensor-complete). -/
def R0 : URoof q X Y ⥤ URoof q X Y where
  obj := R0obj D hY
  map {E E'} n :=
    { α := cotensorCompletionMap (cinHom D hY n)
      β := z2 D n
      hα := (cotensorCompletionMap_spec (cinHom D hY n)).1
      hβ := z2_weak D n
      wa := R0_wa D hY n
      wb := i_z2 D n
      wf := sq_ofT D _ _ _ _ (cotensorCompletionMap_spec (cinHom D hY n)).2.2 }
  map_id E := URoof.hom_ext (by
    change cotensorCompletionMap (cinHom D hY (𝟙 E)) = 𝟙 _
    rw [cinHom_id, cotensorCompletionMap_id]) (z2_id D E)
  map_comp n n' := URoof.hom_ext (by
    change cotensorCompletionMap (cinHom D hY (n ≫ n')) = _
    rw [cinHom_comp, cotensorCompletionMap_comp]; rfl) (z2_comp D n n')

lemma τ₀_wf (E : URoof q X Y) :
    asDeg q (ofT D q ((cin D hY E).g D Δ[q])) ≫ dq q (fb D E).p =
      dq q ((cin D hY E).u D Δ[q]) ≫ asDeg q E.f := by
  have h := sq_ofT D ((cin D hY E).g D Δ[q]) (toT D q E.f) ((cin D hY E).u D Δ[q])
    (fb D E).p (cotensorCompletion (cin D hY E)).2.2
  rw [ofT_toT] at h
  exact h

/-- `τ₀ : R₀ ⟶ 𝟭`, components `(u, h)`. -/
def τ₀ : R0 D hY ⟶ 𝟭 (URoof q X Y) where
  app E :=
    { α := (cin D hY E).u D Δ[q]
      β := (fb D E).p
      hα := ReducedFreeAlgebraMonad.MixedConv.we_of_tf (cotensorCompletion (cin D hY E)).2.1
      hβ := ReducedFreeAlgebraMonad.MixedConv.we_of_tf (fb_p_trivFib D E)
      wa := rfl
      wb := (fb D E).fac
      wf := τ₀_wf D hY E }
  naturality E E' n := URoof.hom_ext (cotensorCompletionMap_spec (cinHom D hY n)).2.1
    (D.factTrivCof.mapZ_p (bmap n))

/-! ### Restricted roofs -/

lemma Dobj_restricted_a (R : URoof q X Y) : trivialFibrations M (Dobj D hX R).a :=
  fa_p_trivFib D R

lemma Dobj_restricted {R : URoof q X Y} (h : restricted q X Y R) :
    restricted q X Y (Dobj D hX R) :=
  ⟨fa_p_trivFib D R, (trivialCofibrations M).comp_mem _ _ h.2
    (tensorCompletion (tin D hX R)).2.1⟩

lemma R0obj_restricted {E : URoof q X Y} (h : trivialFibrations M E.a) :
    restricted q X Y (R0obj D hY E) :=
  ⟨(trivialFibrations M).comp_mem _ _ (cotensorCompletion (cin D hY E)).2.1 h, (fb D E).hi⟩

/-- `R = D ⋙ R₀`, landing in restricted roofs. -/
def Rres : URoof q X Y ⥤ RRoof q X Y :=
  (restricted q X Y).lift (Dfun D hX ⋙ R0 D hY) fun R =>
    R0obj_restricted D hY (Dobj_restricted_a D hX R)

/-- `D` on restricted roofs. -/
def Dres : RRoof q X Y ⥤ RRoof q X Y :=
  (restricted q X Y).lift (incl q X Y ⋙ Dfun D hX) fun R => Dobj_restricted D hX R.property

/-- `τ₂ : R ⋙ ι ⟶ D` on all roofs. -/
def τ₂ : Rres D hX hY ⋙ incl q X Y ⟶ Dfun D hX where
  app R := (τ₀ D hY).app (Dobj D hX R)
  naturality R R' m := (τ₀ D hY).naturality ((Dfun D hX).map m)

/-- `τ₁ : 𝟭 ⟶ D` on restricted roofs. -/
def τ₁r : 𝟭 (RRoof q X Y) ⟶ Dres D hX where
  app R := ObjectProperty.homMk ((τ₁ D hX).app R.obj)
  naturality R R' m := ObjectProperty.hom_ext _ ((τ₁ D hX).naturality m.hom)

/-- `τ₂ : ι ⋙ R ⟶ D` on restricted roofs. -/
def τ₂r : incl q X Y ⋙ Rres D hX hY ⟶ Dres D hX where
  app R := ObjectProperty.homMk ((τ₀ D hY).app (Dobj D hX R.obj))
  naturality R R' m := ObjectProperty.hom_ext _ ((τ₀ D hY).naturality ((Dfun D hX).map m.hom))

/-- **The full inclusion of restricted roofs has an inverse up to finite zigzags of simplicial
homotopies** (`1 → D ← ι R` and `1 → D ← R ι`). -/
theorem isZigzagInverse_incl :
    ReducedFreeAlgebraMonad.MixedConv.IsZigzagInverse (nerveMap (incl q X Y)) (nerveMap (Rres D hX hY)) := by
  refine ⟨?_, ?_⟩
  · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (cyl_natHtpy (τ₂r D hX hY)))
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (cyl_natHtpy (τ₁r D hX))))
  · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (cyl_natHtpy (τ₂ D hX hY)))
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (cyl_natHtpy (τ₁ D hX))))

end StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.REnd
