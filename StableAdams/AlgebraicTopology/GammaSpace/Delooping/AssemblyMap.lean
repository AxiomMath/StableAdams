module

public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.SkeletalFiltration.CoendIsoDiagonal
public import StableAdams.AlgebraicTopology.GammaSpace.Delooping.Defs
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The assembly map `|∇(Ω̃B)₁| → Ω|∇B₁|`

For a Γ-space `B` the simplicial set `∇(Ω̃B)₁` has `m`-simplices the singular `m`-simplices
`sg : Δᵐ → Ω|B(S¹ₘ ∧ 𝟏)|`. The **assembly map** sends such a simplex to the singular simplex
`u ↦ (t ↦ c_m(sg(u)(t), u))` of `Ω|∇B₁|`, where `c_m : |B(S¹ₘ ∧ 𝟏)| × |Δ[m]| → |∇B₁|` is the
realized chart of the bisimplicial set `(k, l) ↦ B(S¹ₖ ∧ 𝟏)_l` (`rc`). It is a simplicial map
`asmS B` into `Sing Ω|∇B₁|`; its adjoint is the based continuous map `asm B`.

Generic tools (any universe): `coord_symm_simplex` (same-dimension pairs), `exists_common_simplex`,
`coord_symm_naturality`, `adj_simplex` (the adjoint of a map into a singular complex on
characteristic maps).
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory
open scoped unitInterval

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.DeloopingAssemblyMap

open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
  StableAdams.GammaSpaceHomotopyTheory.ProdSimplex

/-! ### Generic realization lemmas -/

section Generic

variable {K L M : SSet.{u}}

/-- The coordinate inverse on a pair of same-dimension characteristic points. -/
lemma coord_symm_simplex {n : ℕ} (z : (K ⊗ L) _⦋n⦌) (t : stdSimplex ℝ (Fin (n + 1))) :
    (coordEquiv K L).symm (simplex z.1 t, simplex z.2 t) = simplex z t := by
  rw [Equiv.symm_apply_eq, coordEquiv_apply, coord_simplex]

/-- Every pair of points lies on a common product simplex. -/
lemma exists_common_simplex (p : |K|) (v : |L|) :
    ∃ (n : ℕ) (x : K _⦋n⦌) (y : L _⦋n⦌) (t : stdSimplex ℝ (Fin (n + 1))),
      simplex x t = p ∧ simplex y t = v := by
  obtain ⟨z, hz⟩ := (coordEquiv K L).surjective (p, v)
  obtain ⟨n, z, t, rfl⟩ := exists_simplex z
  rw [coordEquiv_apply, coord_simplex] at hz
  exact ⟨n, z.1, z.2, t, (Prod.mk.inj hz).1, (Prod.mk.inj hz).2⟩

/-- Naturality of the coordinate inverse. -/
lemma coord_symm_naturality {K' L' : SSet.{u}} (f : K ⟶ K') (g : L ⟶ L') (p : |K|) (v : |L|) :
    (coordEquiv K' L').symm (SSet.toTop.map f p, SSet.toTop.map g v) =
      SSet.toTop.map (f ⊗ₘ g) ((coordEquiv K L).symm (p, v)) := by
  rw [Equiv.symm_apply_eq, coordEquiv_apply, coord_naturality, ← coordEquiv_apply,
    Equiv.apply_symm_apply]
  rfl

/-- **The adjoint of a map into a singular complex**, on characteristic maps. -/
lemma adj_simplex {Y : TopCat.{u}} (f : K ⟶ TopCat.toSSet.obj Y) {n : ℕ} (x : K _⦋n⦌)
    (t : stdSimplex ℝ (Fin (n + 1))) :
    ((sSetTopAdj.homEquiv K Y).symm f) (simplex x t) =
      (Y.toSSetObjEquivSet _ (f.app _ x)) t := by
  obtain ⟨g, rfl⟩ := (sSetTopAdj.homEquiv K Y).surjective f
  rw [Equiv.symm_apply_apply, Adjunction.homEquiv_unit]
  rfl

/-- The characteristic map of the top simplex of `Δ[n]`. -/
lemma stdSimplexHomeo_eq (n : ℕ) (t : stdSimplex ℝ (Fin (n + 1))) :
    stdSimplexHomeo n t = simplex (K := (Δ[n] : SSet.{u})) (SSet.stdSimplex.objEquiv.symm (𝟙 _)) t := by
  rw [simplex_stdSimplex, Equiv.apply_symm_apply, SimplexCategory.id_toOrderHom]
  exact congrArg _ (stdSimplex.map_id_apply t).symm

/-- Naturality of `stdSimplexHomeo` in the simplex category. -/
lemma stdSimplexHomeo_map {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (t : stdSimplex ℝ (Fin (m + 1))) :
    stdSimplexHomeo n (stdSimplex.map θ.toOrderHom t) =
      SSet.toTop.map (SSet.stdSimplex.map θ) (stdSimplexHomeo m t) := by
  rw [stdSimplexHomeo_eq m, simplex_naturality, simplex_stdSimplex]
  rfl

end Generic

/-! ### The realized chart of `∇B₁` -/

variable (B : GammaSpace.{u})

/-- The bisimplicial set `(k, l) ↦ B(S¹ₖ ∧ 𝟏)_l`, with diagonal `∇B₁`. -/
abbrev E1 : Bisimplicial.BisSet.{u} := sphere 1 ⋙ B.obj ⋙ PtSSet.toSSet

/-- The row `B(S¹ₘ ∧ 𝟏)`. -/
abbrev Row (m : ℕ) : SSet.{u} := toSSet.obj (B.obj.obj ((sphere 1).obj (op ⦋m⦌)))

/-- `∇B₁` as a simplicial set. -/
abbrev N1 : SSet.{u} := toSSet.obj (B.nablaLevel 1)

/-- The chart `B(S¹ₘ ∧ 𝟏) × Δ[m] → ∇B₁`, `(x, β) ↦ B(S¹(β) ∧ 1)(x)`. -/
def ch (m : ℕ) : Row B m ⊗ Δ[m] ⟶ N1 B := HammockTwoSidedGrothendieck.SkelDiag.comp (E1 B) ⦋m⦌

lemma ch_app (m : ℕ) (r : SimplexCategoryᵒᵖ) (x : (Row B m).obj r) (β : (Δ[m] : SSet.{u}).obj r) :
    (ch B m).app r (x, β) =
      B.act ((sphere 1).map (SSet.stdSimplex.objEquiv β).op) r x := rfl

/-- The cowedge relation of the charts. -/
lemma ch_cowedge {m n : ℕ} (θ : ⦋n⦌ ⟶ ⦋m⦌) :
    (toSSet.map (B.obj.map ((sphere 1).map θ.op)) ▷ (Δ[n] : SSet.{u})) ≫ ch B n =
      (Row B m ◁ SSet.stdSimplex.map θ) ≫ ch B m := by
  ext r ⟨x, β⟩
  change B.act ((sphere 1).map (SSet.stdSimplex.objEquiv β).op) r
      (B.act ((sphere 1).map θ.op) r x) =
    B.act ((sphere 1).map (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.map θ).app r β)).op) r x
  exact (GammaSpace.act_comp B _ _ r x).symm.trans
    (congrArg (fun h => B.act h r x) ((sphere 1).map_comp _ _).symm)

/-- The realized chart `c_m : |B(S¹ₘ ∧ 𝟏)| × |Δ[m]| → |∇B₁|`. -/
def rc (m : ℕ) : C(|Row B m| × |(Δ[m] : SSet.{u})|, |N1 B|) :=
  ⟨fun p => SSet.toTop.map (ch B m) ((productHomeoOfCompact _ _).symm p),
    (SSet.toTop.map _).hom.continuous.comp (productHomeoOfCompact _ _).symm.continuous⟩

lemma rc_apply (m : ℕ) (p : |Row B m| × |(Δ[m] : SSet.{u})|) :
    rc B m p = SSet.toTop.map (ch B m) ((coordEquiv _ _).symm p) := rfl

/-- `c_m` on a same-dimension pair of characteristic points. -/
lemma rc_simplex (m : ℕ) {n : ℕ} (x : (Row B m) _⦋n⦌) (β : (Δ[m] : SSet.{u}) _⦋n⦌)
    (t : stdSimplex ℝ (Fin (n + 1))) :
    rc B m (simplex x t, simplex β t) = simplex ((ch B m).app _ (x, β)) t := by
  rw [rc_apply, coord_symm_simplex (K := Row B m) (L := Δ[m]) (show (Row B m ⊗ Δ[m]) _⦋n⦌ from (x, β)),
    simplex_naturality]

/-- `c_m` sends the basepoint row to the basepoint. -/
lemma rc_base (m : ℕ) (v : |(Δ[m] : SSet.{u})|) :
    rc B m (realBase _, v) = realBase (B.nablaLevel 1) := by
  rw [rc_apply]
  have hv : v = SSet.toTop.map (𝟙 _) v := by rw [CategoryTheory.Functor.map_id]; rfl
  rw [realBase, hv, coord_symm_naturality, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  apply toTop_map_const_eq_realBase
  rintro K ⟨a, β⟩
  change B.act _ K ((basepoint (B.obj.obj ((sphere 1).obj (op ⦋m⦌)))).app K a) = _
  have : (basepoint (B.obj.obj ((sphere 1).obj (op ⦋m⦌)))).app K a =
      ((B.obj.obj ((sphere 1).obj (op ⦋m⦌))).obj K).point := rfl
  rw [this]
  exact GammaSpace.act_point _ _ _

/-- Naturality of the realized charts in the simplex category. -/
lemma rc_naturality {m n : ℕ} (θ : ⦋n⦌ ⟶ ⦋m⦌) (p : |Row B m|) (w : |(Δ[n] : SSet.{u})|) :
    rc B n (SSet.toTop.map (toSSet.map (B.obj.map ((sphere 1).map θ.op))) p, w) =
      rc B m (p, SSet.toTop.map (SSet.stdSimplex.map θ) w) := by
  rw [rc_apply, rc_apply]
  have hw : w = SSet.toTop.map (𝟙 _) w := by rw [CategoryTheory.Functor.map_id]; rfl
  have hp : p = SSet.toTop.map (𝟙 _) p := by rw [CategoryTheory.Functor.map_id]; rfl
  conv_lhs => rw [hw, coord_symm_naturality]
  conv_rhs => rw [hp, coord_symm_naturality]
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp]
  have hc := ch_cowedge B θ
  rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom] at hc
  exact congrArg (fun F => SSet.toTop.map F ((coordEquiv _ _).symm (p, w))) hc

/-! ### The assembly map -/

/-- The basepoint of `|∇B₁|`. -/
abbrev b1 : |N1 B| := realBase (B.nablaLevel 1)

/-- The path `t ↦ c_m(γ(t), v)`. -/
def asmPath (m : ℕ) (γ : Path (realBase (B.obj.obj ((sphere 1).obj (op ⦋m⦌))))
    (realBase (B.obj.obj ((sphere 1).obj (op ⦋m⦌))))) (v : |(Δ[m] : SSet.{u})|) :
    Path (b1 B) (b1 B) where
  toFun t := rc B m (γ t, v)
  continuous_toFun := (rc B m).continuous.comp (γ.continuous.prodMk continuous_const)
  source' := by simp only [Path.source]; exact rc_base B m v
  target' := by simp only [Path.target]; exact rc_base B m v

lemma asmPath_apply (m : ℕ) (γ) (v : |(Δ[m] : SSet.{u})|) (t : I) :
    asmPath B m γ v t = rc B m (γ t, v) := rfl

/-- The singular simplex `u ↦ asmPath(sg(u), u)`. -/
def asmFun (m : ℕ) (sg : C(stdSimplex ℝ (Fin (m + 1)),
    Path (realBase (B.obj.obj ((sphere 1).obj (op ⦋m⦌))))
      (realBase (B.obj.obj ((sphere 1).obj (op ⦋m⦌)))))) :
    C(stdSimplex ℝ (Fin (m + 1)), Path (b1 B) (b1 B)) where
  toFun u := asmPath B m (sg u) (stdSimplexHomeo m u)
  continuous_toFun := by
    refine Path.continuous_uncurry_iff.1 ?_
    exact (rc B m).continuous.comp ((continuous_eval.comp ((sg.continuous.comp continuous_fst).prodMk
      continuous_snd)).prodMk ((stdSimplexHomeo m).continuous.comp continuous_fst))

/-- The target of the assembly map. -/
abbrev PB : TopCat.{u} := TopCat.of (Path (b1 B) (b1 B))

/-- `∇(Ω̃B)₁` as a simplicial set. -/
abbrev NO1 : SSet.{u} := toSSet.obj ((OmB B).nablaLevel 1)

/-- The `m`-simplices of `∇(Ω̃B)₁` as singular simplices. -/
def sEq (m : ℕ) : (NO1 B) _⦋m⦌ ≃ C(stdSimplex ℝ (Fin (m + 1)),
    Path (realBase (B.obj.obj ((sphere 1).obj (op ⦋m⦌))))
      (realBase (B.obj.obj ((sphere 1).obj (op ⦋m⦌))))) :=
  TopCat.toSSetObjEquivSet _ _

/-- **The simplicial assembly map** `∇(Ω̃B)₁ → Sing Ω|∇B₁|`. -/
def asmS : NO1 B ⟶ TopCat.toSSet.obj (PB B) where
  app K := TypeCat.ofHom fun sg =>
    ((PB B).toSSetObjEquivSet K).symm (asmFun B K.unop.len (sEq B K.unop.len sg))
  naturality K L θ := by
    induction K using Opposite.rec with | op K => ?_
    induction L using Opposite.rec with | op L => ?_
    obtain ⟨m⟩ := K
    obtain ⟨n⟩ := L
    obtain ⟨θ⟩ := θ
    ext sg
    change ((PB B).toSSetObjEquivSet _).symm (asmFun B n (sEq B n ((NO1 B).map θ.op sg))) =
      (TopCat.toSSet.obj (PB B)).map θ.op (((PB B).toSSetObjEquivSet _).symm
        (asmFun B m (sEq B m sg)))
    rw [TopCat.toSSetObjEquivSet_symm_naturality]
    congr 1
    ext u t
    change rc B n ((sEq B n ((NO1 B).map θ.op sg) u) t, stdSimplexHomeo n u) =
      rc B m ((sEq B m sg (stdSimplex.map θ u)) t, stdSimplexHomeo m (stdSimplex.map θ u))
    have key : (sEq B n ((NO1 B).map θ.op sg) u) t =
        SSet.toTop.map (toSSet.map (B.obj.map ((sphere 1).map θ.op)))
          ((sEq B m sg (stdSimplex.map θ u)) t) :=
      congrArg (fun γ : Path _ _ => γ t) (TopCat.toSSetObjEquivSet_naturality_apply
        (X := TopCat.of (Path (realBase (B.obj.obj ((sphere 1).obj (op ⦋n⦌))))
          (realBase (B.obj.obj ((sphere 1).obj (op ⦋n⦌)))))) θ
        ((((OmB B).obj.map ((sphere 1).map θ.op)).app (op ⦋m⦌)).toFun sg) u)
    rw [key]
    exact (rc_naturality B θ ((sEq B m sg (stdSimplex.map θ u)) t) (stdSimplexHomeo n u)).trans
      (congrArg (fun v => rc B m ((sEq B m sg (stdSimplex.map θ u)) t, v))
        (stdSimplexHomeo_map θ u).symm)

/-- **The assembly map** `asm : |∇(Ω̃B)₁| → Ω|∇B₁|`. -/
def asm : C(|NO1 B|, Path (b1 B) (b1 B)) :=
  ((sSetTopAdj.homEquiv (NO1 B) (PB B)).symm (asmS B)).hom

/-- The assembly map on characteristic maps. -/
lemma asm_simplex {m : ℕ} (sg : (NO1 B) _⦋m⦌) (u : stdSimplex ℝ (Fin (m + 1))) (t : I) :
    asm B (simplex sg u) t = rc B m ((sEq B m sg u) t, stdSimplexHomeo m u) := by
  have h := adj_simplex (asmS B) sg u
  have h2 : (PB B).toSSetObjEquivSet (op ⦋m⦌) ((asmS B).app (op ⦋m⦌) sg) =
      asmFun B m (sEq B m sg) := Equiv.apply_symm_apply _ _
  calc asm B (simplex sg u) t
      = ((PB B).toSSetObjEquivSet _ ((asmS B).app _ sg) u) t := congrArg (fun γ : Path _ _ => γ t) h
    _ = asmFun B m (sEq B m sg) u t := by rw [h2]
    _ = _ := rfl

/-- **The assembly map is based.** -/
lemma asm_base : asm B (realBase ((OmB B).nablaLevel 1)) = Path.refl (b1 B) := by
  rw [← PtSSet.simplex_point _ 0 default]
  ext t
  rw [asm_simplex]
  have : (sEq B 0 (PtSSet.ptSimplex ((OmB B).nablaLevel 1) 0)) default = Path.refl _ := rfl
  rw [this]
  exact rc_base B 0 _

end StableAdams.GammaSpaceHomotopyTheory.DeloopingAssemblyMap
