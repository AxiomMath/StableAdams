module

public import StableAdams.Topology.Homotopy.HomotopyPullback.ArithmeticHomotopyGroups
public import StableAdams.AlgebraicTopology.FractureSquare.HomotopyGroups
public import StableAdams.AlgebraicTopology.Completion.ModP.SimplyConnected.IntegralKillingTower
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Completion.Rational.EilenbergMacLane.RationalizationMap
import StableAdams.AlgebraicTopology.Completion.Rational.HomotopyGroups
import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Zigzag
import StableAdams.AlgebraicTopology.Localization.Acyclicity.HomologyEquivalenceTensor
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.SourceSimplyConnected
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual unpointed arithmetic functor `𝒫_p`

For a simplicial set `K`, with `ℚ_∞ = ratCompletionFunctor` (the fixed rational affine
totalization) and `C_p = completionFunctor p` (the fixed mod-`p` affine totalization):

* `PUp p K = |ℚ_∞ K| ×^h_{|ℚ_∞ C_p K|} |C_p K|`, the homotopy pullback of
  `|ℚ_∞ η^p_K| : |ℚ_∞ K| → |ℚ_∞ C_p K|` and `|u_{C_p K}| : |C_p K| → |ℚ_∞ C_p K|`;
* `pbUFunctor p : SSet ⥤ TopCat`, defined on **all** maps of simplicial sets (no base points),
  by the induced maps of homotopy pullbacks `hoPbMap`;
* `thetaPUNat p : SSet.toTop ⟶ pbUFunctor p`, the natural unit `|K| → PUp p K` from the strictly
  commuting square `|ℚ_∞ η^p| ∘ |u_K| = |u_{C_p K}| ∘ |η^p_K|`;
* `pUFunctor p = pbUFunctor p ⋙ Sing : SSet ⥤ SSet` and its natural unit
  `varthetaNat p : 𝟭 ⟶ pUFunctor p`.
-/

open CategoryTheory Simplicial TensorProduct
open StableAdams.ArithmeticFractureSquare.ArithmeticFracture StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.Totalization
  StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.GammaSpaceHomotopyTheory SSet StableAdams.ArithmeticFractureSquare.Serre
open scoped Topology

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.ModP

/-! ### Maps of homotopy pullbacks -/

section HoPbMap

variable {Y B C Y' B' C' Y'' B'' C'' : Type*} [TopologicalSpace Y] [TopologicalSpace B]
  [TopologicalSpace C] [TopologicalSpace Y'] [TopologicalSpace B'] [TopologicalSpace C']
  [TopologicalSpace Y''] [TopologicalSpace B''] [TopologicalSpace C'']
  {r : C(Y, B)} {l : C(C, B)} {r' : C(Y', B')} {l' : C(C', B')} {r'' : C(Y'', B'')}
  {l'' : C(C'', B'')}

/-- **The map of homotopy pullbacks** induced by a map of cospans
`(a, b, c) : (r, l) → (r', l')`: `(c₀, y, γ) ↦ (c c₀, a y, b ∘ γ)`. -/
def hoPbMap (a : C(Y, Y')) (b : C(B, B')) (c : C(C, C')) (h1 : r'.comp a = b.comp r)
    (h2 : l'.comp c = b.comp l) : C(hoPullback r l, hoPullback r' l') where
  toFun z := ⟨(c z.1.1, mappingPathMap a b h1 z.1.2), by
    change l' (c z.1.1) = b (endpointMap r z.1.2)
    rw [← z.2]
    exact DFunLike.congr_fun h2 z.1.1⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (c.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      ((mappingPathMap a b h1).continuous.comp (continuous_snd.comp continuous_subtype_val))

theorem hoPbMap_id :
    hoPbMap (r := r) (l := l) (ContinuousMap.id Y) (ContinuousMap.id B) (ContinuousMap.id C) rfl rfl =
      ContinuousMap.id _ :=
  ContinuousMap.ext fun _ => Subtype.ext (Prod.ext rfl (Subtype.ext rfl))

theorem hoPbMap_comp (a : C(Y, Y')) (b : C(B, B')) (c : C(C, C')) (h1 : r'.comp a = b.comp r)
    (h2 : l'.comp c = b.comp l) (a' : C(Y', Y'')) (b' : C(B', B'')) (c' : C(C', C''))
    (h1' : r''.comp a' = b'.comp r') (h2' : l''.comp c' = b'.comp l')
    (h1'' : r''.comp (a'.comp a) = (b'.comp b).comp r)
    (h2'' : l''.comp (c'.comp c) = (b'.comp b).comp l) :
    (hoPbMap a' b' c' h1' h2').comp (hoPbMap a b c h1 h2) =
      hoPbMap (a'.comp a) (b'.comp b) (c'.comp c) h1'' h2'' :=
  ContinuousMap.ext fun _ => Subtype.ext (Prod.ext rfl (Subtype.ext rfl))

theorem hoPbMap_hoLift {X : Type*} [TopologicalSpace X] (a : C(Y, Y')) (b : C(B, B'))
    (c : C(C, C')) (h1 : r'.comp a = b.comp r) (h2 : l'.comp c = b.comp l) (f : C(X, Y))
    (g : C(X, C)) (h : r.comp f = l.comp g) (h' : r'.comp (a.comp f) = l'.comp (c.comp g)) :
    (hoPbMap a b c h1 h2).comp (hoLift r l f g h) = hoLift r' l' (a.comp f) (c.comp g) h' :=
  ContinuousMap.ext fun x => Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext rfl
    (ContinuousMap.ext fun _ => (DFunLike.congr_fun h1 (f x)).symm))))

theorem hoPbMap_congr {a a' : C(Y, Y')} {b b' : C(B, B')} {c c' : C(C, C')}
    (ea : a = a') (eb : b = b') (ec : c = c') (h1 : r'.comp a = b.comp r)
    (h2 : l'.comp c = b.comp l) (h1' : r'.comp a' = b'.comp r) (h2' : l'.comp c' = b'.comp l) :
    hoPbMap a b c h1 h2 = hoPbMap a' b' c' h1' h2' := by
  subst ea eb ec
  rfl

theorem hoLift_congr {X : Type*} [TopologicalSpace X] {f f' : C(X, Y)} {g g' : C(X, C)}
    (ef : f = f') (eg : g = g') (h : r.comp f = l.comp g) (h' : r.comp f' = l.comp g') :
    hoLift r l f g h = hoLift r l f' g' h' := by
  subst ef eg
  rfl

end HoPbMap

/-! ### The functor `𝒫_p` -/

lemma toTop_map_comp_hom {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    (SSet.toTop.map (f ≫ g)).hom = (SSet.toTop.map g).hom.comp (SSet.toTop.map f).hom := by
  rw [CategoryTheory.Functor.map_comp]
  rfl

lemma toTop_map_id_hom (A : SSet.{u}) : (SSet.toTop.map (𝟙 A)).hom = ContinuousMap.id _ := by
  rw [CategoryTheory.Functor.map_id]
  rfl

section Functor

variable (p : ℕ) [hp : Fact p.Prime]

/-- `|ℚ_∞ η^p_K| : |ℚ_∞ K| → |ℚ_∞ C_p K|`. -/
def rU (K : SSet.{u}) : C(SSet.toTop.obj (ratCompletionFunctor.obj K),
    SSet.toTop.obj (ratCompletionFunctor.obj ((completionFunctor p).obj K))) :=
  (SSet.toTop.map (ratCompletionFunctor.map (completionUnit p K))).hom

/-- `|u_{C_p K}| : |C_p K| → |ℚ_∞ C_p K|`. -/
def lU (K : SSet.{u}) : C(SSet.toTop.obj ((completionFunctor p).obj K),
    SSet.toTop.obj (ratCompletionFunctor.obj ((completionFunctor p).obj K))) :=
  (SSet.toTop.map (ratCompletionUnit ((completionFunctor p).obj K))).hom

/-- `|u_K| : |K| → |ℚ_∞ K|`. -/
def aU (K : SSet.{u}) : C(SSet.toTop.obj K, SSet.toTop.obj (ratCompletionFunctor.obj K)) :=
  (SSet.toTop.map (ratCompletionUnit K)).hom

/-- `|η^p_K| : |K| → |C_p K|`. -/
def κU (K : SSet.{u}) : C(SSet.toTop.obj K, SSet.toTop.obj ((completionFunctor p).obj K)) :=
  (SSet.toTop.map (completionUnit p K)).hom

/-- **The strictly commuting unit square** `|ℚ_∞ η^p| ∘ |u_K| = |u_{C_p K}| ∘ |η^p_K|`. -/
theorem sqU (K : SSet.{u}) : (rU p K).comp (aU K) = (lU p K).comp (κU p K) := by
  have h := congrArg (fun φ => (SSet.toTop.map φ).hom) (ratCompletionUnit_naturality (completionUnit p K))
  exact (toTop_map_comp_hom _ _).symm.trans (h.symm.trans (toTop_map_comp_hom _ _))

/-- **`𝒫_p K = |ℚ_∞ K| ×^h_{|ℚ_∞ C_p K|} |C_p K|`.** -/
def PUp (K : SSet.{u}) : TopCat.{u} := TopCat.of (hoPullback (rU p K) (lU p K))

/-- **The unit** `ϑ_K : |K| → 𝒫_p K`. -/
def thetaPU (K : SSet.{u}) : SSet.toTop.obj K ⟶ PUp p K :=
  TopCat.ofHom (hoLift (rU p K) (lU p K) (aU K) (κU p K) (sqU p K))

variable {p}

section Maps

variable {K K' : SSet.{u}} (φ : K ⟶ K')

/-- `|ℚ_∞ φ|`. -/
def aUMap : C(SSet.toTop.obj (ratCompletionFunctor.obj K), SSet.toTop.obj (ratCompletionFunctor.obj K')) :=
  (SSet.toTop.map (ratCompletionFunctor.map φ)).hom

variable (p) in
/-- `|ℚ_∞ C_p φ|`. -/
def bUMap : C(SSet.toTop.obj (ratCompletionFunctor.obj ((completionFunctor p).obj K)),
    SSet.toTop.obj (ratCompletionFunctor.obj ((completionFunctor p).obj K'))) :=
  (SSet.toTop.map (ratCompletionFunctor.map ((completionFunctor p).map φ))).hom

variable (p) in
/-- `|C_p φ|`. -/
def cUMap : C(SSet.toTop.obj ((completionFunctor p).obj K), SSet.toTop.obj ((completionFunctor p).obj K')) :=
  (SSet.toTop.map ((completionFunctor p).map φ)).hom

theorem rU_square : (rU p K').comp (aUMap φ) = (bUMap p φ).comp (rU p K) := by
  exact (toTop_map_comp_hom _ _).symm.trans ((congrArg (fun ψ => (SSet.toTop.map ψ).hom)
    ((ratCompletionFunctor.map_comp _ _).symm.trans ((congrArg ratCompletionFunctor.map
      (completionUnit_naturality p φ)).trans (ratCompletionFunctor.map_comp _ _)))).trans
    (toTop_map_comp_hom _ _))

theorem lU_square : (lU p K').comp (cUMap p φ) = (bUMap p φ).comp (lU p K) := by
  exact (toTop_map_comp_hom _ _).symm.trans ((congrArg (fun ψ => (SSet.toTop.map ψ).hom)
    (ratCompletionUnit_naturality ((completionFunctor p).map φ))).trans (toTop_map_comp_hom _ _))

variable (p) in
/-- **`𝒫_p φ`**, the induced map of homotopy pullbacks (no base points). -/
def PUMap : PUp p K ⟶ PUp p K' :=
  TopCat.ofHom (hoPbMap (aUMap φ) (bUMap p φ) (cUMap p φ) (rU_square φ) (lU_square φ))

end Maps

variable (p)

omit hp in
lemma aUMap_id (K : SSet.{u}) : aUMap (𝟙 K) = ContinuousMap.id _ := by
  unfold aUMap; rw [CategoryTheory.Functor.map_id]; exact toTop_map_id_hom _

lemma bUMap_id (K : SSet.{u}) : bUMap p (𝟙 K) = ContinuousMap.id _ := by
  unfold bUMap; rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]; exact toTop_map_id_hom _

lemma cUMap_id (K : SSet.{u}) : cUMap p (𝟙 K) = ContinuousMap.id _ := by
  unfold cUMap; rw [CategoryTheory.Functor.map_id]; exact toTop_map_id_hom _

omit hp in
lemma aUMap_comp {K K' K'' : SSet.{u}} (φ : K ⟶ K') (ψ : K' ⟶ K'') :
    aUMap (φ ≫ ψ) = (aUMap ψ).comp (aUMap φ) := by
  unfold aUMap; rw [CategoryTheory.Functor.map_comp]; exact toTop_map_comp_hom _ _

lemma bUMap_comp {K K' K'' : SSet.{u}} (φ : K ⟶ K') (ψ : K' ⟶ K'') :
    bUMap p (φ ≫ ψ) = (bUMap p ψ).comp (bUMap p φ) := by
  unfold bUMap; rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  exact toTop_map_comp_hom _ _

lemma cUMap_comp {K K' K'' : SSet.{u}} (φ : K ⟶ K') (ψ : K' ⟶ K'') :
    cUMap p (φ ≫ ψ) = (cUMap p ψ).comp (cUMap p φ) := by
  unfold cUMap; rw [CategoryTheory.Functor.map_comp]; exact toTop_map_comp_hom _ _

theorem PUMap_id (K : SSet.{u}) : PUMap p (𝟙 K) = 𝟙 (PUp p K) := by
  apply TopCat.hom_ext
  exact (hoPbMap_congr (aUMap_id K) (bUMap_id p K) (cUMap_id p K) (rU_square (𝟙 K))
    (lU_square (𝟙 K)) rfl rfl).trans hoPbMap_id

theorem PUMap_comp {K K' K'' : SSet.{u}} (φ : K ⟶ K') (ψ : K' ⟶ K'') :
    PUMap p (φ ≫ ψ) = PUMap p φ ≫ PUMap p ψ := by
  apply TopCat.hom_ext
  change hoPbMap (aUMap (φ ≫ ψ)) (bUMap p (φ ≫ ψ)) (cUMap p (φ ≫ ψ)) (rU_square (φ ≫ ψ))
      (lU_square (φ ≫ ψ)) =
    (hoPbMap (aUMap ψ) (bUMap p ψ) (cUMap p ψ) (rU_square ψ) (lU_square ψ)).comp
      (hoPbMap (aUMap φ) (bUMap p φ) (cUMap p φ) (rU_square φ) (lU_square φ))
  rw [hoPbMap_comp (h1'' := by rw [← aUMap_comp, ← bUMap_comp]; exact rU_square (φ ≫ ψ))
    (h2'' := by rw [← cUMap_comp, ← bUMap_comp]; exact lU_square (φ ≫ ψ))]
  exact hoPbMap_congr (aUMap_comp φ ψ) (bUMap_comp p φ ψ) (cUMap_comp p φ ψ) _ _ _ _

/-- **The actual unpointed functor** `𝒫_p : SSet ⥤ TopCat`. -/
def pbUFunctor : SSet.{u} ⥤ TopCat.{u} where
  obj := PUp p
  map := PUMap p
  map_id := PUMap_id p
  map_comp := PUMap_comp p

theorem thetaPU_natural {K K' : SSet.{u}} (φ : K ⟶ K') :
    SSet.toTop.map φ ≫ thetaPU p K' = thetaPU p K ≫ PUMap p φ := by
  apply TopCat.hom_ext
  change (hoLift (rU p K') (lU p K') (aU K') (κU p K') (sqU p K')).comp (SSet.toTop.map φ).hom =
    (hoPbMap (aUMap φ) (bUMap p φ) (cUMap p φ) (rU_square φ) (lU_square φ)).comp
      (hoLift (rU p K) (lU p K) (aU K) (κU p K) (sqU p K))
  rw [hoLift_comp, hoPbMap_hoLift _ _ _ _ _ _ _ _ (by
    rw [← ContinuousMap.comp_assoc, rU_square, ContinuousMap.comp_assoc, sqU,
      ← ContinuousMap.comp_assoc, ← lU_square, ContinuousMap.comp_assoc])]
  refine hoLift_congr ?_ ?_ _ _
  · exact (toTop_map_comp_hom _ _).symm.trans ((congrArg (fun ψ => (SSet.toTop.map ψ).hom)
      (ratCompletionUnit_naturality φ)).trans (toTop_map_comp_hom _ _))
  · exact (toTop_map_comp_hom _ _).symm.trans ((congrArg (fun ψ => (SSet.toTop.map ψ).hom)
      (completionUnit_naturality p φ)).trans (toTop_map_comp_hom _ _))

/-- **The natural unit** `|K| → 𝒫_p K`. -/
def thetaPUNat : SSet.toTop.{u} ⟶ pbUFunctor p where
  app := thetaPU p
  naturality _ _ φ := thetaPU_natural p φ

/-- **`𝒫_p` as a functor of simplicial sets**, `K ↦ Sing(𝒫_p K)`. -/
def pUFunctor : SSet.{u} ⥤ SSet.{u} := pbUFunctor p ⋙ TopCat.toSSet

/-- **The natural unit** `ϑ : K → Sing(𝒫_p K)`, adjoint to `thetaPU`. -/
def varthetaNat : 𝟭 SSet.{u} ⟶ pUFunctor p :=
  sSetTopAdj.unit ≫ Functor.whiskerRight (thetaPUNat p) TopCat.toSSet

end Functor

/-! ### Realizing simplicial tensor identifications -/

section Realize

/-- Transport of homotopy groups along an equality of base points. -/
def hgTr {n : ℕ} {X : Type*} [TopologicalSpace X] {b b' : X} (h : b = b') :
    HomotopyGroup (Fin (n + 1)) X b ≃* HomotopyGroup (Fin (n + 1)) X b' := by
  subst h
  exact MulEquiv.refl _

lemma hgTr_map {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(Y, X)) {y : Y} {b b' : X} (hg : g y = b) (h : b = b')
    (c : HomotopyGroup (Fin (n + 1)) Y y) :
    hgTr h (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map g hg c) = StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map g (hg.trans h) c := by
  subst h
  rfl

variable {R : Type*} [CommRing R] {L L' : SSet.{u}} [KanComplex L] [KanComplex L'] (f : L ⟶ L')
  (x : L _⦋0⦌) (k : ℕ)

/-- **Realization of a tensor identification through a unit**: from
`Φ : π_{k+2}(L, x) ⊗ R ≅ π_{k+2}(L', f x)` with `Φ(b ⊗ 1) = f_* b` to the realized one at
`|f|`. -/
theorem realTensor
    (H : letI := commGroupOf L x (k + 1) (mul_comm_π_kan L x k)
      letI := commGroupOf L' (f.app _ x) (k + 1) (mul_comm_π_kan L' _ k)
      ∃ Φ : Additive (KanCx.π L (k + 1 + 1) x) ⊗[ℤ] R ≃+
          Additive (KanCx.π L' (k + 1 + 1) (f.app _ x)),
        ∀ b, Φ (b ⊗ₜ 1) = Additive.ofMul (KanCx.mapπ f rfl (Additive.toMul b))) :
    ∃ Φ : Additive (π_ (k + 2) (SSet.toTop.obj L) (realPt L x)) ⊗[ℤ] R ≃+
        Additive (π_ (k + 2) (SSet.toTop.obj L') ((SSet.toTop.map f).hom (realPt L x))),
      ∀ t, Φ (t ⊗ₜ 1) = Additive.ofMul
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (SSet.toTop.map f).hom rfl (Additive.toMul t)) := by
  let _ := commGroupOf L x (k + 1) (mul_comm_π_kan L x k)
  let _ := commGroupOf L' (f.app _ x) (k + 1) (mul_comm_π_kan L' _ k)
  obtain ⟨Φ, hΦ⟩ := H
  have hb := realMap_base f (x := x) rfl
  let ρ : Additive (KanCx.π L (k + 1 + 1) x) ≃+ Additive (π_ (k + 2) (SSet.toTop.obj L) (realPt L x)) :=
    MulEquiv.toAdditive (realPiMulEquiv L x (k + 1))
  let ρ' : Additive (KanCx.π L' (k + 1 + 1) (f.app _ x)) ≃+
      Additive (π_ (k + 2) (SSet.toTop.obj L') ((SSet.toTop.map f).hom (realPt L x))) :=
    (MulEquiv.toAdditive (realPiMulEquiv L' (f.app _ x) (k + 1))).trans
      (MulEquiv.toAdditive (hgTr hb.symm))
  refine ⟨((ρ.symm.toIntLinearEquiv.rTensor R).toAddEquiv.trans Φ).trans ρ', fun t => ?_⟩
  change ρ' (Φ (ρ.symm t ⊗ₜ 1)) = _
  rw [hΦ]
  change Additive.ofMul (hgTr hb.symm (realPiMulEquiv L' (f.app _ x) (k + 1)
    (KanCx.mapπ f rfl ((realPiMulEquiv L x (k + 1)).symm (Additive.toMul t))))) = _
  rw [← realMap_realPi f rfl (k + 1), MulEquiv.apply_symm_apply,
    SimplyConnectedRComparison.map_eq_sffc01, hgTr_map]

/-- `realTensor` at a topological base point `q` equal to the realized vertex. -/
theorem realTensorAt {q : SSet.toTop.obj L} (hq : realPt L x = q)
    (H : letI := commGroupOf L x (k + 1) (mul_comm_π_kan L x k)
      letI := commGroupOf L' (f.app _ x) (k + 1) (mul_comm_π_kan L' _ k)
      ∃ Φ : Additive (KanCx.π L (k + 1 + 1) x) ⊗[ℤ] R ≃+
          Additive (KanCx.π L' (k + 1 + 1) (f.app _ x)),
        ∀ b, Φ (b ⊗ₜ 1) = Additive.ofMul (KanCx.mapπ f rfl (Additive.toMul b))) :
    ∃ Φ : Additive (π_ (k + 2) (SSet.toTop.obj L) q) ⊗[ℤ] R ≃+
        Additive (π_ (k + 2) (SSet.toTop.obj L') ((SSet.toTop.map f).hom q)),
      ∀ t, Φ (t ⊗ₜ 1) = Additive.ofMul
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (SSet.toTop.map f).hom rfl (Additive.toMul t)) := by
  subst hq
  exact realTensor f x k H

end Realize

/-! ### Torsion-free targets of `A ⊗ ℚ` -/

section TensorQ

variable {A M : Type*} [AddCommGroup A] [AddCommGroup M]

lemma zsmul_injective_tensorQ {n : ℤ} (hn : n ≠ 0) :
    Function.Injective fun x : A ⊗[ℤ] ℚ => n • x := by
  let m := (LinearMap.mulLeft ℤ ((n : ℚ)⁻¹)).lTensor A
  have hm : ∀ x : A ⊗[ℤ] ℚ, m (n • x) = x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a q =>
      rw [← TensorProduct.tmul_smul, LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, zsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hn), one_mul]
    | add x y hx hy => rw [smul_add, map_add, hx, hy]
  intro x y hxy
  have := congrArg m hxy
  simp only at this
  rwa [hm, hm] at this

/-- **Additive maps out of `A ⊗ ℚ` into a torsion-free group are determined on `a ⊗ 1`.** -/
theorem ext_tensorQ (hM : ∀ n : ℤ, n ≠ 0 → Function.Injective fun m : M => n • m)
    (f g : A ⊗[ℤ] ℚ →+ M) (h : ∀ t, f (t ⊗ₜ 1) = g (t ⊗ₜ 1)) : f = g := by
  refine AddMonoidHom.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul t q =>
    have hd : ((q.den : ℤ) : ℤ) ≠ 0 := by exact_mod_cast q.den_nz
    have key : (q.den : ℤ) • (t ⊗ₜ[ℤ] q) = q.num • (t ⊗ₜ[ℤ] (1 : ℚ)) := by
      rw [← TensorProduct.tmul_smul, ← TensorProduct.tmul_smul, zsmul_eq_mul, zsmul_eq_mul,
        mul_one]
      congr 1
      push_cast
      exact Rat.den_mul_eq_num q
    apply hM _ hd
    simp only
    rw [← map_zsmul, ← map_zsmul, key, map_zsmul, map_zsmul, h]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

end TensorQ

/-! ### The homotopy groups of `𝒫_p K` at an arbitrary vertex -/

section PUPi

variable (p : ℕ) [hp : Fact p.Prime] (K : SSet.{u}) [KanComplex K] (x : K _⦋0⦌)
  (h0 : Subsingleton K.π₀) (h1 : ∀ y, Subsingleton (KanCx.π K 1 y)) (hfg : ∀ i, FGπ K x i)

include h0 h1 hfg in
/-- **The arithmetic identifications for `𝒫_p K`** at the realized vertex `x`, in every degree. -/
theorem mvHyp_PU (k : ℕ) :
    MVHyp p (rU p K) (lU p K) (aU K) (κU p K) (sqU p K) (realPt K x) k := by
  let _ := kanComplex_ratCompletion K x
  let _ : KanComplex (ratCompletionFunctor.obj K) := kanComplex_ratCompletion K x
  let _ : KanComplex ((completionFunctor p).obj K) := kanComplex_affineCompletion (Fp.{u} p) K x
  let _ : KanComplex ((Cp.{u} p).obj K) := kanComplex_affineCompletion (Fp.{u} p) K x
  let _ : KanComplex (completion p K) := kanComplex_affineCompletion (Fp.{u} p) K x
  let xC := (completionUnit p K).app _ x
  let _ : KanComplex (ratCompletionFunctor.obj ((completionFunctor p).obj K)) :=
    kanComplex_ratCompletion _ xC
  let _ : KanComplex (ratCompletion ((completionFunctor p).obj K)) := kanComplex_ratCompletion _ xC
  have hc := completion_conn p K x 1 h0 fun j hj y => by
    obtain rfl : j = 0 := by omega
    exact h1 y
  -- the three realized identifications
  obtain ⟨u, hu⟩ := realTensor (R := ℚ) (ratCompletionUnit K) x k (ratPi K x h0 h1 k)
  obtain ⟨v, hv⟩ := realTensor (R := ℤ_[p]) (completionUnit p K) x k
    (pcAt_simplyConnected p K x h0 h1 hfg k)
  obtain ⟨Φ, hΦ⟩ := realTensorAt (R := ℚ) (ratCompletionUnit ((completionFunctor p).obj K)) xC k
    (realMap_base (completionUnit p K) (x := x) rfl).symm
    (ratPi ((completionFunctor p).obj K) xC hc.1 (hc.2 0 (by omega)) k)
  let W := (psiMap p _ v).trans Φ
  have hW : ∀ y, W (y ⊗ₜ 1) = Additive.ofMul (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (lU p K) rfl
      (Additive.toMul (v y))) := fun y => hΦ (v y)
  refine ⟨u, v, W, hu, hv, ?_, fun y => (hW y).symm⟩
  -- the rational square, by uniqueness on `a ⊗ 1`
  have htf : ∀ n : ℤ, n ≠ 0 → Function.Injective fun m : Additive (π_ (k + 2)
      (SSet.toTop.obj (ratCompletionFunctor.obj ((completionFunctor p).obj K)))
      (lU p K (κU p K (realPt K x)))) => n • m := by
    intro n hn a b hab
    apply W.symm.injective
    apply zsmul_injective_tensorQ hn
    simp only at hab ⊢
    exact (map_zsmul W.symm n a).symm.trans ((congrArg W.symm hab).trans (map_zsmul W.symm n b))
  let F : Additive (π_ (k + 2) (SSet.toTop.obj K) (realPt K x)) ⊗[ℤ] ℚ →+ Additive (π_ (k + 2)
      (SSet.toTop.obj (ratCompletionFunctor.obj ((completionFunctor p).obj K)))
      (lU p K (κU p K (realPt K x)))) :=
    (MonoidHom.toAdditive (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (rU p K)
      (mvBase (rU p K) (lU p K) (aU K) (κU p K) (sqU p K) (realPt K x)))).comp u.toAddMonoidHom
  let G : Additive (π_ (k + 2) (SSet.toTop.obj K) (realPt K x)) ⊗[ℤ] ℚ →+ Additive (π_ (k + 2)
      (SSet.toTop.obj (ratCompletionFunctor.obj ((completionFunctor p).obj K)))
      (lU p K (κU p K (realPt K x)))) :=
    W.toAddMonoidHom.comp (alpha p _).toAddMonoidHom
  have hFG := ext_tensorQ htf F G fun t => by
    change Additive.ofMul (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (rU p K) _ (Additive.toMul (u (t ⊗ₜ 1)))) =
      W ((t ⊗ₜ 1) ⊗ₜ 1)
    rw [hu, hW, hv]
    refine congrArg Additive.ofMul ?_
    refine (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply _ _ _ _ _).trans ?_
    refine Eq.trans ?_ (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply _ _ _ _ _).symm
    exact StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_congr (sqU p K) _ _ _
  exact fun y => DFunLike.congr_fun hFG y

include h0 h1 hfg in
/-- **The unit calculation for the actual unpointed `𝒫_p`**, at an arbitrary vertex `x` of a
simply connected Kan complex with finitely generated homotopy groups:
`π_{k+2}(|K|, x) ⊗ ℤ_(p) ≅ π_{k+2}(𝒫_p K, ϑ x)`, `a ⊗ 1 ↦ ϑ_* a`. -/
theorem pU_pi (k : ℕ) :
    ∃ ψ : Additive (π_ (k + 2) (SSet.toTop.obj K) (realPt K x)) ⊗[ℤ] PLocal.R p ≃+
        Additive (π_ (k + 2) (PUp p K) ((thetaPU p K).hom (realPt K x))),
      ∀ t, ψ (t ⊗ₜ 1) = Additive.ofMul
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (thetaPU p K).hom rfl (Additive.toMul t)) :=
  mv_pi p _ _ _ _ _ _ (mvHyp_PU p K x h0 h1 hfg k) (mvHyp_PU p K x h0 h1 hfg (k + 1))

include h0 h1 hfg in
/-- **`𝒫_p K` is simply connected.** -/
theorem simplyConnected_PU : SimplyConnectedSpace (PUp p K) := by
  let _ := kanComplex_ratCompletion K x
  let _ : KanComplex (ratCompletionFunctor.obj K) := kanComplex_ratCompletion K x
  let _ : KanComplex ((completionFunctor p).obj K) := kanComplex_affineCompletion (Fp.{u} p) K x
  let _ : KanComplex ((Cp.{u} p).obj K) := kanComplex_affineCompletion (Fp.{u} p) K x
  let _ : KanComplex (completion p K) := kanComplex_affineCompletion (Fp.{u} p) K x
  let xC := (completionUnit p K).app _ x
  let _ : KanComplex (ratCompletionFunctor.obj ((completionFunctor p).obj K)) :=
    kanComplex_ratCompletion _ xC
  let _ : KanComplex (ratCompletion ((completionFunctor p).obj K)) := kanComplex_ratCompletion _ xC
  have hc := completion_conn p K x 1 h0 fun j hj y => by
    obtain rfl : j = 0 := by omega
    exact h1 y
  obtain ⟨q0, q1, -⟩ := ratCompletion_simplyConnected_rational K x
    (reducedHomology_vanish_of_simplyConnected K x h0 h1)
  obtain ⟨c0, c1, -⟩ := ratCompletion_simplyConnected_rational ((completionFunctor p).obj K) xC
    (reducedHomology_vanish_of_simplyConnected _ xC hc.1 (hc.2 0 (by omega)))
  have : SimplyConnectedSpace (SSet.toTop.obj (ratCompletionFunctor.obj K)) :=
    simplyConnectedSpace_realization ((ratCompletionUnit K).app _ x) q0 (q1 _)
  have : SimplyConnectedSpace (SSet.toTop.obj (ratCompletionFunctor.obj ((completionFunctor p).obj K))) :=
    simplyConnectedSpace_realization ((ratCompletionUnit _).app _ xC) c0 (c1 _)
  have : SimplyConnectedSpace (SSet.toTop.obj ((completionFunctor p).obj K)) :=
    simplyConnectedSpace_realization xC hc.1 (hc.2 0 (by omega) _)
  exact mv_simplyConnected p _ _ _ _ _ (realPt K x)
    (fun y => SphereDegreeGen.subsingleton_pi1_of_simplyConnected y)
    (fun y => SphereDegreeGen.subsingleton_pi1_of_simplyConnected y)
    (fun y => SphereDegreeGen.subsingleton_pi1_of_simplyConnected y) (mvHyp_PU p K x h0 h1 hfg 0)

include h0 h1 hfg in
/-- **The higher homotopy groups of `𝒫_p K` are `ℤ_(p)`-local**, at every vertex. -/
theorem isLocal_PUp (k : ℕ) :
    LocalizationCalculus.IsLocal (SP p)
      (Additive (π_ (k + 2) (PUp p K) ((thetaPU p K).hom (realPt K x)))) := by
  obtain ⟨ψ, -⟩ := pU_pi p K x h0 h1 hfg k
  exact isLocal_of_addEquiv p ψ (isLocal_tensorPL p)

end PUPi

end StableAdams.ArithmeticFractureSquare.ModP
