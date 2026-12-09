module

public import StableAdams.Topology.Homotopy.MappingTorus.Basic
public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.ClosedLoopClass
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Finite
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Realization of the spectral cylinder

The ordinary mapping torus maps to the realization of level zero of the spectral
cylinder. Its two path segments are the two actual restrictions of the closed parameter.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.ProdSimplex StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.SequentialMappingCone.SequentialCone StableAdams.FreeSequentialSpectra.TwoEdges StableAdams.MappingTorusLoopClass
open StableAdams.SuspensionSpectrumHomEquiv
open scoped unitInterval

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus

universe u

variable {R : Spectrum.{u}} (f : R ⟶ R)

local notation "K" => toSSet.obj (R.E 0)
local notation "C₀" => toSSet.obj ((StableAdams.FreeSequentialSpectra.parallelCylinder (𝟙 R) f).E 0)

/-- Realization of a simplicial endomorphism as an ordinary continuous map. -/
abbrev realizedEnd {L : SSet.{u}} (a : L ⟶ L) : C(SSet.toTop.obj L, SSet.toTop.obj L) :=
  (SSet.toTop.map a).hom

local notation "f₀" => realizedEnd (toSSet.map (f.f 0))

/-- The realized vertex inclusion of the actual parallel cylinder spectrum in degree zero. -/
def spectrumVertex : C(SSet.toTop.obj K, SSet.toTop.obj C₀) :=
  (SSet.toTop.map (toSSet.map ((StableAdams.FreeSequentialSpectra.base (𝟙 R) f).f 0))).hom

private def smashSimplex (R : Spectrum.{u}) :
    toSSet.obj (R.E 0) ⊗ interval ⟶ toSSet.obj ((tensor R interval).E 0) where
  app _ := TypeCat.ofHom (fun p => PointedSmash.mk p.1 (some p.2))
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

private def cylinderMap : K ⊗ interval ⟶ C₀ :=
  smashSimplex R ≫ toSSet.map ((StableAdams.FreeSequentialSpectra.homotopy (𝟙 R) f).f 0)

/-- The actual realized interval leg, with its ordinary product topology. -/
def spectrumCylinder : C(unitInterval × SSet.toTop.obj K, SSet.toTop.obj C₀) :=
  ⟨fun z => SSet.toTop.map (cylinderMap f)
      ((productHomeoOfCompact K interval).symm (z.2, intervalHomeo z.1)),
    (SSet.toTop.map (cylinderMap f)).hom.continuous.comp
      ((productHomeoOfCompact K interval).symm.continuous.comp
        (continuous_snd.prodMk (intervalHomeo.continuous.comp continuous_fst)))⟩

private def endSimplicial (R : Spectrum.{u}) (i : Fin 2) :
    toSSet.obj (R.E 0) ⟶ toSSet.obj (R.E 0) ⊗ interval where
  app k := TypeCat.ofHom fun a => (a, endpoint i k)
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

private theorem intervalHomeo_end (i : Fin 2) :
    intervalHomeo.{u} (if i = 0 then 0 else 1) = simplex (endpoint i (op ⦋0⦌)) default :=
  StableAdams.TwoEdgeCircle.interval_endpoint i

private theorem product_end (i : Fin 2) (z : SSet.toTop.obj K) :
    (productHomeoOfCompact K interval).symm
      (z, intervalHomeo (if i = 0 then 0 else 1)) = SSet.toTop.map (endSimplicial R i) z := by
  obtain ⟨n, a, w, rfl⟩ := exists_simplex z
  rw [simplex_naturality, productHomeoOfCompact_symm_apply, Equiv.symm_apply_eq,
    coordEquiv_apply, coord_simplex, intervalHomeo_end]
  refine Prod.ext rfl ?_
  change simplex (endpoint i (op ⦋0⦌)) default = simplex (endpoint i (op ⦋n⦌)) w
  exact ((simplex_map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) (endpoint i (op ⦋0⦌)) w).trans
    (congrArg (fun w => simplex (endpoint i (op ⦋0⦌)) w) (Subsingleton.elim _ _))).symm

private theorem spectrumCylinder_end (i : Fin 2) (z : SSet.toTop.obj K) :
    spectrumCylinder f ((if i = 0 then 0 else 1), z) =
      SSet.toTop.map (toSSet.map ((tensorEndpoint R i ≫
        StableAdams.FreeSequentialSpectra.homotopy (𝟙 R) f).f 0)) z := by
  change SSet.toTop.map (cylinderMap f) ((productHomeoOfCompact K interval).symm _) = _
  rw [product_end, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

/-- The ordinary torus of the realized zero-level endomorphism maps into the specified
spectral cylinder by its actual vertex and interval legs. -/
def spectrumCompare : C(Torus f₀, SSet.toTop.obj C₀) :=
  desc f₀ (spectrumVertex f) (spectrumCylinder f)
    (fun z => by
      have h := spectrumCylinder_end f 0 z
      rw [ite_eq_left (show (0 : Fin 2) = 0 from rfl), StableAdams.FreeSequentialSpectra.endpoint_zero,
        Category.id_comp] at h
      exact h)
    (fun z => by
      have h := spectrumCylinder_end f 1 z
      rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), StableAdams.FreeSequentialSpectra.endpoint_one] at h
      exact h.trans (by rw [show (f ≫ StableAdams.FreeSequentialSpectra.base (𝟙 R) f).f 0 =
        f.f 0 ≫ (StableAdams.FreeSequentialSpectra.base (𝟙 R) f).f 0 from rfl,
        Functor.map_comp, Functor.map_comp]; rfl))

@[simp] theorem spectrumCompare_vertex (z : SSet.toTop.obj K) :
    spectrumCompare f (vertex f₀ z) = spectrumVertex f z := rfl

@[simp] theorem spectrumCompare_cylinder (t : unitInterval) (z : SSet.toTop.obj K) :
    spectrumCompare f (cylinder f₀ (t, z)) = spectrumCylinder f (t, z) := rfl

private theorem degenerateVertex {L : SSet.{u}} (x : L _⦋0⦌)
    (w : stdSimplex ℝ (Fin 2)) :
    simplex (L.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) w = RealizationPiZero.vertex x := by
  rw [simplex_map]
  have h := vertex_map x (𝟙 ⦋0⦌)
  change RealizationPiZero.vertex (L.map (𝟙 (op ⦋0⦌)) x) = _ at h
  have hx : L.map (𝟙 (op ⦋0⦌)) x = x :=
    ConcreteCategory.congr_hom (L.map_id (op ⦋0⦌)) x
  exact (congrArg (simplex x) (Subsingleton.elim _ _)).trans
    (h.symm.trans (congrArg RealizationPiZero.vertex hx))

private def vertexIntervalSimplex (x : K _⦋0⦌) : (K ⊗ interval) _⦋1⦌ :=
  ((toSSet.obj (R.E 0)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x,
    SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))

private theorem product_vertex_interval (x : K _⦋0⦌) (t : unitInterval) :
    (productHomeoOfCompact K interval).symm (RealizationPiZero.vertex x, intervalHomeo t) =
      simplex (vertexIntervalSimplex x) (stdSimplexHomeomorphUnitInterval.symm t) := by
  rw [productHomeoOfCompact_symm_apply, Equiv.symm_apply_eq, coordEquiv_apply, coord_simplex]
  refine Prod.ext (degenerateVertex x _).symm ?_
  change stdSimplexHomeo.{u} 1 (stdSimplexHomeomorphUnitInterval.symm t) =
    RealizationPiZero.simplex («K» := interval) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      (stdSimplexHomeomorphUnitInterval.symm t)
  rw [simplex_stdSimplex, Equiv.apply_symm_apply]
  exact congrArg (stdSimplexHomeo 1) (stdSimplex.map_id_apply _).symm

private theorem parameterReadout_interval (x : (R.E 0).obj (op ⦋0⦌)) :
    parameterReadout (intervalFamily f x) =
      CartesianMonoidalCategory.lift (SSet.const x : interval ⟶ K) (𝟙 interval) ≫ cylinderMap f := by
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  intro t
  rfl

/-- At a realized vertex, the spectral cylinder follows exactly the first edge of the closed
parameter, in the increasing affine coordinate. -/
theorem spectrumCylinder_closedParameter_first (x : (R.E 0).obj (op ⦋0⦌))
    (c : SSet.Edge (X := K) ((f.f 0).app (op ⦋0⦌) x) x) (t : unitInterval) :
    spectrumCylinder f (t, RealizationPiZero.vertex x) =
      SSet.toTop.map (closedParameter f x c)
        (StableAdams.TwoEdgeCircle.firstPath (Equiv.swap 0 1) t) := by
  change SSet.toTop.map (cylinderMap f) ((productHomeoOfCompact K interval).symm _) =
    SSet.toTop.map (closedParameter f x c)
      (SSet.toTop.map (first (Equiv.swap 0 1)) (intervalHomeo t))
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, closedParameter_first f x c,
    parameterReadout_interval f x, Functor.map_comp, ConcreteCategory.comp_apply]
  apply congrArg (fun z => SSet.toTop.map (cylinderMap f) z)
  rw [product_vertex_interval (R := R) x t]
  have ht : intervalHomeo.{u} t = RealizationPiZero.simplex («K» := interval)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) (stdSimplexHomeomorphUnitInterval.symm t) := by
    rw [simplex_stdSimplex, Equiv.apply_symm_apply]
    exact congrArg (stdSimplexHomeo 1) (stdSimplex.map_id_apply _).symm
  rw [ht, simplex_naturality]
  rfl

/-- The second edge of the closed parameter is the specified affine closing simplex in the
vertex leg. -/
theorem spectrumVertex_closedParameter_second (x : (R.E 0).obj (op ⦋0⦌))
    (c : SSet.Edge (X := K) ((f.f 0).app (op ⦋0⦌) x) x) (t : unitInterval) :
    spectrumVertex f (simplex c.edge (stdSimplexHomeomorphUnitInterval.symm t)) =
      SSet.toTop.map (closedParameter f x c) (StableAdams.TwoEdgeCircle.oppositeSecond t) := by
  change _ = SSet.toTop.map (closedParameter f x c)
    (SSet.toTop.map (second (Equiv.swap 0 1)) (intervalHomeo t))
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, closedParameter_second f x c, closingFamily,
    parameterReadout_post, sphereEdgeHomotopy, parameterReadout_parameter,
    Functor.map_comp, ConcreteCategory.comp_apply]
  exact congrArg (spectrumVertex f) (simplex_apply c.edge _)

section Equivariant

/-- The map on ordinary mapping tori induced by a commuting square. -/
def torusMap {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {a : C(X, X)} {b : C(Y, Y)} (j : C(X, Y)) (h : ∀ z, j (a z) = b (j z)) :
    C(Torus a, Torus b) :=
  desc a ((vertex b).comp j) ((cylinder b).comp ((ContinuousMap.id unitInterval).prodMap j))
    (fun z => cylinder_zero b (j z))
    (fun z => (cylinder_one b (j z)).trans (congrArg (vertex b) (h z).symm))

variable {L : SSet.{u}} {a : L ⟶ L}

/-- Realizing an equivariant simplicial map gives an equivariant ordinary continuous map. -/
theorem realized_intertwines (j : L ⟶ toSSet.obj (R.E 0))
    (h : a ≫ j = j ≫ toSSet.map (f.f 0)) (z : SSet.toTop.obj L) :
    (SSet.toTop.map j).hom (realizedEnd a z) = f₀ ((SSet.toTop.map j).hom z) := by
  have hz := ConcreteCategory.congr_hom (congrArg SSet.toTop.map h) z
  rw [Functor.map_comp, Functor.map_comp] at hz
  exact hz

/-- The ordinary torus maps to the actual realized spectral cylinder along the specified
level-zero inclusion. -/
def spectrumCompareAlong (j : L ⟶ toSSet.obj (R.E 0))
    (h : a ≫ j = j ≫ toSSet.map (f.f 0)) : C(Torus (realizedEnd a), SSet.toTop.obj C₀) :=
  (spectrumCompare f).comp (torusMap (SSet.toTop.map j).hom (realized_intertwines f j h))

/-- The mapped ordinary loop is pointwise the spectral loop if the closing path maps to the
specified closing simplex. The first interval is traversed in the same direction on both sides. -/
theorem spectrumCompareAlong_loop_apply (j : L ⟶ toSSet.obj (R.E 0))
    (h : a ≫ j = j ≫ toSSet.map (f.f 0)) (x : L _⦋0⦌)
    (c : SSet.Edge (X := K) ((f.f 0).app (op ⦋0⦌) (j.app (op ⦋0⦌) x)) (j.app (op ⦋0⦌) x))
    (p : Path (realizedEnd a (RealizationPiZero.vertex x)) (RealizationPiZero.vertex x))
    (hp : ∀ t, SSet.toTop.map j (p t) = simplex c.edge (stdSimplexHomeomorphUnitInterval.symm t))
    (t : unitInterval) :
    spectrumCompareAlong f j h (loop (realizedEnd a) (RealizationPiZero.vertex x) p t) =
      closedRealLoop f (j.app (op ⦋0⦌) x) c t := by
  change spectrumCompareAlong f j h
      (((intervalPath (realizedEnd a) (RealizationPiZero.vertex x)).trans
        (p.map (vertex (realizedEnd a)).continuous)) t) =
    SSet.toTop.map (closedParameter f (j.app (op ⦋0⦌) x) c)
      (((StableAdams.TwoEdgeCircle.firstPath (Equiv.swap 0 1)).trans StableAdams.TwoEdgeCircle.oppositeSecond) t)
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · change spectrumCylinder f (_, SSet.toTop.map j (RealizationPiZero.vertex x)) = _
    rw [← vertex_naturality j x]
    exact spectrumCylinder_closedParameter_first f (j.app (op ⦋0⦌) x) c _
  · change spectrumVertex f (SSet.toTop.map j (p _)) = _
    rw [hp]
    exact spectrumVertex_closedParameter_second f (j.app (op ⦋0⦌) x) c _

end Equivariant

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus
