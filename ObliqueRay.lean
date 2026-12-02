import Mathlib

/-!
# First-order convergence of uniformly oblique Snell rays on cubic grids

For three-dimensional lower-corner samples of a positive refractive index,
the face Snell law yields an integrated momentum defect bounded by a constant
times the cube width. On a fixed time interval, uniformly oblique transmitted
traces converge in position and momentum, also at equal arclength.

## Results

* `Oblique.momentum_residual` bounds the accumulated defect through any
  stopping time, with separate allowances for the first and last partial slabs.
* `Oblique.cartesian_phase_error` uses a single chronological Cartesian
  traversal to estimate the phase error in Hamilton time.
* `Oblique.common_arclength_rate` gives a first-order estimate at common
  arclength for fixed physical launch position and direction.
* `Oblique.cartesian_optical_ray_convergence` constructs a continuum solution
  from the limiting initial state and proves the original arclength ray equation.
* `Oblique.DiagonalExample.chronological` constructs a non-grazing, three-axis
  example at every dyadic resolution.

`CartesianTrace` records adjacent sampled cells, their unit transmitted
directions, times, and exact flights. Position is continuous, optical momentum
is right-continuous, and coordinate event tables are derived from this record.
The hypotheses include bounded Lipschitz force, a common lower bound on the
absolute value of every tangent component, and finite single-face
transmissions through the horizon. They include neither a limiting trajectory
nor a bound on the accumulated numerical error.

Checked with Lean 4.33.1 and Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`. This source imports only Mathlib.
For the index `3 + tanh x + tanh y / 4`,
`Oblique.TanhIndex.oblique_convergence` discharges the index and force
assumptions with global constants; the angular assumptions concern the traces.
With a matching Lake environment run `lake env lean ObliqueRay.lean`.
-/

section

/-!
# The squared normal component of optical momentum at a Snell crossing

With unit tangent vectors and a unit interface normal, vector Snell refraction
makes the optical momentum jump parallel to the normal. The jump in the
squared normal momentum is exactly the jump in the squared refractive index.
This local identity also applies when some components of the tangent vanish.
-/

open scoped RealInnerProductSpace

namespace SnellFaceJump

theorem normal_momentum_sq_jump {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t₁ t₂ ν : E) (n₁ n₂ : ℝ)
    (ht₁ : ‖t₁‖ = 1) (ht₂ : ‖t₂‖ = 1) (hν : ‖ν‖ = 1)
    (hsnell : ∃ μ : ℝ, n₂ • t₂ - n₁ • t₁ = μ • ν) :
    ⟪n₂ • t₂, ν⟫ ^ 2 - ⟪n₁ • t₁, ν⟫ ^ 2 = n₂ ^ 2 - n₁ ^ 2 := by
  obtain ⟨μ, hμ⟩ := hsnell
  have hvec : n₂ • t₂ = n₁ • t₁ + μ • ν := by
    rw [← hμ]
    abel
  have hn : ⟪ν, ν⟫ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hν]; norm_num
  have energy (n : ℝ) (t : E) (ht : ‖t‖ = 1) : ⟪n • t, n • t⟫ = n ^ 2 := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, ht]
    ring
  have hj := energy n₂ t₂ ht₂
  rw [hvec, inner_add_left, inner_add_right, inner_add_right, energy n₁ t₁ ht₁,
    energy μ ν hν] at hj
  simp only [real_inner_smul_left, real_inner_smul_right, real_inner_comm ν t₁] at hj
  rw [hvec, inner_add_left]
  simp only [real_inner_smul_left, hn, mul_one]
  rw [real_inner_comm ν t₁]
  linear_combination hj

end SnellFaceJump

end

section

/-!
# One face of a Cartesian step medium

For the energy field `f = n²`, write `F = ∇f/2`. The jump in squared
coordinate momentum is exactly a sampled energy difference. Its difference
from the first-order approximation at the point of refraction has a bound
that is quadratic in the grid spacing when the sample is within one cube.
-/

open Set
open scoped RealInnerProductSpace NNReal

namespace Oblique

abbrev FaceSpace := EuclideanSpace ℝ (Fin 3)

noncomputable def axis (i : Fin 3) : FaceSpace := EuclideanSpace.single i 1

/-- Differentiating along each coordinate line gives twice that coordinate of the force. -/
def AxisDerivative (f : FaceSpace → ℝ) (F : FaceSpace → FaceSpace) : Prop :=
  ∀ (a : FaceSpace) (i : Fin 3) (t : ℝ),
    HasDerivAt (fun u : ℝ => f (a + u • axis i)) (2 * F (a + t • axis i) i) t

/-- An ordinary gradient hypothesis supplies the directional derivatives used below. -/
theorem axisDerivative_of_gradient {f : FaceSpace → ℝ} {F : FaceSpace → FaceSpace}
    (h : ∀ x, HasGradientAt f ((2 : ℝ) • F x) x) : AxisDerivative f F := by
  intro a i t
  have hline : HasDerivAt (fun u : ℝ => a + u • axis i) (axis i) t := by
    simpa using (((hasDerivAt_id t).smul_const (axis i)).const_add a)
  simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
    axis, EuclideanSpace.inner_single_right] using (h _).hasFDerivAt.comp_hasDerivAt t hline

/-- For an optical index, the half-gradient of the squared index is `n • gradient n`. -/
theorem axisDerivative_index_sq {n : FaceSpace → ℝ} (hn : Differentiable ℝ n) :
    AxisDerivative (fun x => (n x)^2) (fun x => n x • gradient n x) := by
  intro a i t
  let x := a + t • axis i
  have hline : HasDerivAt (fun u : ℝ => a + u • axis i) (axis i) t := by
    simpa using (((hasDerivAt_id t).smul_const (axis i)).const_add a)
  have hd := (hn x).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hline
  rw [InnerProductSpace.toDual_apply_apply] at hd
  have eval : ⟪gradient n x, axis i⟫ = gradient n x i := by
    unfold axis
    rw [EuclideanSpace.inner_single_right]
    simp
  rw [eval] at hd
  simpa [x, Function.comp_def, mul_assoc] using! hd.fun_pow 2

/-- A finite difference between adjacent sampling corners, in either axial direction. -/
theorem axis_face_estimate {f : FaceSpace → ℝ} {F : FaceSpace → FaceSpace} {K : ℝ≥0}
    (hf : AxisDerivative f F) (hF : LipschitzWith K F) (a x : FaceSpace) (i : Fin 3)
    (d R : ℝ) (hx : dist a x ≤ R) :
    |f (a + d • axis i) - f a - 2 * d * F x i| ≤
      2 * |d| * (K : ℝ) * (R + |d|) := by
  let g (t : ℝ) := f (a + (t * d) • axis i)
  let g' (t : ℝ) := 2 * F (a + (t * d) • axis i) i * d
  have hd (t : ℝ) : HasDerivAt g (g' t) t := by
    simpa [g, g', Function.comp_def] using
      (hf a i (t * d)).comp t ((hasDerivAt_id t).mul_const d)
  obtain ⟨c, hc, hm⟩ := exists_hasDerivAt_eq_slope g g' (zero_lt_one : (0 : ℝ) < 1)
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  simp only [g, g', one_mul, zero_mul, sub_zero, div_one, zero_smul, add_zero] at hm
  let z := a + (c * d) • axis i
  have hz : dist z a ≤ |d| := by
    calc
      dist z a = |c| * |d| := by simp [z, dist_eq_norm, norm_smul, axis, Real.norm_eq_abs]
      _ ≤ 1 * |d| := by gcongr; simpa [abs_of_pos hc.1] using hc.2.le
      _ = |d| := one_mul _
  have hcoord : |F z i - F x i| ≤ (K : ℝ) * (R + |d|) := by
    rw [← Real.dist_eq]
    calc dist (F z i) (F x i) ≤ dist (F z) (F x) := PiLp.dist_apply_le _ _ i
      _ ≤ (K : ℝ) * dist z x := hF.dist_le_mul z x
      _ ≤ (K : ℝ) * (R + |d|) := by
        gcongr
        linarith [dist_triangle z a x]
  calc
    |f (a + d • axis i) - f a - 2 * d * F x i| = |2 * d * (F z i - F x i)| := by
      congr 1
      dsimp [z]
      linarith only [hm, show 2 * F (a + (c * d) • axis i) i * d - 2 * d * F x i =
          2 * d * (F (a + (c * d) • axis i) i - F x i) by ring]
    _ = 2 * |d| * |F z i - F x i| := by simp [abs_mul]
    _ ≤ 2 * |d| * ((K : ℝ) * (R + |d|)) := by gcongr
    _ = 2 * |d| * (K : ℝ) * (R + |d|) := by ring

/-- A corner of a cube of side `h` is no farther than `2*h` from any point in its closure. -/
theorem face_distance_bound (a x : FaceSpace) (h : ℝ) (hh : 0 ≤ h)
    (hc : ∀ i, |a i - x i| ≤ h) : dist a x ≤ 2 * h := by
  rw [EuclideanSpace.dist_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  calc ∑ i, dist (a i) (x i) ^ 2 ≤ ∑ _ : Fin 3, h ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (by simpa [Real.dist_eq] using hc i) _
    _ ≤ (2 * h) ^ 2 := by simp; nlinarith [sq_nonneg h]

/-- Snell refraction at a coordinate face, including transmission in the negative direction. -/
theorem axis_snell_jump (i : Fin 3) (t₁ t₂ : FaceSpace) (n₁ n₂ : ℝ)
    (ht₁ : ‖t₁‖ = 1) (ht₂ : ‖t₂‖ = 1)
    (hsnell : ∃ μ : ℝ, n₂ • t₂ - n₁ • t₁ = μ • axis i) :
    (n₂ * t₂ i) ^ 2 - (n₁ * t₁ i) ^ 2 = n₂ ^ 2 - n₁ ^ 2 := by
  simpa [axis, EuclideanSpace.inner_single_right] using
    SnellFaceJump.normal_momentum_sq_jump t₁ t₂ (axis i) n₁ n₂ ht₁ ht₂ (by simp [axis]) hsnell

/-- A face jump preserves every tangential momentum coordinate. -/
theorem tangent_momentum_eq (i j : Fin 3) (hji : j ≠ i) (t₁ t₂ : FaceSpace) (n₁ n₂ : ℝ)
    (hsnell : ∃ μ : ℝ, n₂ • t₂ - n₁ • t₁ = μ • axis i) :
    n₂ * t₂ j = n₁ * t₁ j := by
  obtain ⟨μ, hμ⟩ := hsnell
  have h := congrArg (fun p : FaceSpace => p j) hμ
  simpa [axis, PiLp.single_apply, hji, Ne.symm hji, sub_eq_zero] using h

/-- Apply the finite-difference estimate to the physical jump in squared momentum. -/
theorem axis_snell_estimate {f : FaceSpace → ℝ} {F : FaceSpace → FaceSpace} {K : ℝ≥0}
    (hf : AxisDerivative f F) (hF : LipschitzWith K F) (a x : FaceSpace) (i : Fin 3)
    (d R : ℝ) (hx : dist a x ≤ R) (t₁ t₂ : FaceSpace) (n₁ n₂ : ℝ)
    (ht₁ : ‖t₁‖ = 1) (ht₂ : ‖t₂‖ = 1)
    (hsnell : ∃ μ : ℝ, n₂ • t₂ - n₁ • t₁ = μ • axis i)
    (h₁ : n₁ ^ 2 = f a) (h₂ : n₂ ^ 2 = f (a + d • axis i)) :
    |(n₂ * t₂ i) ^ 2 - (n₁ * t₁ i) ^ 2 - 2 * d * F x i| ≤
      2 * |d| * (K : ℝ) * (R + |d|) := by
  rw [axis_snell_jump i t₁ t₂ n₁ n₂ ht₁ ht₂ hsnell, h₁, h₂]
  exact axis_face_estimate hf hF _ _ _ _ _ hx

end Oblique

end

section

/-!
# Coordinate momentum error over a sequence of cubic slabs

In Hamilton time a normal coordinate moves at its momentum component `v`. Between
two consecutive faces orthogonal to that coordinate it covers one mesh width
`h = |v| * dt`. Face errors of order `h²` therefore sum to order `h` on a
bounded time interval. Visits to faces in the other two coordinates can be
included in such a slab because they preserve this component of momentum.
-/

namespace ObliqueSum

/-- The denominator in the scalar Snell jump stays separated from zero when both
oriented normal components have the same sign and magnitude at least `c`. -/
theorem oriented_sum_lower {c v w : ℝ} (hc : 0 < c) (hv : c ≤ |v|) (hw : c ≤ |w|)
    (hsign : 0 ≤ v * w) : 2*c ≤ |w+v| := by
  rcases le_or_gt 0 v with h | h
  · rw [abs_of_nonneg h] at hv
    have hvp := hc.trans_le hv
    have hwp := nonneg_of_mul_nonneg_right hsign hvp
    rw [abs_of_nonneg hwp] at hw
    rw [abs_of_nonneg (add_nonneg hwp h)]
    linarith
  · rw [abs_of_neg h] at hv
    have hwn : w ≤ 0 := by
      by_contra! hh
      exact (not_lt_of_ge hsign) (mul_neg_of_neg_of_pos h hh)
    rw [abs_of_nonpos hwn] at hw
    rw [abs_of_nonpos (add_nonpos hwn h.le)]
    linarith

/-- Uniform constant in the bound for the impulse of one coordinate face. -/
noncomputable def jumpCoeff (A B c : ℝ) : ℝ := (A + 2*B) / (2*c)

/-- Uniform constant for the integrated momentum error per unit of time and mesh width. -/
noncomputable def slabCoeff (A B c P D : ℝ) : ℝ :=
  ((A + (jumpCoeff A B c)^2) / (2*c)) * P + D / c

/-- The squared-momentum jump bounds a single impulse, including at the first
face of a ray when its initial coordinate displacement is less than one slab. -/
theorem face_impulse {h c A B v w s F : ℝ}
    (hh : 0 ≤ h) (h1 : h ≤ 1) (hc : 0 < c) (hA : 0 ≤ A)
    (hden : 2*c ≤ |w+v|) (hs : |s| = h) (hF : |F| ≤ B)
    (herr : |w^2-v^2-2*s*F| ≤ A*h^2) :
    |w-v| ≤ jumpCoeff A B c * h := by
  have hpow : h^2 ≤ h := by nlinarith [mul_nonneg hh (sub_nonneg.mpr h1)]
  have hab : |2*s*F| ≤ 2*h*B := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), hs]
    exact mul_le_mul_of_nonneg_left hF (by positivity)
  have hsq : |w^2-v^2| ≤ (A+2*B)*h := by
    calc
      |w^2-v^2| = |(w^2-v^2-2*s*F) + 2*s*F| := by ring_nf
      _ ≤ |w^2-v^2-2*s*F| + |2*s*F| := abs_add_le _ _
      _ ≤ A*h^2 + 2*h*B := add_le_add herr hab
      _ ≤ (A+2*B)*h := by nlinarith [mul_le_mul_of_nonneg_left hpow hA]
  have hf : |w-v| * |w+v| = |w^2-v^2| := by rw [← abs_mul]; ring_nf
  have hle := (mul_le_mul_of_nonneg_left hden (abs_nonneg (w-v))).trans (hf.trans_le hsq)
  unfold jumpCoeff
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact hle

/-- A complete slab has an integrated defect bounded by `slabCoeff * h * dt`.
`F` is a representative force, `I` the force integral over this slab, and
`D * dt²` bounds their quadrature error. -/
theorem fullSlab {h c A B P D v w dt F I : ℝ}
    (hh : 0 ≤ h) (h1 : h ≤ 1) (hc : 0 < c) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hdt : 0 ≤ dt) (hvc : c ≤ |v|) (hvP : |v| ≤ P) (hden : 2*c ≤ |w+v|)
    (htravel : |v| * dt = h) (hF : |F| ≤ B)
    (herr : |w^2-v^2-2*(v*dt)*F| ≤ A*h^2) (hdrift : |I-F*dt| ≤ D*dt^2) :
    |(w-v)-I| ≤ slabCoeff A B c P D * h * dt := by
  have hB := (abs_nonneg F).trans hF
  have hJ : 0 ≤ jumpCoeff A B c := by unfold jumpCoeff; positivity
  have hden2 : 0 < 2*c := by positivity
  have hK : 0 ≤ (A + (jumpCoeff A B c)^2) / (2*c) := by positivity
  have hcd : c*dt ≤ h := htravel ▸ mul_le_mul_of_nonneg_right hvc hdt
  have hpd : h ≤ P*dt := htravel ▸ mul_le_mul_of_nonneg_right hvP hdt
  have hJmp := face_impulse hh h1 hc hA hden (s := v*dt)
    (by rw [abs_mul, abs_of_nonneg hdt, htravel]) hF herr
  have hjsq := pow_le_pow_left₀ (abs_nonneg (w-v)) hJmp 2
  rw [sq_abs] at hjsq
  have hlin : |(w-v)-F*dt| * (2*c) ≤ (A + (jumpCoeff A B c)^2)*h^2 := by
    calc
      |(w-v)-F*dt| * (2*c) ≤ |(w-v)-F*dt| * (2*|v|) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = |2*v*((w-v)-F*dt)| := by simp only [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]; ring
      _ = |(w^2-v^2-2*(v*dt)*F)-(w-v)^2| := by ring_nf
      _ ≤ |w^2-v^2-2*(v*dt)*F| + |(w-v)^2| := abs_sub _ _
      _ ≤ (A + (jumpCoeff A B c)^2)*h^2 := by
        rw [abs_of_nonneg (sq_nonneg (w-v))]
        nlinarith only [herr, hjsq]
  have hquad : |(w-v)-F*dt| ≤ ((A + (jumpCoeff A B c)^2)/(2*c))*h^2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hden2]
    exact hlin
  have hforce : D*dt^2 ≤ (D/c)*h*dt := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc]
    nlinarith only [mul_le_mul_of_nonneg_left hcd (mul_nonneg hD hdt)]
  calc
    |(w-v)-I| = |((w-v)-F*dt)-(I-F*dt)| := by ring_nf
    _ ≤ |(w-v)-F*dt| + |I-F*dt| := abs_sub _ _
    _ ≤ ((A + (jumpCoeff A B c)^2)/(2*c))*h^2 + (D/c)*h*dt :=
      add_le_add hquad (hdrift.trans hforce)
    _ ≤ slabCoeff A B c P D * h * dt := by
      unfold slabCoeff
      nlinarith only [mul_le_mul_of_nonneg_left hpd (mul_nonneg hK hh)]

/-- Summing the slab bounds also handles an arbitrary time cut. The two outer
subintervals may be partial slabs. `I₀`, `I₁` are their integrals, and each
endpoint defect is explicitly accounted for by `K₀*h` or `K₁*h`. -/
theorem prefixEstimate {h C T K₀ K₁ v₀ v₁ I₀ I₁ : ℝ} (m : ℕ) (p I dt : ℕ → ℝ)
    (hC : 0 ≤ C*h) (hslabs : ∀ j < m, |(p (j+1)-p j)-I j| ≤ C*h*dt j)
    (htime : ∑ j ∈ Finset.range m, dt j ≤ T)
    (hstart : |(p 0-v₀)-I₀| ≤ K₀*h)
    (hend : |(v₁-p m)-I₁| ≤ K₁*h) :
    |(v₁-v₀) - (I₀ + (∑ j ∈ Finset.range m, I j) + I₁)| ≤ (C*T+K₀+K₁)*h := by
  have htel : ∑ j ∈ Finset.range m, (p (j+1)-p j) = p m - p 0 := by
    clear hslabs htime hend
    induction m with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have hmid : |(p m-p 0) - ∑ j ∈ Finset.range m, I j| ≤ C*h*T := by
    rw [← htel, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j ∈ Finset.range m, |p (j+1)-p j-I j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range m, C*h*dt j :=
        Finset.sum_le_sum fun j hj => hslabs j (Finset.mem_range.mp hj)
      _ ≤ C*h*T := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left htime hC
  calc
    _ = |((p 0-v₀)-I₀) + ((p m-p 0) - ∑ j ∈ Finset.range m, I j) + ((v₁-p m)-I₁)| := by ring_nf
    _ ≤ (|(p 0-v₀)-I₀| + |(p m-p 0) - ∑ j ∈ Finset.range m, I j|) + |(v₁-p m)-I₁| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ (K₀*h+C*h*T)+K₁*h := add_le_add (add_le_add hstart hmid) hend
    _ = (C*T+K₀+K₁)*h := by ring

/-- Telescope defects at successive face times. A single extra allowance at the
first crossing handles an incomplete initial slab. The triangle inequality
works for any sequence of times satisfying the stated increment estimates. -/
theorem telescoped {C h E : ℝ} (n : ℕ) (r t : ℕ → ℝ) (hE : 0 ≤ E*h)
    (hstep : ∀ j < n, |r (j+1)-r j| ≤ C*h*(t (j+1)-t j) + if j=0 then E*h else 0) :
    |r n-r 0| ≤ C*h*(t n-t 0) + E*h := by
  induction n with
  | zero => simpa using hE
  | succ n ih =>
    cases n with
    | zero => simpa using hstep 0 (by omega)
    | succ n =>
      have h₁ := ih (fun j hj => hstep j (by omega))
      have h₂ := hstep (n+1) (by omega)
      simp only [Nat.succ_ne_zero, if_false, add_zero] at h₂
      calc
        _ = |(r (n+1+1)-r (n+1)) + (r (n+1)-r 0)| := by ring_nf
        _ ≤ |r (n+1+1)-r (n+1)| + |r (n+1)-r 0| := abs_add_le _ _
        _ ≤ _ := by linarith only [h₁,h₂]

end ObliqueSum

end

section

open Set MeasureTheory
open scoped RealInnerProductSpace Interval

namespace Oblique

abbrev RaySpace := EuclideanSpace ℝ (Fin 3)

/-- One ordinary (single-face, transmitted) hit, with the cell samples taken
at lower corners. The signed displacement goes from the incoming sample to
the outgoing sample, including when the ray travels in a negative direction. -/
structure CubicHit (n : RaySpace → ℝ) (i : Fin 3) (h : ℝ) (x : RaySpace)
    (v w : ℝ) where
  corner : RaySpace
  displacement : ℝ
  width : |displacement| = h
  closedCube : ∀ j, corner j ≤ x j ∧ x j ≤ corner j + h
  incoming : RaySpace
  outgoing : RaySpace
  incomingUnit : ‖incoming‖ = 1
  outgoingUnit : ‖outgoing‖ = 1
  before : n corner * incoming i = v
  after : n (corner + displacement • EuclideanSpace.single i 1) * outgoing i = w
  snell : ∃ μ : ℝ, n (corner + displacement • EuclideanSpace.single i 1) • outgoing -
    n corner • incoming = μ • EuclideanSpace.single i 1
  transmitted : 0 ≤ v * w

/-- Coordinate-wise event log for the trace up to time t. Its time variable is
Hamilton time, in which position has velocity p. Entry 0 is the initial time.
The first and last portions may be shorter than a cell, including when there
are no hits at all. Values of p at a face are the transmitted values.
No estimate on forces, accumulated impulses or convergence is part of this log. -/
structure AxisLog (n : RaySpace → ℝ) (X P : ℝ → RaySpace) (i : Fin 3) (h t : ℝ) where
  count : ℕ
  time : ℕ → ℝ
  start : time 0 = 0
  ordered : Monotone time
  last_le : time count ≤ t
  hit : ∀ j, j < count → CubicHit n i h (X (time (j+1))) (P (time j) i) (P (time (j+1)) i)
  travel : ∀ j, j < count → X (time (j+1)) i - X (time j) i =
    P (time j) i * (time (j+1) - time j)
  full : ∀ j (hj : j < count), j ≠ 0 →
    X (time (j+1)) i - X (time j) i = (hit j hj).displacement
  first : 0 < count → |X (time 1) i - X (time 0) i| ≤ h
  tailMomentum : P t i = P (time count) i
  tailTravel : X t i - X (time count) i = P (time count) i * (t - time count)
  tailWidth : |X t i - X (time count) i| ≤ h

theorem norm_le_three_coordinates (v : RaySpace) {b : ℝ} (hb : 0 ≤ b)
    (hv : ∀ i, |v i| ≤ b) : ‖v‖ ≤ 2*b := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hi (i : Fin 3) : ‖v i‖ ^ 2 ≤ b^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (by simpa [Real.norm_eq_abs] using hv i) 2
  rw [Fin.sum_univ_three]
  nlinarith [hi 0, hi 1, hi 2, sq_nonneg b]

theorem corner_dist {a x : RaySpace} {h : ℝ} (hh : 0 ≤ h)
    (hx : ∀ j, a j ≤ x j ∧ x j ≤ a j + h) : dist a x ≤ 2*h := by
  rw [dist_eq_norm]
  apply norm_le_three_coordinates _ hh
  intro i
  rw [PiLp.sub_apply, abs_le]
  constructor <;> linarith [(hx i).1, (hx i).2]

theorem trace_move {T M : ℝ} {X P : ℝ → RaySpace} (hX : ContinuousOn X (Icc 0 T))
    (hder : ∀ s ∈ Ico 0 T, HasDerivWithinAt X (P s) (Ici s) s)
    (hp : ∀ s ∈ Icc 0 T, ‖P s‖ ≤ M)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    dist (X b) (X a) ≤ M*(b-a) := by
  rw [dist_eq_norm]
  exact norm_image_sub_le_of_norm_deriv_right_le_segment (hX.mono (Icc_subset_Icc ha hb))
    (fun u hu => hder u ⟨ha.trans hu.1, hu.2.trans_le hb⟩)
    (fun u hu => hp u ⟨ha.trans hu.1, hu.2.le.trans hb⟩) b ⟨hab, le_rfl⟩

theorem component_dist (v w : RaySpace) (i : Fin 3) : |v i - w i| ≤ dist v w := by
  simpa [dist_eq_norm, Real.norm_eq_abs, PiLp.sub_apply] using
    (PiLp.norm_apply_le (p := (2 : ENNReal)) (v-w) i)

noncomputable def forcePrimitive (F : RaySpace → RaySpace) (X : ℝ → RaySpace) (t : ℝ) : RaySpace :=
  ∫ u in 0..t, F (X u)

theorem force_increment {F : RaySpace → RaySpace} {X : ℝ → RaySpace}
    (hF : Continuous F) {T a b : ℝ} (hX : ContinuousOn X (Icc 0 T))
    (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (i : Fin 3) :
    forcePrimitive F X b i - forcePrimitive F X a i = ∫ u in a..b, F (X u) i := by
  let l : RaySpace →L[ℝ] ℝ := EuclideanSpace.proj i
  have hc := hF.comp_continuousOn hX
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, ha.1.trans ha.2⟩
  have hi (u v : ℝ) (hu : u ∈ Icc 0 T) (hv : v ∈ Icc 0 T) :
      IntervalIntegrable (fun t => F (X t)) volume u v :=
    (hc.mono (uIcc_subset_Icc hu hv)).intervalIntegrable
  have hv : forcePrimitive F X b - forcePrimitive F X a = ∫ u in a..b, F (X u) := by
    have hh := intervalIntegral.integral_add_adjacent_intervals
      (hi 0 a h0 ha) (hi a b ha hb)
    unfold forcePrimitive
    exact sub_eq_iff_eq_add.mpr (hh.symm.trans (add_comm _ _))
  calc
    _ = l (forcePrimitive F X b - forcePrimitive F X a) := rfl
    _ = _ := by rw [hv]; exact (l.intervalIntegral_comp_comm (hi a b ha hb)).symm

theorem quadrature_at_right {g : ℝ → ℝ} {a b D : ℝ} (hg : ContinuousOn g (Icc a b)) (hab : a ≤ b)
    (hd : ∀ u ∈ Icc a b, |g u - g b| ≤ D*(b-a)) :
    |(∫ u in a..b, g u) - g b*(b-a)| ≤ D*(b-a)^2 := by
  have he : (∫ u in a..b, g u - g b) = (∫ u in a..b, g u) - g b*(b-a) := by
    rw [intervalIntegral.integral_sub ((uIcc_of_le hab ▸ hg : ContinuousOn g (uIcc a b)).intervalIntegrable) (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [← he, ← Real.norm_eq_abs]
  have H := intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=b)
    (f := fun u => g u - g b) (C:=D*(b-a)) (by
      intro u hu
      rw [uIoc_of_le hab] at hu
      exact (Real.norm_eq_abs _).trans_le (hd u ⟨hu.1.le, hu.2⟩))
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at H
  linarith only [H]

end Oblique

end

section

open Set

namespace Oblique

/-- A single finite list of crossings normal to axis `i` on the whole time
interval. Entry zero denotes launch. The momentum component is
right-continuous at hits; the position follows the same affine formula up to
the next hit. Other face crossings can occur between consecutive entries. -/
structure AxisTraversal (n : RaySpace → ℝ) (X P : ℝ → RaySpace) (i : Fin 3) (h T : ℝ) where
  count : ℕ
  time : ℕ → ℝ
  start : time 0 = 0
  ordered : Monotone time
  distinctTimes : ∀ j < count, time j < time (j+1)
  last_le : time count ≤ T
  hit : ∀ j, j < count → CubicHit n i h (X (time (j+1))) (P (time j) i) (P (time (j+1)) i)
  full : ∀ j (hj : j < count), j ≠ 0 →
    X (time (j+1)) i - X (time j) i = (hit j hj).displacement
  first : 0 < count → |X (time 1) i - X (time 0) i| ≤ h
  finalWidth : |X T i - X (time count) i| ≤ h
  affine : ∀ j ≤ count, ∀ s ∈ Icc (time j) (if j < count then time (j+1) else T),
    X s i - X (time j) i = P (time j) i * (s-time j)
  momentum : ∀ j ≤ count, ∀ s ∈ Icc (time j) T, (j < count → s < time (j+1)) →
    P s i = P (time j) i

/-- Cut the traversal at any time, including a crossing or an endpoint. -/
theorem AxisTraversal.truncate {n : RaySpace → ℝ} {X P : ℝ → RaySpace} {i : Fin 3} {h T t : ℝ}
    (G : AxisTraversal n X P i h T) (ht : t ∈ Icc 0 T) : Nonempty (AxisLog n X P i h t) := by
  classical
  let k := Nat.findGreatest (fun j => G.time j ≤ t) G.count
  have hk : k ≤ G.count := Nat.findGreatest_le _
  have hkt : G.time k ≤ t := Nat.findGreatest_spec (P := fun j => G.time j ≤ t) (Nat.zero_le G.count) (by simpa [G.start] using ht.1 : G.time 0 ≤ t)
  have hn (hj : k < G.count) : t < G.time (k+1) := by
    by_contra! he
    have := Nat.le_findGreatest (P := fun j => G.time j ≤ t) (Nat.succ_le_of_lt hj) he
    change k + 1 ≤ k at this
    omega
  let b := if k < G.count then G.time (k+1) else T
  have htb : t ≤ b := by
    dsimp [b]
    split_ifs with hj
    · exact (hn hj).le
    · exact ht.2
  have he := G.affine k hk t ⟨hkt, htb⟩
  have hb := G.affine k hk b ⟨hkt.trans htb, le_rfl⟩
  have hwidth : |X b i - X (G.time k) i| ≤ h := by
    by_cases hj : k < G.count
    · rw [show b = G.time (k+1) by simp [b, hj]]
      by_cases hzero : k = 0
      · simpa [hzero] using G.first (hzero ▸ hj)
      · rw [G.full k hj hzero, (G.hit k hj).width]
    · have hlast : k = G.count := by omega
      simpa [b, hj, hlast] using G.finalWidth
  refine ⟨{
    count := k
    time := G.time
    start := G.start
    ordered := G.ordered
    last_le := hkt
    hit := fun j hj => G.hit j (hj.trans_le hk)
    travel := ?_
    full := fun j hj => G.full j (hj.trans_le hk)
    first := fun hc => G.first (hc.trans_le hk)
    tailMomentum := G.momentum k hk t ⟨hkt, ht.2⟩ hn
    tailTravel := he
    tailWidth := ?_ }⟩
  · intro j hj
    have hjg := hj.trans_le hk
    apply G.affine j hjg.le (G.time (j+1))
    simp [hjg, G.ordered (Nat.le_succ j)]
  · rw [he, abs_mul, abs_of_nonneg (sub_nonneg.mpr hkt)]
    rw [hb, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hkt.trans htb))] at hwidth
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_right htb _) (abs_nonneg _)).trans hwidth

/-- An ordered selection of precisely the events having normal `i`.
Node zero is launch, and global node `r+1` is the hit with label `normal r`. -/
structure AxisSelection (normal : ℕ → Fin 3) (m : ℕ) (i : Fin 3) where
  count : ℕ
  node : ℕ → ℕ
  start : node 0 = 0
  ordered : Monotone node
  bounded : ∀ j ≤ count, node j ≤ m
  strict : ∀ j < count, node j < node (j+1)
  «matches» : ∀ j < count, normal (node (j+1)-1) = i
  gap : ∀ j ≤ count, ∀ r, node j ≤ r → r < m →
    (j<count → r+1 < node (j+1)) → normal r ≠ i

/-- Sort the launch node together with all matching face nodes.
Indices beyond the final selected node are padded with the final node. -/
noncomputable def selectAxis (normal : ℕ → Fin 3) (m : ℕ) (i : Fin 3) :
    AxisSelection normal m i := by
  classical
  let S := (Finset.range (m+1)).filter (fun r => r = 0 ∨ normal (r-1) = i)
  have hzero : 0 ∈ S := by simp [S]
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨0, hzero⟩
  let q := S.card - 1
  have hcard : S.card = q + 1 := by dsimp [q]; omega
  let emb := S.orderEmbOfFin hcard
  let pick (j : ℕ) : Fin (q+1) := ⟨min j q, by omega⟩
  let node (j : ℕ) := emb (pick j)
  have hmono : Monotone node := by
    intro a b hab
    apply emb.monotone
    exact min_le_min_right q hab
  have hstrict (j : ℕ) (hj : j < q) : node j < node (j+1) := by
    apply emb.strictMono
    change min j q < min (j+1) q
    omega
  have hmem (j : ℕ) : node j ∈ S := S.orderEmbOfFin_mem hcard (pick j)
  have hsur (z : ℕ) (hz : z ∈ S) : ∃ j ≤ q, node j = z := by
    have hr : z ∈ Set.range emb := by simpa [emb] using hz
    obtain ⟨f, hf⟩ := hr
    have hfq : (f : ℕ) ≤ q := by omega
    refine ⟨f.val, hfq, ?_⟩
    change emb (pick f.val) = z
    have he : pick f.val = f := Fin.ext (min_eq_left hfq)
    rwa [he]
  have hstart : node 0 = 0 := by
    obtain ⟨j₀, _, hj₀⟩ := hsur 0 hzero
    simpa [hj₀] using hmono (Nat.zero_le j₀)
  refine {
    count := q
    node := node
    start := hstart
    ordered := hmono
    bounded := ?_
    strict := hstrict
    «matches» := ?_
    gap := ?_ }
  · intro j _
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (hmem j)).1)
  · intro j hj
    exact (Finset.mem_filter.mp (hmem (j+1))).2.resolve_left
      (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) (hstrict j hj)))
  · intro j hj r hr hrm hgap hri
    have hhit : r+1 ∈ S := by simp [S, hrm, hri]
    obtain ⟨l, hl, hnode⟩ := hsur (r+1) hhit
    have hjl : j < l := by
      by_contra! hh
      have := hmono hh
      omega
    have hup := hmono (Nat.succ_le_of_lt hjl)
    have hlow := hgap (lt_of_lt_of_le hjl hl)
    exact hlow.not_ge (hup.trans_eq hnode)

end Oblique

end

section

/-!
# Traversing a block of Cartesian cells

Global events are numbered in increasing chronological order. The event
numbered `j` is at the end of segment `j`, with segment momentum changing
from `p j` to `p (j+1)`. Crossings whose normals belong to other coordinates
preserve a fixed coordinate of momentum. The flight distances over those
events telescope to the corresponding total coordinate displacement.
-/

open Set

namespace Oblique

/-- Tangential components of vector optical momentum agree on the two sides. -/
theorem tangent_jump_component {p q : FaceSpace} {i j : Fin 3} (hji : j ≠ i)
    (hsnell : ∃ μ : ℝ, q - p = μ • axis i) : q j = p j := by
  obtain ⟨μ, hμ⟩ := hsnell
  have hj := congrArg (fun (v : FaceSpace) => v j) hμ
  simpa [axis, PiLp.single_apply, hji, Ne.symm hji, sub_eq_zero] using hj

/-- Momentum is constant up to any event preceded only by tangential hits. -/
theorem block_momentum {p : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (hsame : ∀ r, a ≤ r → r < b → p (r+1) = p r) : p b = p a := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    rw [hsame b hab (by omega), ih (fun r har hrb => hsame r har (by omega))]

/-- Accumulate straight flight distances up to the next normal hit.
That last hit is allowed to change momentum: its incoming segment still travels
with the momentum immediately after the previous normal hit. -/
theorem block_travel {x p time : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (hflight : ∀ r, a ≤ r → r < b → x (r+1) - x r = p r * (time (r+1) - time r))
    (hsame : ∀ r, a ≤ r → r+1 < b → p (r+1) = p r) :
    x b - x a = p a * (time b - time a) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hprev := ih (fun r har hrb => hflight r har (by omega))
      (fun r har hrb => hsame r har (by omega))
    have hp := block_momentum hab (fun r har hrb => hsame r har (by omega))
    have hl := hflight b hab (by omega)
    rw [hp] at hl
    linarith only [hl, hprev, show
      p a * (time (b+1) - time a) = p a * (time (b+1) - time b) + p a * (time b - time a) by ring]

/-- A chronological record of straight flights through Cartesian cubes.
The corners are the lower corners of the current cube. `offset i` locates
the entering face in the outgoing cube, so it is zero for increasing
motion or one mesh width for decreasing motion. Its constancy encodes
consistent transmission across each family of planes. -/
structure CartesianTrace (n : RaySpace → ℝ) (X P : ℝ → RaySpace) (h T : ℝ) where
  count : ℕ
  time : ℕ → ℝ
  normal : ℕ → Fin 3
  corner : ℕ → RaySpace
  offset : Fin 3 → ℝ
  start : time 0 = 0
  ordered : Monotone time
  distinctTimes : ∀ j < count, time j < time (j+1)
  last_le : time count ≤ T
  hit : ∀ j, j < count → CubicHit n (normal j) h (X (time (j+1)))
    (P (time j) (normal j)) (P (time (j+1)) (normal j))
  sample : ∀ j (hj : j < count), (hit j hj).corner = corner j
  adjacent : ∀ j (hj : j < count), corner (j+1) = corner j +
    (hit j hj).displacement • EuclideanSpace.single (normal j) 1
  facePoint : ∀ j < count, X (time (j+1)) (normal j) = corner (j+1) (normal j) + offset (normal j)
  incomingMomentum : ∀ j (hj : j < count),
    P (time j) = n (hit j hj).corner • (hit j hj).incoming
  outgoingMomentum : ∀ j (hj : j < count),
    P (time (j+1)) = n (corner (j+1)) • (hit j hj).outgoing
  initialCube : ∀ i, corner 0 i ≤ X (time 0) i ∧ X (time 0) i ≤ corner 0 i + h
  terminalCube : ∀ i, corner count i ≤ X T i ∧ X T i ≤ corner count i + h
  offsetBound : ∀ i, 0 ≤ offset i ∧ offset i ≤ h
  affine : ∀ j ≤ count, ∀ s ∈ Icc (time j) (if j < count then time (j+1) else T),
    X s - X (time j) = (s-time j) • P (time j)
  momentum : ∀ j ≤ count, ∀ s ∈ Icc (time j) T, (j < count → s < time (j+1)) →
    P s = P (time j)

namespace CartesianTrace

variable {n : RaySpace → ℝ} {X P : ℝ → RaySpace} {h T : ℝ} (G : CartesianTrace n X P h T)

theorem tangent_same {r : ℕ} (hr : r < G.count) {i : Fin 3} (hi : G.normal r ≠ i) :
    P (G.time (r+1)) i = P (G.time r) i := by
  apply tangent_jump_component (Ne.symm hi)
  obtain ⟨μ, hμ⟩ := (G.hit r hr).snell
  refine ⟨μ, ?_⟩
  calc
    _ = n (G.corner (r+1)) • (G.hit r hr).outgoing - n (G.hit r hr).corner • (G.hit r hr).incoming :=
      congrArg₂ (· - ·) (G.outgoingMomentum r hr) (G.incomingMomentum r hr)
    _ = _ := by simpa only [G.adjacent r hr, ← G.sample r hr, axis] using hμ

theorem corner_same {r : ℕ} (hr : r < G.count) {i : Fin 3} (hi : G.normal r ≠ i) :
    G.corner (r+1) i = G.corner r i := by
  rw [G.adjacent r hr]
  simp [Ne.symm hi]

theorem affine_coord (i : Fin 3) {j : ℕ} (hj : j ≤ G.count) {s : ℝ}
    (hs : s ∈ Icc (G.time j) (if j < G.count then G.time (j+1) else T)) :
    X s i - X (G.time j) i = P (G.time j) i * (s - G.time j) := by
  simpa [mul_comm] using congrArg (fun v : RaySpace => v i) (G.affine j hj s hs)

theorem time_strict {a b : ℕ} (hab : a < b) (hb : b ≤ G.count) : G.time a < G.time b :=
  (G.distinctTimes a (hab.trans_le hb)).trans_le (G.ordered (by omega))

/-- The latest completed chronological event before a time. -/
noncomputable def nodeAt (s : ℝ) : ℕ := by
  classical
  exact Nat.findGreatest (fun j => G.time j ≤ s) G.count

theorem nodeAt_le (s : ℝ) : G.nodeAt s ≤ G.count := Nat.findGreatest_le _

theorem le_nodeAt {s : ℝ} {a : ℕ} (ha : a ≤ G.count) (has : G.time a ≤ s) : a ≤ G.nodeAt s :=
  Nat.le_findGreatest ha has

theorem nodeAt_spec {s : ℝ} (hs : 0 ≤ s) : G.time (G.nodeAt s) ≤ s :=
  Nat.findGreatest_spec (P := fun j => G.time j ≤ s) (Nat.zero_le _) (G.start ▸ hs : G.time 0 ≤ s)

theorem nodeAt_next {s : ℝ} (hr : G.nodeAt s < G.count) : s < G.time (G.nodeAt s+1) := by
  by_contra! H
  have := G.le_nodeAt (Nat.succ_le_of_lt hr) H
  omega

theorem nodeAt_interval {s : ℝ} (hs : s ∈ Icc 0 T) :
    s ∈ Icc (G.time (G.nodeAt s)) (if G.nodeAt s < G.count then G.time (G.nodeAt s+1) else T) := by
  refine ⟨G.nodeAt_spec hs.1, ?_⟩
  split_ifs with hr
  · exact (G.nodeAt_next hr).le
  · exact hs.2

theorem flight_to_node (i : Fin 3) {r : ℕ} (hr : r < G.count) :
    X (G.time (r+1)) i - X (G.time r) i =
      P (G.time r) i * (G.time (r+1)-G.time r) := by
  apply G.affine_coord i hr.le
  simp [hr, G.ordered (Nat.le_succ r)]

theorem travel_to_node (i : Fin 3) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ G.count)
    (hgap : ∀ r, a ≤ r → r+1 < b → G.normal r ≠ i) :
    X (G.time b) i - X (G.time a) i = P (G.time a) i * (G.time b-G.time a) :=
  block_travel (x := fun r => X (G.time r) i) (p := fun r => P (G.time r) i)
    (time := G.time) hab (fun _ _ h => G.flight_to_node i (h.trans_le hb))
      (fun r ha h => G.tangent_same (by omega) (hgap r ha h))

theorem travel_to_time (i : Fin 3) {a : ℕ} {s : ℝ} (hs : s ∈ Icc 0 T)
    (ha : a ≤ G.nodeAt s) (hgap : ∀ r, a ≤ r → r < G.nodeAt s → G.normal r ≠ i) :
    X s i - X (G.time a) i = P (G.time a) i * (s-G.time a) ∧ P s i = P (G.time a) i := by
  let r := G.nodeAt s
  have hr : r ≤ G.count := G.nodeAt_le _
  have hprev := G.travel_to_node i ha hr (fun k h₁ h₂ => hgap k h₁ (by omega))
  have hp : P (G.time r) i = P (G.time a) i :=
    block_momentum (p := fun k => P (G.time k) i) ha
      (fun k h₁ h₂ => G.tangent_same (h₂.trans_le hr) (hgap k h₁ h₂))
  have hflight := G.affine_coord i hr (G.nodeAt_interval hs)
  have hstore := G.momentum r hr s ⟨G.nodeAt_spec hs.1, hs.2⟩ G.nodeAt_next
  refine ⟨?_, (congrArg (fun v : RaySpace => v i) hstore).trans hp⟩
  rw [hp] at hflight
  change X (G.time r) i - _ = _ at hprev
  linarith only [hprev, hflight, show
    P (G.time a) i *(s-G.time a) =
      P (G.time a) i *(s-G.time r) + P (G.time a) i *(G.time r-G.time a) by ring]

variable {i : Fin 3} (S : AxisSelection G.normal G.count i)

/-- Reindex a physical hit without changing its signed corner displacement. -/
private theorem reindexHit {k l : Fin 3} {x x' : RaySpace} {v v' w w' : ℝ}
    (H : CubicHit n k h x v w) (hi : k=l) (hx : x=x') (hv : v=v') (hw : w=w') :
    ∃ H' : CubicHit n l h x' v' w', H'.displacement = H.displacement := by
  subst l x' v' w'
  exact ⟨H, rfl⟩

theorem selectedHit {j : ℕ} (hj : j < S.count) :
    ∃ H : CubicHit n i h (X (G.time (S.node (j+1)))) (P (G.time (S.node j)) i)
        (P (G.time (S.node (j+1))) i),
      G.corner (S.node (j+1)) i - G.corner (S.node j) i = H.displacement := by
  let a := S.node j
  let b := S.node (j+1)
  let r := b-1
  have hab : a < b := S.strict j hj
  have hb : b ≤ G.count := S.bounded _ (by omega)
  have hrb : r+1 = b := by dsimp [r]; omega
  have hr : r < G.count := by omega
  have hmatch : G.normal r = i := S.matches j hj
  have hgap (q : ℕ) (haq : a ≤ q) (hqr : q < r) : G.normal q ≠ i :=
    S.gap j hj.le q haq (by omega) (fun _ => by change q+1 < b; omega)
  have hpa : P (G.time r) i = P (G.time a) i :=
    block_momentum (p := fun q => P (G.time q) i) (by omega : a ≤ r)
      (fun q h₁ h₂ => G.tangent_same (h₂.trans hr) (hgap q h₁ h₂))
  have hca : G.corner r i = G.corner a i :=
    block_momentum (p := fun q => G.corner q i) (by omega : a ≤ r)
      (fun q h₁ h₂ => G.corner_same (h₂.trans hr) (hgap q h₁ h₂))
  let H := G.hit r hr
  have h1 : P (G.time r) (G.normal r) = P (G.time a) i := hmatch ▸ hpa
  have h2 : P (G.time (r+1)) (G.normal r) = P (G.time b) i := by rw [hmatch, hrb]
  obtain ⟨H', h'⟩ := reindexHit H hmatch (congrArg (fun k => X (G.time k)) hrb) h1 h2
  refine ⟨H', ?_⟩
  have hadj := congrArg (fun v : RaySpace => v i) (G.adjacent r hr)
  have hcoord : EuclideanSpace.single (G.normal r) (1:ℝ) i = 1 := by simp [hmatch]
  change G.corner (r+1) i = G.corner r i + H.displacement * EuclideanSpace.single (G.normal r) (1:ℝ) i at hadj
  rw [hcoord, mul_one, hca] at hadj
  have hcorner : G.corner (r+1) i = G.corner b i := congrArg (fun k => G.corner k i) hrb
  change G.corner b i - G.corner a i = H'.displacement
  linarith only [h', hadj, hcorner]

theorem selected_face_point {j : ℕ} (hj : 0 < j) (hjc : j ≤ S.count) :
    X (G.time (S.node j)) i = G.corner (S.node j) i + G.offset i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
  have hk : k < S.count := by omega
  have hpos := S.strict k hk
  have hb := S.bounded (k+1) hjc
  let r := S.node (k+1)-1
  have hr : r+1 = S.node (k+1) := by dsimp [r]; omega
  have H := G.facePoint r (by omega)
  have hm : G.normal r = i := S.matches k hk
  rw [hm, hr] at H
  exact H

theorem regular_block_time {j : ℕ} (hj : j ≤ S.count) {s : ℝ}
    (hjs : G.time (S.node j) ≤ s) (hsT : s ≤ T)
    (hs : j < S.count → s < G.time (S.node (j+1))) :
    X s i - X (G.time (S.node j)) i = P (G.time (S.node j)) i * (s-G.time (S.node j)) ∧
      P s i = P (G.time (S.node j)) i := by
  have hs0 : 0 ≤ s := G.start ▸ ((G.ordered (Nat.zero_le _)).trans hjs)
  have hns := G.nodeAt_spec hs0
  apply G.travel_to_time i ⟨hs0, hsT⟩ (G.le_nodeAt (S.bounded _ hj) hjs)
  intro r har hr
  apply S.gap j hj r har (hr.trans_le (G.nodeAt_le s))
  intro hjc
  have hlt : G.nodeAt s < S.node (j+1) := by
    by_contra! H
    exact (not_lt_of_ge ((G.ordered H).trans hns)) (hs hjc)
  omega

theorem first_selected_width (hc : 0 < S.count) :
    |X (G.time (S.node 1)) i - X (G.time (S.node 0)) i| ≤ h := by
  let r := S.node 1 - 1
  have hp : S.node 0 < S.node 1 := S.strict 0 hc
  have hb : S.node 1 ≤ G.count := S.bounded 1 (by omega)
  have hr : r+1 = S.node 1 := by dsimp [r]; omega
  have hrc : r < G.count := by omega
  have hcorner : G.corner r i = G.corner 0 i :=
    block_momentum (p := fun k => G.corner k i) (Nat.zero_le _) fun k _ hk =>
      G.corner_same (hk.trans hrc) (S.gap 0 hc.le k (by rw [S.start]; omega)
        (hk.trans hrc) (fun _ => by change k+1 < S.node 1; omega))
  have h := (G.hit r hrc).closedCube i
  rw [G.sample r hrc, hcorner, hr] at h
  rw [S.start, abs_le]
  constructor <;> linarith [(G.initialCube i).1, (G.initialCube i).2, h.1, h.2]

theorem last_selected_width : |X T i - X (G.time (S.node S.count)) i| ≤ h := by
  have hC : G.corner G.count i = G.corner (S.node S.count) i :=
    block_momentum (p := fun k => G.corner k i) (S.bounded _ le_rfl)
      (fun r ha hr => G.corner_same hr (S.gap _ le_rfl r ha hr (by omega)))
  have ht := G.terminalCube i
  rw [hC] at ht
  have hh : G.corner (S.node S.count) i ≤ X (G.time (S.node S.count)) i ∧
      X (G.time (S.node S.count)) i ≤ G.corner (S.node S.count) i + h := by
    by_cases hz : S.count = 0
    · rw [hz, S.start]
      exact G.initialCube i
    · rw [G.selected_face_point S (by omega : 0 < S.count) le_rfl]
      constructor <;> linarith [(G.offsetBound i).1, (G.offsetBound i).2]
  rw [abs_le]
  constructor <;> linarith [hh.1, hh.2, ht.1, ht.2]

/-- Extract all crossings with one prescribed face normal from the single global
event record, including the initial and terminal partial slabs. -/
noncomputable def axisTraversal (i : Fin 3) : AxisTraversal n X P i h T := by
  classical
  let S := selectAxis G.normal G.count i
  let hit (j : ℕ) (hj : j < S.count) := (G.selectedHit S hj).choose
  refine {
    count := S.count
    time := fun k => G.time (S.node k)
    start := by rw [S.start, G.start]
    ordered := G.ordered.comp S.ordered
    distinctTimes := fun j hj => G.time_strict (S.strict j hj) (S.bounded _ (by omega))
    last_le := (G.ordered (S.bounded _ le_rfl)).trans G.last_le
    hit := hit
    full := ?_
    first := G.first_selected_width S
    finalWidth := G.last_selected_width S
    affine := ?_
    momentum := ?_ }
  · intro j hj hj0
    have h0 := G.selected_face_point S (by omega : 0 < j) hj.le
    have h1 := G.selected_face_point S (by omega : 0 < j+1) (by omega)
    have hd := (G.selectedHit S hj).choose_spec
    change X (G.time (S.node (j+1))) i - X (G.time (S.node j)) i = _
    linarith only [h0, h1, hd]
  · intro j hj s hs
    have hjs := hs.1
    have hub := hs.2
    by_cases hc : j < S.count
    · rw [if_pos hc] at hub
      rcases lt_or_eq_of_le hub with hs' | rfl
      · exact (G.regular_block_time S hj hjs
          (hub.trans ((G.ordered (S.bounded _ (by omega))).trans G.last_le)) (fun _ => hs')).1
      · apply G.travel_to_node i (S.strict j hc).le (S.bounded _ (by omega))
        intro r har hr
        exact S.gap j hj r har (by have := S.bounded (j+1) (by omega); omega) (fun _ => hr)
    · rw [if_neg hc] at hub
      exact (G.regular_block_time S hj hjs hub (fun h => (hc h).elim)).1
  · intro j hj s hs hall
    exact (G.regular_block_time S hj hs.1 hs.2 hall).2

end CartesianTrace
end Oblique

end

section

open Set MeasureTheory Filter Topology

namespace Oblique.CartesianTrace

variable {n : RaySpace → ℝ} {X P : ℝ → RaySpace} {h T : ℝ} (G : CartesianTrace n X P h T)

private def stop (j : ℕ) : ℝ := if j < G.count then G.time (j+1) else T

private theorem stop_le (j : ℕ) : G.stop j ≤ T := by
  dsimp [stop]
  split_ifs with hj
  · exact (G.ordered hj).trans G.last_le
  · exact le_rfl

private theorem start_le_stop (j : ℕ) (hj : j ≤ G.count) : G.time j ≤ G.stop j := by
  dsimp [stop]
  split_ifs
  · exact G.ordered (Nat.le_succ _)
  · exact (G.ordered hj).trans G.last_le

private theorem affine_eq (j : ℕ) (hj : j ≤ G.count) (s : ℝ) (hs : s ∈ Icc (G.time j) (G.stop j)) :
    X s = X (G.time j)+(s-G.time j) • P (G.time j) := by
  have he := G.affine j hj s hs
  exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)

include G in
theorem regularity : ContinuousOn X (Icc 0 T) ∧
    (∀ s ∈ Ico 0 T, HasDerivWithinAt X (P s) (Ici s) s) ∧
    IntervalIntegrable (fun s => ‖P s‖) volume 0 T := by
  have seg (j : ℕ) (hj : j ≤ G.count) :
      ContinuousOn X (Icc (G.time j) (G.stop j)) ∧
      IntervalIntegrable (fun s => ‖P s‖) volume (G.time j) (G.stop j) := by
    constructor
    · have hc : Continuous (fun s : ℝ => X (G.time j)+(s-G.time j) • P (G.time j)) := by fun_prop
      exact hc.continuousOn.congr (fun s hs => G.affine_eq j hj s hs)
    · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (G.start_le_stop j hj)]
      have hconst : IntegrableOn (fun _ : ℝ => ‖P (G.time j)‖) (Ioo (G.time j) (G.stop j)) volume :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le (f := fun _ : ℝ => ‖P (G.time j)‖) (μ := volume) (G.start_le_stop j hj)).mp intervalIntegrable_const
      apply hconst.congr_fun _ measurableSet_Ioo
      intro u hu
      have he := G.momentum j hj u ⟨hu.1.le, hu.2.le.trans (G.stop_le j)⟩ (fun hh => by
        simpa [stop, hh] using hu.2)
      simp [he]
  have partials (k : ℕ) (hk : k ≤ G.count) :
      ContinuousOn X (Icc 0 (G.time k)) ∧ IntervalIntegrable (fun s => ‖P s‖) volume 0 (G.time k) := by
    induction k with
    | zero => simp [G.start]
    | succ j ih =>
      have hj : j < G.count := hk
      have he := seg j hj.le
      rw [show G.stop j = G.time (j+1) by simp [stop, hj]] at he
      obtain ⟨hx,hp⟩ := ih hj.le
      rw [← Icc_union_Icc_eq_Icc (show 0 ≤ G.time j from G.start ▸ G.ordered (Nat.zero_le _))
        (G.ordered (Nat.le_succ _))]
      exact ⟨hx.union_of_isClosed he.1 isClosed_Icc isClosed_Icc, hp.trans he.2⟩
  obtain ⟨hx,hp⟩ := partials G.count le_rfl
  have he := seg G.count le_rfl
  rw [show G.stop G.count = T by simp [stop]] at he
  refine ⟨?_, ?_, hp.trans he.2⟩
  · rw [← Icc_union_Icc_eq_Icc (show 0 ≤ G.time G.count from G.start ▸ G.ordered (Nat.zero_le _)) G.last_le]
    exact hx.union_of_isClosed he.1 isClosed_Icc isClosed_Icc
  · intro s hs
    let j := G.nodeAt s
    have hj := G.nodeAt_le s
    have hjs := G.nodeAt_spec hs.1
    have hsEnd : s < G.stop j := by
      dsimp [stop,j]
      split_ifs with h
      · exact G.nodeAt_next h
      · exact hs.2
    have hv := G.momentum j hj s ⟨hjs,hs.2.le⟩ (fun hh => G.nodeAt_next hh)
    rw [hv]
    have hd : HasDerivAt (fun u : ℝ => X (G.time j)+(u-G.time j) • P (G.time j)) (P (G.time j)) s := by
      simpa using ((((hasDerivAt_id s).sub_const (G.time j)).smul_const (P (G.time j))).const_add (X (G.time j)))
    apply hd.hasDerivWithinAt.congr_of_eventuallyEq
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hsEnd)] with u hu hu'
    exact G.affine_eq j hj u ⟨hjs.trans hu,hu'.le⟩
    exact G.affine_eq j hj s ⟨hjs,hsEnd.le⟩

end Oblique.CartesianTrace

end

section

/-!
# Physical speed bounds for an oblique Cartesian ray

The initial direction covers also the case of an empty event log. On every
other segment the outgoing unit tangent and its sampled index determine the
physical momentum. Only these finitely many tangents are tested for obliqueness.
The limiting initial optical-shell identity follows from the cube geometry.
-/

open Set Filter Topology

namespace Oblique
namespace CartesianTrace

variable {n : RaySpace → ℝ} {X P : ℝ → RaySpace} {h T : ℝ} (G : CartesianTrace n X P h T)

/-- Unit launch direction and the sampled-index normalization of momentum. -/
structure Launch where
  tangent : RaySpace
  unit : ‖tangent‖ = 1
  momentum : P 0 = n (G.corner 0) • tangent

theorem launch_shell (L : G.Launch) (hn : 0 ≤ n (G.corner 0)) : ‖P 0‖ = n (G.corner 0) := by
  rw [L.momentum, norm_smul, L.unit, mul_one, Real.norm_eq_abs, abs_of_nonneg hn]

/-- Lower and upper speed bounds and coordinate-wise obliqueness on the entire
ray from physical data at launch and after the finitely many refractions. -/
theorem physicalBounds (L : G.Launch) {m M δ : ℝ} (hm : 0 ≤ m) (hδ : 0 ≤ δ)
    (hn : ∀ j ≤ G.count, m ≤ n (G.corner j) ∧ n (G.corner j) ≤ M)
    (hstart : ∀ i, δ ≤ |L.tangent i|)
    (hout : ∀ j (hj : j < G.count) i, δ ≤ |(G.hit j hj).outgoing i|) :
    ∀ t ∈ Icc 0 T, (m ≤ ‖P t‖ ∧ ‖P t‖ ≤ M) ∧ ∀ i, m*δ ≤ |P t i| := by
  intro t ht
  let j := G.nodeAt t
  have hj : j ≤ G.count := G.nodeAt_le t
  have flight (a : ℕ) (ha : a ≤ G.count) : ∃ u : RaySpace, ‖u‖ = 1 ∧
      P (G.time a) = n (G.corner a) • u ∧ ∀ i, δ ≤ |u i| := by
    cases a with
    | zero => exact ⟨L.tangent, L.unit, G.start ▸ L.momentum, hstart⟩
    | succ k =>
      have hk : k < G.count := by omega
      exact ⟨(G.hit k hk).outgoing, (G.hit k hk).outgoingUnit, G.outgoingMomentum k hk, hout k hk⟩
  obtain ⟨u, hu, hrep, hdir⟩ := flight j hj
  have hP : P t = n (G.corner j) • u :=
    (G.momentum j hj t ⟨G.nodeAt_spec ht.1, ht.2⟩ G.nodeAt_next).trans hrep
  have hn₀ := hm.trans (hn j hj).1
  have hnorm : ‖P t‖ = n (G.corner j) := by
    rw [hP, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_nonneg hn₀]
  refine ⟨hnorm ▸ hn j hj, fun i => ?_⟩
  rw [hP, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hn₀]
  exact mul_le_mul (hn j hj).1 (hdir i) hδ hn₀

/-- The sample at launch is within two grid widths of the physical launch point. -/
theorem launch_sample_dist (hh : 0 ≤ h) : dist (X 0) (G.corner 0) ≤ 2*h := by
  rw [dist_comm]
  apply corner_dist hh
  intro i
  simpa only [G.start] using G.initialCube i

/-- With the same physical launch point and direction, lower-corner sampling
changes the initial momentum by at most two grid widths times the index Lipschitz constant. -/
theorem launch_error (L : G.Launch) {K : NNReal} (hLip : LipschitzWith K n)
    (hh : 0 ≤ h) :
    dist (P 0) (n (X 0) • L.tangent) ≤ 2 * (K : ℝ) * h := by
  have hd := hLip.dist_le_mul (G.corner 0) (X 0)
  have hc : dist (G.corner 0) (X 0) ≤ 2*h := by rw [dist_comm]; exact G.launch_sample_dist hh
  rw [L.momentum, dist_eq_norm, ← sub_smul, norm_smul, L.unit, mul_one, Real.norm_eq_abs, ← Real.dist_eq]
  calc _ ≤ (K : ℝ) * dist (G.corner 0) (X 0) := hd
       _ ≤ (K : ℝ) * (2*h) := mul_le_mul_of_nonneg_left hc K.coe_nonneg
       _ = _ := by ring

/-- Error of the full launch state for a prescribed initial point and a common direction. -/
theorem fixed_launch_bound (L : G.Launch) {x₀ u₀ : RaySpace}
    (hx : X 0 = x₀) (hu : L.tangent = u₀) {K : NNReal} (hLip : LipschitzWith K n)
    (hh : 0 ≤ h) :
    dist (X 0, P 0) (x₀, n x₀ • u₀) ≤ 2*(K : ℝ)*h := by
  subst x₀ u₀
  change max (dist (X 0) (X 0)) _ ≤ _
  rw [dist_self, max_le_iff]
  exact ⟨by positivity, G.launch_error L hLip hh⟩

end CartesianTrace

/-- The optical energy shell at launch survives refinement. Only continuity of the
underlying index at the limiting launch point is required. -/
theorem limiting_launch_shell {n : RaySpace → ℝ} {X P : ℕ → ℝ → RaySpace} {h : ℕ → ℝ} {T : ℝ}
    (G : ∀ k, CartesianTrace n (X k) (P k) (h k) T) (L : ∀ k, (G k).Launch)
    {x₀ p₀ : RaySpace} (hn : ContinuousAt n x₀)
    (hpos : ∀ k, 0 ≤ n ((G k).corner 0)) (hh : ∀ k, 0 ≤ h k)
    (hmesh : Tendsto h atTop (𝓝 0)) (hx : Tendsto (fun k => X k 0) atTop (𝓝 x₀))
    (hp : Tendsto (fun k => P k 0) atTop (𝓝 p₀)) : ‖p₀‖ = n x₀ := by
  have hd : Tendsto (fun k => dist (X k 0) ((G k).corner 0)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun k => (G k).launch_sample_dist (hh k)) (by simpa using hmesh.const_mul 2)
  have hc := hn.tendsto.comp (hx.congr_dist hd)
  have hnorm : (fun k => ‖P k 0‖) = fun k => n ((G k).corner 0) :=
    funext fun k => (G k).launch_shell (L k) (hpos k)
  apply tendsto_nhds_unique hp.norm
  simpa only [hnorm, Function.comp_def] using hc

end Oblique

end

section

/-!
# Stability from the integrated momentum defect

Use Hamilton's parameter, in which position has derivative equal to momentum.
A numerical ray may have discontinuous, right-continuous momentum. We replace
it by the primitive of the force along its actual position only in the
comparison argument. The given defect controls the distance between the
original and reconstructed momenta at every time, including mesh crossings.
-/

open Set Filter Topology MeasureTheory

namespace Oblique

variable {V : Type*} [NormedAddCommGroup V]

def hamiltonField (F : V → V) (w : V × V) : V × V := (w.2, F w.1)

lemma hamilton_lipschitz {K : NNReal} {F : V → V} (hF : LipschitzWith K F) :
    LipschitzWith (max 1 K) (hamiltonField F) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  change max (dist a.2 b.2) (dist (F a.1) (F b.1)) ≤
    ↑(max 1 K) * max (dist a.1 b.1) (dist a.2 b.2)
  have hm : (1:ℝ) ≤ ↑(max 1 K) := by exact_mod_cast (le_max_left 1 K)
  apply max_le
  · calc
      dist a.2 b.2 ≤ max (dist a.1 b.1) (dist a.2 b.2) := le_max_right _ _
      _ ≤ _ := le_mul_of_one_le_left (le_trans dist_nonneg (le_max_left _ _)) hm
  · exact (hF.dist_le_mul _ _).trans
      (mul_le_mul (by exact_mod_cast (le_max_right 1 K)) (le_max_left _ _)
        dist_nonneg (NNReal.coe_nonneg _))

variable [NormedSpace ℝ V] [CompleteSpace V]

/-- The upper bound is uniform on the full interval. Only position needs to
be continuous; at a crossing its right derivative is the outgoing momentum. -/
theorem hamilton_stability {T ε : ℝ} (hT : 0 ≤ T) (hε : 0 ≤ ε)
    {K : NNReal} {F : V → V} (hF : LipschitzWith K F)
    (X P x p : ℝ → V)
    (hX : ContinuousOn X (Icc 0 T))
    (hX' : ∀ t ∈ Ico 0 T, HasDerivWithinAt X (P t) (Ici t) t)
    (res : ∀ t ∈ Icc 0 T, dist (P t) (P 0 + ∫ u in 0..t, F (X u)) ≤ ε)
    (hex : ContinuousOn (fun t => (x t, p t)) (Icc 0 T))
    (hex' : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun u => (x u, p u))
      (p t, F (x t)) (Ici t) t) :
    ∀ t ∈ Icc 0 T, dist (X t, P t) (x t, p t) ≤
      ε + (dist (X 0, P 0) (x 0, p 0) + ε) * Real.exp ((max 1 (K : ℝ)) * T) := by
  let force := IccExtend hT (fun u : Icc 0 T => F (X u))
  have hc : Continuous force := (continuous_IccExtend_iff).2
    (hF.continuous.comp (continuousOn_iff_continuous_domRestrict.1 hX))
  have hval (t : ℝ) (ht : t ∈ Icc 0 T) : force t = F (X t) :=
    IccExtend_of_mem hT _ ht
  let Q (t : ℝ) := P 0 + ∫ u in 0..t, force u
  have hQ (t : ℝ) : HasDerivAt Q (force t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add _
  have hres (t : ℝ) (ht : t ∈ Icc 0 T) : dist (P t) (Q t) ≤ ε := by
    have he : ∫ u in 0..t, force u = ∫ u in 0..t, F (X u) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht.1]
      exact fun u hu => hval u ⟨hu.1, hu.2.trans ht.2⟩
    simpa [Q, he] using res t ht
  let d := dist (X 0, P 0) (x 0, p 0)
  let M : NNReal := max 1 K
  have hM : (1:ℝ) ≤ M := by exact_mod_cast (le_max_left 1 K)
  have bound := dist_le_of_approx_trajectories_ODE (a := 0) (b := T)
    (v := fun _ => hamiltonField F) (K := M)
    (f := fun t => (X t, Q t)) (f' := fun t => (P t, F (X t)))
    (g := fun t => (x t, p t)) (g' := fun t => (p t, F (x t)))
    (δ := d) (εf := ε) (εg := 0)
    (fun _ => hamilton_lipschitz hF)
    (hX.prodMk (continuous_iff_continuousAt.2 (fun t => (hQ t).continuousAt)).continuousOn)
    (fun t ht => (hX' t ht).prodMk ((hval t ⟨ht.1, ht.2.le⟩) ▸ (hQ t).hasDerivWithinAt))
    (fun t ht => by simpa [hamiltonField, Prod.dist_eq] using hres t ⟨ht.1, ht.2.le⟩)
    hex hex' (by simp [hamiltonField]) (by simp [Q, d])
  intro t ht
  have hi := (bound t ht).trans (by
    simpa only [sub_zero, add_zero] using
      (gronwallBound_mono (show 0 ≤ d from dist_nonneg) hε (NNReal.coe_nonneg M) ht.2) :
      gronwallBound d M (ε + 0) (t - 0) ≤ gronwallBound d M ε T)
  have hdist : dist (X t, P t) (X t, Q t) ≤ ε := by
    simpa [Prod.dist_eq] using hres t ht
  have hpos : 0 < (M : ℝ) := by linarith
  have hcoef : ε / M ≤ ε := (div_le_iff₀ hpos).mpr (le_mul_of_one_le_right hε hM)
  have hG : gronwallBound d M ε T ≤ (d + ε) * Real.exp (M * T) := by
    rw [gronwallBound_of_K_ne_0 hpos.ne']
    have aux := mul_le_mul_of_nonneg_right hcoef (Real.exp_nonneg ((M:ℝ) * T))
    nlinarith [div_nonneg hε hpos.le]
  exact (dist_triangle _ (X t, Q t) _).trans
    (by simpa [M, d] using add_le_add hdist (hi.trans hG))

/-- Consistency in integrated momentum and convergence of the initial data give
uniform convergence of position and momentum together in the maximum norm. -/
theorem hamilton_convergence {T : ℝ} (hT : 0 ≤ T)
    {K : NNReal} {F : V → V} (hF : LipschitzWith K F)
    (X P : ℕ → ℝ → V) (x p : ℝ → V) (ε : ℕ → ℝ)
    (hε : ∀ k, 0 ≤ ε k) (limε : Tendsto ε atTop (𝓝 0))
    (hX : ∀ k, ContinuousOn (X k) (Icc 0 T))
    (hX' : ∀ k t, t ∈ Ico 0 T → HasDerivWithinAt (X k) (P k t) (Ici t) t)
    (res : ∀ k t, t ∈ Icc 0 T → dist (P k t) (P k 0 + ∫ u in 0..t, F (X k u)) ≤ ε k)
    (hstart : Tendsto (fun k => dist (X k 0, P k 0) (x 0, p 0)) atTop (𝓝 0))
    (hex : ContinuousOn (fun t => (x t, p t)) (Icc 0 T))
    (hex' : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun u => (x u, p u))
      (p t, F (x t)) (Ici t) t) :
    TendstoUniformlyOn (fun k t => (X k t, P k t)) (fun t => (x t, p t)) atTop (Icc 0 T) := by
  let C := Real.exp ((max 1 (K:ℝ)) * T)
  have he : Tendsto (fun k => ε k + (dist (X k 0, P k 0) (x 0, p 0) + ε k) * C) atTop (𝓝 0) := by
    simpa using limε.add ((hstart.add limε).mul_const C)
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  filter_upwards [(tendsto_order.1 he).2 η hη] with k hk t ht
  rw [dist_comm]
  exact (hamilton_stability hT (hε k) hF (X k) (P k) x p (hX k) (hX' k)
    (res k) hex hex' t ht).trans_lt hk

end Oblique

end

section

/-! Existence on an arbitrary fixed finite interval. Using y = x - t p makes the
auxiliary field globally bounded on the interval, so Picard–Lindelöf applies
on a single ball even for large initial momentum or a long time horizon. -/

open Set
open scoped NNReal

namespace Oblique

theorem exists_hamilton_flow {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {F : V → V} {K : ℝ≥0} (lip : LipschitzWith K F) {B T : ℝ}
    (bound : ∀ x, ‖F x‖ ≤ B) (hT : 0 ≤ T) (x₀ p₀ : V) :
    ∃ x p : ℝ → V, (x 0, p 0) = (x₀,p₀) ∧ ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun s => (x s,p s)) (p t,F (x t)) (Icc 0 T) t := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (bound 0)
  let tt : ℝ≥0 := ⟨T,hT⟩
  let bb : ℝ≥0 := ⟨B,hB⟩
  let L := (1+tt)*bb
  let A := L*tt
  let H := (1+tt)*K*(1+tt)
  let G (t : ℝ) (z : V × V) : V × V :=
    ((-t) • F (z.1+t • z.2), F (z.1+t • z.2))
  let t₀ : Icc 0 T := ⟨0,le_rfl,hT⟩
  have pic : IsPicardLindelof G t₀ (x₀,p₀) A 0 L H := by
    constructor
    · intro t ht
      apply LipschitzWith.lipschitzOnWith
      apply LipschitzWith.of_dist_le_mul
      intro z w
      have harg : dist (z.1+t • z.2) (w.1+t • w.2) ≤ (1+T)*dist z w := by
        have h₁ : dist z.1 w.1 ≤ dist z w := le_max_left _ _
        have h₂ : dist z.2 w.2 ≤ dist z w := le_max_right _ _
        calc
          _ ≤ dist z.1 w.1 + dist (t • z.2) (t • w.2) := dist_add_add_le _ _ _ _
          _ ≤ _ := by
            rw [dist_eq_norm (t • _), ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1,
              ← dist_eq_norm]
            nlinarith [mul_le_mul_of_nonneg_left h₂ ht.1, mul_le_mul_of_nonneg_right ht.2 (dist_nonneg (x:=z) (y:=w))]
      have hf := (lip.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left harg K.2)
      change max (dist ((-t) • _) ((-t) • _)) (dist _ _) ≤ _
      rw [dist_eq_norm ((-t) • _), ← smul_sub, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg ht.1, ← dist_eq_norm]
      have hb : 0 ≤ (K:ℝ) * ((1+T)*dist z w) := by positivity
      change _ ≤ ((1+T)*(K:ℝ)*(1+T))*dist z w
      apply max_le
      · nlinarith only [mul_le_mul_of_nonneg_left hf ht.1,
          mul_le_mul_of_nonneg_right (show t ≤ 1+T by linarith [ht.2]) hb]
      · nlinarith only [hf, mul_nonneg hT hb]
    · intro z _
      have hf : Continuous F := lip.continuous
      exact Continuous.continuousOn (by dsimp [G]; fun_prop)
    · intro t ht z _
      change max ‖(-t) • F _‖ ‖F _‖ ≤ (1+T)*B
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht.1]
      have hb := bound (z.1+t • z.2)
      apply max_le
      · nlinarith [mul_le_mul_of_nonneg_left hb ht.1, mul_le_mul_of_nonneg_right ht.2 hB]
      · nlinarith [mul_nonneg hT hB]
    · change (L:ℝ)*max (T-0) (0-0) ≤ (A:ℝ)-(0:ℝ)
      simp only [sub_zero, sub_self, max_eq_left hT]
      exact le_rfl
  obtain ⟨u,hu0,hu⟩ := pic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  change u 0 = _ at hu0
  let p (t : ℝ) := (u t).2
  let x (t : ℝ) := (u t).1+t • p t
  refine ⟨x,p,by simp [x,p,hu0], fun t ht => ?_⟩
  have hy := (ContinuousLinearMap.fst ℝ V V).hasFDerivAt.comp_hasDerivWithinAt t (hu t ht)
  have hp := (ContinuousLinearMap.snd ℝ V V).hasFDerivAt.comp_hasDerivWithinAt t (hu t ht)
  change HasDerivWithinAt (fun s => (u s).1) ((-t) • F (x t)) (Icc 0 T) t at hy
  change HasDerivWithinAt p (F (x t)) (Icc 0 T) t at hp
  have hx := hy.add ((hasDerivWithinAt_id t _).smul hp)
  change HasDerivWithinAt x ((-t) • F (x t) + (t • F (x t) + (1:ℝ) • p t)) _ _ at hx
  rw [neg_smul, one_smul, neg_add_cancel_left] at hx
  exact hx.prodMk hp

end Oblique

end

section

open Set Filter Topology MeasureTheory
open scoped NNReal Interval

namespace Oblique

structure SampledField (n : RaySpace → ℝ) (F : RaySpace → RaySpace) (K : ℝ≥0) (B : ℝ) : Prop where
  derivative : AxisDerivative (fun x => (n x)^2) F
  lip : LipschitzWith K F
  bounded : ∀ x, ‖F x‖ ≤ B

/-- A Hamilton-time ray with oblique, ordinary face crossings. -/
structure MeshTrace (n : RaySpace → ℝ) (X P : ℝ → RaySpace) (h T c M : ℝ) : Prop where
  continuous : ContinuousOn X (Icc 0 T)
  velocity : ∀ s ∈ Ico 0 T, HasDerivWithinAt X (P s) (Ici s) s
  speed : ∀ s ∈ Icc 0 T, ‖P s‖ ≤ M
  oblique : ∀ s ∈ Icc 0 T, ∀ i : Fin 3, c ≤ |P s i|
  events : ∀ s ∈ Icc 0 T, ∀ i : Fin 3, Nonempty (AxisLog n X P i h s)

noncomputable def gridCoeff (K B c M T : ℝ) : ℝ :=
  2 * (ObliqueSum.slabCoeff (6*K) B c M (K*M) * T +
       ObliqueSum.jumpCoeff (6*K) B c + 2*(B/c))

private theorem hit_error {n : RaySpace → ℝ} {F : RaySpace → RaySpace} {K : ℝ≥0} {B : ℝ}
    (f : SampledField n F K B) {i : Fin 3} {h : ℝ} {x : RaySpace} {v w : ℝ}
    (hh : 0 ≤ h) (H : CubicHit n i h x v w) :
    |w^2-v^2-2*H.displacement*F x i| ≤ 6*(K:ℝ)*h^2 := by
  have he := axis_snell_estimate f.derivative f.lip H.corner x i H.displacement (2*h)
    (corner_dist hh H.closedCube) H.incoming H.outgoing _ _ H.incomingUnit H.outgoingUnit
    H.snell rfl rfl
  rw [H.width, H.before, H.after] at he
  nlinarith only [he]

private theorem impulse_bound {F : RaySpace → RaySpace} {X : ℝ → RaySpace} {B a b : ℝ}
    (hc : Continuous F) {T : ℝ} (hx : ContinuousOn X (Icc 0 T)) (hf : ∀ x, ‖F x‖ ≤ B)
    (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hab : a ≤ b) (i : Fin 3) :
    |forcePrimitive F X b i - forcePrimitive F X a i| ≤ B*(b-a) := by
  rw [force_increment hc hx ha hb]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=b)
    (f := fun u => F (X u) i) (C:=B) (fun u _ => (PiLp.norm_apply_le _ i).trans (hf (X u)))
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using hi

private theorem duration_of_width {h c v dt : ℝ} (hc : 0 < c) (hv : c ≤ |v|)
    (hdt : 0 ≤ dt) (hw : |v*dt| ≤ h) : dt ≤ h/c := by
  rw [le_div_iff₀ hc, mul_comm]
  rw [abs_mul, abs_of_nonneg hdt] at hw
  exact (mul_le_mul_of_nonneg_right hv hdt).trans hw

theorem momentum_residual {n : RaySpace → ℝ} {F : RaySpace → RaySpace} {K : ℝ≥0}
    {X P : ℝ → RaySpace} {B c M T h : ℝ} (field : SampledField n F K B)
    (trace : MeshTrace n X P h T c M) (hh : 0 < h) (h1 : h ≤ 1)
    (hc : 0 < c) (hM : 0 ≤ M) (hT : 0 ≤ T) :
    ∀ t ∈ Icc 0 T, dist (P t) (P 0 + ∫ u in 0..t, F (X u)) ≤ gridCoeff K B c M T * h := by
  let A := 6*(K:ℝ)
  let D := (K:ℝ)*M
  let J := ObliqueSum.jumpCoeff A B c
  let C := ObliqueSum.slabCoeff A B c M D
  let E := J + B/c
  let Q := forcePrimitive F X
  have hB : 0 ≤ B := (norm_nonneg _).trans (field.bounded 0)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hJ : 0 ≤ J := by dsimp [J, ObliqueSum.jumpCoeff]; positivity
  have hC : 0 ≤ C := by dsimp [C, ObliqueSum.slabCoeff]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have forceBound (x : RaySpace) (i : Fin 3) : |F x i| ≤ B := by
    exact (Real.norm_eq_abs _).symm.trans_le ((PiLp.norm_apply_le _ i).trans (field.bounded x))
  intro t ht
  have component (i : Fin 3) : |P t i - (P 0 i + Q t i)| ≤ (C*T+E+B/c)*h := by
    obtain ⟨L⟩ := trace.events t ht i
    let v (j : ℕ) := P (L.time j) i
    let r (j : ℕ) := v j - Q (L.time j) i
    have ts (j : ℕ) (hj : j ≤ L.count) : L.time j ∈ Icc 0 T :=
      ⟨L.start ▸ L.ordered (Nat.zero_le j), (L.ordered hj).trans (L.last_le.trans ht.2)⟩
    have step (j : ℕ) (hj : j < L.count) :
        |r (j+1)-r j| ≤ C*h*(L.time (j+1)-L.time j)+(if j=0 then E*h else 0) := by
      let a := L.time j
      let b := L.time (j+1)
      let dt := b-a
      let I := Q b i - Q a i
      have ha := ts j hj.le
      have hb := ts (j+1) hj
      have hab : a ≤ b := L.ordered (Nat.le_succ j)
      have hdt : 0 ≤ dt := sub_nonneg.mpr hab
      let H := L.hit j hj
      have hs := hit_error field hh.le H
      have hv := trace.oblique a ha i
      have hw := trace.oblique b hb i
      have hden := ObliqueSum.oriented_sum_lower hc hv hw H.transmitted
      have hf := forceBound (X b) i
      have heq : r (j+1)-r j = (v (j+1)-v j)-I := by dsimp [r,I,a,b]; ring
      rw [heq]
      by_cases hj0 : j=0
      · rw [if_pos hj0]
        have hjump := ObliqueSum.face_impulse hh.le h1 hc hA hden H.width hf hs
        have hwidth : |v j * dt| ≤ h := by
          change |P (L.time j) i * (L.time (j+1)-L.time j)| ≤ h
          rw [← L.travel j hj]
          subst j
          exact L.first hj
        have htime := duration_of_width hc hv hdt hwidth
        have hI := impulse_bound field.lip.continuous trace.continuous field.bounded ha hb hab i
        have habs : |I| ≤ (B/c)*h := by
          calc |I| ≤ B*dt := hI
               _ ≤ B*(h/c) := mul_le_mul_of_nonneg_left htime hB
               _ = _ := by ring
        have hhC : 0 ≤ C*h*dt := by positivity
        calc
          _ ≤ |v (j+1)-v j|+|I| := abs_sub _ _
          _ ≤ J*h+(B/c)*h := add_le_add hjump habs
          _ ≤ _ := by dsimp [E]; linarith only [hhC]
      · rw [if_neg hj0, add_zero]
        have he : H.displacement = v j * dt := (L.full j hj hj0).symm.trans (L.travel j hj)
        have htravel : |v j| * dt = h := by rw [← abs_of_nonneg hdt, ← abs_mul, ← he, H.width]
        have hquadr : |I - F (X b) i * dt| ≤ D*dt^2 := by
          change |forcePrimitive F X b i - forcePrimitive F X a i - F (X b) i * (b-a)| ≤ _
          rw [force_increment field.lip.continuous trace.continuous ha hb]
          apply quadrature_at_right (g:= fun u => F (X u) i)
            ((EuclideanSpace.proj i : RaySpace →L[ℝ] ℝ).continuous.comp_continuousOn
              ((field.lip.continuous.comp_continuousOn trace.continuous).mono (Icc_subset_Icc ha.1 hb.2))) hab
          intro u hu
          have hm := trace_move trace.continuous trace.velocity trace.speed
            (ha.1.trans hu.1) hu.2 hb.2
          have hz : dist (X u) (X b) ≤ M*(b-a) := by
            rw [dist_comm]
            exact hm.trans (mul_le_mul_of_nonneg_left (by linarith [hu.1]) hM)
          exact ((component_dist _ _ i).trans (field.lip.dist_le_mul _ _)).trans
            ((mul_le_mul_of_nonneg_left hz K.2).trans_eq (by dsimp [D]; ring))
        have hvP : |v j| ≤ M :=
          (Real.norm_eq_abs _).symm.trans_le ((PiLp.norm_apply_le _ i).trans (trace.speed a ha))
        rw [he] at hs
        exact ObliqueSum.fullSlab hh.le h1 hc hA hD hdt hv hvP hden htravel hf hs hquadr
    have htelescope := ObliqueSum.telescoped L.count r L.time (mul_nonneg hE hh.le) step
    let last := L.time L.count
    have ht0 : 0 ≤ t-last := sub_nonneg.mpr L.last_le
    have htw := L.tailWidth
    rw [L.tailTravel] at htw
    have htd := duration_of_width hc (trace.oblique last (ts _ le_rfl) i) ht0 htw
    have htail : |Q t i - Q last i| ≤ (B/c)*h := by
      calc
        _ ≤ B*(t-last) := impulse_bound field.lip.continuous trace.continuous field.bounded (ts _ le_rfl) ht L.last_le i
        _ ≤ B*(h/c) := mul_le_mul_of_nonneg_left htd hB
        _ = _ := by ring
    have hz : Q 0 i = 0 := by simp [Q,forcePrimitive]
    have hfinal : P t i - (P 0 i + Q t i) = (r L.count-r 0) - (Q t i-Q last i) := by
      dsimp only [r,v,last]
      rw [L.start, hz, L.tailMomentum]
      ring
    rw [hfinal]
    have htime : L.time L.count-L.time 0 ≤ T := by rw [L.start, sub_zero]; exact (ts _ le_rfl).2
    calc
      _ ≤ |r L.count-r 0| + |Q t i-Q last i| := abs_sub _ _
      _ ≤ (C*h*(L.time L.count-L.time 0)+E*h) + (B/c)*h := add_le_add htelescope htail
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left htime (mul_nonneg hC hh.le)]
  have hnorm := norm_le_three_coordinates (P t-(P 0+Q t)) (b:=(C*T+E+B/c)*h)
    (by positivity) (by simpa only [PiLp.sub_apply, PiLp.add_apply] using component)
  rw [dist_eq_norm]
  change ‖P t-(P 0+Q t)‖ ≤ _
  apply hnorm.trans_eq
  dsimp [gridCoeff,C,E,J,A,D]
  ring

end Oblique

end

section

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace Oblique

theorem gridCoeff_nonneg {K B c M T : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B) (hc : 0 < c)
    (hM : 0 ≤ M) (hT : 0 ≤ T) : 0 ≤ gridCoeff K B c M T := by
  unfold gridCoeff ObliqueSum.slabCoeff ObliqueSum.jumpCoeff
  positivity

theorem CartesianTrace.meshTrace {n : RaySpace → ℝ} {X P : ℝ → RaySpace} {h T M c : ℝ}
    (G : CartesianTrace n X P h T) (hspd : ∀ s ∈ Icc 0 T, ‖P s‖ ≤ M)
    (hob : ∀ s ∈ Icc 0 T, ∀ i : Fin 3, c ≤ |P s i|) : MeshTrace n X P h T c M := by
  obtain ⟨hX,hder,_⟩ := G.regularity
  exact ⟨hX,hder,hspd,hob,fun t ht i => (G.axisTraversal i).truncate ht⟩

/-- A uniform, finite-grid bound in the maximum of position and momentum
Euclidean errors. It includes the grid-dependent initial error. -/
theorem cartesian_phase_error {n : RaySpace → ℝ} {F : RaySpace → RaySpace} {K : ℝ≥0}
    {B c M T h : ℝ} (field : SampledField n F K B) (hh : 0 < h) (h1 : h ≤ 1)
    (hc : 0 < c) (hM : 0 ≤ M) (hT : 0 ≤ T)
    {X P x p : ℝ → RaySpace} (G : CartesianTrace n X P h T)
    (hspd : ∀ s ∈ Icc 0 T, ‖P s‖ ≤ M) (hob : ∀ s ∈ Icc 0 T, ∀ i : Fin 3, c ≤ |P s i|)
    (exactFlow : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => (x s,p s)) (p t,F (x t)) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, dist (X t,P t) (x t,p t) ≤ gridCoeff K B c M T*h +
      (dist (X 0,P 0) (x 0,p 0) + gridCoeff K B c M T*h)*Real.exp (max 1 (K:ℝ)*T) := by
  let trace := G.meshTrace hspd hob
  have hB := (norm_nonneg _).trans (field.bounded 0)
  have herr := momentum_residual field trace hh h1 hc hM hT
  exact hamilton_stability hT (mul_nonneg (gridCoeff_nonneg K.2 hB hc hM hT) hh.le)
    field.lip X P x p trace.continuous trace.velocity herr
    (fun t ht => (exactFlow t ht).continuousWithinAt)
    (fun t ht => (exactFlow t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))

/-- On each fixed interval the cubic traces converge to a Hamilton solution
constructed from their limiting initial data. All error and compactness
conditions on impulses have been derived from the chronological face logs. -/
theorem cartesian_phase_convergence {n : RaySpace → ℝ} {F : RaySpace → RaySpace} {K : ℝ≥0}
    {B c M T : ℝ} (field : SampledField n F K B) (hc : 0 < c) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (h : ℕ → ℝ) (hh : ∀ k, 0 < h k) (h1 : ∀ k, h k ≤ 1) (hlim : Tendsto h atTop (𝓝 0))
    (X P : ℕ → ℝ → RaySpace) (G : ∀ k, CartesianTrace n (X k) (P k) (h k) T)
    (hspd : ∀ k s, s ∈ Icc 0 T → ‖P k s‖ ≤ M)
    (hob : ∀ k s, s ∈ Icc 0 T → ∀ i : Fin 3, c ≤ |P k s i|)
    (x₀ p₀ : RaySpace) (hstart : Tendsto (fun k => (X k 0,P k 0)) atTop (𝓝 (x₀,p₀))) :
    ∃ x p : ℝ → RaySpace, (x 0,p 0) = (x₀,p₀) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => (x s,p s)) (p t,F (x t)) (Icc 0 T) t) ∧
      TendstoUniformlyOn (fun k t => (X k t,P k t)) (fun t => (x t,p t)) atTop (Icc 0 T) := by
  obtain ⟨x,p,init,sol⟩ := exists_hamilton_flow field.lip field.bounded hT x₀ p₀
  refine ⟨x,p,init,sol,?_⟩
  let C := gridCoeff K B c M T
  have hC : 0 ≤ C := gridCoeff_nonneg K.2 ((norm_nonneg _).trans (field.bounded 0)) hc hM hT
  have he : Tendsto (fun k => C*h k) atTop (𝓝 0) := by simpa using hlim.const_mul C
  have hstart' : Tendsto (fun k => dist (X k 0,P k 0) (x 0,p 0)) atTop (𝓝 0) := by
    rw [init]
    simpa using hstart.dist (tendsto_const_nhds (x := (x₀,p₀)))
  let tr (k : ℕ) := (G k).meshTrace (hspd k) (hob k)
  exact hamilton_convergence hT field.lip X P x p _ (fun k => mul_nonneg hC (hh k).le) he
    (fun k => (tr k).continuous) (fun k => (tr k).velocity)
    (fun k => momentum_residual field (tr k) (hh k) (h1 k) hc hM hT) hstart'
    (fun t ht => (sol t ht).continuousWithinAt)
    (fun t ht => (sol t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))

end Oblique

end

section

/-!
# Reparametrization of Hamilton trajectories by common arclength

The discrete speed can jump at mesh faces. Its integral defines the discrete
arclength clock. Uniform control of both Hamilton variables controls the
clock error, and a positive lower bound for the limiting speed controls the
inverse time error. For the smooth optical Hamiltonian, conservation of energy
then identifies momentum with the index times the arclength tangent.
-/

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace Oblique

variable {V : Type*} [NormedAddCommGroup V]

noncomputable def arcClock (p : ℝ → V) (t : ℝ) : ℝ := ∫ u in 0..t, ‖p u‖

lemma clock_integrable_subinterval {p : ℝ → V} {T a b : ℝ} (ha : a ∈ Icc 0 T)
    (hb : b ∈ Icc 0 T) (hp : IntervalIntegrable (fun u => ‖p u‖) volume 0 T) :
    IntervalIntegrable (fun u => ‖p u‖) volume a b := by
  apply hp.mono_set
  rw [uIcc_of_le (ha.1.trans ha.2)]
  exact uIcc_subset_Icc ha hb

lemma arcClock_error {P p : ℝ → V} {T ε t : ℝ} (ht : t ∈ Icc 0 T) (hε : 0 ≤ ε)
    (hP : IntervalIntegrable (fun u => ‖P u‖) volume 0 T)
    (hp : IntervalIntegrable (fun u => ‖p u‖) volume 0 T)
    (he : ∀ u ∈ Icc 0 T, dist (P u) (p u) ≤ ε) :
    |arcClock P t - arcClock p t| ≤ ε * T := by
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  rw [arcClock, arcClock, ← intervalIntegral.integral_sub
    (clock_integrable_subinterval h0 ht hP) (clock_integrable_subinterval h0 ht hp)]
  rw [← Real.norm_eq_abs]
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε) _)
  · simp [abs_of_nonneg ht.1, mul_le_mul_of_nonneg_left ht.2 hε]
  · intro u hu
    rw [uIoc_of_le ht.1] at hu
    simpa [Real.norm_eq_abs] using (abs_norm_sub_norm_le (P u) (p u)).trans
      (by simpa [dist_eq_norm] using he u ⟨hu.1.le, hu.2.trans ht.2⟩)

lemma arcClock_lower {p : ℝ → V} {T c a b : ℝ}
    (hp : IntervalIntegrable (fun u => ‖p u‖) volume 0 T)
    (hspd : ∀ t ∈ Icc 0 T, c ≤ ‖p t‖) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
    c * |a-b| ≤ |arcClock p a - arcClock p b| := by
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, ha.1.trans ha.2⟩
  have lower (u v : ℝ) (hu : u ∈ Icc 0 T) (hv : v ∈ Icc 0 T) (huv : u ≤ v) :
      c * (v-u) ≤ arcClock p v - arcClock p u := by
    rw [arcClock, arcClock, intervalIntegral.integral_interval_sub_left
      (clock_integrable_subinterval h0 hv hp) (clock_integrable_subinterval h0 hu hp)]
    simpa [mul_comm] using (intervalIntegral.integral_mono_on huv
      (intervalIntegrable_const (c := c)) (clock_integrable_subinterval hu hv hp)
      fun x hx => hspd x ⟨hu.1.trans hx.1, hx.2.trans hv.2⟩)
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (lower b a hb ha h).trans (le_abs_self _)
  · rw [abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm (arcClock p a)]
    exact (lower a b ha hb h).trans (le_abs_self _)

/-- Every length up to the speed lower bound times the duration is attained once. -/
theorem exists_unique_arcTime {p : ℝ → V} {T c s : ℝ} (hT : 0 ≤ T) (hc : 0 < c)
    (hp : IntervalIntegrable (fun t => ‖p t‖) volume 0 T)
    (hspd : ∀ t ∈ Icc 0 T, c ≤ ‖p t‖) (hs : s ∈ Icc 0 (c*T)) :
    ∃! t, t ∈ Icc 0 T ∧ arcClock p t = s := by
  have hc0 : ContinuousOn (arcClock p) (Icc 0 T) := by
    change ContinuousOn (fun t => ∫ u in 0..t, ‖p u‖) (Icc 0 T)
    simpa only [uIcc_of_le hT] using
      (intervalIntegral.continuousOn_primitive_interval' hp (left_mem_uIcc : 0 ∈ uIcc (0:ℝ) T))
  have hupper : c*T ≤ arcClock p T := by
    simpa [arcClock, mul_comm] using intervalIntegral.integral_mono_on hT
      (intervalIntegrable_const (c := c)) hp hspd
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hT hc0
    (show s ∈ Icc (arcClock p 0) (arcClock p T) from
      ⟨by simpa [arcClock] using hs.1, hs.2.trans hupper⟩)
  refine ⟨t, ⟨ht,he⟩, ?_⟩
  rintro u ⟨hu,heu⟩
  have hlow := arcClock_lower hp hspd hu ht
  rw [he, heu, sub_self, abs_zero] at hlow
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
    (nonpos_of_mul_nonpos_right hlow hc) (abs_nonneg _)))

/-- The values `a` and `b` are the two inverse-clock times for the same length.
The statement applies to any such values at the endpoints as well. -/
theorem arclength_stability {T ε c : ℝ} {A : NNReal}
    (X P x p : ℝ → V) (hc : 0 < c) (hε : 0 ≤ ε)
    (hP : IntervalIntegrable (fun u => ‖P u‖) volume 0 T)
    (hp : IntervalIntegrable (fun u => ‖p u‖) volume 0 T)
    (hspd : ∀ t ∈ Icc 0 T, c ≤ ‖p t‖)
    (hlip : LipschitzOnWith A (fun t => (x t, p t)) (Icc 0 T))
    (he : ∀ u ∈ Icc 0 T, dist (X u, P u) (x u, p u) ≤ ε)
    (a b : ℝ) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hab : arcClock P a = arcClock p b) :
    |a-b| ≤ ε * T / c ∧ dist (X a, P a) (x b, p b) ≤ ε * (1 + A*T/c) := by
  have h1 := arcClock_lower hp hspd ha hb
  have h2 := arcClock_error ha hε hP hp (fun u hu => (le_max_right _ _).trans (he u hu))
  rw [← hab, abs_sub_comm (arcClock p a)] at h1
  have htime : |a-b| ≤ ε * T / c := (le_div_iff₀ hc).mpr (by linarith)
  refine ⟨htime, (dist_triangle _ (x a,p a) _).trans ?_⟩
  have hst := hlip.dist_le_mul a ha b hb
  rw [Real.dist_eq] at hst
  calc
    _ ≤ ε + (A:ℝ) * (ε*T/c) := add_le_add (he a ha)
      (hst.trans (mul_le_mul_of_nonneg_left htime A.coe_nonneg))
    _ = _ := by ring

/-- Uniform convergence at common arclengths. The inverse clocks are required
only on `J`, a common interval of length values covered by every ray. -/
theorem arclength_convergence {T c : ℝ} {A : NNReal} {J : Set ℝ}
    (X P : ℕ → ℝ → V) (x p : ℝ → V) (τh : ℕ → ℝ → ℝ) (τ : ℝ → ℝ)
    (hc : 0 < c) (hp : IntervalIntegrable (fun u => ‖p u‖) volume 0 T)
    (hP : ∀ k, IntervalIntegrable (fun u => ‖P k u‖) volume 0 T)
    (hspd : ∀ t ∈ Icc 0 T, c ≤ ‖p t‖)
    (hlip : LipschitzOnWith A (fun t => (x t, p t)) (Icc 0 T))
    (he : TendstoUniformlyOn (fun k t => (X k t, P k t)) (fun t => (x t, p t)) atTop (Icc 0 T))
    (hτh : ∀ k s, s ∈ J → τh k s ∈ Icc 0 T ∧ arcClock (P k) (τh k s) = s)
    (hτ : ∀ s ∈ J, τ s ∈ Icc 0 T ∧ arcClock p (τ s) = s) :
    TendstoUniformlyOn (fun k s => (X k (τh k s), P k (τh k s)))
      (fun s => (x (τ s), p (τ s))) atTop J := by
  rw [Metric.tendstoUniformlyOn_iff] at he ⊢
  intro e hepos
  by_cases hT : 0 ≤ T
  · let M : ℝ := 1 + A*T/c
    have hM : 0 < M := by dsimp [M]; positivity
    filter_upwards [he (e/(2*M)) (by positivity)] with k hk s hs
    have h := (arclength_stability (X k) (P k) x p hc (show 0 ≤ e/(2*M) by positivity)
      (hP k) hp hspd hlip (fun u hu => by simpa only [dist_comm (X k u, P k u)] using (hk u hu).le)
      (τh k s) (τ s) (hτh k s hs).1 (hτ s hs).1
      ((hτh k s hs).2.trans (hτ s hs).2.symm)).2
    rw [dist_comm]
    apply h.trans_lt
    change e/(2*M)*M < e
    field_simp
    linarith
  · exact Eventually.of_forall fun _ s hs => False.elim (hT ((hτ s hs).1.1.trans (hτ s hs).1.2))

section OpticalEnergy

variable [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Conservation of `‖p‖² − n(x)²` on a finite Hamilton trajectory. -/
theorem optical_energy {n : V → ℝ} (hn : Differentiable ℝ n)
    (x p : ℝ → V) {T : ℝ}
    (hx : ∀ t ∈ Icc 0 T, HasDerivAt x (p t) t)
    (hp : ∀ t ∈ Icc 0 T, HasDerivAt p (n (x t) • gradient n (x t)) t)
    (hinit : ‖p 0‖ = n (x 0)) (npos : ∀ t ∈ Icc 0 T, 0 ≤ n (x t)) :
    ∀ t ∈ Icc 0 T, ‖p t‖ = n (x t) := by
  let E (t : ℝ) := ‖p t‖^2 - n (x t)^2
  have hE (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt E 0 t := by
    have hn' := (hn (x t)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t (hx t ht)
    convert ((hp t ht).norm_sq.sub (hn'.pow 2)) using 1 <;> try rfl
    simp [real_inner_smul_right]
    ring
  intro t ht
  rcases ht.1.eq_or_lt with h | h
  · simpa [← h] using hinit
  obtain ⟨z, _, hz⟩ := exists_hasDerivAt_eq_slope E (fun _ => 0) h
    (fun u hu => (hE u ⟨hu.1, hu.2.trans ht.2⟩).continuousAt.continuousWithinAt)
    (fun u hu => hE u ⟨hu.1.le, hu.2.le.trans ht.2⟩)
  have hzero : E 0 = 0 := by simp [E, hinit]
  rw [hzero, sub_zero, sub_zero, eq_div_iff h.ne'] at hz
  dsimp [E] at hz
  nlinarith [norm_nonneg (p t), npos t ht]

/-- The derivative of the inverse clock is obtained from the clock identity.
The resulting curve has unit arclength speed and satisfies the optical ray
equation at every interior point of its arclength interval. -/
theorem hamilton_to_ray_equation {n : V → ℝ} (x p : ℝ → V) (τ : ℝ → ℝ) {J : Set ℝ}
    (hJ : IsOpen J) (hτ : ContinuousOn τ J)
    (hpcont : Continuous p)
    (hinv : ∀ s ∈ J, arcClock p (τ s) = s)
    (hx : ∀ s ∈ J, HasDerivAt x (p (τ s)) (τ s))
    (hp : ∀ s ∈ J, HasDerivAt p (n (x (τ s)) • gradient n (x (τ s))) (τ s))
    (henergy : ∀ s ∈ J, ‖p (τ s)‖ = n (x (τ s)))
    (npos : ∀ s ∈ J, 0 < n (x (τ s))) :
    ∀ s ∈ J, ‖deriv (x ∘ τ) s‖ = 1 ∧ HasDerivAt
      (fun u => n ((x ∘ τ) u) • deriv (x ∘ τ) u) (gradient n ((x ∘ τ) s)) s := by
  have hinvd (s : ℝ) (hs : s ∈ J) : HasDerivAt τ (n (x (τ s)))⁻¹ s := by
    have hc : HasDerivAt (arcClock p) (‖p (τ s)‖) (τ s) :=
      intervalIntegral.integral_hasDerivAt_right (hpcont.norm.intervalIntegrable _ _)
        hpcont.norm.aestronglyMeasurable.stronglyMeasurableAtFilter hpcont.norm.continuousAt
    rw [henergy s hs] at hc
    exact hc.of_local_left_inverse ((hτ s hs).continuousAt (hJ.mem_nhds hs)) (npos s hs).ne'
      (Filter.mem_of_superset (hJ.mem_nhds hs) fun u hu => hinv u hu)
  have hvel (s : ℝ) (hs : s ∈ J) : deriv (x ∘ τ) s = (n (x (τ s)))⁻¹ • p (τ s) :=
    ((hx s hs).scomp s (hinvd s hs)).deriv
  intro s hs
  constructor
  · rw [hvel s hs, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (npos s hs)), henergy s hs,
      inv_mul_cancel₀ (npos s hs).ne']
  · have hd := (hp s hs).scomp s (hinvd s hs)
    simp only [smul_smul, inv_mul_cancel₀ (npos s hs).ne', one_smul] at hd
    apply hd.congr_of_eventuallyEq
    filter_upwards [hJ.mem_nhds hs] with u hu
    simp [Function.comp_apply, hvel u hu, smul_smul, (npos u hu).ne']

end OpticalEnergy

end Oblique

end

section

/-!
# The optical limit on the closed Hamilton interval

The inverse arclength time is the unique preimage inside the computed time
interval. All continuity and inverse differentiability used for the limiting
ray follow on that interval, irrespective of the trajectory outside it.
-/

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace Oblique

variable {V : Type*} [NormedAddCommGroup V]

/-- The inverse time inside the chosen interval wherever a preimage exists. -/
noncomputable def arcInverse (p : ℝ → V) (T s : ℝ) : ℝ := by
  classical
  exact if h : ∃ t, t ∈ Icc 0 T ∧ arcClock p t = s then h.choose else 0

lemma arcInverse_spec {p : ℝ → V} {T c s : ℝ} (hT : 0 ≤ T) (hc : 0 < c)
    (hp : IntervalIntegrable (fun t => ‖p t‖) volume 0 T)
    (hspd : ∀ t ∈ Icc 0 T, c ≤ ‖p t‖) (hs : s ∈ Icc 0 (c*T)) :
    arcInverse p T s ∈ Icc 0 T ∧ arcClock p (arcInverse p T s) = s := by
  have h := (exists_unique_arcTime hT hc hp hspd hs).exists
  unfold arcInverse
  split
  next he => exact he.choose_spec
  next he => exact False.elim (he h)

lemma arcInverse_lipschitz {p : ℝ → V} {T c : ℝ} (hT : 0 ≤ T) (hc : 0 < c)
    (hp : IntervalIntegrable (fun t => ‖p t‖) volume 0 T)
    (hspd : ∀ t ∈ Icc 0 T, c ≤ ‖p t‖) :
    LipschitzOnWith (Real.toNNReal c⁻¹) (arcInverse p T) (Icc 0 (c*T)) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  obtain ⟨htu, heu⟩ := arcInverse_spec hT hc hp hspd hu
  obtain ⟨htv, hev⟩ := arcInverse_spec hT hc hp hspd hv
  have h := arcClock_lower hp hspd htu htv
  rw [heu, hev] at h
  simp only [Real.dist_eq, Real.coe_toNNReal _ (inv_nonneg.mpr hc.le), ← div_eq_inv_mul]
  exact (le_div_iff₀ hc).mpr (by linarith)

lemma arcInverse_interior {p : ℝ → V} {T c s : ℝ} (hT : 0 ≤ T) (hc : 0 < c)
    (hp : IntervalIntegrable (fun t => ‖p t‖) volume 0 T)
    (hspd : ∀ t ∈ Icc 0 T, c ≤ ‖p t‖) (hs : s ∈ Ioo 0 (c*T)) :
    arcInverse p T s ∈ Ioo 0 T := by
  obtain ⟨ht, he⟩ := arcInverse_spec hT hc hp hspd (Ioo_subset_Icc_self hs)
  have hupper : c*T ≤ arcClock p T := by
    simpa [arcClock, mul_comm] using intervalIntegral.integral_mono_on hT
      (intervalIntegrable_const (c := c)) hp hspd
  constructor
  · apply lt_of_le_of_ne ht.1
    intro h
    rw [← h] at he
    simp [arcClock] at he
    linarith [hs.1]
  · apply lt_of_le_of_ne ht.2
    intro h
    rw [h] at he
    linarith [hs.2]

/-- Canonical inverse clocks turn uniform Hamilton convergence into uniform
arclength convergence. Compactness provides the exact trajectory's modulus of
continuity, so this qualitative theorem does not require a Lipschitz bound on
the exact trajectory. -/
theorem canonical_arc_convergence {T c : ℝ} (hT : 0 ≤ T) (hc : 0 < c)
    (X P : ℕ → ℝ → V) (x p : ℝ → V)
    (hp : IntervalIntegrable (fun u => ‖p u‖) volume 0 T)
    (hP : ∀ k, IntervalIntegrable (fun u => ‖P k u‖) volume 0 T)
    (hspd : ∀ t ∈ Icc 0 T, c ≤ ‖p t‖)
    (hspdk : ∀ k t, t ∈ Icc 0 T → c ≤ ‖P k t‖)
    (hcont : ContinuousOn (fun t => (x t,p t)) (Icc 0 T))
    (he : TendstoUniformlyOn (fun k t => (X k t, P k t)) (fun t => (x t, p t)) atTop (Icc 0 T)) :
    TendstoUniformlyOn (fun k s => (X k (arcInverse (P k) T s), P k (arcInverse (P k) T s)))
      (fun s => (x (arcInverse p T s), p (arcInverse p T s))) atTop (Icc 0 (c*T)) := by
  rw [Metric.tendstoUniformlyOn_iff] at he ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδval⟩ := (Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hcont)) (ε / 2) (by linarith)
  let e := min (ε/2) (δ*c/(2*(T+1)))
  have hepos : 0 < e := by dsimp [e]; positivity
  filter_upwards [he e hepos] with k hk s hs
  let a := arcInverse (P k) T s
  let b := arcInverse p T s
  obtain ⟨ha, hea⟩ := arcInverse_spec hT hc (hP k) (hspdk k) hs
  obtain ⟨hb, heb⟩ := arcInverse_spec hT hc hp hspd hs
  have ht := arcClock_lower hp hspd ha hb
  change c*|a-b| ≤ |arcClock p a - arcClock p b| at ht
  have heq : arcClock p b = arcClock (P k) a := heb.trans hea.symm
  rw [heq, abs_sub_comm (arcClock p a)] at ht
  have hdiff (u : ℝ) (hu : u ∈ Icc 0 T) : dist (P k u) (p u) ≤ e := by
    rw [dist_comm]
    exact (le_max_right (dist (x u) (X k u)) _).trans (hk u hu).le
  have htime : dist a b < δ := by
    rw [Real.dist_eq]
    have hbd := ht.trans (arcClock_error ha hepos.le (hP k) hp hdiff)
    change c*|a-b| ≤ e*T at hbd
    have he2 := (le_div_iff₀ (show 0 < 2*(T+1) by positivity)).mp (min_le_right (ε/2) (δ*c/(2*(T+1))))
    change e * (2*(T+1)) ≤ δ*c at he2
    nlinarith only [hbd, he2, mul_nonneg hepos.le hT, hepos, hc, hδ, mul_pos hc hδ]
  have hclos : dist (x b,p b) (x a,p a) < ε/2 := by
    exact hδval b hb a ha (by rwa [dist_comm])
  calc
    dist (x b,p b) (X k a,P k a) ≤ dist (x b,p b) (x a,p a) + dist (x a,p a) (X k a,P k a) :=
      dist_triangle _ _ _
    _ < ε/2 + ε/2 := add_lt_add hclos ((hk a ha).trans_le (min_le_left _ _))
    _ = ε := by ring

section Flow

variable [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Propagation of the optical shell with one-sided endpoint derivatives. -/
theorem optical_energy_closed {n : V → ℝ} (hn : Differentiable ℝ n)
    (x p : ℝ → V) {T : ℝ}
    (flow : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun u => (x u,p u))
      (p t,n (x t) • gradient n (x t)) (Icc 0 T) t)
    (hinit : ‖p 0‖ = n (x 0)) (npos : ∀ t ∈ Icc 0 T, 0 ≤ n (x t)) :
    ∀ t ∈ Icc 0 T, ‖p t‖ = n (x t) := by
  let E (t : ℝ) := ‖p t‖^2 - n (x t)^2
  have hcont : ContinuousOn (fun u => (x u,p u)) (Icc 0 T) := fun t ht =>
    (flow t ht).continuousWithinAt
  have hEc : ContinuousOn E (Icc 0 T) := (hcont.snd.norm.pow 2).sub
    ((hn.continuous.comp_continuousOn hcont.fst).pow 2)
  have hE (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt E 0 t := by
    have hd := (flow t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hx := (ContinuousLinearMap.fst ℝ V V).hasFDerivAt.comp_hasDerivAt t hd
    have hp := (ContinuousLinearMap.snd ℝ V V).hasFDerivAt.comp_hasDerivAt t hd
    change HasDerivAt x (p t) t at hx
    change HasDerivAt p (n (x t) • gradient n (x t)) t at hp
    have hn' := (hn (x t)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hx
    convert (hp.norm_sq.sub (hn'.pow 2)) using 1 <;> try rfl
    simp [real_inner_smul_right]
    ring
  intro t ht
  rcases ht.1.eq_or_lt with h | h
  · simpa [← h] using hinit
  obtain ⟨z, _, hz⟩ := exists_hasDerivAt_eq_slope E (fun _ => 0) h
    (hEc.mono (Icc_subset_Icc le_rfl ht.2))
    (fun u hu => hE u ⟨hu.1, hu.2.trans_le ht.2⟩)
  have hz0 : E 0 = 0 := by simp [E,hinit]
  rw [hz0, sub_zero, sub_zero, eq_div_iff h.ne'] at hz
  dsimp [E] at hz
  nlinarith [npos t ht, norm_nonneg (p t)]

/-- The arclength limit obeys the original ray equation. All hypotheses refer
to the Hamilton flow on the closed interval. The inverse clock, its continuity
and derivative, and the energy shell away from time zero are deduced. -/
theorem canonical_ray_equation {n : V → ℝ} (hn : Differentiable ℝ n)
    (x p : ℝ → V) {T c : ℝ} (hT : 0 ≤ T) (hc : 0 < c)
    (flow : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun u => (x u,p u))
      (p t,n (x t) • gradient n (x t)) (Icc 0 T) t)
    (hinit : ‖p 0‖ = n (x 0)) (nmin : ∀ t ∈ Icc 0 T, c ≤ n (x t)) :
    ∀ s ∈ Ioo 0 (c*T),
      ‖deriv (x ∘ arcInverse p T) s‖ = 1 ∧ HasDerivAt
      (fun u => n ((x ∘ arcInverse p T) u) • deriv (x ∘ arcInverse p T) u)
      (gradient n ((x ∘ arcInverse p T) s)) s := by
  have hpc : ContinuousOn p (Icc 0 T) := fun t ht => (flow t ht).continuousWithinAt.snd
  have hint := hpc.norm.intervalIntegrable_of_Icc (μ := volume) hT
  have shell := optical_energy_closed hn x p flow hinit (fun t ht => hc.le.trans (nmin t ht))
  have hspd (t : ℝ) (ht : t ∈ Icc 0 T) : c ≤ ‖p t‖ := (shell t ht).symm ▸ nmin t ht
  let τ := arcInverse p T
  have htime (s : ℝ) (hs : s ∈ Ioo 0 (c*T)) := arcInverse_interior hT hc hint hspd hs
  let q := IccExtend hT (fun t : Icc 0 T => p t)
  have hq : Continuous q := continuous_IccExtend_iff.2 (continuousOn_iff_continuous_domRestrict.1 hpc)
  have hqp (t : ℝ) (ht : t ∈ Icc 0 T) : q t = p t := IccExtend_of_mem _ _ ht
  have hsClock (s : ℝ) (hs : s ∈ Ioo 0 (c*T)) : arcClock q (τ s) = s := by
    obtain ⟨ht, he⟩ := arcInverse_spec hT hc hint hspd (Ioo_subset_Icc_self hs)
    apply Eq.trans _ he
    change arcClock q (τ s) = arcClock p (τ s)
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    intro t ht'
    exact congrArg norm (hqp t ⟨ht'.1,ht'.2.trans ht.2⟩)
  have hd (s : ℝ) (hs : s ∈ Ioo 0 (c*T)) := (flow (τ s)
    (Ioo_subset_Icc_self (htime s hs))).hasDerivAt (Icc_mem_nhds (htime s hs).1 (htime s hs).2)
  apply hamilton_to_ray_equation x q τ isOpen_Ioo
    ((arcInverse_lipschitz hT hc hint hspd).continuousOn.mono Ioo_subset_Icc_self) hq hsClock
  · intro s hs
    rw [hqp _ (Ioo_subset_Icc_self (htime s hs))]
    exact (ContinuousLinearMap.fst ℝ V V).hasFDerivAt.comp_hasDerivAt _ (hd s hs)
  · intro s hs
    have hp := (ContinuousLinearMap.snd ℝ V V).hasFDerivAt.comp_hasDerivAt _ (hd s hs)
    change HasDerivAt p (n (x (τ s)) • gradient n (x (τ s))) (τ s) at hp
    exact hp.congr_of_eventuallyEq (Filter.mem_of_superset
      (Icc_mem_nhds (htime s hs).1 (htime s hs).2) (fun t ht => hqp t ht))
  · intro s hs
    rw [hqp _ (Ioo_subset_Icc_self (htime s hs))]
    exact shell _ (Ioo_subset_Icc_self (htime s hs))
  · exact fun s hs => hc.trans_le (nmin _ (Ioo_subset_Icc_self (htime s hs)))

end Flow
end Oblique

end

section

open Set Filter Topology
open scoped NNReal

namespace Oblique

/-- The force bound also controls corner-sampling error in the initial index. -/
theorem index_lipschitz {n : RaySpace → ℝ} (hn : Differentiable ℝ n) {m B : ℝ}
    (hm : 0 < m) (hmin : ∀ x, m ≤ n x) (hf : ∀ x, ‖n x • gradient n x‖ ≤ B) :
    LipschitzWith (Real.toNNReal (B/m)) n := by
  have hb : 0 ≤ B := (norm_nonneg _).trans (hf 0)
  apply lipschitzWith_of_nnnorm_fderiv_le hn
  intro x
  change ‖fderiv ℝ n x‖ ≤ (Real.toNNReal (B/m) : ℝ)
  rw [Real.coe_toNNReal _ (div_nonneg hb hm.le)]
  have hgrad : ‖gradient n x‖ = ‖fderiv ℝ n x‖ := by simp [gradient]
  rw [← hgrad, le_div_iff₀ hm, mul_comm]
  have hx := hf x
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hm.trans_le (hmin x))] at hx
  exact (mul_le_mul_of_nonneg_right (hmin _) (norm_nonneg _)).trans hx

/-- Error coefficient for matching launch position and unit tangent, including
the difference between the continuous and sampled launch indices. -/
noncomputable def phaseRate (K B c M T m : ℝ) : ℝ :=
  gridCoeff K B c M T + (2*(B/m)+gridCoeff K B c M T)*Real.exp (max 1 K*T)

theorem common_arclength_rate {n : RaySpace → ℝ} (hn : Differentiable ℝ n)
    {K : ℝ≥0} {B m M δ h T : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (hnBound : ∀ x, m ≤ n x ∧ n x ≤ M)
    (hF : LipschitzWith K (fun x => n x • gradient n x))
    (hB : ∀ x, ‖n x • gradient n x‖ ≤ B)
    (hh : 0 < h) (h1 : h ≤ 1) (hT : 0 ≤ T)
    {X P x p : ℝ → RaySpace} (G : CartesianTrace n X P h T) (L : G.Launch)
    (hinitAngle : ∀ i, δ ≤ |L.tangent i|)
    (hangle : ∀ j (hj : j < G.count) i, δ ≤ |(G.hit j hj).outgoing i|)
    (launch : (x 0,p 0) = (X 0,n (X 0) • L.tangent))
    (flow : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => (x s,p s))
      (p t,n (x t) • gradient n (x t)) (Icc 0 T) t) :
    ∀ s ∈ Icc 0 (m*T), dist
      (X (arcInverse P T s), P (arcInverse P T s)) (x (arcInverse p T s),p (arcInverse p T s)) ≤
      (1+max M B*T/m)*phaseRate K B (m*δ) M T m*h := by
  have hM := hm.le.trans ((hnBound 0).1.trans (hnBound 0).2)
  have hb := (norm_nonneg _).trans (hB 0)
  let field : SampledField n (fun a => n a • gradient n a) K B :=
    ⟨axisDerivative_index_sq hn,hF,hB⟩
  have bounded := G.physicalBounds L hm.le hδ.le (fun j _ => hnBound (G.corner j)) hinitAngle hangle
  let C := gridCoeff K B (m*δ) M T
  let R := phaseRate K B (m*δ) M T m
  have hc := mul_pos hm hδ
  have cn : 0 ≤ C := gridCoeff_nonneg K.2 hb hc hM hT
  have er : 0 ≤ R*h := by
    change 0 ≤ (C + (2*(B/m) + C)*Real.exp _)*h
    positivity
  have initErr : dist (X 0,P 0) (x 0,p 0) ≤ 2*(B/m)*h := by
    have hi := G.launch_error L (index_lipschitz hn hm (fun z => (hnBound z).1) hB) hh.le
    rw [launch, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.coe_toNNReal _ (div_nonneg hb hm.le)] at *
    exact hi
  have fullErr (t : ℝ) (ht : t ∈ Icc 0 T) : dist (X t, P t) (x t,p t) ≤ R*h := by
    have hz := cartesian_phase_error field hh h1 hc hM hT G (fun u hu => (bounded u hu).1.2)
      (fun u hu => (bounded u hu).2) flow t ht
    calc
      _ ≤ _ := hz
      _ ≤ C*h + (2*(B/m)*h+C*h)*Real.exp (max 1 (K:ℝ)*T) := by gcongr
      _ = _ := by dsimp [R,phaseRate,C]; ring
  have hi0 : ‖p 0‖ = n (x 0) := by
    have hx := congrArg Prod.fst launch
    have hp := congrArg Prod.snd launch
    change x 0 = X 0 at hx
    change p 0 = _ at hp
    rw [hp,norm_smul,L.unit,mul_one,hx,Real.norm_eq_abs,abs_of_pos (hm.trans_le (hnBound _).1)]
  have energy := optical_energy_closed hn x p flow hi0 (fun t _ => hm.le.trans (hnBound _).1)
  have hpcont : ContinuousOn p (Icc 0 T) := fun t ht => (flow t ht).continuousWithinAt.snd
  have hint := hpcont.norm.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hT
  let A := Real.toNNReal (max M B)
  have hA : (A:ℝ) = max M B := Real.coe_toNNReal _ (hM.trans (le_max_left _ _))
  have hlip : LipschitzOnWith A (fun t => (x t,p t)) (Icc 0 T) := by
    apply Convex.lipschitzOnWith_of_nnnorm_hasDerivWithin_le (convex_Icc _ _) flow
    intro u hu
    change max ‖p u‖ ‖n (x u) • gradient n (x u)‖ ≤ (A:ℝ)
    rw [hA,energy u hu]
    exact max_le_max (hnBound _).2 (hB _)
  intro s hs
  have hi := G.regularity.2.2
  have H := arcInverse_spec hT hm hi (fun t ht => (bounded t ht).1.1) hs
  have S := arcInverse_spec hT hm hint (fun t ht => (energy t ht) ▸ (hnBound _).1) hs
  have result := (arclength_stability X P x p hm er hi hint
    (fun t ht => (energy t ht) ▸ (hnBound _).1) hlip fullErr _ _ H.1 S.1 (H.2.trans S.2.symm)).2
  rw [hA] at result
  exact result.trans_eq (by ring)

end Oblique

end

section

/-!
# Convergence of uniformly oblique Snell rays on Cartesian cubes

The data are the finite cube traversal at each mesh width, the refractive
index, and the tagged launch and transmitted unit tangents. A fixed angular
lower bound applies to all three coordinate components, including components
parallel to faces the ray is currently crossing. The conclusion constructs a
smooth-medium Hamilton trajectory and gives uniform position and momentum
convergence at both common Hamilton time and common arclength. The limit
parametrized by arclength satisfies the continuous optical ray equation.
-/

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace Oblique

theorem cartesian_optical_ray_convergence {n : RaySpace → ℝ} (hn : Differentiable ℝ n)
    {K : ℝ≥0} {B m M δ T : ℝ} (hT : 0 ≤ T) (hm : 0 < m) (hδ : 0 < δ)
    (indexBounds : ∀ x, m ≤ n x ∧ n x ≤ M)
    (forceLip : LipschitzWith K (fun x => n x • gradient n x))
    (forceBound : ∀ x, ‖n x • gradient n x‖ ≤ B)
    (h : ℕ → ℝ) (hh : ∀ k, 0 < h k) (refinement : Tendsto h atTop (𝓝 0))
    (X P : ℕ → ℝ → RaySpace) (G : ∀ k, CartesianTrace n (X k) (P k) (h k) T)
    (L : ∀ k, (G k).Launch)
    (launchAngle : ∀ k i, δ ≤ |(L k).tangent i|)
    (transmissionAngle : ∀ k j (hj : j < (G k).count) i, δ ≤ |((G k).hit j hj).outgoing i|)
    (x₀ p₀ : RaySpace) (initial : Tendsto (fun k => (X k 0,P k 0)) atTop (𝓝 (x₀,p₀))) :
    ∃ x p : ℝ → RaySpace, (x 0,p 0) = (x₀,p₀) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt (fun u => (x u,p u))
        (p t, n (x t) • gradient n (x t)) (Icc 0 T) t) ∧
      TendstoUniformlyOn (fun k t => (X k t,P k t)) (fun t => (x t,p t)) atTop (Icc 0 T) ∧
      TendstoUniformlyOn (fun k s => (X k (arcInverse (P k) T s),P k (arcInverse (P k) T s)))
        (fun s => (x (arcInverse p T s),p (arcInverse p T s))) atTop (Icc 0 (m*T)) ∧
      ∀ s ∈ Ioo 0 (m*T), ‖deriv (x ∘ arcInverse p T) s‖ = 1 ∧
        HasDerivAt (fun u => n ((x ∘ arcInverse p T) u) • deriv (x ∘ arcInverse p T) u)
          (gradient n ((x ∘ arcInverse p T) s)) s := by
  have physical (k : ℕ) := (G k).physicalBounds (L k) hm.le hδ.le
    (fun j _ => indexBounds _) (launchAngle k) (transmissionAngle k)
  have shell₀ : ‖p₀‖ = n x₀ := limiting_launch_shell G L hn.continuous.continuousAt
    (fun k => hm.le.trans (indexBounds _).1) (fun k => (hh k).le) refinement
    (continuous_fst.continuousAt.tendsto.comp initial) (continuous_snd.continuousAt.tendsto.comp initial)
  have field : SampledField n (fun x => n x • gradient n x) K B :=
    ⟨axisDerivative_index_sq hn, forceLip, forceBound⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_order.1 refinement).2 1 zero_lt_one)
  obtain ⟨x,p,init,flow,along⟩ := cartesian_phase_convergence field (mul_pos hm hδ)
    (hm.le.trans ((indexBounds 0).1.trans (indexBounds 0).2)) hT
    (fun k => h (k+N)) (fun k => hh _) (fun k => (hN _ (by omega)).le)
    ((tendsto_add_atTop_iff_nat N).2 refinement)
    (fun k => X (k+N)) (fun k => P (k+N)) (fun k => G (k+N))
    (fun k s hs => (physical _ s hs).1.2) (fun k s hs => (physical _ s hs).2)
    x₀ p₀ ((tendsto_add_atTop_iff_nat N).2 initial)
  have phase : TendstoUniformlyOn (fun k t => (X k t,P k t)) (fun t => (x t,p t))
      atTop (Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff] at along ⊢
    intro e he
    rw [← map_add_atTop_eq_nat N, eventually_map]
    exact along e he
  have en0 : ‖p 0‖ = n (x 0) := by
    rw [show p 0 = p₀ from congrArg Prod.snd init, show x 0 = x₀ from congrArg Prod.fst init]
    exact shell₀
  have hcont : ContinuousOn (fun t => (x t,p t)) (Icc 0 T) := fun t ht => (flow t ht).continuousWithinAt
  have shell := optical_energy_closed hn x p flow en0 (fun t _ => hm.le.trans (indexBounds _).1)
  refine ⟨x,p,init,flow,phase,?_,?_⟩
  · exact canonical_arc_convergence hT hm X P x p (hcont.snd.norm.intervalIntegrable_of_Icc hT)
      (fun k => (G k).regularity.2.2) (fun t ht => (shell t ht).symm ▸ (indexBounds _).1)
      (fun k t ht => (physical k t ht).1.1) hcont phase
  · exact canonical_ray_equation hn x p hT hm flow en0 (fun t _ => (indexBounds _).1)

end Oblique

end

section

/-!
# A dyadic ray meeting every coordinate face family

The momentum is `(1,1,1)` and the refractive index is `√3`. On the grid of
side `h = 1/2^k` the ray starts at `(0,h/3,2h/3)` and travels until
Hamilton time 1. The three families have staggered hit times. Every cell
corner below is an actual point of this grid.
-/

open Set Filter Topology
open scoped RealInnerProductSpace

namespace Oblique.DiagonalExample

def count (k : ℕ) : ℕ := 2^k

noncomputable def side (k : ℕ) : ℝ := 1 / (count k : ℝ)

noncomputable def offset (k : ℕ) (i : Fin 3) : ℝ := side k * i.val / 3

noncomputable def position (k : ℕ) (t : ℝ) : RaySpace :=
  WithLp.toLp 2 (fun i : Fin 3 => t + offset k i)

noncomputable def p : RaySpace := WithLp.toLp 2 (fun _ : Fin 3 => (1 : ℝ))

noncomputable def tangent : RaySpace := (‖p‖)⁻¹ • p

theorem count_pos (k : ℕ) : 0 < count k := by unfold count; positivity

theorem side_pos (k : ℕ) : 0 < side k := by
  apply one_div_pos.mpr
  exact_mod_cast count_pos k

theorem mesh_length (k : ℕ) : (count k : ℝ)*side k = 1 := by
  have h : (count k : ℝ) ≠ 0 := by exact_mod_cast (count_pos k).ne'
  simp [side,h]

theorem offset_bounds (k : ℕ) (i : Fin 3) : 0 ≤ offset k i ∧ offset k i < side k := by
  have hi : (i.val:ℝ) < 3 := by exact_mod_cast i.isLt
  unfold offset
  constructor
  · positivity [side_pos k]
  · nlinarith [mul_pos (side_pos k) (sub_pos.mpr hi)]

theorem momentum_norm : ‖p‖ = Real.sqrt 3 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  norm_num [p]
theorem momentum_norm_pos : 0 < ‖p‖ := by rw [momentum_norm]; positivity
theorem tangent_unit : ‖tangent‖ = 1 := by
  simp [tangent, norm_smul, momentum_norm_pos.ne']
theorem momentum_eq : ‖p‖ • tangent = p := by
  simp [tangent, smul_smul, momentum_norm_pos.ne']

noncomputable def time (k : ℕ) (i : Fin 3) (j : ℕ) : ℝ :=
  if j = 0 then 0 else (j : ℝ)*side k - offset k i

theorem hitTime (k : ℕ) (i : Fin 3) (j : ℕ) :
    time k i (j+1) = ((j:ℝ)+1)*side k-offset k i := by simp [time]

theorem successive (k : ℕ) (i : Fin 3) (j : ℕ) : time k i j < time k i (j+1) := by
  rw [hitTime]
  by_cases h : j = 0
  · simp [h,time,(offset_bounds k i).2]
  · rw [time, if_neg h]
    linarith [side_pos k]

theorem distinct_families (k r s : ℕ) {i j : Fin 3} (hij : i ≠ j) :
    time k i (r+1) ≠ time k j (s+1) := by
  intro he
  rw [hitTime,hitTime] at he
  unfold offset at he
  have hc : ((3*(r:ℝ)+j.val) - (3*s+i.val))*side k = 0 := by linear_combination 3*he
  have hdiff := (mul_eq_zero.mp hc).resolve_right (side_pos k).ne'
  have hreal : 3*(r:ℝ)+j.val = 3*(s:ℝ)+i.val := sub_eq_zero.mp hdiff
  have hnat : 3*r+j.val = 3*s+i.val := by exact_mod_cast hreal
  exact hij (Fin.ext (by omega))

/-- At an `i`-hit the point lies on no transverse grid plane, including
planes indexed by negative integers. Thus each event is a single-face hit. -/
theorem transverse_interior (k r : ℕ) {i j : Fin 3} (hij : i ≠ j) (z : ℤ) :
    position k (time k i (r+1)) j ≠ (z:ℝ)*side k := by
  intro he
  change time k i (r+1) + offset k j = _ at he
  rw [hitTime] at he
  unfold offset at he
  have hc : (3*((r:ℝ)+1) + j.val - (3*z + i.val))*side k = 0 := by
    linear_combination 3*he
  have ha : 3*((r:ℝ)+1) + j.val = 3*z+i.val :=
    sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right (side_pos k).ne')
  have hz : 3*((r:ℤ)+1)+j.val = 3*z+i.val := by exact_mod_cast ha
  exact hij (Fin.ext (by omega))

theorem mesh_tends_to_zero : Tendsto side atTop (𝓝 0) := by
  change Tendsto (fun k : ℕ => 1 / ((2^k : ℕ):ℝ)) atTop (𝓝 0)
  simpa [one_div,inv_pow] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num))

/-- An integer address of the incident cube. On the crossing coordinate choose
the cube immediately below the face; on transverse coordinates use floor. -/
noncomputable def address (k : ℕ) (i : Fin 3) (r : ℕ) (j : Fin 3) : ℤ :=
  if j=i then r else ⌊position k (time k i (r+1)) j / side k⌋

noncomputable def lowerCorner (k : ℕ) (i : Fin 3) (r : ℕ) : RaySpace :=
  WithLp.toLp 2 (fun j : Fin 3 => (address k i r j : ℝ)*side k)

theorem on_face (k : ℕ) (i : Fin 3) (r : ℕ) :
    position k (time k i (r+1)) i = (r:ℝ)*side k + side k := by
  change time k i (r+1) + offset k i = _
  rw [hitTime]
  ring

theorem in_cube (k : ℕ) (i : Fin 3) (r : ℕ) (j : Fin 3) :
    lowerCorner k i r j ≤ position k (time k i (r+1)) j ∧
    position k (time k i (r+1)) j ≤ lowerCorner k i r j + side k := by
  change (address k i r j:ℝ)*side k ≤ _ ∧ _ ≤ (address k i r j:ℝ)*side k + _
  by_cases hj : j=i
  · subst j
    rw [on_face]
    simp [address, (side_pos k).le]
  · let z := position k (time k i (r+1)) j
    have hl := (le_div_iff₀ (side_pos k)).mp (Int.floor_le (z / side k))
    have hu := (div_lt_iff₀ (side_pos k)).mp (Int.lt_floor_add_one (z / side k))
    simp only [address, if_neg hj]
    exact ⟨hl, by dsimp [z] at hu; linarith⟩

noncomputable def hit (k : ℕ) (i : Fin 3) (r : ℕ) :
    CubicHit (fun _ => ‖p‖) i (side k) (position k (time k i (r+1))) (p i) (p i) where
  corner := lowerCorner k i r
  displacement := side k
  width := abs_of_pos (side_pos k)
  closedCube := in_cube k i r
  incoming := tangent
  outgoing := tangent
  incomingUnit := tangent_unit
  outgoingUnit := tangent_unit
  before := congrArg (fun z : RaySpace => z i) momentum_eq
  after := congrArg (fun z : RaySpace => z i) momentum_eq
  snell := ⟨0, by simp⟩
  transmitted := by change 0 ≤ (1:ℝ)*1; norm_num

/-- Every grid resolution gives a traversal of every axis through time one. -/
noncomputable def traversal (k : ℕ) (i : Fin 3) :
    AxisTraversal (fun _ => ‖p‖) (position k) (fun _ => p) i (side k) 1 where
  count := count k
  time := time k i
  start := by simp [time]
  ordered := (strictMono_nat_of_lt_succ (successive k i)).monotone
  distinctTimes := fun j _ => successive k i j
  last_le := by simp [time,(count_pos k).ne',mesh_length,(offset_bounds k i).1]
  hit := fun j _ => hit k i j
  full := by
    intro j _ hj
    change (time k i (j+1)+_) - (time k i j + _) = side k
    rw [hitTime, time, if_neg hj]
    ring
  first := by
    intro _
    change |(time k i 1 + offset k i) - (time k i 0 + offset k i)| ≤ _
    have hoff := offset_bounds k i
    simp [time, abs_of_nonneg (sub_nonneg.mpr hoff.2.le), hoff.1]
  finalWidth := by
    change |(1+offset k i) - (time k i (count k) + offset k i)| ≤ _
    simp [time,(count_pos k).ne',mesh_length,abs_of_nonneg (offset_bounds k i).1,
      (offset_bounds k i).2.le]
  affine := by
    intro j hj t ht
    change t + offset k i - (time k i j + offset k i) = 1*(t-time k i j)
    ring
  momentum := by intros; rfl

theorem position_hasDerivAt (k : ℕ) (t : ℝ) : HasDerivAt (position k) p t := by
  have he : position k = fun s : ℝ => s • p + position k 0 := by
    ext s j
    simp [position, p]
  rw [he]
  simpa using ((hasDerivAt_id t).smul_const p).add_const (position k 0)

/-- Every component of the velocity stays one, and the off-axis launch shifts
vanish uniformly as the mesh is refined. -/
theorem position_limit : TendstoUniformly (fun k => position k) (fun t : ℝ => t • p) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have he : Tendsto (fun k => 2*side k) atTop (𝓝 0) := by simpa using mesh_tends_to_zero.const_mul 2
  filter_upwards [(tendsto_order.mp he).2 ε hε] with k hk t
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ hk
  apply norm_le_three_coordinates _ (side_pos k).le
  intro i
  have h := offset_bounds k i
  simp [p, position, h.2.le, abs_of_nonpos (neg_nonpos.mpr h.1)]

/-- In chronological order the crossed axes are 2, 1, 0, repeated. -/
def eventAxis (r : ℕ) : Fin 3 := ⟨2 - r % 3, by omega⟩

def cellNumber (r : ℕ) (i : Fin 3) : ℕ := (r + i.val)/3

noncomputable def eventTime (k r : ℕ) : ℝ := r * side k / 3

noncomputable def eventCorner (k r : ℕ) : RaySpace :=
  WithLp.toLp 2 (fun i : Fin 3 => (cellNumber r i : ℝ)*side k)

lemma position_event (k r : ℕ) (i : Fin 3) :
    position k (eventTime k r) i = ((r:ℝ)+i.val)*side k/3 := by
  change eventTime k r + offset k i = _
  unfold eventTime offset
  ring

lemma eventClosedCube (k r b : ℕ) (hr : r ≤ b) (hb : b ≤ r+1) (i : Fin 3) :
    eventCorner k r i ≤ position k (eventTime k b) i ∧
    position k (eventTime k b) i ≤ eventCorner k r i + side k := by
  rw [position_event]
  change (cellNumber r i:ℝ)*_ ≤ _ ∧ _ ≤ (cellNumber r i:ℝ)*_ + _
  have hlow : 3 * cellNumber r i ≤ b+i.val := by unfold cellNumber; omega
  have hhigh : b+i.val ≤ 3 * (cellNumber r i + 1) := by unfold cellNumber; omega
  have h₁ : 3*(cellNumber r i:ℝ) ≤ (b:ℝ)+i.val := by exact_mod_cast hlow
  have h₂ : (b:ℝ)+i.val ≤ 3*((cellNumber r i:ℝ)+1) := by exact_mod_cast hhigh
  constructor <;> nlinarith only [mul_le_mul_of_nonneg_right h₁ (side_pos k).le,
    mul_le_mul_of_nonneg_right h₂ (side_pos k).le]

noncomputable def chronologicalHit (k r : ℕ) :
    CubicHit (fun _ => ‖p‖) (eventAxis r) (side k) (position k (eventTime k (r+1)))
      (p (eventAxis r)) (p (eventAxis r)) where
  corner := eventCorner k r
  displacement := side k
  width := abs_of_pos (side_pos k)
  closedCube := eventClosedCube k r (r+1) (by omega) le_rfl
  incoming := tangent
  outgoing := tangent
  incomingUnit := tangent_unit
  outgoingUnit := tangent_unit
  before := congrArg (fun z : RaySpace => z (eventAxis r)) momentum_eq
  after := congrArg (fun z : RaySpace => z (eventAxis r)) momentum_eq
  snell := ⟨0, by simp⟩
  transmitted := by change 0 ≤ (1:ℝ)*1; norm_num

lemma nextCorner (k r : ℕ) :
    eventCorner k (r+1) = eventCorner k r + side k • EuclideanSpace.single (eventAxis r) 1 := by
  ext j
  change (cellNumber (r+1) j:ℝ)*_ = (cellNumber r j:ℝ)*_ + (side k • EuclideanSpace.single (eventAxis r) 1 : RaySpace) j
  by_cases h : j = eventAxis r
  · subst j
    have hn : cellNumber (r+1) (eventAxis r) = cellNumber r (eventAxis r) + 1 := by
      simp only [cellNumber,eventAxis]; omega
    simp [hn, add_mul]
  · have hne : j.val ≠ 2 - r%3 := by intro he; exact h (Fin.ext he)
    have hn : cellNumber (r+1) j = cellNumber r j := by unfold cellNumber; omega
    simp [hn, h]

theorem horizon (k : ℕ) : eventTime k (3*count k) = 1 := by
  simp [eventTime, mul_assoc, mesh_length]

/-- One event table interleaves all three families: there are exactly
`3 * 2^k` ordinary face hits, at multiples of `h/3`. -/
noncomputable def chronological (k : ℕ) :
    CartesianTrace (fun _ => ‖p‖) (position k) (fun _ => p) (side k) 1 where
  count := 3*count k
  time := eventTime k
  normal := eventAxis
  corner := eventCorner k
  offset := fun _ => 0
  start := by simp [eventTime]
  ordered := by
    intro a b hab
    unfold eventTime
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) (side_pos k).le) (by norm_num)
  distinctTimes := by
    intro j _
    simp [eventTime]
    linarith [side_pos k]
  last_le := (horizon k).le
  hit := fun r _ => chronologicalHit k r
  sample := by intros; rfl
  adjacent := fun r _ => nextCorner k r
  facePoint := by
    intro r _
    rw [position_event, add_zero]
    change ((↑(r+1):ℝ)+(eventAxis r).val)*side k/3 = (cellNumber (r+1) (eventAxis r):ℝ)*side k
    have hn : r+1+(eventAxis r).val = 3*cellNumber (r+1) (eventAxis r) := by
      simp only [eventAxis,cellNumber]; omega
    have h₁ : (↑(r+1):ℝ)+(eventAxis r).val = 3*(cellNumber (r+1) (eventAxis r):ℝ) := by exact_mod_cast hn
    rw [h₁]; ring
  incomingMomentum := by intros; exact momentum_eq.symm
  outgoingMomentum := by intros; exact momentum_eq.symm
  initialCube := eventClosedCube k 0 0 le_rfl (by decide)
  terminalCube := by rw [← horizon k]; exact eventClosedCube k _ _ le_rfl (by omega)
  offsetBound := fun _ => ⟨le_rfl, (side_pos k).le⟩
  affine := by
    intro r _ t _
    ext i
    change (t+offset k i) - (eventTime k r + offset k i) = (t-eventTime k r)*1
    ring
  momentum := by intros; rfl

end Oblique.DiagonalExample

end

section

/-! # The globally smooth tanh index

All material hypotheses in the oblique Cartesian convergence theorem hold
for `3 + tanh(x₀) + tanh(x₁)/4`. The constants below come from global
first- and second-derivative bounds and hold throughout Euclidean space.
-/

open Set Filter Topology
open scoped RealInnerProductSpace NNReal ContDiff

namespace Oblique.TanhIndex

noncomputable def index (x : RaySpace) : ℝ :=
  3 + Real.tanh (x 0) + (1/4 : ℝ) * Real.tanh (x 1)

private noncomputable def slope (u : ℝ) : ℝ := 1 - (Real.tanh u)^2

private lemma quotient_eq : Real.sinh / Real.cosh = Real.tanh :=
  funext fun x => (Real.tanh_eq_sinh_div_cosh (x := x)).symm

private lemma tanh_deriv (x : ℝ) : HasDerivAt Real.tanh (slope x) x := by
  have h : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
    simpa [quotient_eq, ← sq, Real.cosh_sq_sub_sinh_sq] using
      (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  convert h using 1
  unfold slope
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos x).ne']
  nlinarith only [Real.cosh_sq_sub_sinh_sq x]

private lemma slope_bound (u : ℝ) : |slope u| ≤ 1 := by
  rw [abs_le, slope]
  constructor <;> nlinarith [Real.tanh_sq_lt_one u, sq_nonneg (Real.tanh u)]

private lemma tanh_lip : LipschitzWith 1 Real.tanh := by
  apply lipschitzWith_of_nnnorm_deriv_le fun u => (tanh_deriv u).differentiableAt
  intro u
  change ‖deriv Real.tanh u‖ ≤ (1:ℝ)
  simpa [(tanh_deriv u).deriv, Real.norm_eq_abs] using slope_bound u

private lemma slope_dist (u v : ℝ) : |slope u-slope v| ≤ 2*dist u v := by
  have hdiff : |Real.tanh u - Real.tanh v| ≤ dist u v := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using tanh_lip.dist_le_mul u v
  have hsum : |Real.tanh u + Real.tanh v| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [Real.neg_one_lt_tanh u, Real.neg_one_lt_tanh v,
      Real.tanh_lt_one u, Real.tanh_lt_one v]
  have he : slope u - slope v = -(Real.tanh u+Real.tanh v)*(Real.tanh u-Real.tanh v) := by
    unfold slope
    ring
  rw [he, abs_mul, abs_neg]
  exact mul_le_mul hsum hdiff (abs_nonneg _) (by norm_num)

theorem index_bounds (x : RaySpace) : 7/4 ≤ index x ∧ index x ≤ 17/4 := by
  unfold index
  constructor <;> linarith [Real.neg_one_lt_tanh (x 0), Real.neg_one_lt_tanh (x 1),
    Real.tanh_lt_one (x 0), Real.tanh_lt_one (x 1)]

theorem index_smooth : ContDiff ℝ ∞ index := by
  have ht : ContDiff ℝ ∞ Real.tanh := by
    simpa [quotient_eq] using (Real.contDiff_sinh.div Real.contDiff_cosh fun x => (Real.cosh_pos x).ne')
  exact (contDiff_const.add (ht.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff)).add
    (contDiff_const.mul (ht.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff))

theorem index_lip : LipschitzWith (5/4 : NNReal) index := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have ht (i : Fin 3) : |Real.tanh (x i)-Real.tanh (y i)| ≤ dist x y := by
    have h := tanh_lip.dist_le_mul (x i) (y i)
    rw [Real.dist_eq (Real.tanh _), NNReal.coe_one, one_mul] at h
    exact h.trans (PiLp.dist_apply_le x y i)
  rw [Real.dist_eq, abs_le]
  norm_num only [NNReal.coe_div, NNReal.coe_ofNat]
  unfold index
  constructor <;> linarith [(abs_le.mp (ht 0)).1,(abs_le.mp (ht 0)).2,
    (abs_le.mp (ht 1)).1,(abs_le.mp (ht 1)).2]

private noncomputable def derivativeMap (x : RaySpace) : StrongDual ℝ RaySpace :=
  slope (x 0) • EuclideanSpace.proj 0 + (1/4:ℝ) • (slope (x 1) • EuclideanSpace.proj 1)

private lemma index_derivative (x : RaySpace) : HasFDerivAt index (derivativeMap x) x := by
  have hd (i : Fin 3) := (tanh_deriv (x i)).comp_hasFDerivAt x
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  exact ((hd 0).const_add 3).add ((hd 1).const_mul (1/4:ℝ))

private lemma index_grad (x : RaySpace) : gradient index x =
    slope (x 0) • axis 0 + ((1/4:ℝ)*slope (x 1)) • axis 1 := by
  apply ext_inner_right ℝ
  intro v
  rw [gradient, InnerProductSpace.toDual_symm_apply, (index_derivative x).fderiv]
  simp [derivativeMap, real_inner_smul_left, inner_add_left, axis, EuclideanSpace.inner_single_left]
  ring

theorem gradient_bound (x : RaySpace) : ‖gradient index x‖ ≤ 5/4 := by
  rw [index_grad]
  apply (norm_add_le _ _).trans
  simp only [norm_smul, axis, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_mul]
  norm_num
  linarith [slope_bound (x 0), slope_bound (x 1)]

private lemma gradient_dist (x y : RaySpace) : dist (gradient index x) (gradient index y) ≤
    (5/2:ℝ) * dist x y := by
  rw [dist_eq_norm, index_grad x, index_grad y]
  have eq (a b c d : ℝ) : (a • axis 0 + (1/4*c) • axis 1) - (b • axis 0 + (1/4*d) • axis 1) =
      (a-b) • axis 0 + ((1/4:ℝ)*(c-d)) • axis 1 := by
    rw [mul_sub, sub_smul, sub_smul]
    abel
  rw [eq]
  apply (norm_add_le _ _).trans
  have h (i : Fin 3) : |slope (x i)-slope (y i)| ≤ 2*dist x y :=
    (slope_dist _ _).trans (mul_le_mul_of_nonneg_left (PiLp.dist_apply_le x y i) (by norm_num))
  simp only [norm_smul, axis, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_mul]
  norm_num
  linarith [h 0, h 1]

theorem force_bound (x : RaySpace) : ‖index x • gradient index x‖ ≤ 85/16 := by
  have hn := index_bounds x
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have H := mul_le_mul hn.2 (gradient_bound x) (norm_nonneg _) (by norm_num)
  linarith only [H]

theorem force_lip : LipschitzWith (195/16 : NNReal) (fun x => index x • gradient index x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have he : index x • gradient index x - index y • gradient index y =
      (index x-index y) • gradient index x + index y • (gradient index x-gradient index y) := by
    rw [sub_smul, smul_sub]
    abel
  rw [dist_eq_norm, he]
  apply (norm_add_le _ _).trans
  simp only [norm_smul, Real.norm_eq_abs]
  have hdiff := index_lip.dist_le_mul x y
  rw [Real.dist_eq] at hdiff
  norm_num only [NNReal.coe_div, NNReal.coe_ofNat] at hdiff ⊢
  have h1 := mul_le_mul hdiff (gradient_bound x) (norm_nonneg _) (by positivity)
  have h2 := mul_le_mul (index_bounds y).2 (gradient_dist x y) dist_nonneg (by norm_num)
  rw [dist_eq_norm] at h2
  rw [abs_of_nonneg (by linarith [(index_bounds y).1] : 0 ≤ index y)]
  linarith only [h1,h2]

/-- Concrete analytic material data for lower-corner sampling on the cubic grid. -/
theorem sampledField : SampledField index (fun x => index x • gradient index x)
    (195/16 : NNReal) (85/16) :=
  ⟨axisDerivative_index_sq (index_smooth.differentiable (by simp)), force_lip, force_bound⟩

/-- For the tanh medium only the geometric traversal, angular lower bound,
mesh refinement and convergent launch data remain to be supplied. -/
theorem oblique_convergence {T δ : ℝ} (hT : 0 ≤ T) (hδ : 0 < δ)
    (h : ℕ → ℝ) (hh : ∀ k, 0 < h k) (refinement : Tendsto h atTop (𝓝 0))
    (X P : ℕ → ℝ → RaySpace) (G : ∀ k, CartesianTrace index (X k) (P k) (h k) T)
    (L : ∀ k, (G k).Launch)
    (launchAngle : ∀ k i, δ ≤ |(L k).tangent i|)
    (transmissionAngle : ∀ k j (hj : j < (G k).count) i, δ ≤ |((G k).hit j hj).outgoing i|)
    (x₀ p₀ : RaySpace) (initial : Tendsto (fun k => (X k 0,P k 0)) atTop (𝓝 (x₀,p₀))) :
    ∃ x p : ℝ → RaySpace, (x 0,p 0) = (x₀,p₀) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt (fun u => (x u,p u))
        (p t, index (x t) • gradient index (x t)) (Icc 0 T) t) ∧
      TendstoUniformlyOn (fun k t => (X k t,P k t)) (fun t => (x t,p t)) atTop (Icc 0 T) ∧
      TendstoUniformlyOn (fun k s => (X k (arcInverse (P k) T s),P k (arcInverse (P k) T s)))
        (fun s => (x (arcInverse p T s),p (arcInverse p T s))) atTop (Icc 0 ((7/4)*T)) ∧
      ∀ s ∈ Ioo 0 ((7/4)*T), ‖deriv (x ∘ arcInverse p T) s‖ = 1 ∧
        HasDerivAt (fun u => index ((x ∘ arcInverse p T) u) • deriv (x ∘ arcInverse p T) u)
          (gradient index ((x ∘ arcInverse p T) s)) s :=
  cartesian_optical_ray_convergence (index_smooth.differentiable (by simp)) hT (by norm_num) hδ
    index_bounds force_lip force_bound h hh refinement X P G L launchAngle transmissionAngle
    x₀ p₀ initial

end Oblique.TanhIndex

end
