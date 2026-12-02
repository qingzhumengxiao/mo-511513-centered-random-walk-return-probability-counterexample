import OMAStatements.S_mo_511513
import Mathlib

/-! Finite-stage elementary estimates for the sparse centered random-walk counterexample. -/
noncomputable section
open Finset Filter Real
open scoped Topology BigOperators
namespace SparseWalk

/-- A positive exponentially small sequence has unbounded backward ratios at
any prescribed divergent sequence of time shifts. -/
theorem unbounded_ratios (b : ℕ → ℝ) (hb : ∀ n, 0 < b n)
    {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hdecay : ∀ n, b n ≤ ρ^n)
    (s : ℕ → ℕ) (hs : Tendsto s atTop atTop) (hlo : ∀ᶠ n in atTop, 1 ≤ s n)
    (hhi : ∀ᶠ n in atTop, s n ≤ n) {M : ℝ} (hM : 0 < M)
    (N : ℕ) : ∃ n ≥ N, M < b (n - s n) / b n := by
  by_contra! H
  obtain ⟨r,hρr,hr₁⟩ := exists_between hρ₁
  have hr₀ := hρ₀.trans hρr
  have hsmall := (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀.le hr₁).comp hs
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    ((eventually_ge_atTop N).and (hlo.and (hhi.and (hsmall.eventually_lt_const (inv_pos.mpr hM)))))
  let C := (Finset.range (K+1)).inf' (by simp) (fun j ↦ b j / r^j)
  have hC : 0 < C := (Finset.lt_inf'_iff _).2 (fun j _ ↦ div_pos (hb j) (pow_pos hr₀ _))
  have lower (n : ℕ) : C * r^n ≤ b n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < K
      · apply (le_div_iff₀ (pow_pos hr₀ _)).mp
        exact Finset.inf'_le _ (mem_range.mpr (by omega : n < K+1))
      · obtain ⟨hnN,hn₁,hn₂,hn₃⟩ := hK n (by omega)
        have l := ih (n-s n) (by omega)
        have hbound := (div_le_iff₀ (hb n)).mp (H n hnN)
        have hpow : r ^ n = r^(n-s n) * r^(s n) := by
          rw [← pow_add, Nat.sub_add_cancel hn₂]
        have hpart : r^(s n) * M ≤ 1 := by
          have := (lt_div_iff₀ hM).mp (show r^(s n) < 1 / M by simpa using hn₃)
          linarith
        rw [hpow]
        apply (mul_le_mul_iff_left₀ hM).mp
        calc
          (C * (r^(n-s n)*r^(s n))) * M = (C*r^(n-s n))*(r^(s n)*M) := by ring
          _ ≤ (C*r^(n-s n))*1 := mul_le_mul_of_nonneg_left hpart (by positivity)
          _ ≤ b n * M := by simpa [mul_comm] using l.trans hbound
  have hg (n : ℕ) : C ≤ (ρ/r)^n := by
    rw [div_pow]
    exact (le_div_iff₀ (pow_pos hr₀ _)).2 ((lower n).trans (hdecay n))
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hρ₀.le hr₀.le)
      ((div_lt_one hr₀).2 hρr)
  exact (not_lt_of_ge (le_of_tendsto_of_tendsto' tendsto_const_nhds ht hg)) hC

abbrev Atom := ℤ × ℝ

/-- Unnormalized integration against a finite list of weighted atoms. -/
def integrate : List Atom → (ℤ → ℝ) → ℝ
  | [], _ => 0
  | (x,w)::rest, f => w*f x + integrate rest f

def raw (L : List Atom) : ℕ → ℤ → ℝ
  | 0, k => if k=0 then 1 else 0
  | n+1, k => integrate L (fun x ↦ raw L n (k-x))

def positive (L : List Atom) := ∀ a ∈ L, 0 ≤ a.2

lemma integrate_mono {L : List Atom} (hL : positive L) (f g : ℤ → ℝ)
    (hfg : ∀ a ∈ L, f a.1 ≤ g a.1) : integrate L f ≤ integrate L g := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (hfg a (by simp)) (hL a (by simp)))
      (ih (fun z hz ↦ hL z (by simp [hz])) (fun z hz ↦ hfg z (by simp [hz])))

lemma integrate_scale (L : List Atom) (f : ℤ → ℝ) (c : ℝ) :
    integrate L (fun x ↦ c*f x) = c*integrate L f := by
  induction L with
  | nil => simp [integrate]
  | cons a L ih => cases a; simp only [integrate, ih]; ring

lemma integrate_drift_deriv (L : List Atom) :
    HasDerivAt (fun t : ℝ ↦ integrate L (fun x ↦ Real.exp (-t*x))) (-integrate L Int.cast) 0 := by
  induction L with
  | nil => simpa [integrate] using (hasDerivAt_const (x := (0:ℝ)) (c := (0:ℝ)))
  | cons a L ih =>
    rcases a with ⟨x,w⟩
    have h := (((hasDerivAt_id (0:ℝ)).neg.mul_const (x:ℝ)).exp.const_mul w).add ih
    convert h using 1 <;> first | rfl | (simp [integrate]; ring)

lemma strictly_tilt {L : List Atom} (h : 0 < integrate L Int.cast) :
    ∃ t : ℝ, integrate L (fun x ↦ Real.exp (-t*x)) < integrate L (fun _ ↦ 1) := by
  have hd := integrate_drift_deriv L
  by_contra! H
  have hm : IsLocalMin (fun t : ℝ ↦ integrate L (fun x ↦ Real.exp (-t*x))) 0 := by
    apply IsMinOn.isLocalMin (s := Set.univ) _ Filter.univ_mem
    apply isMinOn_univ_iff.mpr
    intro t
    simpa using H t
  have hz := hm.hasDerivAt_eq_zero hd
  linarith

lemma raw_tilt_bound (L : List Atom) (hL : positive L) (t : ℝ)
    (n : ℕ) (k : ℤ) :
    raw L n k ≤ Real.exp (t*k) * (integrate L (fun x ↦ Real.exp (-t*x)))^n := by
  induction n generalizing k with
  | zero => by_cases hk : k=0 <;> simp [raw,hk, (Real.exp_pos _).le]
  | succ n ih =>
    rw [raw, pow_succ]
    calc
      _ ≤ integrate L (fun x ↦ Real.exp (t*(k-x)) * (integrate L (fun x ↦ Real.exp (-t*x)))^n) := by
        apply integrate_mono hL
        intro a _
        simpa using ih (k-a.1)
      _ = integrate L (fun x ↦ (Real.exp (t*k)*(integrate L (fun x ↦ Real.exp (-t*x)))^n) *
          Real.exp (-t*x)) := by
        congr 1
        funext x
        rw [show t*((k:ℝ)-x) = t*k + (-t*x) by ring, Real.exp_add]
        ring
      _ = _ := by rw [integrate_scale]; ring

def atomWeight (i A : ℕ) : ℝ := (1/2 : ℝ)^(i+1) / (A:ℝ)

def stageAtoms (a : ℕ → ℕ) : ℕ → List Atom
  | 0 => [(0,1),(1,1)]
  | j+1 => (-(a j : ℤ), atomWeight j (a j)) :: stageAtoms a j

def stageMass (a : ℕ → ℕ) (j : ℕ) : ℝ := integrate (stageAtoms a j) (fun _ ↦ 1)

lemma stage_positive (a : ℕ → ℕ) (j : ℕ) : positive (stageAtoms a j) := by
  induction j with
  | zero => intro x hx; simp [stageAtoms] at hx; rcases hx with rfl | rfl <;> norm_num
  | succ j ih =>
    intro x hx
    rcases List.mem_cons.mp hx with h | h
    · rw [h]; unfold atomWeight; positivity
    · exact ih x h

lemma stage_le_one (a : ℕ → ℕ) (j : ℕ) : ∀ x ∈ stageAtoms a j, x.1 ≤ 1 := by
  induction j with
  | zero => intro x hx; simp [stageAtoms] at hx; rcases hx with rfl | rfl <;> norm_num
  | succ j ih =>
    intro x hx
    rcases List.mem_cons.mp hx with h | h
    · rw [h]; simp
    · exact ih x h

lemma integrate_congr (L : List Atom) (f g : ℤ → ℝ) (h : ∀ x ∈ L, f x.1 = g x.1) :
    integrate L f = integrate L g := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rcases a with ⟨x,w⟩
    simp only [integrate]
    rw [h (x,w) (by simp), ih (fun u hu ↦ h u (by simp [hu]))]

lemma integrate_zero (L : List Atom) : integrate L (fun _ ↦ 0) = 0 := by
  induction L with
  | nil => rfl
  | cons a L ih => cases a; simp [integrate,ih]

lemma overshoot_zero (L : List Atom) (hL : ∀ x ∈ L, x.1 ≤ 1) (n : ℕ) (k : ℤ)
    (hk : (n:ℤ) < k) : raw L n k = 0 := by
  induction n generalizing k with
  | zero => simp [raw, ne_of_gt (show 0 < k by simpa using hk)]
  | succ n ih =>
    rw [raw, ← integrate_zero L]
    apply integrate_congr
    intro x hx
    apply ih
    have := hL x hx
    omega

/-- Extra negative atoms of magnitude at least A are invisible up to a time m
at endpoints k ≥ m−A. All other increments are at most one. -/
theorem cutoff_stable (a : ℕ → ℕ) (ha : Monotone a) (j l : ℕ) (hjl : j ≤ l)
    (m : ℕ) (k : ℤ) (hk : (m:ℤ)-(a j:ℤ) ≤ k) :
    raw (stageAtoms a l) m k = raw (stageAtoms a j) m k := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    rw [raw, raw]
    have trim (v : ℕ) (hv : j ≤ v) :
        integrate (stageAtoms a v) (fun x ↦ raw (stageAtoms a l) m (k-x)) =
        integrate (stageAtoms a j) (fun x ↦ raw (stageAtoms a l) m (k-x)) := by
      induction v, hv using Nat.le_induction with
      | base => rfl
      | succ v hv ihv =>
        have hav : (a j : ℤ) ≤ a v := by exact_mod_cast ha hv
        have eq := overshoot_zero (stageAtoms a l) (stage_le_one a l) m
          (k-(-(a v:ℤ))) (by omega)
        simp only [stageAtoms,integrate,eq,mul_zero,zero_add,ihv]
    rw [trim l hjl]
    apply integrate_congr
    intro x hx
    apply ih
    have := stage_le_one a j x hx
    omega

lemma stage_mass_gt (a : ℕ → ℕ) (j : ℕ) : 0 < stageMass a j := by
  induction j with
  | zero => norm_num [stageMass,stageAtoms,integrate]
  | succ j ih =>
    change 0 < atomWeight j (a j) * 1 + stageMass a j
    have : 0 ≤ atomWeight j (a j) := by unfold atomWeight; positivity
    linarith

lemma stage_drift (a : ℕ → ℕ) (ha : ∀ j, 0 < a j) (j : ℕ) :
    integrate (stageAtoms a j) Int.cast = (1/2 : ℝ)^j := by
  induction j with
  | zero => norm_num [stageAtoms,integrate]
  | succ j ih =>
    simp only [stageAtoms, integrate, ih, atomWeight, Int.cast_neg, Int.cast_natCast,
      pow_succ]
    have h : (a j:ℝ) ≠ 0 := by exact_mod_cast (ha j).ne'
    field_simp
    ring

lemma integrate_nonneg {L : List Atom} (hL : positive L) {f : ℤ → ℝ}
    (hf : ∀ a ∈ L, 0 ≤ f a.1) : 0 ≤ integrate L f := by
  rw [← integrate_zero L]
  exact integrate_mono hL _ _ hf

lemma integrate_pos_of_atom {L : List Atom} (hL : positive L) {f : ℤ → ℝ}
    (hf : ∀ a ∈ L, 0 ≤ f a.1) (x : Atom) (hx : x ∈ L)
    (hw : 0 < x.2) (hfx : 0 < f x.1) : 0 < integrate L f := by
  induction L with
  | nil => simp at hx
  | cons a L ih =>
    have hp : positive L := fun y hy ↦ hL y (by simp [hy])
    have hrest : ∀ y ∈ L, 0 ≤ f y.1 := fun y hy ↦ hf y (by simp [hy])
    change 0 < a.2 * f a.1 + integrate L f
    rcases List.mem_cons.mp hx with h | h
    · subst a
      exact add_pos_of_pos_of_nonneg (mul_pos hw hfx) (integrate_nonneg hp hrest)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (hL a (by simp)) (hf a (by simp))) (ih hp hrest h)

lemma raw_nonneg {L : List Atom} (hL : positive L) (n : ℕ) (k : ℤ) : 0 ≤ raw L n k := by
  induction n generalizing k with
  | zero => simp [raw,apply_ite]
  | succ n ih => exact integrate_nonneg hL (fun _ _ ↦ ih _)

lemma base_atom (a : ℕ → ℕ) (j : ℕ) : ((0,1) : Atom) ∈ stageAtoms a j := by
  induction j with
  | zero => simp [stageAtoms]
  | succ j ih => simp [stageAtoms,ih]

lemma raw_pos (a : ℕ → ℕ) (j n : ℕ) : 0 < raw (stageAtoms a j) n 0 := by
  induction n with
  | zero => norm_num [raw]
  | succ n ih =>
    rw [raw]
    apply integrate_pos_of_atom (f := fun x ↦ raw (stageAtoms a j) n (0-x))
      (stage_positive a j) (fun _ _ ↦ raw_nonneg (stage_positive a j) _ _)
      (0,1) (base_atom a j) (by norm_num)
    simpa using ih

def normalized (a : ℕ → ℕ) (j n : ℕ) : ℝ := raw (stageAtoms a j) n 0 / (stageMass a j)^n

theorem stage_bad (a : ℕ → ℕ) (ha : ∀ i, 0 < a i) (j : ℕ)
    (s : ℕ → ℕ) (hs : Tendsto s atTop atTop) (hlo : ∀ᶠ n in atTop, 1 ≤ s n)
    (hhi : ∀ᶠ n in atTop, s n ≤ n) (M : ℝ) (hM : 0 < M) (N : ℕ) :
    ∃ n ≥ N, M < normalized a j (n-s n) / normalized a j n := by
  have h := stage_drift a ha j
  have hd : 0 < integrate (stageAtoms a j) Int.cast := by rw [h]; positivity
  obtain ⟨t,ht⟩ := strictly_tilt hd
  let z := integrate (stageAtoms a j) (fun x ↦ Real.exp (-t*x))
  have hz : 0 < z := integrate_pos_of_atom (stage_positive a j)
    (fun _ _ ↦ (Real.exp_pos _).le) (0,1) (base_atom a j) (by norm_num) (Real.exp_pos _)
  have hW := stage_mass_gt a j
  apply unbounded_ratios (normalized a j) (fun n ↦ div_pos (raw_pos a j n) (pow_pos hW n))
    (ρ := z / stageMass a j) (div_pos hz hW) ((div_lt_one hW).mpr ht) _ s hs hlo hhi hM N
  intro n
  rw [normalized,div_pow]
  apply div_le_div_of_nonneg_right _ (pow_nonneg hW.le _)
  simpa [z] using raw_tilt_bound (stageAtoms a j) (stage_positive a j) t n 0

end SparseWalk

/-! A diagonal distribution whose finite-stage return ratios grow without bound. -/
noncomputable section
open Filter
open scoped Topology
namespace SparseWalk

def admissibleTime (a : ℕ → ℕ) (s : ℕ → ℕ) (j n : ℕ) : Prop :=
  j+1 ≤ n ∧ a j < n ∧ s n ≤ n ∧
    (j+1 : ℕ) < normalized a (j+1) (n-s n) / normalized a (j+1) n

lemma exists_time (a s : ℕ → ℕ) (ha : ∀ i, 0 < a i) (hs : Tendsto s atTop atTop)
    (hhi : ∀ᶠ n in atTop, s n ≤ n) (j : ℕ) : ∃ n, admissibleTime a s j n := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp hhi
  obtain ⟨n,hn,hr⟩ := stage_bad a ha (j+1) s hs (hs.eventually_ge_atTop 1) hhi
    (j+1 : ℕ) (by positivity) (max K (max (j+1) (a j+1)))
  exact ⟨n,by unfold admissibleTime; exact ⟨by omega,by omega,hK n (by omega),hr⟩⟩

open Classical in
def chooseTime (a s : ℕ → ℕ) (j : ℕ) : ℕ :=
  if h : ∃ n, admissibleTime a s j n then Nat.find h else 0

lemma chooseTime_spec (a s : ℕ → ℕ) (ha : ∀ i, 0 < a i) (hs : Tendsto s atTop atTop)
    (hhi : ∀ᶠ n in atTop, s n ≤ n) (j : ℕ) :
    admissibleTime a s j (chooseTime a s j) := by
  classical
  have h := exists_time a s ha hs hhi j
  simpa [chooseTime, dif_pos h] using Nat.find_spec h

/-- On advancing a stage, retain the prefix and fill the unused tail with the
new jump length. The dummy tail never enters the stage's convolution. -/
def approxLaw (s : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | j+1, i => if i ≤ j then approxLaw s j i else chooseTime (approxLaw s j) s j + 1

def magnitude (s : ℕ → ℕ) (i : ℕ) := approxLaw s i i
def witnessTime (s : ℕ → ℕ) (j : ℕ) := chooseTime (approxLaw s j) s j

lemma approx_pos (s : ℕ → ℕ) (j i : ℕ) : 0 < approxLaw s j i := by
  induction j generalizing i with
  | zero => simp [approxLaw]
  | succ j ih => simp only [approxLaw]; split <;> first | apply ih | omega

lemma magnitude_pos (s : ℕ → ℕ) (i : ℕ) : 0 < magnitude s i := approx_pos s i i

lemma approx_eq (s : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) :
    approxLaw s j i = magnitude s i := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ j hj ih => simpa [approxLaw,hj] using ih

lemma next_magnitude (s : ℕ → ℕ) (j : ℕ) : magnitude s (j+1) = witnessTime s j + 1 := by
  simp [magnitude,approxLaw,witnessTime]

lemma stage_congr {a b : ℕ → ℕ} (j : ℕ) (h : ∀ i < j, a i = b i) :
    stageAtoms a j = stageAtoms b j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [stageAtoms,h j (by omega),ih (fun i hi ↦ h i (by omega))]

lemma witness_spec (s : ℕ → ℕ) (hs : Tendsto s atTop atTop) (hhi : ∀ᶠ n in atTop, s n ≤ n)
    (j : ℕ) : admissibleTime (magnitude s) s j (witnessTime s j) := by
  have h := chooseTime_spec (approxLaw s j) s (approx_pos s j) hs hhi j
  have heq := stage_congr (a := approxLaw s j) (b := magnitude s) (j+1)
      (fun i hi ↦ approx_eq s (by omega))
  simpa only [admissibleTime, normalized, stageMass, heq, magnitude, witnessTime] using h

lemma magnitude_strictMono (s : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    (hhi : ∀ᶠ n in atTop, s n ≤ n) : StrictMono (magnitude s) := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [next_magnitude]
  exact (witness_spec s hs hhi j).2.1.trans (Nat.lt_succ_self _)

/-- The inequality survives renormalization by any larger positive mass. -/
lemma normalization_ratio (A B m n : ℝ) (hA : 0 < A) (hB : 0 < B) (hm : 0 < m)
    (hmn : m ≤ n) (t d : ℕ) :
    (A/m^t)/(B/m^(t+d)) ≤ (A/n^t)/(B/n^(t+d)) := by
  have hn := hm.trans_le hmn
  have eq (u : ℝ) (hu : 0 < u) : (A/u^t)/(B/u^(t+d)) = (A/B)*u^d := by
    rw [pow_add]
    field_simp
  rw [eq m hm,eq n hn]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le hmn d) (div_pos hA hB).le

/-- An arbitrary normalized return law agreeing with all applicable cutoffs
has infinitely many arbitrarily large backward ratios. -/
theorem arbitrarily_bad_full (s : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    (hhi : ∀ᶠ n in atTop, s n ≤ n) (W : ℝ)
    (hW : ∀ j, stageMass (magnitude s) j ≤ W) (p : ℕ → ℝ)
    (hp : ∀ j m, m ≤ magnitude s j → p m = raw (stageAtoms (magnitude s) j) m 0 / W^m)
    (j : ℕ) : ∃ n ≥ j+1, (j+1 : ℕ) < p (n-s n) / p n := by
  let n := witnessTime s j
  obtain ⟨hjn,_,hsn,hbad⟩ := witness_spec s hs hhi j
  have hb : n ≤ magnitude s (j+1) := by rw [next_magnitude]; exact Nat.le_succ _
  refine ⟨n,hjn,?_⟩
  rw [hp (j+1) n hb, hp (j+1) (n-s n) ((Nat.sub_le ..).trans hb)]
  apply hbad.trans_le
  unfold normalized
  have hm := stage_mass_gt (magnitude s) (j+1)
  have he := normalization_ratio _ _ _ _ (raw_pos (magnitude s) (j+1) (n-s n))
    (raw_pos (magnitude s) (j+1) n) hm (hW (j+1)) (n-s n) (s n)
  have hsn' : s n ≤ n := hsn
  simpa only [Nat.sub_add_cancel hsn'] using he

theorem full_not_tendsto (s : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    (hhi : ∀ᶠ n in atTop, s n ≤ n) (W : ℝ)
    (hW : ∀ j, stageMass (magnitude s) j ≤ W) (p : ℕ → ℝ)
    (hp : ∀ j m, m ≤ magnitude s j → p m = raw (stageAtoms (magnitude s) j) m 0 / W^m) :
    ¬ Tendsto (fun n ↦ p (n-s n) / p n) atTop (𝓝 1) := by
  intro ht
  obtain ⟨K,hK⟩ := eventually_atTop.mp (ht.eventually_lt_const (by norm_num : (1:ℝ)<2))
  obtain ⟨n,hn,hr⟩ := arbitrarily_bad_full s hs hhi W hW p hp (K+2)
  have he := hK n (by omega)
  norm_num only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at hr
  linarith [Nat.cast_nonneg (α := ℝ) K]

/-- The concrete time shift in the disproof of the question. -/
def logShift (n : ℕ) : ℕ := ⌊Real.log (n:ℝ)⌋₊

lemma logShift_tendsto : Tendsto logShift atTop atTop :=
  tendsto_nat_floor_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

lemma logShift_le (n : ℕ) : logShift n ≤ n :=
  Nat.floor_le_of_le (Real.log_le_self (Nat.cast_nonneg n))

lemma logShift_growth : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, (logShift n : ℝ) ≤ C * Real.log (n:ℝ) := by
  refine ⟨1,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  simpa [logShift] using Nat.floor_le (Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn))

end SparseWalk

open scoped BigOperators ENNReal NNReal
open MeasureTheory

namespace SparseWalk

def jump (a : ℕ → ℕ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | i + 2 => -(a i : ℤ)

noncomputable def labelWeight (a : ℕ → ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | i + 2 => (1 / 2 : ℝ) ^ (i + 1) / (a i : ℝ)

noncomputable def totalMass (a : ℕ → ℕ) : ℝ :=
  2 + ∑' i, (1 / 2 : ℝ) ^ (i + 1) / (a i : ℝ)

noncomputable def labelLaw (a : ℕ → ℕ) : Measure ℕ :=
  Measure.sum (fun m => ENNReal.ofReal (labelWeight a m / totalMass a) • Measure.dirac m)



theorem geometric_jump_mass : HasSum (fun i : ℕ => (1 / 2 : ℝ) ^ (i + 1)) 1 := by
  simpa [pow_succ] using hasSum_geometric_two.mul_right (1 / 2 : ℝ)

theorem negative_weights_summable {a : ℕ → ℕ} (ha : ∀ i, 0 < a i) :
    Summable (fun i => (1 / 2 : ℝ) ^ (i + 1) / (a i : ℝ)) := by
  apply Summable.of_nonneg_of_le (fun i => by positivity) _ geometric_jump_mass.summable
  intro i
  exact div_le_self (by positivity) (by exact_mod_cast ha i)

theorem labelWeight_nonneg (a : ℕ → ℕ) (m : ℕ) : 0 ≤ labelWeight a m := by
  match m with
  | 0 | 1 => norm_num [labelWeight]
  | n + 2 => simp only [labelWeight]; positivity

theorem totalMass_ge_two (a : ℕ → ℕ) : 2 ≤ totalMass a := by
  have h : 0 ≤ ∑' i, (1 / 2 : ℝ) ^ (i + 1) / (a i : ℝ) :=
    tsum_nonneg (fun i => by positivity)
  unfold totalMass
  linarith

theorem labelWeight_summable {a : ℕ → ℕ} (ha : ∀ i, 0 < a i) :
    Summable (labelWeight a) :=
  (summable_nat_add_iff 2).mp (negative_weights_summable ha)

theorem tsum_labelWeight {a : ℕ → ℕ} (ha : ∀ i, 0 < a i) :
    ∑' m, labelWeight a m = totalMass a := by
  rw [← (labelWeight_summable ha).sum_add_tsum_nat_add 2]
  norm_num [Finset.sum_range_succ, labelWeight, totalMass]

theorem truncated_mass_le {a : ℕ → ℕ} (ha : ∀ i, 0 < a i) (j : ℕ) :
    2 + ∑ i ∈ Finset.range j, (1 / 2 : ℝ) ^ (i + 1) / (a i : ℝ) ≤ totalMass a := by
  exact add_le_add_right ((negative_weights_summable ha).sum_le_tsum _ (fun i _ => by positivity)) 2

theorem labelLaw_singleton (a : ℕ → ℕ) (m : ℕ) :
    labelLaw a {m} = ENNReal.ofReal (labelWeight a m / totalMass a) := by
  classical
  rw [labelLaw, Measure.sum_apply _ (measurableSet_singleton _), tsum_eq_single m]
  · simp
  · intro b hb
    simp [Measure.dirac_apply' _ (measurableSet_singleton _), hb]

theorem labelLaw_real_singleton (a : ℕ → ℕ) (m : ℕ) :
    (labelLaw a).real {m} = labelWeight a m / totalMass a := by
  rw [Measure.real, labelLaw_singleton, ENNReal.toReal_ofReal]
  exact div_nonneg (labelWeight_nonneg a m) (by linarith [totalMass_ge_two a])

theorem labelLaw_probability {a : ℕ → ℕ} (ha : ∀ i, 0 < a i) :
    IsProbabilityMeasure (labelLaw a) := by
  constructor
  rw [labelLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => div_nonneg (labelWeight_nonneg a i)
    (by linarith [totalMass_ge_two a])) ((labelWeight_summable ha).div_const _),
    tsum_div_const, tsum_labelWeight ha, div_self (by linarith [totalMass_ge_two a]),
    ENNReal.ofReal_one]

theorem jump_integrable {a : ℕ → ℕ} (ha : ∀ i, 0 < a i) :
    Integrable (fun m => (jump a m : ℝ)) (labelLaw a) := by
  apply integrable_sum_dirac (fun _ => ENNReal.ofReal_ne_top)
  apply (summable_nat_add_iff 2).mp
  refine (geometric_jump_mass.summable.div_const (totalMass a)).congr (fun i => ?_)
  have hai : 0 < (a i : ℝ) := by exact_mod_cast ha i
  rw [ENNReal.toReal_ofReal (div_nonneg (labelWeight_nonneg a _) (by linarith [totalMass_ge_two a]))]
  simp [jump, labelWeight]
  field_simp

theorem jump_integral {a : ℕ → ℕ} (ha : ∀ i, 0 < a i) :
    ∫ m, (jump a m : ℝ) ∂labelLaw a = 0 := by
  rw [labelLaw, integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_ofReal (div_nonneg (labelWeight_nonneg a _) (by linarith [totalMass_ge_two a])),
    smul_eq_mul]
  let f := fun m => labelWeight a m / totalMass a * (jump a m : ℝ)
  change ∑' m, f m = 0
  have ht : HasSum (fun i => f (i + 2)) (-(1 / totalMass a)) := by
    have eqfun : (fun i => f (i + 2)) = (fun i : ℕ => -((1/2 : ℝ)^(i+1) / totalMass a)) := by
      funext i
      have hai : 0 < (a i : ℝ) := by exact_mod_cast ha i
      simp [f, labelWeight, jump]
      field_simp
    rw [eqfun]
    exact (geometric_jump_mass.div_const (totalMass a)).neg
  have hs : Summable f := (summable_nat_add_iff 2).mp ht.summable
  rw [← hs.sum_add_tsum_nat_add 2, ht.tsum_eq]
  simp [Finset.sum_range_succ, f, jump, labelWeight]



theorem stageMass_eq_sum (a : ℕ → ℕ) (j : ℕ) :
    stageMass a j = 2 + ∑ i ∈ Finset.range j, (1 / 2 : ℝ) ^ (i + 1) / (a i : ℝ) := by
  induction j with
  | zero => norm_num [stageMass, stageAtoms, integrate]
  | succ i ih =>
    change atomWeight i (a i) * 1 + stageMass a i = _
    rw [ih, Finset.sum_range_succ]
    unfold atomWeight
    ring

theorem stageMass_le_totalMass {a : ℕ → ℕ} (ha : ∀ i, 0 < a i) (j : ℕ) :
    stageMass a j ≤ totalMass a := by
  rw [stageMass_eq_sum]
  exact truncated_mass_le ha j

theorem totalMass_sub_stageMass {a : ℕ → ℕ} (ha : ∀ i, 0 < a i) (j : ℕ) :
    totalMass a - stageMass a j =
      ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + j + 1) / (a (i + j) : ℝ) := by
  rw [stageMass_eq_sum, totalMass, ← (negative_weights_summable ha).sum_add_tsum_nat_add j]
  ring

theorem totalMass_sub_stageMass_le {a : ℕ → ℕ} (ha : ∀ i, 0 < a i) (hm : Monotone a) (j : ℕ) :
    totalMass a - stageMass a j ≤ (1/2 : ℝ)^j / (a j : ℝ) := by
  rw [totalMass_sub_stageMass ha]
  have hg : HasSum (fun i : ℕ => (1 / 2 : ℝ) ^ (i + j + 1)) ((1 / 2 : ℝ)^j) := by
    simpa only [show ∀ i : ℕ, i + j + 1 = i + 1 + j by omega, pow_add _ (_ + 1), one_mul] using
      geometric_jump_mass.mul_right ((1/2 : ℝ)^j)
  rw [← (hg.div_const (a j : ℝ)).tsum_eq]
  apply Summable.tsum_le_tsum _ ((summable_nat_add_iff j).mpr (negative_weights_summable ha))
    (hg.div_const (a j : ℝ)).summable
  intro i
  exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast ha j)
    (by exact_mod_cast hm (Nat.le_add_left j i))

end SparseWalk

/-! Independent increments on their countable product sample space and
finite convolution after the impossible negative jumps have been discarded. -/
noncomputable section
open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Topology ENNReal
namespace SparseWalk

abbrev labelProduct (μ : Measure ℕ) [IsProbabilityMeasure μ] : Measure (ℕ → ℕ) :=
  Measure.infinitePi fun _ : ℕ ↦ μ

def posAt (v : ℕ → ℤ) (n : ℕ) (ω : ℕ → ℕ) : ℤ := ∑ i ∈ range n, v (ω i)

lemma pos_meas (v : ℕ → ℤ) (n : ℕ) : Measurable (posAt v n) := by
  apply Finset.measurable_fun_sum
  intro i _
  exact (measurable_of_countable v).comp (measurable_pi_apply i)

lemma pos_bound {v : ℕ → ℤ} (hv : ∀ m, v m ≤ 1) (n : ℕ) (ω : ℕ → ℕ) :
    posAt v n ω ≤ n := by
  calc
    _ ≤ ∑ _i ∈ range n, (1:ℤ) := Finset.sum_le_sum fun i _ ↦ hv (ω i)
    _ = _ := by simp

lemma pos_succ (v : ℕ → ℤ) (n : ℕ) (ω : ℕ → ℕ) :
    posAt v (n+1) ω = posAt v n ω + v (ω n) := Finset.sum_range_succ _ _

lemma label_indep (μ : Measure ℕ) [IsProbabilityMeasure μ] (v : ℕ → ℤ) :
    iIndepFun (fun i (ω : ℕ → ℕ) ↦ v (ω i)) (labelProduct μ) :=
  iIndepFun_infinitePi (fun _ ↦ measurable_of_countable v)

lemma label_map (μ : Measure ℕ) [IsProbabilityMeasure μ] (v : ℕ → ℤ) (i : ℕ) :
    (labelProduct μ).map (fun ω ↦ v (ω i)) = μ.map v := by
  calc
    _ = ((labelProduct μ).map (fun ω ↦ ω i)).map v :=
      (Measure.map_map (measurable_of_countable v) (measurable_pi_apply i)).symm
    _ = _ := congrArg (Measure.map v) (Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) i)

lemma past_indep (μ : Measure ℕ) [IsProbabilityMeasure μ] (v : ℕ → ℤ) (n : ℕ) :
    IndepFun (fun ω : ℕ → ℕ ↦ ω n) (posAt v n) (labelProduct μ) := by
  have h : iIndepFun (fun i (ω : ℕ → ℕ) ↦ ω i) (labelProduct μ) :=
    iIndepFun_infinitePi (X := fun _ ↦ id) (fun _ ↦ measurable_id)
  have hp := h.indepFun_finset ({n} : Finset ℕ) (range n) (by simp) (fun i ↦ measurable_pi_apply i)
  let left : ((i : ({n} : Finset ℕ)) → ℕ) → ℕ := fun H ↦ H ⟨n, by simp⟩
  let right : ((i : range n) → ℕ) → ℤ := fun H ↦ ∑ i, v (H i)
  have hright : Measurable right :=
    Finset.measurable_fun_sum _ (fun i _ ↦ (measurable_of_countable v).comp (measurable_pi_apply i))
  have hh := hp.comp (show Measurable left from measurable_pi_apply _) hright
  change IndepFun (fun ω : ℕ → ℕ ↦ ω n) (fun ω ↦ ∑ i : range n, v (ω i)) _ at hh
  have he (ω : ℕ → ℕ) : (∑ i : range n, v (ω i)) = posAt v n ω := by
    exact Finset.sum_attach (range n) (fun i ↦ v (ω i))
  simpa only [he] using hh

lemma coordinate_mass (μ : Measure ℕ) [IsProbabilityMeasure μ] (n m : ℕ) :
    (labelProduct μ) {ω | ω n = m} = μ {m} := by
  have h := congrArg (fun ν : Measure ℕ ↦ ν {m}) (Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) n)
  exact (Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton m)).symm.trans h

lemma finite_step (μ : Measure ℕ) [IsProbabilityMeasure μ] (v : ℕ → ℤ)
    (hv : ∀ m, v m ≤ 1) (n : ℕ) (k : ℤ) (L : ℕ)
    (outside : ∀ m ≥ L, (n : ℤ) + v m < k) :
    (labelProduct μ).real {ω | posAt v (n+1) ω = k} =
      ∑ m ∈ range L, μ.real {m} * (labelProduct μ).real {ω | posAt v n ω = k - v m} := by
  let E (m : ℕ) : Set (ℕ → ℕ) := {ω | ω n = m} ∩ {ω | posAt v n ω = k - v m}
  have heq : {ω | posAt v (n+1) ω = k} = ⋃ m ∈ range L, E m := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop, E, Set.mem_inter_iff]
    rw [pos_succ]
    constructor
    · intro h
      refine ⟨ω n, ?_, rfl, by omega⟩
      by_contra! hlarge
      have := outside (ω n) hlarge
      have := pos_bound hv n ω
      omega
    · rintro ⟨m, _, rfl, hm⟩
      omega
  have hd : Set.PairwiseDisjoint (↑(range L)) E := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun ω hi hj ↦ hij (hi.1.symm.trans hj.1)
  have hm (i : ℕ) : MeasurableSet (E i) :=
    (measurableSet_eq_fun (measurable_pi_apply n) measurable_const).inter
      (measurableSet_eq_fun (pos_meas v n) measurable_const)
  rw [heq, measureReal_biUnion_finset hd (fun i _ ↦ hm i)]
  apply Finset.sum_congr rfl
  intro m _
  have h := (past_indep μ v n).measure_inter_preimage_eq_mul {m} {k-v m}
    (measurableSet_singleton _) (measurableSet_singleton _)
  change ((labelProduct μ) (E m)).toReal = _ * _
  change (labelProduct μ) (E m) = (labelProduct μ) {ω | ω n = m} * _ at h
  rw [h, ENNReal.toReal_mul, coordinate_mass]
  rfl

lemma jump_le_one (a : ℕ → ℕ) (m : ℕ) : jump a m ≤ 1 := by
  rcases m with _ | (_ | i) <;> simp [jump]

lemma sum_stage (a : ℕ → ℕ) (j : ℕ) (f : ℤ → ℝ) :
    (∑ m ∈ range (j+2), labelWeight a m * f (jump a m)) = integrate (stageAtoms a j) f := by
  induction j with
  | zero => simp [Finset.sum_range_succ, labelWeight, jump, stageAtoms, integrate]
  | succ j ih =>
    rw [show j+1+2 = (j+2)+1 by omega, Finset.sum_range_succ, ih]
    simp [labelWeight, jump, stageAtoms, integrate, atomWeight, add_comm]

lemma true_cutoff (μ : Measure ℕ) [IsProbabilityMeasure μ] (a : ℕ → ℕ) (ha : Monotone a)
    (W : ℝ) (_hW : 0 < W) (hm : ∀ m, μ.real {m} = labelWeight a m / W)
    (j n : ℕ) (k : ℤ) (hk : (n : ℤ) - a j ≤ k) :
    (labelProduct μ).real {ω | posAt (jump a) n ω = k} = raw (stageAtoms a j) n k / W^n := by
  induction n generalizing k with
  | zero =>
    by_cases hz : k = 0
    · subst k
      simp [posAt, raw]
    · simp [posAt, raw, hz, Ne.symm hz]
  | succ n ih =>
    have hout (m : ℕ) (hm' : j+2 ≤ m) : (n : ℤ) + jump a m < k := by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ m by omega)
      have hai : a j ≤ a i := ha (by omega)
      simp only [jump]
      omega
    rw [finite_step μ _ (jump_le_one a) n k (j+2) hout]
    calc
      _ = ∑ m ∈ range (j+2), (labelWeight a m * raw (stageAtoms a j) n (k - jump a m)) / W^(n+1) := by
        apply Finset.sum_congr rfl
        intro m _
        have := jump_le_one a m
        rw [hm, ih _ (by omega), pow_succ]
        ring
      _ = _ := by rw [← Finset.sum_div, sum_stage a j (fun x ↦ raw (stageAtoms a j) n (k-x)), raw]

end SparseWalk

/-! The negation is stated with the two definitions of the official statement unfolded.
This lets the module be checked without importing the official placeholder. -/
noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Topology ENNReal
namespace SparseWalk

theorem fullDisproof :
    ¬ (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P],
      ∀ X : ℕ → Ω → ℤ,
        (∀ i, Measurable (X i)) →
        iIndepFun X P →
        (∀ i, Measure.map (X i) P = Measure.map (X 0) P) →
        Integrable (fun ω => (X 0 ω : ℝ)) P →
        (∫ ω, (X 0 ω : ℝ) ∂P) = 0 →
        (∀ u b : ℤ, 1 < u → ∃ z ∈ {z | 0 < P {ω | X 0 ω = z}}, ¬u ∣ z-b) →
        ∀ (s : ℕ → ℕ) (z : ℕ → ℤ),
          (∃ C : ℝ, ∀ᶠ n : ℕ in atTop, (s n : ℝ) ≤ C * Real.log (n : ℝ)) →
          (∃ B : ℤ, ∀ᶠ n : ℕ in atTop, |z n| ≤ B) →
          Tendsto (fun n =>
            (P {ω | (∑ i ∈ range (n-s n), X i ω) = -z n}).toReal /
            (P {ω | (∑ i ∈ range n, X i ω) = 0}).toReal) atTop (𝓝 1)) := by
  intro H
  let a := magnitude logShift
  have ha : ∀ i, 0 < a i := magnitude_pos logShift
  have hle : ∀ᶠ n in atTop, logShift n ≤ n := .of_forall logShift_le
  have ham : Monotone a := (magnitude_strictMono _ logShift_tendsto hle).monotone
  let μ := labelLaw a
  let _ : IsProbabilityMeasure μ := labelLaw_probability ha
  let P := labelProduct μ
  let X := fun (i : ℕ) (ω : ℕ → ℕ) => jump a (ω i)
  let g := fun m => (jump a m : ℝ)
  let e := fun ω : ℕ → ℕ => ω 0
  have hme : Measurable e := measurable_pi_apply 0
  have hmg : Measurable g := measurable_of_countable _
  have hmap : P.map e = μ := Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) 0
  have hi : Integrable (fun ω => (X 0 ω : ℝ)) P := by
    have h : Integrable g (P.map e) := by rw [hmap]; exact jump_integrable ha
    exact (integrable_map_measure hmg.aestronglyMeasurable hme.aemeasurable).mp h
  have hmean : ∫ ω, (X 0 ω : ℝ) ∂P = 0 := by
    calc
      _ = ∫ m, g m ∂(P.map e) := (integral_map hme.aemeasurable hmg.aestronglyMeasurable).symm
      _ = 0 := by rw [hmap]; exact jump_integral ha
  have hW : 0 < totalMass a := by linarith [totalMass_ge_two a]
  have atom (m : ℕ) (hm : labelWeight a m = 1) : 0 < P {ω | X 0 ω = jump a m} := by
    have hp : 0 < P {ω | ω 0 = m} := by
      rw [show P {ω | ω 0 = m} = μ {m} from coordinate_mass μ 0 m,
        show μ {m} = _ from labelLaw_singleton a m, hm]
      exact ENNReal.ofReal_pos.mpr (one_div_pos.mpr hW)
    exact hp.trans_le (measure_mono (fun ω h => congrArg (jump a) h))
  have span : ∀ u b : ℤ, 1 < u → ∃ z ∈ {z | 0 < P {ω | X 0 ω = z}}, ¬u ∣ z-b := by
    intro u b hu
    by_cases hd : u ∣ 0-b
    · refine ⟨1, atom 1 rfl, ?_⟩
      intro hh
      have h1 : u ∣ 1 := by simpa using Int.dvd_sub hh hd
      exact (not_le_of_gt hu) (Int.le_of_dvd (by norm_num) h1)
    · exact ⟨0, atom 0 rfl, hd⟩
  have ht := H (ℕ → ℕ) P X (fun i => (measurable_of_countable (jump a)).comp (measurable_pi_apply i))
    (label_indep μ (jump a))
    (fun i => (label_map μ (jump a) i).trans (label_map μ (jump a) 0).symm)
    hi hmean span logShift (fun _ => 0) logShift_growth
    (⟨0, .of_forall (fun _ => by simp)⟩)
  let p := fun n => P.real {ω | posAt (jump a) n ω = 0}
  have hp (j m : ℕ) (hm : m ≤ a j) : p m = raw (stageAtoms a j) m 0 / (totalMass a)^m := by
    apply true_cutoff μ a ham _ hW (labelLaw_real_singleton a) j m 0
    exact sub_nonpos.mpr (by exact_mod_cast hm)
  apply full_not_tendsto logShift logShift_tendsto hle (totalMass a)
    (stageMass_le_totalMass ha) p hp
  simpa only [p, Measure.real, posAt, X, neg_zero] using ht

end SparseWalk

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511513.main) := SparseWalk.fullDisproof
