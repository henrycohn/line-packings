module

public import LinePackings.Census.PackedDiskBridge.FaceSimulation
public import LinePackings.Census.PackedDiskBridge.GeometricEncoding
public import LinePackings.Census.PackedDiskBridge.TableMatch
import LinePackings.Census.EdgePrefixes
import LinePackings.Geometry.BoundedCornerWeights
import LinePackings.Geometry.Contact.ContactGirth

/-! # From the geometric disk to the packed census

Open the first region, follow the actual finite raw face derivation
inside the packed path search, then repeat along the peeling trace. The
terminal packing supplies the signed contacts and corner weights needed
by the packed guards at the earlier stages.
-/

public section
namespace LinePackings.Census.PackedDiskBridge
open PackedDisk (PS Reach mkPar FitsFace root)

/-- All three initial path invariants come from the current geometric
prefix and the first directed edge of its pending region. -/
private theorem start_of_prefix {N K cap a b : ℕ} {s : RawState} {tail : List ℕ}
    {pending : List (List ℕ)} (bounds : PrefixBounds N K s) (hmax : N ≤ 12)
    (hk : 3 ≤ K) (hc : 3 ≤ cap) (hr : s.regions = (a::b::tail)::pending) :
    let D : Disk := ⟨a::b::tail,pending,a,boundaryEdges (a::b::tail)⟩
    let p := startPath K s a b
    PathShape N K cap s.nextVertex D p (cap-2) 1 ∧
      RepresentsPath K D p 1 (encodeState N K s) ∧
      Inventory K D.pairs s.faces s.nextVertex s := by
  let B := a::b::tail
  have hmem : B ∈ s.regions := hr ▸ List.mem_cons_self
  obtain ⟨_,simple,assigned⟩ := bounds.boundary B hmem
  have hlo := bounds.fresh_ge
  have hhi := bounds.fresh_le
  have lt24 (v : ℕ) (hv : v ∈ B) : v < 24 := by have := assigned v hv; omega
  have len : B.length ≤ 24 := by
    have h := simple.length_le_of_subset (l₂ := List.range 24)
      (fun _ hv => List.mem_range.mpr (lt24 _ hv))
    simpa only [List.length_range] using h
  have first_edge : (a,b) ∈ directedBoundaryEdges B := by
    apply (mem_directedBoundaryEdges_iff_getElem _ _ _).2
    refine ⟨0, by simp [B], rfl, ?_⟩
    have one : 1 < B.length := by simp [B]
    have he : (⟨(0+1)%B.length, Nat.mod_lt _ (by omega)⟩ : Fin B.length) = ⟨1,one⟩ :=
      Fin.ext (Nat.mod_eq_of_lt one)
    exact congrArg B.get he
  have ne := bounds.boundary_distinct a b (List.mem_flatMap.mpr ⟨B,hmem,first_edge⟩)
  exact ⟨PathShape.start hc hhi (assigned _ List.mem_cons_self)
      (assigned _ (List.mem_cons_of_mem _ List.mem_cons_self)) ne,
    RepresentsPath.at_start hk (by omega) hr len lt24,
    ⟨fun key he => bounds.boundaryStored key (List.mem_flatMap.mpr ⟨B,hmem,he⟩),
      bounds.disk_endpoints_assigned, bounds.endpoints_assigned, rfl⟩⟩

/-- Simulate the raw call that completes one face. -/
theorem simulate_step_of_path {N K cap : ℕ} {s t : RawState} {X : Configuration 3 N}
    (hX : IsLinePacking X) (hN : 8 ≤ N) (hmax : N ≤ 12) (hk : 3 ≤ K) (hcap : cap ≤ 8)
    (before : PrefixBounds N K s) (after : PrefixBounds N K t)
    (edges : RealizesContactEdges X t.edges)
    (fit : ∀ seen : ℕ, (∀ i < 12, seen.testBit i → i < t.nextVertex-K) →
      FitsFace 5 (t.nextVertex-K) (mkPar N K).wt seen (vertexWord t.edges (faceData K t)))
    (step : FiniteSearch.Step terminal (children ⟨N,5,cap⟩ K) s t) :
    Reach (mkPar N K) (encodeState N K s) (encodeState N K t) := by
  obtain ⟨a,b,tail,pending,hr,hc,path⟩ := facePath_of_step step
  obtain ⟨sh,rep,inv⟩ := start_of_prefix before hmax hk hc hr
  have hm : a::b::tail ∈ s.regions := hr ▸ List.mem_cons_self
  obtain ⟨_,simple,labels⟩ := before.boundary _ hm
  exact FacePath.reachesPacked hX hN hmax hk hcap before.fresh_ge rfl simple rfl labels
    before.corners_le after edges fit path sh rep inv

private theorem append_reach {p : PackedDisk.Par} {t : PS} :
    {a b : PS} → Reach p a b → Reach p b t → Reach p a t
  | _, _, .refl _, h => h
  | _, _, .step he route, h => .step he (append_reach route h)

/-- The packed traversal visits the encoding of the last state of this
particular trace. Every face guard uses the weights of the same terminal. -/
theorem PeelingTrace.reachesPacked {N K cap : ℕ} {leaf : RawState} {X : Configuration 3 N}
    (trace : PeelingTrace N K cap leaf) (hX : IsLinePacking X)
    (hN : 8 ≤ N) (hmax : N ≤ 12) (hk : 3 ≤ K) (hcap : cap ≤ 8)
    (realized : RealizesContactEdges X leaf.edges)
    (heavy : (mkPar N K).wt → ∀ i < leaf.nextVertex-K, 10 < cornerWeight K leaf i) :
    Reach (mkPar N K) (root (mkPar N K)) (encodeState N K leaf) := by
  have endBounds := trace.bounds (Fin.last trace.length)
  rw [trace.last] at endBounds
  have hK : K ≤ 12 := by have := endBounds.fresh_ge; have := endBounds.fresh_le; omega
  have reach (i : Fin (trace.length+1)) :
      Reach (mkPar N K) (root (mkPar N K)) (encodeState N K (trace.state i)) := by
    induction i using Fin.induction with
    | zero => rw [trace.first, encodeState_initial hk hK]; exact .refl _
    | succ j ih =>
      apply append_reach ih
      exact simulate_step_of_path hX hN hmax hk hcap (trace.bounds j.castSucc) (trace.bounds j.succ)
        (realized.of_subset (edges_prefix_of_reachable (trace.remaining j.succ)).subset)
        (fun seen allocated => trace.fitsFace j.succ _ seen allocated heavy) (trace.step j)
  simpa only [trace.last] using reach (Fin.last trace.length)

/-- The geometric terminal of an actual strictly starred packing is
reachable in the packed census with its original cut length. -/
theorem reachesPacked_of_bounded_leaf {N K cap : ℕ} {P : LinePacking 3 N}
    (leaf : BoundedPeelingLeaf P K cap) (hN : 8 ≤ N) (hmax : N ≤ 12)
    (hk : 3 ≤ K) (hcap : cap ≤ 8) (hstar : StrictContactStars P.val) :
    Reach (mkPar N K) (root (mkPar N K)) (encodeState N K leaf.state) := by
  have hreal : RealizesContactEdges leaf.indexed.val leaf.state.edges :=
    fun e he => realizes_actualContactEdges _ e (leaf.edges.mem_iff.mp he)
  have hc := half_lt_coherence_of_seven_le (by omega : 7 ≤ N) P.val P.property.1
  exact leaf.trace.reachesPacked leaf.indexed.property hN hmax hk hcap hreal
    (fun _ _ hi => leaf.ten_lt_weight_of_half_lt hc hstar hi)

/-- Apply an exhaustive numerical census to the actual raw leaf. The
match includes the precise in-range index and all its signed corner data. -/
theorem bounded_leaf_matched_by_census {N K K₀ cap size : ℕ} {tab : List ℕ} {P : LinePacking 3 N}
    (leaf : BoundedPeelingLeaf P K cap) (hN : 8 ≤ N) (hmax : N ≤ 12) (hk : 3 ≤ K)
    (hcap : cap ≤ 8) (hstar : StrictContactStars P.val) (hcut : K₀ ≤ K)
    (census : PackedDisk.Census N K₀ tab) (ends : PackedDisk.TableEnds tab size) :
    Matched tab size K leaf.state := by
  have bounds := leaf.trace.bounds (Fin.last leaf.trace.length)
  rw [leaf.trace.last] at bounds
  have hK : K ≤ N := by have := bounds.fresh_ge; have := bounds.fresh_le; omega
  have reach := reachesPacked_of_bounded_leaf leaf hN hmax hk hcap hstar
  have same := sameLeaf_of_bounded_leaf leaf hmax hK
  exact matched_of_packed_census census ends (by omega) hcut hK reach same

end LinePackings.Census.PackedDiskBridge
