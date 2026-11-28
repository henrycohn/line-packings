module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part307.Row30205Box307.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part307.Row30205Box307.Bounds

/-! # Gram and frame checks on coherence interval 307
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box307_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box307_gram51_left.bind (run signs 32 0x20b7b296b09672b5706370b260b2906276a0b2a0ba7060ba60b992b690b6b296b096ba86a28672b5a894825460b37083a072905260b1b091a0515431b2a0ba70a97098303120))).map Grid.toRows)
private def box307_gram52_run0 : Option (Grid 12) := box307_gram52_run0Rows.map Grid.ofRows
private theorem box307_gram52_run0_eq : (box307_gram51_left.bind (run signs 32 0x20b7b296b09672b5706370b260b2906276a0b2a0ba7060ba60b992b690b6b296b096ba86a28672b5a894825460b37083a072905260b1b091a0515431b2a0ba70a97098303120)) = box307_gram52_run0 := by decide +kernel

private def box307_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box307_gram52_run0.bind (run signs 3 0x20b7b296b096))).map Grid.toRows)
private def box307_gram52_run32 : Option (Grid 12) := box307_gram52_run32Rows.map Grid.ofRows
private theorem box307_gram52_run32_eq : (box307_gram52_run0.bind (run signs 3 0x20b7b296b096)) = box307_gram52_run32 := by decide +kernel

private theorem box307_gram52_run : box307_gram51_left.bind (run signs 35 0x20b7b296b09672b5706370b260b2906276a0b2a0ba7060ba60b992b690b6b296b096ba86a28672b5a894825460b37083a072905260b1b091a0515431b2a0ba70a97098303120) = box307_gram52_run32 :=
  run_from_eq signs 32 3 0x20b7b296b09672b5706370b260b2906276a0b2a0ba7060ba60b992b690b6b296b096ba86a28672b5a894825460b37083a072905260b1b091a0515431b2a0ba70a97098303120 box307_gram52_run0_eq (box307_gram52_run32_eq)

def box307_gram52 : Tree 12 := .close 35 0x20b7b296b09672b5706370b260b2906276a0b2a0ba7060ba60b992b690b6b296b096ba86a28672b5a894825460b37083a072905260b1b091a0515431b2a0ba70a97098303120
theorem box307_gram52_checked : box307_gram52.checkToFrom signs ((TwelveFrame.finish placements) bounds307) box307_gram51_left = true :=
  Tree.checkToFrom_close_eq box307_gram52_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
