module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13176Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13176Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13176 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13176_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13176Pattern row13176Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box13176_3_start : Option (Grid 12) := box13176_3_startRows.map Grid.ofRows
private theorem box13176_3_start_eq : (some (angleStart row13176Pattern row13176Cuts (206004498580110, 206373934487043))) = box13176_3_start := by decide +kernel

private def box13176_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_3_start.bind (run row13176Orientation.signs 32 0x43929342425143212130321092a642a632a6a276a374215492b3a372437276a1a251425121306120321060b842b54375b074b2547254215476a2213042a6b2969286a27682a576a2a251425153414031327061baa27676a54375a1b465a4b1745174b05470544031213051ba86b964b963b993b853b854b754a7b1a7a9b6a8b563723270))).map Grid.toRows)
private def box13176_3_gram0_run0 : Option (Grid 12) := box13176_3_gram0_run0Rows.map Grid.ofRows
private theorem box13176_3_gram0_run0_eq : (box13176_3_start.bind (run row13176Orientation.signs 32 0x43929342425143212130321092a642a632a6a276a374215492b3a372437276a1a251425121306120321060b842b54375b074b2547254215476a2213042a6b2969286a27682a576a2a251425153414031327061baa27676a54375a1b465a4b1745174b05470544031213051ba86b964b963b993b853b854b754a7b1a7a9b6a8b563723270)) = box13176_3_gram0_run0 := by decide +kernel

private def box13176_3_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_3_gram0_run0.bind (run row13176Orientation.signs 32 0x43929342425143212130321092a642a632a6a276a374215492b3a372437276a1a251425121306120321060b842b54375b074b2547254215476a2213042a6b2969286a276))).map Grid.toRows)
private def box13176_3_gram0_run32 : Option (Grid 12) := box13176_3_gram0_run32Rows.map Grid.ofRows
private theorem box13176_3_gram0_run32_eq : (box13176_3_gram0_run0.bind (run row13176Orientation.signs 32 0x43929342425143212130321092a642a632a6a276a374215492b3a372437276a1a251425121306120321060b842b54375b074b2547254215476a2213042a6b2969286a276)) = box13176_3_gram0_run32 := by decide +kernel

private def box13176_3_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_3_gram0_run32.bind (run row13176Orientation.signs 2 0x43929342))).map Grid.toRows)
private def box13176_3_gram0_run64 : Option (Grid 12) := box13176_3_gram0_run64Rows.map Grid.ofRows
private theorem box13176_3_gram0_run64_eq : (box13176_3_gram0_run32.bind (run row13176Orientation.signs 2 0x43929342)) = box13176_3_gram0_run64 := by decide +kernel

private theorem box13176_3_gram0_run : box13176_3_start.bind (run row13176Orientation.signs 66 0x43929342425143212130321092a642a632a6a276a374215492b3a372437276a1a251425121306120321060b842b54375b074b2547254215476a2213042a6b2969286a27682a576a2a251425153414031327061baa27676a54375a1b465a4b1745174b05470544031213051ba86b964b963b993b853b854b754a7b1a7a9b6a8b563723270) = box13176_3_gram0_run64 :=
  run_from_eq row13176Orientation.signs 32 34 0x43929342425143212130321092a642a632a6a276a374215492b3a372437276a1a251425121306120321060b842b54375b074b2547254215476a2213042a6b2969286a27682a576a2a251425153414031327061baa27676a54375a1b465a4b1745174b05470544031213051ba86b964b963b993b853b854b754a7b1a7a9b6a8b563723270 box13176_3_gram0_run0_eq (run_from_eq row13176Orientation.signs 32 2 0x43929342425143212130321092a642a632a6a276a374215492b3a372437276a1a251425121306120321060b842b54375b074b2547254215476a2213042a6b2969286a276 box13176_3_gram0_run32_eq (box13176_3_gram0_run64_eq))

def box13176_3_gram0 : Tree 12 := .close 66 0x43929342425143212130321092a642a632a6a276a374215492b3a372437276a1a251425121306120321060b842b54375b074b2547254215476a2213042a6b2969286a27682a576a2a251425153414031327061baa27676a54375a1b465a4b1745174b05470544031213051ba86b964b963b993b853b854b754a7b1a7a9b6a8b563723270
private theorem box13176_3_gram0_checked : box13176_3_gram0.checkToFrom row13176Orientation.signs (fun _ => false) box13176_3_start = true :=
  Tree.checkToFrom_close_eq box13176_3_gram0_run (by decide +kernel)

def box13176_3 : CoherenceTree 12 := .box box13176_3_gram0

theorem box13176_3_checked : box13176_3.withAngles row13176Pattern row13176Orientation.signs row13176Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13176Pattern) (s := row13176Orientation.signs) (cuts := row13176Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box13176_3_gram0)
    box13176_3_start_eq box13176_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
