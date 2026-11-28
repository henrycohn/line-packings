module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12138Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12138Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12138 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12138_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12138Pattern row12138Cuts (205265626766245, 206004498580110)))).map Grid.toRows)
private def box12138_1_start : Option (Grid 12) := box12138_1_startRows.map Grid.ofRows
private theorem box12138_1_start_eq : (some (angleStart row12138Pattern row12138Cuts (205265626766245, 206004498580110))) = box12138_1_start := by decide +kernel

private def box12138_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_1_start.bind (run row12138Orientation.signs 32 0x645264714271726121306120321061b961a74297219772b6b132603296719271213061203210a1b761a7b27665b2b132603221303210a1b7219772b6b276b132927121303210219772b6b27692712130321021303210219772b6b276927121303210219772b6b27692712130321096a764a772b6b27692b5b194a9749174b17321303210))).map Grid.toRows)
private def box12138_1_gram0_run0 : Option (Grid 12) := box12138_1_gram0_run0Rows.map Grid.ofRows
private theorem box12138_1_gram0_run0_eq : (box12138_1_start.bind (run row12138Orientation.signs 32 0x645264714271726121306120321061b961a74297219772b6b132603296719271213061203210a1b761a7b27665b2b132603221303210a1b7219772b6b276b132927121303210219772b6b27692712130321021303210219772b6b276927121303210219772b6b27692712130321096a764a772b6b27692b5b194a9749174b17321303210)) = box12138_1_gram0_run0 := by decide +kernel

private def box12138_1_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_1_gram0_run0.bind (run row12138Orientation.signs 32 0x645264714271726121306120321061b961a74297219772b6b132603296719271213061203210a1b761a7b27665b2b132603221303210a1b7219772b6b276b13292712130))).map Grid.toRows)
private def box12138_1_gram0_run32 : Option (Grid 12) := box12138_1_gram0_run32Rows.map Grid.ofRows
private theorem box12138_1_gram0_run32_eq : (box12138_1_gram0_run0.bind (run row12138Orientation.signs 32 0x645264714271726121306120321061b961a74297219772b6b132603296719271213061203210a1b761a7b27665b2b132603221303210a1b7219772b6b276b13292712130)) = box12138_1_gram0_run32 := by decide +kernel

private def box12138_1_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_1_gram0_run32.bind (run row12138Orientation.signs 2 0x64526471))).map Grid.toRows)
private def box12138_1_gram0_run64 : Option (Grid 12) := box12138_1_gram0_run64Rows.map Grid.ofRows
private theorem box12138_1_gram0_run64_eq : (box12138_1_gram0_run32.bind (run row12138Orientation.signs 2 0x64526471)) = box12138_1_gram0_run64 := by decide +kernel

private theorem box12138_1_gram0_run : box12138_1_start.bind (run row12138Orientation.signs 66 0x645264714271726121306120321061b961a74297219772b6b132603296719271213061203210a1b761a7b27665b2b132603221303210a1b7219772b6b276b132927121303210219772b6b27692712130321021303210219772b6b276927121303210219772b6b27692712130321096a764a772b6b27692b5b194a9749174b17321303210) = box12138_1_gram0_run64 :=
  run_from_eq row12138Orientation.signs 32 34 0x645264714271726121306120321061b961a74297219772b6b132603296719271213061203210a1b761a7b27665b2b132603221303210a1b7219772b6b276b132927121303210219772b6b27692712130321021303210219772b6b276927121303210219772b6b27692712130321096a764a772b6b27692b5b194a9749174b17321303210 box12138_1_gram0_run0_eq (run_from_eq row12138Orientation.signs 32 2 0x645264714271726121306120321061b961a74297219772b6b132603296719271213061203210a1b761a7b27665b2b132603221303210a1b7219772b6b276b13292712130 box12138_1_gram0_run32_eq (box12138_1_gram0_run64_eq))

def box12138_1_gram0 : Tree 12 := .close 66 0x645264714271726121306120321061b961a74297219772b6b132603296719271213061203210a1b761a7b27665b2b132603221303210a1b7219772b6b276b132927121303210219772b6b27692712130321021303210219772b6b276927121303210219772b6b27692712130321096a764a772b6b27692b5b194a9749174b17321303210
private theorem box12138_1_gram0_checked : box12138_1_gram0.checkToFrom row12138Orientation.signs (fun _ => false) box12138_1_start = true :=
  Tree.checkToFrom_close_eq box12138_1_gram0_run (by decide +kernel)

def box12138_1 : CoherenceTree 12 := .box box12138_1_gram0

theorem box12138_1_checked : box12138_1.withAngles row12138Pattern row12138Orientation.signs row12138Cuts
    (fun _ _ => false) (205265626766245, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12138Pattern) (s := row12138Orientation.signs) (cuts := row12138Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206004498580110)) (t := box12138_1_gram0)
    box12138_1_start_eq box12138_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
