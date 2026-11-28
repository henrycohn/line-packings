module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box15.Bounds

/-! # Gram checks for row 30312 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30312_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram0_right.bind (run row30312Orientation.signs 22 0x615265a16571615265a16571615265a16571615265a1657121a6615265a1657121a6615265a16571615265a1))).map Grid.toRows)
private def box30312_15_gram58_run0 : Option (Grid 12) := box30312_15_gram58_run0Rows.map Grid.ofRows
private theorem box30312_15_gram58_run0_eq : (box30312_15_gram0_right.bind (run row30312Orientation.signs 22 0x615265a16571615265a16571615265a16571615265a1657121a6615265a1657121a6615265a16571615265a1)) = box30312_15_gram58_run0 := by decide +kernel

private theorem box30312_15_gram58_run : box30312_15_gram0_right.bind (run row30312Orientation.signs 22 0x615265a16571615265a16571615265a16571615265a1657121a6615265a1657121a6615265a16571615265a1) = box30312_15_gram58_run0 :=
  box30312_15_gram58_run0_eq

private def box30312_15_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_15_gram58_run0 0 0 5 11 (-106689034705874) false).map Grid.toRows)
private def box30312_15_gram58_left : Option (Grid 12) := box30312_15_gram58_leftRows.map Grid.ofRows
private theorem box30312_15_gram58_left_eq : splitChild? row30312Orientation.signs box30312_15_gram58_run0 0 0 5 11 (-106689034705874) false = box30312_15_gram58_left := by decide +kernel

private def box30312_15_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_15_gram58_run0 0 0 5 11 (-106689034705874) true).map Grid.toRows)
private def box30312_15_gram58_right : Option (Grid 12) := box30312_15_gram58_rightRows.map Grid.ofRows
private theorem box30312_15_gram58_right_eq : splitChild? row30312Orientation.signs box30312_15_gram58_run0 0 0 5 11 (-106689034705874) true = box30312_15_gram58_right := by decide +kernel

private def box30312_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram58_left.bind (run row30312Orientation.signs 23 0x615265a1652121a6a2b5a1b5b195615265b1b5a165a1b2a9b1a991b7b1a5a295b195ba75a975615265a16571a761))).map Grid.toRows)
private def box30312_15_gram59_run0 : Option (Grid 12) := box30312_15_gram59_run0Rows.map Grid.ofRows
private theorem box30312_15_gram59_run0_eq : (box30312_15_gram58_left.bind (run row30312Orientation.signs 23 0x615265a1652121a6a2b5a1b5b195615265b1b5a165a1b2a9b1a991b7b1a5a295b195ba75a975615265a16571a761)) = box30312_15_gram59_run0 := by decide +kernel

private theorem box30312_15_gram59_run : box30312_15_gram58_left.bind (run row30312Orientation.signs 23 0x615265a1652121a6a2b5a1b5b195615265b1b5a165a1b2a9b1a991b7b1a5a295b195ba75a975615265a16571a761) = box30312_15_gram59_run0 :=
  box30312_15_gram59_run0_eq

def box30312_15_gram59 : Tree 12 := .close 23 0x615265a1652121a6a2b5a1b5b195615265b1b5a165a1b2a9b1a991b7b1a5a295b195ba75a975615265a16571a761
private theorem box30312_15_gram59_checked : box30312_15_gram59.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram58_left = true :=
  Tree.checkToFrom_close_eq box30312_15_gram59_run (by decide +kernel)

private def box30312_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram58_right.bind (run row30312Orientation.signs 12 0x21a6615265a16571a295a97561526571a761615265a16571))).map Grid.toRows)
private def box30312_15_gram60_run0 : Option (Grid 12) := box30312_15_gram60_run0Rows.map Grid.ofRows
private theorem box30312_15_gram60_run0_eq : (box30312_15_gram58_right.bind (run row30312Orientation.signs 12 0x21a6615265a16571a295a97561526571a761615265a16571)) = box30312_15_gram60_run0 := by decide +kernel

private theorem box30312_15_gram60_run : box30312_15_gram58_right.bind (run row30312Orientation.signs 12 0x21a6615265a16571a295a97561526571a761615265a16571) = box30312_15_gram60_run0 :=
  box30312_15_gram60_run0_eq

private def box30312_15_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_15_gram60_run0 0 0 5 6 (107391337781846) false).map Grid.toRows)
private def box30312_15_gram60_left : Option (Grid 12) := box30312_15_gram60_leftRows.map Grid.ofRows
private theorem box30312_15_gram60_left_eq : splitChild? row30312Orientation.signs box30312_15_gram60_run0 0 0 5 6 (107391337781846) false = box30312_15_gram60_left := by decide +kernel

private def box30312_15_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_15_gram60_run0 0 0 5 6 (107391337781846) true).map Grid.toRows)
private def box30312_15_gram60_right : Option (Grid 12) := box30312_15_gram60_rightRows.map Grid.ofRows
private theorem box30312_15_gram60_right_eq : splitChild? row30312Orientation.signs box30312_15_gram60_run0 0 0 5 6 (107391337781846) true = box30312_15_gram60_right := by decide +kernel

private def box30312_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram60_left.bind (run row30312Orientation.signs 2 0x51626152))).map Grid.toRows)
private def box30312_15_gram61_run0 : Option (Grid 12) := box30312_15_gram61_run0Rows.map Grid.ofRows
private theorem box30312_15_gram61_run0_eq : (box30312_15_gram60_left.bind (run row30312Orientation.signs 2 0x51626152)) = box30312_15_gram61_run0 := by decide +kernel

private theorem box30312_15_gram61_run : box30312_15_gram60_left.bind (run row30312Orientation.signs 2 0x51626152) = box30312_15_gram61_run0 :=
  box30312_15_gram61_run0_eq

def box30312_15_gram61 : Tree 12 := .close 2 0x51626152
private theorem box30312_15_gram61_checked : box30312_15_gram61.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram60_left = true :=
  Tree.checkToFrom_close_eq box30312_15_gram61_run (by decide +kernel)

private def box30312_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram60_right.bind (run row30312Orientation.signs 4 0x652121a6a2656152))).map Grid.toRows)
private def box30312_15_gram62_run0 : Option (Grid 12) := box30312_15_gram62_run0Rows.map Grid.ofRows
private theorem box30312_15_gram62_run0_eq : (box30312_15_gram60_right.bind (run row30312Orientation.signs 4 0x652121a6a2656152)) = box30312_15_gram62_run0 := by decide +kernel

private theorem box30312_15_gram62_run : box30312_15_gram60_right.bind (run row30312Orientation.signs 4 0x652121a6a2656152) = box30312_15_gram62_run0 :=
  box30312_15_gram62_run0_eq

def box30312_15_gram62 : Tree 12 := .close 4 0x652121a6a2656152
private theorem box30312_15_gram62_checked : box30312_15_gram62.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram60_right = true :=
  Tree.checkToFrom_close_eq box30312_15_gram62_run (by decide +kernel)

def box30312_15_gram60 : Tree 12 := .split 12 0x21a6615265a16571a295a97561526571a761615265a16571 5 6 (107391337781846) box30312_15_gram61 box30312_15_gram62
private theorem box30312_15_gram60_checked : box30312_15_gram60.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram58_right = true :=
  Tree.checkToFrom_split_eq box30312_15_gram60_run box30312_15_gram60_left_eq box30312_15_gram60_right_eq box30312_15_gram61_checked box30312_15_gram62_checked

def box30312_15_gram58 : Tree 12 := .split 22 0x615265a16571615265a16571615265a16571615265a1657121a6615265a1657121a6615265a16571615265a1 5 11 (-106689034705874) box30312_15_gram59 box30312_15_gram60
theorem box30312_15_gram58_checked : box30312_15_gram58.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box30312_15_gram58_run box30312_15_gram58_left_eq box30312_15_gram58_right_eq box30312_15_gram59_checked box30312_15_gram60_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
