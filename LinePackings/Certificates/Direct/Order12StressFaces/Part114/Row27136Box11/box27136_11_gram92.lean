module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box11.Bounds

/-! # Gram checks for row 27136 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27136_11_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram28_right.bind (run row27136Orientation.signs 27 0x607476926072649792767692927121809276904380437692978192718271937491748473807397817340714074307130213032877043))).map Grid.toRows)
private def box27136_11_gram92_run0 : Option (Grid 12) := box27136_11_gram92_run0Rows.map Grid.ofRows
private theorem box27136_11_gram92_run0_eq : (box27136_11_gram28_right.bind (run row27136Orientation.signs 27 0x607476926072649792767692927121809276904380437692978192718271937491748473807397817340714074307130213032877043)) = box27136_11_gram92_run0 := by decide +kernel

private theorem box27136_11_gram92_run : box27136_11_gram28_right.bind (run row27136Orientation.signs 27 0x607476926072649792767692927121809276904380437692978192718271937491748473807397817340714074307130213032877043) = box27136_11_gram92_run0 :=
  box27136_11_gram92_run0_eq

private def box27136_11_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram92_run0 0 0 4 7 (-42570256015797) false).map Grid.toRows)
private def box27136_11_gram92_left : Option (Grid 12) := box27136_11_gram92_leftRows.map Grid.ofRows
private theorem box27136_11_gram92_left_eq : splitChild? row27136Orientation.signs box27136_11_gram92_run0 0 0 4 7 (-42570256015797) false = box27136_11_gram92_left := by decide +kernel

private def box27136_11_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram92_run0 0 0 4 7 (-42570256015797) true).map Grid.toRows)
private def box27136_11_gram92_right : Option (Grid 12) := box27136_11_gram92_rightRows.map Grid.ofRows
private theorem box27136_11_gram92_right_eq : splitChild? row27136Orientation.signs box27136_11_gram92_run0 0 0 4 7 (-42570256015797) true = box27136_11_gram92_right := by decide +kernel

private def box27136_11_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram92_left.bind (run row27136Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27136_11_gram93_run0 : Option (Grid 12) := box27136_11_gram93_run0Rows.map Grid.ofRows
private theorem box27136_11_gram93_run0_eq : (box27136_11_gram92_left.bind (run row27136Orientation.signs 1 0x7043)) = box27136_11_gram93_run0 := by decide +kernel

private theorem box27136_11_gram93_run : box27136_11_gram92_left.bind (run row27136Orientation.signs 1 0x7043) = box27136_11_gram93_run0 :=
  box27136_11_gram93_run0_eq

def box27136_11_gram93 : Tree 12 := .close 1 0x7043
private theorem box27136_11_gram93_checked : box27136_11_gram93.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram92_left = true :=
  Tree.checkToFrom_close_eq box27136_11_gram93_run (by decide +kernel)

private def box27136_11_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram92_right.bind (run row27136Orientation.signs 18 0x607460727062649076406074607290626490764064976074769260729062978192717140))).map Grid.toRows)
private def box27136_11_gram94_run0 : Option (Grid 12) := box27136_11_gram94_run0Rows.map Grid.ofRows
private theorem box27136_11_gram94_run0_eq : (box27136_11_gram92_right.bind (run row27136Orientation.signs 18 0x607460727062649076406074607290626490764064976074769260729062978192717140)) = box27136_11_gram94_run0 := by decide +kernel

private theorem box27136_11_gram94_run : box27136_11_gram92_right.bind (run row27136Orientation.signs 18 0x607460727062649076406074607290626490764064976074769260729062978192717140) = box27136_11_gram94_run0 :=
  box27136_11_gram94_run0_eq

def box27136_11_gram94 : Tree 12 := .close 18 0x607460727062649076406074607290626490764064976074769260729062978192717140
private theorem box27136_11_gram94_checked : box27136_11_gram94.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram92_right = true :=
  Tree.checkToFrom_close_eq box27136_11_gram94_run (by decide +kernel)

def box27136_11_gram92 : Tree 12 := .split 27 0x607476926072649792767692927121809276904380437692978192718271937491748473807397817340714074307130213032877043 4 7 (-42570256015797) box27136_11_gram93 box27136_11_gram94
theorem box27136_11_gram92_checked : box27136_11_gram92.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram28_right = true :=
  Tree.checkToFrom_split_eq box27136_11_gram92_run box27136_11_gram92_left_eq box27136_11_gram92_right_eq box27136_11_gram93_checked box27136_11_gram94_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
