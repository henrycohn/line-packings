module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box11.Bounds

/-! # Gram checks for row 27141 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27141_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram24_right.bind (run row27141Orientation.signs 21 0x74a6706276327320706232505263a65376a250413250a263546152615061216063406140641063106041))).map Grid.toRows)
private def box27141_11_gram72_run0 : Option (Grid 12) := box27141_11_gram72_run0Rows.map Grid.ofRows
private theorem box27141_11_gram72_run0_eq : (box27141_11_gram24_right.bind (run row27141Orientation.signs 21 0x74a6706276327320706232505263a65376a250413250a263546152615061216063406140641063106041)) = box27141_11_gram72_run0 := by decide +kernel

private theorem box27141_11_gram72_run : box27141_11_gram24_right.bind (run row27141Orientation.signs 21 0x74a6706276327320706232505263a65376a250413250a263546152615061216063406140641063106041) = box27141_11_gram72_run0 :=
  box27141_11_gram72_run0_eq

private def box27141_11_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram72_run0 0 0 4 6 (-42570256015797) false).map Grid.toRows)
private def box27141_11_gram72_left : Option (Grid 12) := box27141_11_gram72_leftRows.map Grid.ofRows
private theorem box27141_11_gram72_left_eq : splitChild? row27141Orientation.signs box27141_11_gram72_run0 0 0 4 6 (-42570256015797) false = box27141_11_gram72_left := by decide +kernel

private def box27141_11_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram72_run0 0 0 4 6 (-42570256015797) true).map Grid.toRows)
private def box27141_11_gram72_right : Option (Grid 12) := box27141_11_gram72_rightRows.map Grid.ofRows
private theorem box27141_11_gram72_right_eq : splitChild? row27141Orientation.signs box27141_11_gram72_run0 0 0 4 6 (-42570256015797) true = box27141_11_gram72_right := by decide +kernel

private def box27141_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram72_left.bind (run row27141Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27141_11_gram73_run0 : Option (Grid 12) := box27141_11_gram73_run0Rows.map Grid.ofRows
private theorem box27141_11_gram73_run0_eq : (box27141_11_gram72_left.bind (run row27141Orientation.signs 1 0x6041)) = box27141_11_gram73_run0 := by decide +kernel

private theorem box27141_11_gram73_run : box27141_11_gram72_left.bind (run row27141Orientation.signs 1 0x6041) = box27141_11_gram73_run0 :=
  box27141_11_gram73_run0_eq

def box27141_11_gram73 : Tree 12 := .close 1 0x6041
private theorem box27141_11_gram73_checked : box27141_11_gram73.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram72_left = true :=
  Tree.checkToFrom_close_eq box27141_11_gram73_run (by decide +kernel)

private def box27141_11_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram72_right.bind (run row27141Orientation.signs 29 0x70646072706274a0764074a6a0767064706274a0764074a67064a653a0727062a041764074a6a276a364a1647064a263a6537062763263407320))).map Grid.toRows)
private def box27141_11_gram74_run0 : Option (Grid 12) := box27141_11_gram74_run0Rows.map Grid.ofRows
private theorem box27141_11_gram74_run0_eq : (box27141_11_gram72_right.bind (run row27141Orientation.signs 29 0x70646072706274a0764074a6a0767064706274a0764074a67064a653a0727062a041764074a6a276a364a1647064a263a6537062763263407320)) = box27141_11_gram74_run0 := by decide +kernel

private theorem box27141_11_gram74_run : box27141_11_gram72_right.bind (run row27141Orientation.signs 29 0x70646072706274a0764074a6a0767064706274a0764074a67064a653a0727062a041764074a6a276a364a1647064a263a6537062763263407320) = box27141_11_gram74_run0 :=
  box27141_11_gram74_run0_eq

def box27141_11_gram74 : Tree 12 := .close 29 0x70646072706274a0764074a6a0767064706274a0764074a67064a653a0727062a041764074a6a276a364a1647064a263a6537062763263407320
private theorem box27141_11_gram74_checked : box27141_11_gram74.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram72_right = true :=
  Tree.checkToFrom_close_eq box27141_11_gram74_run (by decide +kernel)

def box27141_11_gram72 : Tree 12 := .split 21 0x74a6706276327320706232505263a65376a250413250a263546152615061216063406140641063106041 4 6 (-42570256015797) box27141_11_gram73 box27141_11_gram74
theorem box27141_11_gram72_checked : box27141_11_gram72.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram24_right = true :=
  Tree.checkToFrom_split_eq box27141_11_gram72_run box27141_11_gram72_left_eq box27141_11_gram72_right_eq box27141_11_gram73_checked box27141_11_gram74_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
