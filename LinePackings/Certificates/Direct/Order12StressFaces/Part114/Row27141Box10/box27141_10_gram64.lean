module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box10.Bounds

/-! # Gram checks for row 27141 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27141_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram24_right.bind (run row27141Orientation.signs 14 0x3250526376a250413250546152615061216063406140641063106041))).map Grid.toRows)
private def box27141_10_gram64_run0 : Option (Grid 12) := box27141_10_gram64_run0Rows.map Grid.ofRows
private theorem box27141_10_gram64_run0_eq : (box27141_10_gram24_right.bind (run row27141Orientation.signs 14 0x3250526376a250413250546152615061216063406140641063106041)) = box27141_10_gram64_run0 := by decide +kernel

private theorem box27141_10_gram64_run : box27141_10_gram24_right.bind (run row27141Orientation.signs 14 0x3250526376a250413250546152615061216063406140641063106041) = box27141_10_gram64_run0 :=
  box27141_10_gram64_run0_eq

private def box27141_10_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram64_run0 0 0 4 6 (-44534524471341) false).map Grid.toRows)
private def box27141_10_gram64_left : Option (Grid 12) := box27141_10_gram64_leftRows.map Grid.ofRows
private theorem box27141_10_gram64_left_eq : splitChild? row27141Orientation.signs box27141_10_gram64_run0 0 0 4 6 (-44534524471341) false = box27141_10_gram64_left := by decide +kernel

private def box27141_10_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram64_run0 0 0 4 6 (-44534524471341) true).map Grid.toRows)
private def box27141_10_gram64_right : Option (Grid 12) := box27141_10_gram64_rightRows.map Grid.ofRows
private theorem box27141_10_gram64_right_eq : splitChild? row27141Orientation.signs box27141_10_gram64_run0 0 0 4 6 (-44534524471341) true = box27141_10_gram64_right := by decide +kernel

private def box27141_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram64_left.bind (run row27141Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27141_10_gram65_run0 : Option (Grid 12) := box27141_10_gram65_run0Rows.map Grid.ofRows
private theorem box27141_10_gram65_run0_eq : (box27141_10_gram64_left.bind (run row27141Orientation.signs 1 0x6041)) = box27141_10_gram65_run0 := by decide +kernel

private theorem box27141_10_gram65_run : box27141_10_gram64_left.bind (run row27141Orientation.signs 1 0x6041) = box27141_10_gram65_run0 :=
  box27141_10_gram65_run0_eq

def box27141_10_gram65 : Tree 12 := .close 1 0x6041
private theorem box27141_10_gram65_checked : box27141_10_gram65.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram64_left = true :=
  Tree.checkToFrom_close_eq box27141_10_gram65_run (by decide +kernel)

private def box27141_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram64_right.bind (run row27141Orientation.signs 3 0x732070626340))).map Grid.toRows)
private def box27141_10_gram66_run0 : Option (Grid 12) := box27141_10_gram66_run0Rows.map Grid.ofRows
private theorem box27141_10_gram66_run0_eq : (box27141_10_gram64_right.bind (run row27141Orientation.signs 3 0x732070626340)) = box27141_10_gram66_run0 := by decide +kernel

private theorem box27141_10_gram66_run : box27141_10_gram64_right.bind (run row27141Orientation.signs 3 0x732070626340) = box27141_10_gram66_run0 :=
  box27141_10_gram66_run0_eq

private def box27141_10_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram66_run0 0 0 1 6 (178238050441241) false).map Grid.toRows)
private def box27141_10_gram66_left : Option (Grid 12) := box27141_10_gram66_leftRows.map Grid.ofRows
private theorem box27141_10_gram66_left_eq : splitChild? row27141Orientation.signs box27141_10_gram66_run0 0 0 1 6 (178238050441241) false = box27141_10_gram66_left := by decide +kernel

private def box27141_10_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_10_gram66_run0 0 0 1 6 (178238050441241) true).map Grid.toRows)
private def box27141_10_gram66_right : Option (Grid 12) := box27141_10_gram66_rightRows.map Grid.ofRows
private theorem box27141_10_gram66_right_eq : splitChild? row27141Orientation.signs box27141_10_gram66_run0 0 0 1 6 (178238050441241) true = box27141_10_gram66_right := by decide +kernel

private def box27141_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram66_left.bind (run row27141Orientation.signs 32 0x20a7a276a0647064a263a6536372a07260727062534174a054a032507640a340541074a673a6a276706450a3a072746270624250764074a6a2767064a2635263a65370627632534132507320541074a6a653a0537062763253415041325073205410526370627632546150616341))).map Grid.toRows)
private def box27141_10_gram67_run0 : Option (Grid 12) := box27141_10_gram67_run0Rows.map Grid.ofRows
private theorem box27141_10_gram67_run0_eq : (box27141_10_gram66_left.bind (run row27141Orientation.signs 32 0x20a7a276a0647064a263a6536372a07260727062534174a054a032507640a340541074a673a6a276706450a3a072746270624250764074a6a2767064a2635263a65370627632534132507320541074a6a653a0537062763253415041325073205410526370627632546150616341)) = box27141_10_gram67_run0 := by decide +kernel

private def box27141_10_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram67_run0.bind (run row27141Orientation.signs 23 0x20a7a276a0647064a263a6536372a07260727062534174a054a032507640a340541074a673a6a276706450a3a072))).map Grid.toRows)
private def box27141_10_gram67_run32 : Option (Grid 12) := box27141_10_gram67_run32Rows.map Grid.ofRows
private theorem box27141_10_gram67_run32_eq : (box27141_10_gram67_run0.bind (run row27141Orientation.signs 23 0x20a7a276a0647064a263a6536372a07260727062534174a054a032507640a340541074a673a6a276706450a3a072)) = box27141_10_gram67_run32 := by decide +kernel

private theorem box27141_10_gram67_run : box27141_10_gram66_left.bind (run row27141Orientation.signs 55 0x20a7a276a0647064a263a6536372a07260727062534174a054a032507640a340541074a673a6a276706450a3a072746270624250764074a6a2767064a2635263a65370627632534132507320541074a6a653a0537062763253415041325073205410526370627632546150616341) = box27141_10_gram67_run32 :=
  run_from_eq row27141Orientation.signs 32 23 0x20a7a276a0647064a263a6536372a07260727062534174a054a032507640a340541074a673a6a276706450a3a072746270624250764074a6a2767064a2635263a65370627632534132507320541074a6a653a0537062763253415041325073205410526370627632546150616341 box27141_10_gram67_run0_eq (box27141_10_gram67_run32_eq)

def box27141_10_gram67 : Tree 12 := .close 55 0x20a7a276a0647064a263a6536372a07260727062534174a054a032507640a340541074a673a6a276706450a3a072746270624250764074a6a2767064a2635263a65370627632534132507320541074a6a653a0537062763253415041325073205410526370627632546150616341
private theorem box27141_10_gram67_checked : box27141_10_gram67.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram66_left = true :=
  Tree.checkToFrom_close_eq box27141_10_gram67_run (by decide +kernel)

private def box27141_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_10_gram66_right.bind (run row27141Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27141_10_gram68_run0 : Option (Grid 12) := box27141_10_gram68_run0Rows.map Grid.ofRows
private theorem box27141_10_gram68_run0_eq : (box27141_10_gram66_right.bind (run row27141Orientation.signs 1 0x6041)) = box27141_10_gram68_run0 := by decide +kernel

private theorem box27141_10_gram68_run : box27141_10_gram66_right.bind (run row27141Orientation.signs 1 0x6041) = box27141_10_gram68_run0 :=
  box27141_10_gram68_run0_eq

def box27141_10_gram68 : Tree 12 := .close 1 0x6041
private theorem box27141_10_gram68_checked : box27141_10_gram68.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram66_right = true :=
  Tree.checkToFrom_close_eq box27141_10_gram68_run (by decide +kernel)

def box27141_10_gram66 : Tree 12 := .split 3 0x732070626340 1 6 (178238050441241) box27141_10_gram67 box27141_10_gram68
private theorem box27141_10_gram66_checked : box27141_10_gram66.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram64_right = true :=
  Tree.checkToFrom_split_eq box27141_10_gram66_run box27141_10_gram66_left_eq box27141_10_gram66_right_eq box27141_10_gram67_checked box27141_10_gram68_checked

def box27141_10_gram64 : Tree 12 := .split 14 0x3250526376a250413250546152615061216063406140641063106041 4 6 (-44534524471341) box27141_10_gram65 box27141_10_gram66
theorem box27141_10_gram64_checked : box27141_10_gram64.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram24_right = true :=
  Tree.checkToFrom_split_eq box27141_10_gram64_run box27141_10_gram64_left_eq box27141_10_gram64_right_eq box27141_10_gram65_checked box27141_10_gram66_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
