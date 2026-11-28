module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.Bounds

/-! # Gram checks for row 30328 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_13_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram53_right.bind (run row30328Orientation.signs 9 0x72a687b5a8b7a6b775a687b5ba7565b765a7))).map Grid.toRows)
private def box30328_13_gram93_run0 : Option (Grid 12) := box30328_13_gram93_run0Rows.map Grid.ofRows
private theorem box30328_13_gram93_run0_eq : (box30328_13_gram53_right.bind (run row30328Orientation.signs 9 0x72a687b5a8b7a6b775a687b5ba7565b765a7)) = box30328_13_gram93_run0 := by decide +kernel

private theorem box30328_13_gram93_run : box30328_13_gram53_right.bind (run row30328Orientation.signs 9 0x72a687b5a8b7a6b775a687b5ba7565b765a7) = box30328_13_gram93_run0 :=
  box30328_13_gram93_run0_eq

private def box30328_13_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram93_run0 0 0 0 7 (159931728949547) false).map Grid.toRows)
private def box30328_13_gram93_left : Option (Grid 12) := box30328_13_gram93_leftRows.map Grid.ofRows
private theorem box30328_13_gram93_left_eq : splitChild? row30328Orientation.signs box30328_13_gram93_run0 0 0 0 7 (159931728949547) false = box30328_13_gram93_left := by decide +kernel

private def box30328_13_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram93_run0 0 0 0 7 (159931728949547) true).map Grid.toRows)
private def box30328_13_gram93_right : Option (Grid 12) := box30328_13_gram93_rightRows.map Grid.ofRows
private theorem box30328_13_gram93_right_eq : splitChild? row30328Orientation.signs box30328_13_gram93_run0 0 0 0 7 (159931728949547) true = box30328_13_gram93_right := by decide +kernel

private def box30328_13_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram93_left.bind (run row30328Orientation.signs 3 0x8073a0726072))).map Grid.toRows)
private def box30328_13_gram94_run0 : Option (Grid 12) := box30328_13_gram94_run0Rows.map Grid.ofRows
private theorem box30328_13_gram94_run0_eq : (box30328_13_gram93_left.bind (run row30328Orientation.signs 3 0x8073a0726072)) = box30328_13_gram94_run0 := by decide +kernel

private theorem box30328_13_gram94_run : box30328_13_gram93_left.bind (run row30328Orientation.signs 3 0x8073a0726072) = box30328_13_gram94_run0 :=
  box30328_13_gram94_run0_eq

private def box30328_13_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram94_run0 0 0 0 5 (67047317874557) false).map Grid.toRows)
private def box30328_13_gram94_left : Option (Grid 12) := box30328_13_gram94_leftRows.map Grid.ofRows
private theorem box30328_13_gram94_left_eq : splitChild? row30328Orientation.signs box30328_13_gram94_run0 0 0 0 5 (67047317874557) false = box30328_13_gram94_left := by decide +kernel

private def box30328_13_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram94_run0 0 0 0 5 (67047317874557) true).map Grid.toRows)
private def box30328_13_gram94_right : Option (Grid 12) := box30328_13_gram94_rightRows.map Grid.ofRows
private theorem box30328_13_gram94_right_eq : splitChild? row30328Orientation.signs box30328_13_gram94_run0 0 0 0 5 (67047317874557) true = box30328_13_gram94_right := by decide +kernel

private def box30328_13_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram94_left.bind (run row30328Orientation.signs 18 0x7630632070b860b880b7b0a7a0857085a875867580757083b05150217580857087502150))).map Grid.toRows)
private def box30328_13_gram95_run0 : Option (Grid 12) := box30328_13_gram95_run0Rows.map Grid.ofRows
private theorem box30328_13_gram95_run0_eq : (box30328_13_gram94_left.bind (run row30328Orientation.signs 18 0x7630632070b860b880b7b0a7a0857085a875867580757083b05150217580857087502150)) = box30328_13_gram95_run0 := by decide +kernel

private theorem box30328_13_gram95_run : box30328_13_gram94_left.bind (run row30328Orientation.signs 18 0x7630632070b860b880b7b0a7a0857085a875867580757083b05150217580857087502150) = box30328_13_gram95_run0 :=
  box30328_13_gram95_run0_eq

def box30328_13_gram95 : Tree 12 := .close 18 0x7630632070b860b880b7b0a7a0857085a875867580757083b05150217580857087502150
private theorem box30328_13_gram95_checked : box30328_13_gram95.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram94_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram95_run (by decide +kernel)

private def box30328_13_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram94_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_13_gram96_run0 : Option (Grid 12) := box30328_13_gram96_run0Rows.map Grid.ofRows
private theorem box30328_13_gram96_run0_eq : (box30328_13_gram94_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_13_gram96_run0 := by decide +kernel

private theorem box30328_13_gram96_run : box30328_13_gram94_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_13_gram96_run0 :=
  box30328_13_gram96_run0_eq

private def box30328_13_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram96_run0 0 0 5 7 (-78497427463298) false).map Grid.toRows)
private def box30328_13_gram96_left : Option (Grid 12) := box30328_13_gram96_leftRows.map Grid.ofRows
private theorem box30328_13_gram96_left_eq : splitChild? row30328Orientation.signs box30328_13_gram96_run0 0 0 5 7 (-78497427463298) false = box30328_13_gram96_left := by decide +kernel

private def box30328_13_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram96_run0 0 0 5 7 (-78497427463298) true).map Grid.toRows)
private def box30328_13_gram96_right : Option (Grid 12) := box30328_13_gram96_rightRows.map Grid.ofRows
private theorem box30328_13_gram96_right_eq : splitChild? row30328Orientation.signs box30328_13_gram96_run0 0 0 5 7 (-78497427463298) true = box30328_13_gram96_right := by decide +kernel

private def box30328_13_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram96_left.bind (run row30328Orientation.signs 11 0x875353805320321080733180875081508073875087b5))).map Grid.toRows)
private def box30328_13_gram97_run0 : Option (Grid 12) := box30328_13_gram97_run0Rows.map Grid.ofRows
private theorem box30328_13_gram97_run0_eq : (box30328_13_gram96_left.bind (run row30328Orientation.signs 11 0x875353805320321080733180875081508073875087b5)) = box30328_13_gram97_run0 := by decide +kernel

private theorem box30328_13_gram97_run : box30328_13_gram96_left.bind (run row30328Orientation.signs 11 0x875353805320321080733180875081508073875087b5) = box30328_13_gram97_run0 :=
  box30328_13_gram97_run0_eq

def box30328_13_gram97 : Tree 12 := .close 11 0x875353805320321080733180875081508073875087b5
private theorem box30328_13_gram97_checked : box30328_13_gram97.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram96_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram97_run (by decide +kernel)

private def box30328_13_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram96_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_13_gram98_run0 : Option (Grid 12) := box30328_13_gram98_run0Rows.map Grid.ofRows
private theorem box30328_13_gram98_run0_eq : (box30328_13_gram96_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_13_gram98_run0 := by decide +kernel

private theorem box30328_13_gram98_run : box30328_13_gram96_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_13_gram98_run0 :=
  box30328_13_gram98_run0_eq

def box30328_13_gram98 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_13_gram98_checked : box30328_13_gram98.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram96_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram98_run (by decide +kernel)

def box30328_13_gram96 : Tree 12 := .split 2 0x31202150 5 7 (-78497427463298) box30328_13_gram97 box30328_13_gram98
private theorem box30328_13_gram96_checked : box30328_13_gram96.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram94_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram96_run box30328_13_gram96_left_eq box30328_13_gram96_right_eq box30328_13_gram97_checked box30328_13_gram98_checked

def box30328_13_gram94 : Tree 12 := .split 3 0x8073a0726072 0 5 (67047317874557) box30328_13_gram95 box30328_13_gram96
private theorem box30328_13_gram94_checked : box30328_13_gram94.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram93_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram94_run box30328_13_gram94_left_eq box30328_13_gram94_right_eq box30328_13_gram95_checked box30328_13_gram96_checked

private def box30328_13_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram93_right.bind (run row30328Orientation.signs 13 0x723032a772a6a672a3723270a32072a6a073a672a37232707230))).map Grid.toRows)
private def box30328_13_gram99_run0 : Option (Grid 12) := box30328_13_gram99_run0Rows.map Grid.ofRows
private theorem box30328_13_gram99_run0_eq : (box30328_13_gram93_right.bind (run row30328Orientation.signs 13 0x723032a772a6a672a3723270a32072a6a073a672a37232707230)) = box30328_13_gram99_run0 := by decide +kernel

private theorem box30328_13_gram99_run : box30328_13_gram93_right.bind (run row30328Orientation.signs 13 0x723032a772a6a672a3723270a32072a6a073a672a37232707230) = box30328_13_gram99_run0 :=
  box30328_13_gram99_run0_eq

def box30328_13_gram99 : Tree 12 := .close 13 0x723032a772a6a672a3723270a32072a6a073a672a37232707230
private theorem box30328_13_gram99_checked : box30328_13_gram99.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram93_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram99_run (by decide +kernel)

def box30328_13_gram93 : Tree 12 := .split 9 0x72a687b5a8b7a6b775a687b5ba7565b765a7 0 7 (159931728949547) box30328_13_gram94 box30328_13_gram99
theorem box30328_13_gram93_checked : box30328_13_gram93.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram53_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram93_run box30328_13_gram93_left_eq box30328_13_gram93_right_eq box30328_13_gram94_checked box30328_13_gram99_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
