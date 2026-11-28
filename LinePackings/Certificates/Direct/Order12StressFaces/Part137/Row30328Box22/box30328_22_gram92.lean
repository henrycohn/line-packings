module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.Bounds

/-! # Gram checks for row 30328 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_22_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram91_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75))).map Grid.toRows)
private def box30328_22_gram92_run0 : Option (Grid 12) := box30328_22_gram92_run0Rows.map Grid.ofRows
private theorem box30328_22_gram92_run0_eq : (box30328_22_gram91_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75)) = box30328_22_gram92_run0 := by decide +kernel

private theorem box30328_22_gram92_run : box30328_22_gram91_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75) = box30328_22_gram92_run0 :=
  box30328_22_gram92_run0_eq

private def box30328_22_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram92_run0 0 0 0 5 (93948630028776) false).map Grid.toRows)
private def box30328_22_gram92_left : Option (Grid 12) := box30328_22_gram92_leftRows.map Grid.ofRows
private theorem box30328_22_gram92_left_eq : splitChild? row30328Orientation.signs box30328_22_gram92_run0 0 0 0 5 (93948630028776) false = box30328_22_gram92_left := by decide +kernel

private def box30328_22_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram92_run0 0 0 0 5 (93948630028776) true).map Grid.toRows)
private def box30328_22_gram92_right : Option (Grid 12) := box30328_22_gram92_rightRows.map Grid.ofRows
private theorem box30328_22_gram92_right_eq : splitChild? row30328Orientation.signs box30328_22_gram92_run0 0 0 0 5 (93948630028776) true = box30328_22_gram92_right := by decide +kernel

private def box30328_22_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram92_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_22_gram93_run0 : Option (Grid 12) := box30328_22_gram93_run0Rows.map Grid.ofRows
private theorem box30328_22_gram93_run0_eq : (box30328_22_gram92_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_22_gram93_run0 := by decide +kernel

private theorem box30328_22_gram93_run : box30328_22_gram92_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_22_gram93_run0 :=
  box30328_22_gram93_run0_eq

private def box30328_22_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram93_run0 0 0 0 7 (139583736444561) false).map Grid.toRows)
private def box30328_22_gram93_left : Option (Grid 12) := box30328_22_gram93_leftRows.map Grid.ofRows
private theorem box30328_22_gram93_left_eq : splitChild? row30328Orientation.signs box30328_22_gram93_run0 0 0 0 7 (139583736444561) false = box30328_22_gram93_left := by decide +kernel

private def box30328_22_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram93_run0 0 0 0 7 (139583736444561) true).map Grid.toRows)
private def box30328_22_gram93_right : Option (Grid 12) := box30328_22_gram93_rightRows.map Grid.ofRows
private theorem box30328_22_gram93_right_eq : splitChild? row30328Orientation.signs box30328_22_gram93_run0 0 0 0 7 (139583736444561) true = box30328_22_gram93_right := by decide +kernel

private theorem box30328_22_gram94_run : box30328_22_gram93_left.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram93_left :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram93_left

private def box30328_22_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram93_left 0 0 5 7 (-187146056203559) false).map Grid.toRows)
private def box30328_22_gram94_left : Option (Grid 12) := box30328_22_gram94_leftRows.map Grid.ofRows
private theorem box30328_22_gram94_left_eq : splitChild? row30328Orientation.signs box30328_22_gram93_left 0 0 5 7 (-187146056203559) false = box30328_22_gram94_left := by decide +kernel

private def box30328_22_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram93_left 0 0 5 7 (-187146056203559) true).map Grid.toRows)
private def box30328_22_gram94_right : Option (Grid 12) := box30328_22_gram94_rightRows.map Grid.ofRows
private theorem box30328_22_gram94_right_eq : splitChild? row30328Orientation.signs box30328_22_gram93_left 0 0 5 7 (-187146056203559) true = box30328_22_gram94_right := by decide +kernel

private def box30328_22_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram94_left.bind (run row30328Orientation.signs 32 0x31203210327672636372763231503120321063b831a586536572a3726372a13265b053203120321063b853b772b531a5b0738653a3726372607265b0a1b0b3a053203120b210321063b853b772b531a5a372b052a1b0b3a032a0865053203120b21053b7b073a372b3a032a0b073a372a0726072b0523270b3a7b2a772b5b2a5ba756572a37232707250))).map Grid.toRows)
private def box30328_22_gram95_run0 : Option (Grid 12) := box30328_22_gram95_run0Rows.map Grid.ofRows
private theorem box30328_22_gram95_run0_eq : (box30328_22_gram94_left.bind (run row30328Orientation.signs 32 0x31203210327672636372763231503120321063b831a586536572a3726372a13265b053203120321063b853b772b531a5b0738653a3726372607265b0a1b0b3a053203120b210321063b853b772b531a5a372b052a1b0b3a032a0865053203120b21053b7b073a372b3a032a0b073a372a0726072b0523270b3a7b2a772b5b2a5ba756572a37232707250)) = box30328_22_gram95_run0 := by decide +kernel

private def box30328_22_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram95_run0.bind (run row30328Orientation.signs 32 0x31203210327672636372763231503120321063b831a586536572a3726372a13265b053203120321063b853b772b531a5b0738653a3726372607265b0a1b0b3a053203120b210321063b8))).map Grid.toRows)
private def box30328_22_gram95_run32 : Option (Grid 12) := box30328_22_gram95_run32Rows.map Grid.ofRows
private theorem box30328_22_gram95_run32_eq : (box30328_22_gram95_run0.bind (run row30328Orientation.signs 32 0x31203210327672636372763231503120321063b831a586536572a3726372a13265b053203120321063b853b772b531a5b0738653a3726372607265b0a1b0b3a053203120b210321063b8)) = box30328_22_gram95_run32 := by decide +kernel

private def box30328_22_gram95_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram95_run32.bind (run row30328Orientation.signs 5 0x31203210327672636372))).map Grid.toRows)
private def box30328_22_gram95_run64 : Option (Grid 12) := box30328_22_gram95_run64Rows.map Grid.ofRows
private theorem box30328_22_gram95_run64_eq : (box30328_22_gram95_run32.bind (run row30328Orientation.signs 5 0x31203210327672636372)) = box30328_22_gram95_run64 := by decide +kernel

private theorem box30328_22_gram95_run : box30328_22_gram94_left.bind (run row30328Orientation.signs 69 0x31203210327672636372763231503120321063b831a586536572a3726372a13265b053203120321063b853b772b531a5b0738653a3726372607265b0a1b0b3a053203120b210321063b853b772b531a5a372b052a1b0b3a032a0865053203120b21053b7b073a372b3a032a0b073a372a0726072b0523270b3a7b2a772b5b2a5ba756572a37232707250) = box30328_22_gram95_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0x31203210327672636372763231503120321063b831a586536572a3726372a13265b053203120321063b853b772b531a5b0738653a3726372607265b0a1b0b3a053203120b210321063b853b772b531a5a372b052a1b0b3a032a0865053203120b21053b7b073a372b3a032a0b073a372a0726072b0523270b3a7b2a772b5b2a5ba756572a37232707250 box30328_22_gram95_run0_eq (run_from_eq row30328Orientation.signs 32 5 0x31203210327672636372763231503120321063b831a586536572a3726372a13265b053203120321063b853b772b531a5b0738653a3726372607265b0a1b0b3a053203120b210321063b8 box30328_22_gram95_run32_eq (box30328_22_gram95_run64_eq))

def box30328_22_gram95 : Tree 12 := .close 69 0x31203210327672636372763231503120321063b831a586536572a3726372a13265b053203120321063b853b772b531a5b0738653a3726372607265b0a1b0b3a053203120b210321063b853b772b531a5a372b052a1b0b3a032a0865053203120b21053b7b073a372b3a032a0b073a372a0726072b0523270b3a7b2a772b5b2a5ba756572a37232707250
private theorem box30328_22_gram95_checked : box30328_22_gram95.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram94_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram95_run (by decide +kernel)

private def box30328_22_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram94_right.bind (run row30328Orientation.signs 6 0x71a5a07272b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_22_gram96_run0 : Option (Grid 12) := box30328_22_gram96_run0Rows.map Grid.ofRows
private theorem box30328_22_gram96_run0_eq : (box30328_22_gram94_right.bind (run row30328Orientation.signs 6 0x71a5a07272b5a1b5b2a5ba75)) = box30328_22_gram96_run0 := by decide +kernel

private theorem box30328_22_gram96_run : box30328_22_gram94_right.bind (run row30328Orientation.signs 6 0x71a5a07272b5a1b5b2a5ba75) = box30328_22_gram96_run0 :=
  box30328_22_gram96_run0_eq

private def box30328_22_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram96_run0 0 0 0 5 (82539853424829) false).map Grid.toRows)
private def box30328_22_gram96_left : Option (Grid 12) := box30328_22_gram96_leftRows.map Grid.ofRows
private theorem box30328_22_gram96_left_eq : splitChild? row30328Orientation.signs box30328_22_gram96_run0 0 0 0 5 (82539853424829) false = box30328_22_gram96_left := by decide +kernel

private def box30328_22_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram96_run0 0 0 0 5 (82539853424829) true).map Grid.toRows)
private def box30328_22_gram96_right : Option (Grid 12) := box30328_22_gram96_rightRows.map Grid.ofRows
private theorem box30328_22_gram96_right_eq : splitChild? row30328Orientation.signs box30328_22_gram96_run0 0 0 0 5 (82539853424829) true = box30328_22_gram96_right := by decide +kernel

private def box30328_22_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram96_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_22_gram97_run0 : Option (Grid 12) := box30328_22_gram97_run0Rows.map Grid.ofRows
private theorem box30328_22_gram97_run0_eq : (box30328_22_gram96_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_22_gram97_run0 := by decide +kernel

private theorem box30328_22_gram97_run : box30328_22_gram96_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_22_gram97_run0 :=
  box30328_22_gram97_run0_eq

private def box30328_22_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram97_run0 0 0 0 7 (128174959840615) false).map Grid.toRows)
private def box30328_22_gram97_left : Option (Grid 12) := box30328_22_gram97_leftRows.map Grid.ofRows
private theorem box30328_22_gram97_left_eq : splitChild? row30328Orientation.signs box30328_22_gram97_run0 0 0 0 7 (128174959840615) false = box30328_22_gram97_left := by decide +kernel

private def box30328_22_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram97_run0 0 0 0 7 (128174959840615) true).map Grid.toRows)
private def box30328_22_gram97_right : Option (Grid 12) := box30328_22_gram97_rightRows.map Grid.ofRows
private theorem box30328_22_gram97_right_eq : splitChild? row30328Orientation.signs box30328_22_gram97_run0 0 0 0 7 (128174959840615) true = box30328_22_gram97_right := by decide +kernel

private def box30328_22_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram97_left.bind (run row30328Orientation.signs 9 0x70b5b0a5a075b073b3a2a372a07232707250))).map Grid.toRows)
private def box30328_22_gram98_run0 : Option (Grid 12) := box30328_22_gram98_run0Rows.map Grid.ofRows
private theorem box30328_22_gram98_run0_eq : (box30328_22_gram97_left.bind (run row30328Orientation.signs 9 0x70b5b0a5a075b073b3a2a372a07232707250)) = box30328_22_gram98_run0 := by decide +kernel

private theorem box30328_22_gram98_run : box30328_22_gram97_left.bind (run row30328Orientation.signs 9 0x70b5b0a5a075b073b3a2a372a07232707250) = box30328_22_gram98_run0 :=
  box30328_22_gram98_run0_eq

def box30328_22_gram98 : Tree 12 := .close 9 0x70b5b0a5a075b073b3a2a372a07232707250
private theorem box30328_22_gram98_checked : box30328_22_gram98.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram97_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram98_run (by decide +kernel)

private def box30328_22_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram97_right.bind (run row30328Orientation.signs 19 0x315053203120321053b731b771a5b3a0a12071203120b0a5b073a073b3a2a372a07232707230))).map Grid.toRows)
private def box30328_22_gram99_run0 : Option (Grid 12) := box30328_22_gram99_run0Rows.map Grid.ofRows
private theorem box30328_22_gram99_run0_eq : (box30328_22_gram97_right.bind (run row30328Orientation.signs 19 0x315053203120321053b731b771a5b3a0a12071203120b0a5b073a073b3a2a372a07232707230)) = box30328_22_gram99_run0 := by decide +kernel

private theorem box30328_22_gram99_run : box30328_22_gram97_right.bind (run row30328Orientation.signs 19 0x315053203120321053b731b771a5b3a0a12071203120b0a5b073a073b3a2a372a07232707230) = box30328_22_gram99_run0 :=
  box30328_22_gram99_run0_eq

def box30328_22_gram99 : Tree 12 := .close 19 0x315053203120321053b731b771a5b3a0a12071203120b0a5b073a073b3a2a372a07232707230
private theorem box30328_22_gram99_checked : box30328_22_gram99.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram97_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram99_run (by decide +kernel)

def box30328_22_gram97 : Tree 12 := .split 1 0x2150 0 7 (128174959840615) box30328_22_gram98 box30328_22_gram99
private theorem box30328_22_gram97_checked : box30328_22_gram97.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram96_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram97_run box30328_22_gram97_left_eq box30328_22_gram97_right_eq box30328_22_gram98_checked box30328_22_gram99_checked

private def box30328_22_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram96_right.bind (run row30328Orientation.signs 2 0xb0522150))).map Grid.toRows)
private def box30328_22_gram100_run0 : Option (Grid 12) := box30328_22_gram100_run0Rows.map Grid.ofRows
private theorem box30328_22_gram100_run0_eq : (box30328_22_gram96_right.bind (run row30328Orientation.signs 2 0xb0522150)) = box30328_22_gram100_run0 := by decide +kernel

private theorem box30328_22_gram100_run : box30328_22_gram96_right.bind (run row30328Orientation.signs 2 0xb0522150) = box30328_22_gram100_run0 :=
  box30328_22_gram100_run0_eq

private def box30328_22_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram100_run0 0 0 0 7 (128174959840615) false).map Grid.toRows)
private def box30328_22_gram100_left : Option (Grid 12) := box30328_22_gram100_leftRows.map Grid.ofRows
private theorem box30328_22_gram100_left_eq : splitChild? row30328Orientation.signs box30328_22_gram100_run0 0 0 0 7 (128174959840615) false = box30328_22_gram100_left := by decide +kernel

private def box30328_22_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram100_run0 0 0 0 7 (128174959840615) true).map Grid.toRows)
private def box30328_22_gram100_right : Option (Grid 12) := box30328_22_gram100_rightRows.map Grid.ofRows
private theorem box30328_22_gram100_right_eq : splitChild? row30328Orientation.signs box30328_22_gram100_run0 0 0 0 7 (128174959840615) true = box30328_22_gram100_right := by decide +kernel

private def box30328_22_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram100_left.bind (run row30328Orientation.signs 32 0x76507630753065305320321063b860b853b780b66583b0738653805363726072b352b052605265b031505320b2107210321063b853b731b771a5b0736072b3a08650a12071203120721071a5b073b3a26572a372a172a072607272a0327072507120))).map Grid.toRows)
private def box30328_22_gram101_run0 : Option (Grid 12) := box30328_22_gram101_run0Rows.map Grid.ofRows
private theorem box30328_22_gram101_run0_eq : (box30328_22_gram100_left.bind (run row30328Orientation.signs 32 0x76507630753065305320321063b860b853b780b66583b0738653805363726072b352b052605265b031505320b2107210321063b853b731b771a5b0736072b3a08650a12071203120721071a5b073b3a26572a372a172a072607272a0327072507120)) = box30328_22_gram101_run0 := by decide +kernel

private def box30328_22_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram101_run0.bind (run row30328Orientation.signs 17 0x76507630753065305320321063b860b853b780b66583b0738653805363726072b352))).map Grid.toRows)
private def box30328_22_gram101_run32 : Option (Grid 12) := box30328_22_gram101_run32Rows.map Grid.ofRows
private theorem box30328_22_gram101_run32_eq : (box30328_22_gram101_run0.bind (run row30328Orientation.signs 17 0x76507630753065305320321063b860b853b780b66583b0738653805363726072b352)) = box30328_22_gram101_run32 := by decide +kernel

private theorem box30328_22_gram101_run : box30328_22_gram100_left.bind (run row30328Orientation.signs 49 0x76507630753065305320321063b860b853b780b66583b0738653805363726072b352b052605265b031505320b2107210321063b853b731b771a5b0736072b3a08650a12071203120721071a5b073b3a26572a372a172a072607272a0327072507120) = box30328_22_gram101_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x76507630753065305320321063b860b853b780b66583b0738653805363726072b352b052605265b031505320b2107210321063b853b731b771a5b0736072b3a08650a12071203120721071a5b073b3a26572a372a172a072607272a0327072507120 box30328_22_gram101_run0_eq (box30328_22_gram101_run32_eq)

def box30328_22_gram101 : Tree 12 := .close 49 0x76507630753065305320321063b860b853b780b66583b0738653805363726072b352b052605265b031505320b2107210321063b853b731b771a5b0736072b3a08650a12071203120721071a5b073b3a26572a372a172a072607272a0327072507120
private theorem box30328_22_gram101_checked : box30328_22_gram101.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram100_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram101_run (by decide +kernel)

private def box30328_22_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram100_right.bind (run row30328Orientation.signs 31 0x8065658385638053637265b05320321063b853b731b771a5b0736072b3a072a08650a12071203120b073a0738073b3a26572a372a0726072327072507230))).map Grid.toRows)
private def box30328_22_gram102_run0 : Option (Grid 12) := box30328_22_gram102_run0Rows.map Grid.ofRows
private theorem box30328_22_gram102_run0_eq : (box30328_22_gram100_right.bind (run row30328Orientation.signs 31 0x8065658385638053637265b05320321063b853b731b771a5b0736072b3a072a08650a12071203120b073a0738073b3a26572a372a0726072327072507230)) = box30328_22_gram102_run0 := by decide +kernel

private theorem box30328_22_gram102_run : box30328_22_gram100_right.bind (run row30328Orientation.signs 31 0x8065658385638053637265b05320321063b853b731b771a5b0736072b3a072a08650a12071203120b073a0738073b3a26572a372a0726072327072507230) = box30328_22_gram102_run0 :=
  box30328_22_gram102_run0_eq

def box30328_22_gram102 : Tree 12 := .close 31 0x8065658385638053637265b05320321063b853b731b771a5b0736072b3a072a08650a12071203120b073a0738073b3a26572a372a0726072327072507230
private theorem box30328_22_gram102_checked : box30328_22_gram102.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram100_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram102_run (by decide +kernel)

def box30328_22_gram100 : Tree 12 := .split 2 0xb0522150 0 7 (128174959840615) box30328_22_gram101 box30328_22_gram102
private theorem box30328_22_gram100_checked : box30328_22_gram100.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram96_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram100_run box30328_22_gram100_left_eq box30328_22_gram100_right_eq box30328_22_gram101_checked box30328_22_gram102_checked

def box30328_22_gram96 : Tree 12 := .split 6 0x71a5a07272b5a1b5b2a5ba75 0 5 (82539853424829) box30328_22_gram97 box30328_22_gram100
private theorem box30328_22_gram96_checked : box30328_22_gram96.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram94_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram96_run box30328_22_gram96_left_eq box30328_22_gram96_right_eq box30328_22_gram97_checked box30328_22_gram100_checked

def box30328_22_gram94 : Tree 12 := .split 0 0x0 5 7 (-187146056203559) box30328_22_gram95 box30328_22_gram96
private theorem box30328_22_gram94_checked : box30328_22_gram94.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram93_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram94_run box30328_22_gram94_left_eq box30328_22_gram94_right_eq box30328_22_gram95_checked box30328_22_gram96_checked

private def box30328_22_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram93_right.bind (run row30328Orientation.signs 27 0x7620607363b8b3a0865065206073b052b21063b8b073b3a08650b073b3a2ba72b0526052b2a7a07380736572a3726372a07232707230))).map Grid.toRows)
private def box30328_22_gram103_run0 : Option (Grid 12) := box30328_22_gram103_run0Rows.map Grid.ofRows
private theorem box30328_22_gram103_run0_eq : (box30328_22_gram93_right.bind (run row30328Orientation.signs 27 0x7620607363b8b3a0865065206073b052b21063b8b073b3a08650b073b3a2ba72b0526052b2a7a07380736572a3726372a07232707230)) = box30328_22_gram103_run0 := by decide +kernel

private theorem box30328_22_gram103_run : box30328_22_gram93_right.bind (run row30328Orientation.signs 27 0x7620607363b8b3a0865065206073b052b21063b8b073b3a08650b073b3a2ba72b0526052b2a7a07380736572a3726372a07232707230) = box30328_22_gram103_run0 :=
  box30328_22_gram103_run0_eq

def box30328_22_gram103 : Tree 12 := .close 27 0x7620607363b8b3a0865065206073b052b21063b8b073b3a08650b073b3a2ba72b0526052b2a7a07380736572a3726372a07232707230
private theorem box30328_22_gram103_checked : box30328_22_gram103.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram93_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram103_run (by decide +kernel)

def box30328_22_gram93 : Tree 12 := .split 1 0x2150 0 7 (139583736444561) box30328_22_gram94 box30328_22_gram103
private theorem box30328_22_gram93_checked : box30328_22_gram93.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram92_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram93_run box30328_22_gram93_left_eq box30328_22_gram93_right_eq box30328_22_gram94_checked box30328_22_gram103_checked

private def box30328_22_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram92_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_22_gram104_run0 : Option (Grid 12) := box30328_22_gram104_run0Rows.map Grid.ofRows
private theorem box30328_22_gram104_run0_eq : (box30328_22_gram92_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_22_gram104_run0 := by decide +kernel

private theorem box30328_22_gram104_run : box30328_22_gram92_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_22_gram104_run0 :=
  box30328_22_gram104_run0_eq

private def box30328_22_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram104_run0 0 0 0 7 (139583736444561) false).map Grid.toRows)
private def box30328_22_gram104_left : Option (Grid 12) := box30328_22_gram104_leftRows.map Grid.ofRows
private theorem box30328_22_gram104_left_eq : splitChild? row30328Orientation.signs box30328_22_gram104_run0 0 0 0 7 (139583736444561) false = box30328_22_gram104_left := by decide +kernel

private def box30328_22_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram104_run0 0 0 0 7 (139583736444561) true).map Grid.toRows)
private def box30328_22_gram104_right : Option (Grid 12) := box30328_22_gram104_rightRows.map Grid.ofRows
private theorem box30328_22_gram104_right_eq : splitChild? row30328Orientation.signs box30328_22_gram104_run0 0 0 0 7 (139583736444561) true = box30328_22_gram104_right := by decide +kernel

private theorem box30328_22_gram105_run : box30328_22_gram104_left.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram104_left :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram104_left

private def box30328_22_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram104_left 0 0 5 7 (-187146056203559) false).map Grid.toRows)
private def box30328_22_gram105_left : Option (Grid 12) := box30328_22_gram105_leftRows.map Grid.ofRows
private theorem box30328_22_gram105_left_eq : splitChild? row30328Orientation.signs box30328_22_gram104_left 0 0 5 7 (-187146056203559) false = box30328_22_gram105_left := by decide +kernel

private def box30328_22_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram104_left 0 0 5 7 (-187146056203559) true).map Grid.toRows)
private def box30328_22_gram105_right : Option (Grid 12) := box30328_22_gram105_rightRows.map Grid.ofRows
private theorem box30328_22_gram105_right_eq : splitChild? row30328Orientation.signs box30328_22_gram104_left 0 0 5 7 (-187146056203559) true = box30328_22_gram105_right := by decide +kernel

private def box30328_22_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram105_left.bind (run row30328Orientation.signs 32 0x76306320327672b5b26560737630652063b860738653637253726052321063b831a586536572a37263725372a1b0321063b872b531a5a3725372a07265b0a1b032708650b21053b772b5b073a072b052b3a0b21072b5b073b0526052b3a0b210b0736572a372a072b0523270b3a7b2a772b5b2a5ba75a37232707250))).map Grid.toRows)
private def box30328_22_gram106_run0 : Option (Grid 12) := box30328_22_gram106_run0Rows.map Grid.ofRows
private theorem box30328_22_gram106_run0_eq : (box30328_22_gram105_left.bind (run row30328Orientation.signs 32 0x76306320327672b5b26560737630652063b860738653637253726052321063b831a586536572a37263725372a1b0321063b872b531a5a3725372a07265b0a1b032708650b21053b772b5b073a072b052b3a0b21072b5b073b0526052b3a0b210b0736572a372a072b0523270b3a7b2a772b5b2a5ba75a37232707250)) = box30328_22_gram106_run0 := by decide +kernel

private def box30328_22_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram106_run0.bind (run row30328Orientation.signs 30 0x76306320327672b5b26560737630652063b860738653637253726052321063b831a586536572a37263725372a1b0321063b872b531a5a3725372a072))).map Grid.toRows)
private def box30328_22_gram106_run32 : Option (Grid 12) := box30328_22_gram106_run32Rows.map Grid.ofRows
private theorem box30328_22_gram106_run32_eq : (box30328_22_gram106_run0.bind (run row30328Orientation.signs 30 0x76306320327672b5b26560737630652063b860738653637253726052321063b831a586536572a37263725372a1b0321063b872b531a5a3725372a072)) = box30328_22_gram106_run32 := by decide +kernel

private theorem box30328_22_gram106_run : box30328_22_gram105_left.bind (run row30328Orientation.signs 62 0x76306320327672b5b26560737630652063b860738653637253726052321063b831a586536572a37263725372a1b0321063b872b531a5a3725372a07265b0a1b032708650b21053b772b5b073a072b052b3a0b21072b5b073b0526052b3a0b210b0736572a372a072b0523270b3a7b2a772b5b2a5ba75a37232707250) = box30328_22_gram106_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x76306320327672b5b26560737630652063b860738653637253726052321063b831a586536572a37263725372a1b0321063b872b531a5a3725372a07265b0a1b032708650b21053b772b5b073a072b052b3a0b21072b5b073b0526052b3a0b210b0736572a372a072b0523270b3a7b2a772b5b2a5ba75a37232707250 box30328_22_gram106_run0_eq (box30328_22_gram106_run32_eq)

def box30328_22_gram106 : Tree 12 := .close 62 0x76306320327672b5b26560737630652063b860738653637253726052321063b831a586536572a37263725372a1b0321063b872b531a5a3725372a07265b0a1b032708650b21053b772b5b073a072b052b3a0b21072b5b073b0526052b3a0b210b0736572a372a072b0523270b3a7b2a772b5b2a5ba75a37232707250
private theorem box30328_22_gram106_checked : box30328_22_gram106.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram105_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram106_run (by decide +kernel)

private def box30328_22_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram105_right.bind (run row30328Orientation.signs 18 0xb073b3a0b073b3a0b073b3a0b073b3a0b073b3a7a372a072b052327072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_22_gram107_run0 : Option (Grid 12) := box30328_22_gram107_run0Rows.map Grid.ofRows
private theorem box30328_22_gram107_run0_eq : (box30328_22_gram105_right.bind (run row30328Orientation.signs 18 0xb073b3a0b073b3a0b073b3a0b073b3a0b073b3a7a372a072b052327072b5a1b5b2a5ba75)) = box30328_22_gram107_run0 := by decide +kernel

private theorem box30328_22_gram107_run : box30328_22_gram105_right.bind (run row30328Orientation.signs 18 0xb073b3a0b073b3a0b073b3a0b073b3a0b073b3a7a372a072b052327072b5a1b5b2a5ba75) = box30328_22_gram107_run0 :=
  box30328_22_gram107_run0_eq

private def box30328_22_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram107_run0 0 0 0 5 (105357406632722) false).map Grid.toRows)
private def box30328_22_gram107_left : Option (Grid 12) := box30328_22_gram107_leftRows.map Grid.ofRows
private theorem box30328_22_gram107_left_eq : splitChild? row30328Orientation.signs box30328_22_gram107_run0 0 0 0 5 (105357406632722) false = box30328_22_gram107_left := by decide +kernel

private def box30328_22_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram107_run0 0 0 0 5 (105357406632722) true).map Grid.toRows)
private def box30328_22_gram107_right : Option (Grid 12) := box30328_22_gram107_rightRows.map Grid.ofRows
private theorem box30328_22_gram107_right_eq : splitChild? row30328Orientation.signs box30328_22_gram107_run0 0 0 0 5 (105357406632722) true = box30328_22_gram107_right := by decide +kernel

private def box30328_22_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram107_left.bind (run row30328Orientation.signs 32 0x7632321063b886536372b35265b031505320321063b853b772b531a5b073a372a132b3a08650b25053203120321053b731b78053a372a0726072b3a05320321053b731b772b571a5b073a372a172a072b052b3a071203120b21072b571a5b0736572a372a172a072b052b3a032707120b21072b571a5b073a372a072b052b3a03270a120b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b0522150))).map Grid.toRows)
private def box30328_22_gram108_run0 : Option (Grid 12) := box30328_22_gram108_run0Rows.map Grid.ofRows
private theorem box30328_22_gram108_run0_eq : (box30328_22_gram107_left.bind (run row30328Orientation.signs 32 0x7632321063b886536372b35265b031505320321063b853b772b531a5b073a372a132b3a08650b25053203120321053b731b78053a372a0726072b3a05320321053b731b772b571a5b073a372a172a072b052b3a071203120b21072b571a5b0736572a372a172a072b052b3a032707120b21072b571a5b073a372a072b052b3a03270a120b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b0522150)) = box30328_22_gram108_run0 := by decide +kernel

private def box30328_22_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram108_run0.bind (run row30328Orientation.signs 32 0x7632321063b886536372b35265b031505320321063b853b772b531a5b073a372a132b3a08650b25053203120321053b731b78053a372a0726072b3a05320321053b731b772b571a5b073a372a172a072b052b3a071203120b21072b571a5b0736572a372a172a072b052b3a032707120b21072b571a5b073))).map Grid.toRows)
private def box30328_22_gram108_run32 : Option (Grid 12) := box30328_22_gram108_run32Rows.map Grid.ofRows
private theorem box30328_22_gram108_run32_eq : (box30328_22_gram108_run0.bind (run row30328Orientation.signs 32 0x7632321063b886536372b35265b031505320321063b853b772b531a5b073a372a132b3a08650b25053203120321053b731b78053a372a0726072b3a05320321053b731b772b571a5b073a372a172a072b052b3a071203120b21072b571a5b0736572a372a172a072b052b3a032707120b21072b571a5b073)) = box30328_22_gram108_run32 := by decide +kernel

private def box30328_22_gram108_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram108_run32.bind (run row30328Orientation.signs 28 0x7632321063b886536372b35265b031505320321063b853b772b531a5b073a372a132b3a08650b25053203120321053b731b78053a372a072))).map Grid.toRows)
private def box30328_22_gram108_run64 : Option (Grid 12) := box30328_22_gram108_run64Rows.map Grid.ofRows
private theorem box30328_22_gram108_run64_eq : (box30328_22_gram108_run32.bind (run row30328Orientation.signs 28 0x7632321063b886536372b35265b031505320321063b853b772b531a5b073a372a132b3a08650b25053203120321053b731b78053a372a072)) = box30328_22_gram108_run64 := by decide +kernel

private theorem box30328_22_gram108_run : box30328_22_gram107_left.bind (run row30328Orientation.signs 92 0x7632321063b886536372b35265b031505320321063b853b772b531a5b073a372a132b3a08650b25053203120321053b731b78053a372a0726072b3a05320321053b731b772b571a5b073a372a172a072b052b3a071203120b21072b571a5b0736572a372a172a072b052b3a032707120b21072b571a5b073a372a072b052b3a03270a120b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b0522150) = box30328_22_gram108_run64 :=
  run_from_eq row30328Orientation.signs 32 60 0x7632321063b886536372b35265b031505320321063b853b772b531a5b073a372a132b3a08650b25053203120321053b731b78053a372a0726072b3a05320321053b731b772b571a5b073a372a172a072b052b3a071203120b21072b571a5b0736572a372a172a072b052b3a032707120b21072b571a5b073a372a072b052b3a03270a120b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b0522150 box30328_22_gram108_run0_eq (run_from_eq row30328Orientation.signs 32 28 0x7632321063b886536372b35265b031505320321063b853b772b531a5b073a372a132b3a08650b25053203120321053b731b78053a372a0726072b3a05320321053b731b772b571a5b073a372a172a072b052b3a071203120b21072b571a5b0736572a372a172a072b052b3a032707120b21072b571a5b073 box30328_22_gram108_run32_eq (box30328_22_gram108_run64_eq))

def box30328_22_gram108 : Tree 12 := .close 92 0x7632321063b886536372b35265b031505320321063b853b772b531a5b073a372a132b3a08650b25053203120321053b731b78053a372a0726072b3a05320321053b731b772b571a5b073a372a172a072b052b3a071203120b21072b571a5b0736572a372a172a072b052b3a032707120b21072b571a5b073a372a072b052b3a03270a120b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b0522150
private theorem box30328_22_gram108_checked : box30328_22_gram108.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram107_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram108_run (by decide +kernel)

private def box30328_22_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram107_right.bind (run row30328Orientation.signs 32 0x53b772b531a5b073a372a132b3a0b2505320321053b731b772b571a5b073a372a172a072b3a0b250321031b772b571a5b073a372a172a072b3a03270b250b21072b571a5b073a372a172a072b052b3a03270b21072b571a5b073a372a172a072b052b3a03270b21072b571a5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b052b3a0b210b073b3a071203120a372a072b052327072502150))).map Grid.toRows)
private def box30328_22_gram109_run0 : Option (Grid 12) := box30328_22_gram109_run0Rows.map Grid.ofRows
private theorem box30328_22_gram109_run0_eq : (box30328_22_gram107_right.bind (run row30328Orientation.signs 32 0x53b772b531a5b073a372a132b3a0b2505320321053b731b772b571a5b073a372a172a072b3a0b250321031b772b571a5b073a372a172a072b3a03270b250b21072b571a5b073a372a172a072b052b3a03270b21072b571a5b073a372a172a072b052b3a03270b21072b571a5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b052b3a0b210b073b3a071203120a372a072b052327072502150)) = box30328_22_gram109_run0 := by decide +kernel

private def box30328_22_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram109_run0.bind (run row30328Orientation.signs 32 0x53b772b531a5b073a372a132b3a0b2505320321053b731b772b571a5b073a372a172a072b3a0b250321031b772b571a5b073a372a172a072b3a03270b250b21072b571a5b073a372a172a072b052b3a03270b21072b571a5b073a372a172a072b052b3a03270b21072b571a5b073a372a072b052b3a03270b21072b5b073a372))).map Grid.toRows)
private def box30328_22_gram109_run32 : Option (Grid 12) := box30328_22_gram109_run32Rows.map Grid.ofRows
private theorem box30328_22_gram109_run32_eq : (box30328_22_gram109_run0.bind (run row30328Orientation.signs 32 0x53b772b531a5b073a372a132b3a0b2505320321053b731b772b571a5b073a372a172a072b3a0b250321031b772b571a5b073a372a172a072b3a03270b250b21072b571a5b073a372a172a072b052b3a03270b21072b571a5b073a372a172a072b052b3a03270b21072b571a5b073a372a072b052b3a03270b21072b5b073a372)) = box30328_22_gram109_run32 := by decide +kernel

private def box30328_22_gram109_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram109_run32.bind (run row30328Orientation.signs 32 0x53b772b531a5b073a372a132b3a0b2505320321053b731b772b571a5b073a372a172a072b3a0b250321031b772b571a5b073a372a172a072b3a03270b250b210))).map Grid.toRows)
private def box30328_22_gram109_run64 : Option (Grid 12) := box30328_22_gram109_run64Rows.map Grid.ofRows
private theorem box30328_22_gram109_run64_eq : (box30328_22_gram109_run32.bind (run row30328Orientation.signs 32 0x53b772b531a5b073a372a132b3a0b2505320321053b731b772b571a5b073a372a172a072b3a0b250321031b772b571a5b073a372a172a072b3a03270b250b210)) = box30328_22_gram109_run64 := by decide +kernel

private theorem box30328_22_gram109_run : box30328_22_gram107_right.bind (run row30328Orientation.signs 96 0x53b772b531a5b073a372a132b3a0b2505320321053b731b772b571a5b073a372a172a072b3a0b250321031b772b571a5b073a372a172a072b3a03270b250b21072b571a5b073a372a172a072b052b3a03270b21072b571a5b073a372a172a072b052b3a03270b21072b571a5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b052b3a0b210b073b3a071203120a372a072b052327072502150) = box30328_22_gram109_run64 :=
  run_from_eq row30328Orientation.signs 32 64 0x53b772b531a5b073a372a132b3a0b2505320321053b731b772b571a5b073a372a172a072b3a0b250321031b772b571a5b073a372a172a072b3a03270b250b21072b571a5b073a372a172a072b052b3a03270b21072b571a5b073a372a172a072b052b3a03270b21072b571a5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b052b3a0b210b073b3a071203120a372a072b052327072502150 box30328_22_gram109_run0_eq (run_from_eq row30328Orientation.signs 32 32 0x53b772b531a5b073a372a132b3a0b2505320321053b731b772b571a5b073a372a172a072b3a0b250321031b772b571a5b073a372a172a072b3a03270b250b21072b571a5b073a372a172a072b052b3a03270b21072b571a5b073a372a172a072b052b3a03270b21072b571a5b073a372a072b052b3a03270b21072b5b073a372 box30328_22_gram109_run32_eq (box30328_22_gram109_run64_eq))

private def box30328_22_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram109_run64 0 0 0 7 (128174959840615) false).map Grid.toRows)
private def box30328_22_gram109_left : Option (Grid 12) := box30328_22_gram109_leftRows.map Grid.ofRows
private theorem box30328_22_gram109_left_eq : splitChild? row30328Orientation.signs box30328_22_gram109_run64 0 0 0 7 (128174959840615) false = box30328_22_gram109_left := by decide +kernel

private def box30328_22_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram109_run64 0 0 0 7 (128174959840615) true).map Grid.toRows)
private def box30328_22_gram109_right : Option (Grid 12) := box30328_22_gram109_rightRows.map Grid.ofRows
private theorem box30328_22_gram109_right_eq : splitChild? row30328Orientation.signs box30328_22_gram109_run64 0 0 0 7 (128174959840615) true = box30328_22_gram109_right := by decide +kernel

private def box30328_22_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram109_left.bind (run row30328Orientation.signs 29 0x865363727632853265325320321063b882b672b58653637265b08650b25031505320321053b731b771a5b0738073875365726072a132b3707120))).map Grid.toRows)
private def box30328_22_gram110_run0 : Option (Grid 12) := box30328_22_gram110_run0Rows.map Grid.ofRows
private theorem box30328_22_gram110_run0_eq : (box30328_22_gram109_left.bind (run row30328Orientation.signs 29 0x865363727632853265325320321063b882b672b58653637265b08650b25031505320321053b731b771a5b0738073875365726072a132b3707120)) = box30328_22_gram110_run0 := by decide +kernel

private theorem box30328_22_gram110_run : box30328_22_gram109_left.bind (run row30328Orientation.signs 29 0x865363727632853265325320321063b882b672b58653637265b08650b25031505320321053b731b771a5b0738073875365726072a132b3707120) = box30328_22_gram110_run0 :=
  box30328_22_gram110_run0_eq

def box30328_22_gram110 : Tree 12 := .close 29 0x865363727632853265325320321063b882b672b58653637265b08650b25031505320321053b731b771a5b0738073875365726072a132b3707120
private theorem box30328_22_gram110_checked : box30328_22_gram110.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram109_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram110_run (by decide +kernel)

private def box30328_22_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram109_right.bind (run row30328Orientation.signs 28 0x652060b880b660b5b0656583865380536372605265b086505320321053b772b531a5b0736572a372a1726072b3703270b250723053203210))).map Grid.toRows)
private def box30328_22_gram111_run0 : Option (Grid 12) := box30328_22_gram111_run0Rows.map Grid.ofRows
private theorem box30328_22_gram111_run0_eq : (box30328_22_gram109_right.bind (run row30328Orientation.signs 28 0x652060b880b660b5b0656583865380536372605265b086505320321053b772b531a5b0736572a372a1726072b3703270b250723053203210)) = box30328_22_gram111_run0 := by decide +kernel

private theorem box30328_22_gram111_run : box30328_22_gram109_right.bind (run row30328Orientation.signs 28 0x652060b880b660b5b0656583865380536372605265b086505320321053b772b531a5b0736572a372a1726072b3703270b250723053203210) = box30328_22_gram111_run0 :=
  box30328_22_gram111_run0_eq

def box30328_22_gram111 : Tree 12 := .close 28 0x652060b880b660b5b0656583865380536372605265b086505320321053b772b531a5b0736572a372a1726072b3703270b250723053203210
private theorem box30328_22_gram111_checked : box30328_22_gram111.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram109_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram111_run (by decide +kernel)

def box30328_22_gram109 : Tree 12 := .split 96 0x53b772b531a5b073a372a132b3a0b2505320321053b731b772b571a5b073a372a172a072b3a0b250321031b772b571a5b073a372a172a072b3a03270b250b21072b571a5b073a372a172a072b052b3a03270b21072b571a5b073a372a172a072b052b3a03270b21072b571a5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b052b3a0b210b073b3a071203120a372a072b052327072502150 0 7 (128174959840615) box30328_22_gram110 box30328_22_gram111
private theorem box30328_22_gram109_checked : box30328_22_gram109.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram107_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram109_run box30328_22_gram109_left_eq box30328_22_gram109_right_eq box30328_22_gram110_checked box30328_22_gram111_checked

def box30328_22_gram107 : Tree 12 := .split 18 0xb073b3a0b073b3a0b073b3a0b073b3a0b073b3a7a372a072b052327072b5a1b5b2a5ba75 0 5 (105357406632722) box30328_22_gram108 box30328_22_gram109
private theorem box30328_22_gram107_checked : box30328_22_gram107.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram105_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram107_run box30328_22_gram107_left_eq box30328_22_gram107_right_eq box30328_22_gram108_checked box30328_22_gram109_checked

def box30328_22_gram105 : Tree 12 := .split 0 0x0 5 7 (-187146056203559) box30328_22_gram106 box30328_22_gram107
private theorem box30328_22_gram105_checked : box30328_22_gram105.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram104_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram105_run box30328_22_gram105_left_eq box30328_22_gram105_right_eq box30328_22_gram106_checked box30328_22_gram107_checked

private def box30328_22_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram104_right.bind (run row30328Orientation.signs 32 0x321032878276317672b57685638586758765b26565725372756271526152327072607160825061508730652080b66073b0528650b21063b853b780b6b0736152b3a08650b073b0526052b3a0b2a7b0a7b0a5a07380736572a3726372a07232707230))).map Grid.toRows)
private def box30328_22_gram112_run0 : Option (Grid 12) := box30328_22_gram112_run0Rows.map Grid.ofRows
private theorem box30328_22_gram112_run0_eq : (box30328_22_gram104_right.bind (run row30328Orientation.signs 32 0x321032878276317672b57685638586758765b26565725372756271526152327072607160825061508730652080b66073b0528650b21063b853b780b6b0736152b3a08650b073b0526052b3a0b2a7b0a7b0a5a07380736572a3726372a07232707230)) = box30328_22_gram112_run0 := by decide +kernel

private def box30328_22_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram112_run0.bind (run row30328Orientation.signs 17 0x321032878276317672b57685638586758765b2656572537275627152615232707260))).map Grid.toRows)
private def box30328_22_gram112_run32 : Option (Grid 12) := box30328_22_gram112_run32Rows.map Grid.ofRows
private theorem box30328_22_gram112_run32_eq : (box30328_22_gram112_run0.bind (run row30328Orientation.signs 17 0x321032878276317672b57685638586758765b2656572537275627152615232707260)) = box30328_22_gram112_run32 := by decide +kernel

private theorem box30328_22_gram112_run : box30328_22_gram104_right.bind (run row30328Orientation.signs 49 0x321032878276317672b57685638586758765b26565725372756271526152327072607160825061508730652080b66073b0528650b21063b853b780b6b0736152b3a08650b073b0526052b3a0b2a7b0a7b0a5a07380736572a3726372a07232707230) = box30328_22_gram112_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x321032878276317672b57685638586758765b26565725372756271526152327072607160825061508730652080b66073b0528650b21063b853b780b6b0736152b3a08650b073b0526052b3a0b2a7b0a7b0a5a07380736572a3726372a07232707230 box30328_22_gram112_run0_eq (box30328_22_gram112_run32_eq)

def box30328_22_gram112 : Tree 12 := .close 49 0x321032878276317672b57685638586758765b26565725372756271526152327072607160825061508730652080b66073b0528650b21063b853b780b6b0736152b3a08650b073b0526052b3a0b2a7b0a7b0a5a07380736572a3726372a07232707230
private theorem box30328_22_gram112_checked : box30328_22_gram112.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram104_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram112_run (by decide +kernel)

def box30328_22_gram104 : Tree 12 := .split 2 0x31202150 0 7 (139583736444561) box30328_22_gram105 box30328_22_gram112
private theorem box30328_22_gram104_checked : box30328_22_gram104.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram92_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram104_run box30328_22_gram104_left_eq box30328_22_gram104_right_eq box30328_22_gram105_checked box30328_22_gram112_checked

def box30328_22_gram92 : Tree 12 := .split 3 0xb2a572a5ba75 0 5 (93948630028776) box30328_22_gram93 box30328_22_gram104
theorem box30328_22_gram92_checked : box30328_22_gram92.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram91_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram92_run box30328_22_gram92_left_eq box30328_22_gram92_right_eq box30328_22_gram93_checked box30328_22_gram104_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
