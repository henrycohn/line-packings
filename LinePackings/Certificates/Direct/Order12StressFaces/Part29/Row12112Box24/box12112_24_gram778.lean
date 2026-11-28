module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

/-! # Gram checks for row 12112 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_24_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram777_left.bind (run row12112Orientation.signs 2 0x65828652))).map Grid.toRows)
private def box12112_24_gram778_run0 : Option (Grid 12) := box12112_24_gram778_run0Rows.map Grid.ofRows
private theorem box12112_24_gram778_run0_eq : (box12112_24_gram777_left.bind (run row12112Orientation.signs 2 0x65828652)) = box12112_24_gram778_run0 := by decide +kernel

private theorem box12112_24_gram778_run : box12112_24_gram777_left.bind (run row12112Orientation.signs 2 0x65828652) = box12112_24_gram778_run0 :=
  box12112_24_gram778_run0_eq

private def box12112_24_gram778_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram778_run0 0 0 3 6 (90191445375991) false).map Grid.toRows)
private def box12112_24_gram778_left : Option (Grid 12) := box12112_24_gram778_leftRows.map Grid.ofRows
private theorem box12112_24_gram778_left_eq : splitChild? row12112Orientation.signs box12112_24_gram778_run0 0 0 3 6 (90191445375991) false = box12112_24_gram778_left := by decide +kernel

private def box12112_24_gram778_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram778_run0 0 0 3 6 (90191445375991) true).map Grid.toRows)
private def box12112_24_gram778_right : Option (Grid 12) := box12112_24_gram778_rightRows.map Grid.ofRows
private theorem box12112_24_gram778_right_eq : splitChild? row12112Orientation.signs box12112_24_gram778_run0 0 0 3 6 (90191445375991) true = box12112_24_gram778_right := by decide +kernel

private def box12112_24_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram778_left.bind (run row12112Orientation.signs 3 0x756376836532))).map Grid.toRows)
private def box12112_24_gram779_run0 : Option (Grid 12) := box12112_24_gram779_run0Rows.map Grid.ofRows
private theorem box12112_24_gram779_run0_eq : (box12112_24_gram778_left.bind (run row12112Orientation.signs 3 0x756376836532)) = box12112_24_gram779_run0 := by decide +kernel

private theorem box12112_24_gram779_run : box12112_24_gram778_left.bind (run row12112Orientation.signs 3 0x756376836532) = box12112_24_gram779_run0 :=
  box12112_24_gram779_run0_eq

private def box12112_24_gram779_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram779_run0 0 0 2 8 (-185678623163834) false).map Grid.toRows)
private def box12112_24_gram779_left : Option (Grid 12) := box12112_24_gram779_leftRows.map Grid.ofRows
private theorem box12112_24_gram779_left_eq : splitChild? row12112Orientation.signs box12112_24_gram779_run0 0 0 2 8 (-185678623163834) false = box12112_24_gram779_left := by decide +kernel

private def box12112_24_gram779_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram779_run0 0 0 2 8 (-185678623163834) true).map Grid.toRows)
private def box12112_24_gram779_right : Option (Grid 12) := box12112_24_gram779_rightRows.map Grid.ofRows
private theorem box12112_24_gram779_right_eq : splitChild? row12112Orientation.signs box12112_24_gram779_run0 0 0 2 8 (-185678623163834) true = box12112_24_gram779_right := by decide +kernel

private def box12112_24_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram779_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_24_gram780_run0 : Option (Grid 12) := box12112_24_gram780_run0Rows.map Grid.ofRows
private theorem box12112_24_gram780_run0_eq : (box12112_24_gram779_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_24_gram780_run0 := by decide +kernel

private theorem box12112_24_gram780_run : box12112_24_gram779_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_24_gram780_run0 :=
  box12112_24_gram780_run0_eq

def box12112_24_gram780 : Tree 12 := .close 1 0x8120
private theorem box12112_24_gram780_checked : box12112_24_gram780.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram779_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram780_run (by decide +kernel)

private def box12112_24_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram779_right.bind (run row12112Orientation.signs 1 0xb263))).map Grid.toRows)
private def box12112_24_gram781_run0 : Option (Grid 12) := box12112_24_gram781_run0Rows.map Grid.ofRows
private theorem box12112_24_gram781_run0_eq : (box12112_24_gram779_right.bind (run row12112Orientation.signs 1 0xb263)) = box12112_24_gram781_run0 := by decide +kernel

private theorem box12112_24_gram781_run : box12112_24_gram779_right.bind (run row12112Orientation.signs 1 0xb263) = box12112_24_gram781_run0 :=
  box12112_24_gram781_run0_eq

private def box12112_24_gram781_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram781_run0 0 0 2 3 (47465958306483) false).map Grid.toRows)
private def box12112_24_gram781_left : Option (Grid 12) := box12112_24_gram781_leftRows.map Grid.ofRows
private theorem box12112_24_gram781_left_eq : splitChild? row12112Orientation.signs box12112_24_gram781_run0 0 0 2 3 (47465958306483) false = box12112_24_gram781_left := by decide +kernel

private def box12112_24_gram781_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram781_run0 0 0 2 3 (47465958306483) true).map Grid.toRows)
private def box12112_24_gram781_right : Option (Grid 12) := box12112_24_gram781_rightRows.map Grid.ofRows
private theorem box12112_24_gram781_right_eq : splitChild? row12112Orientation.signs box12112_24_gram781_run0 0 0 2 3 (47465958306483) true = box12112_24_gram781_right := by decide +kernel

private def box12112_24_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram781_left.bind (run row12112Orientation.signs 14 0xb263b3877285b873b173b362b3877283b873b263b362516261322130))).map Grid.toRows)
private def box12112_24_gram782_run0 : Option (Grid 12) := box12112_24_gram782_run0Rows.map Grid.ofRows
private theorem box12112_24_gram782_run0_eq : (box12112_24_gram781_left.bind (run row12112Orientation.signs 14 0xb263b3877285b873b173b362b3877283b873b263b362516261322130)) = box12112_24_gram782_run0 := by decide +kernel

private theorem box12112_24_gram782_run : box12112_24_gram781_left.bind (run row12112Orientation.signs 14 0xb263b3877285b873b173b362b3877283b873b263b362516261322130) = box12112_24_gram782_run0 :=
  box12112_24_gram782_run0_eq

private def box12112_24_gram782_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram782_run0 0 0 3 6 (78370006716073) false).map Grid.toRows)
private def box12112_24_gram782_left : Option (Grid 12) := box12112_24_gram782_leftRows.map Grid.ofRows
private theorem box12112_24_gram782_left_eq : splitChild? row12112Orientation.signs box12112_24_gram782_run0 0 0 3 6 (78370006716073) false = box12112_24_gram782_left := by decide +kernel

private def box12112_24_gram782_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram782_run0 0 0 3 6 (78370006716073) true).map Grid.toRows)
private def box12112_24_gram782_right : Option (Grid 12) := box12112_24_gram782_rightRows.map Grid.ofRows
private theorem box12112_24_gram782_right_eq : splitChild? row12112Orientation.signs box12112_24_gram782_run0 0 0 3 6 (78370006716073) true = box12112_24_gram782_right := by decide +kernel

private def box12112_24_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram782_left.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_24_gram783_run0 : Option (Grid 12) := box12112_24_gram783_run0Rows.map Grid.ofRows
private theorem box12112_24_gram783_run0_eq : (box12112_24_gram782_left.bind (run row12112Orientation.signs 1 0x6532)) = box12112_24_gram783_run0 := by decide +kernel

private theorem box12112_24_gram783_run : box12112_24_gram782_left.bind (run row12112Orientation.signs 1 0x6532) = box12112_24_gram783_run0 :=
  box12112_24_gram783_run0_eq

private def box12112_24_gram783_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram783_run0 0 0 2 8 (-174315018758165) false).map Grid.toRows)
private def box12112_24_gram783_left : Option (Grid 12) := box12112_24_gram783_leftRows.map Grid.ofRows
private theorem box12112_24_gram783_left_eq : splitChild? row12112Orientation.signs box12112_24_gram783_run0 0 0 2 8 (-174315018758165) false = box12112_24_gram783_left := by decide +kernel

private def box12112_24_gram783_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram783_run0 0 0 2 8 (-174315018758165) true).map Grid.toRows)
private def box12112_24_gram783_right : Option (Grid 12) := box12112_24_gram783_rightRows.map Grid.ofRows
private theorem box12112_24_gram783_right_eq : splitChild? row12112Orientation.signs box12112_24_gram783_run0 0 0 2 8 (-174315018758165) true = box12112_24_gram783_right := by decide +kernel

private def box12112_24_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram783_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_24_gram784_run0 : Option (Grid 12) := box12112_24_gram784_run0Rows.map Grid.ofRows
private theorem box12112_24_gram784_run0_eq : (box12112_24_gram783_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_24_gram784_run0 := by decide +kernel

private theorem box12112_24_gram784_run : box12112_24_gram783_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_24_gram784_run0 :=
  box12112_24_gram784_run0_eq

def box12112_24_gram784 : Tree 12 := .close 1 0x8120
private theorem box12112_24_gram784_checked : box12112_24_gram784.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram783_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram784_run (by decide +kernel)

private def box12112_24_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram783_right.bind (run row12112Orientation.signs 21 0xa3b772857563b26376b2b372b36272857563b263a7b276b2b372b362b263b372b36272857563b26376b2))).map Grid.toRows)
private def box12112_24_gram785_run0 : Option (Grid 12) := box12112_24_gram785_run0Rows.map Grid.ofRows
private theorem box12112_24_gram785_run0_eq : (box12112_24_gram783_right.bind (run row12112Orientation.signs 21 0xa3b772857563b26376b2b372b36272857563b263a7b276b2b372b362b263b372b36272857563b26376b2)) = box12112_24_gram785_run0 := by decide +kernel

private theorem box12112_24_gram785_run : box12112_24_gram783_right.bind (run row12112Orientation.signs 21 0xa3b772857563b26376b2b372b36272857563b263a7b276b2b372b362b263b372b36272857563b26376b2) = box12112_24_gram785_run0 :=
  box12112_24_gram785_run0_eq

private def box12112_24_gram785_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram785_run0 0 0 2 3 (37027059895470) false).map Grid.toRows)
private def box12112_24_gram785_left : Option (Grid 12) := box12112_24_gram785_leftRows.map Grid.ofRows
private theorem box12112_24_gram785_left_eq : splitChild? row12112Orientation.signs box12112_24_gram785_run0 0 0 2 3 (37027059895470) false = box12112_24_gram785_left := by decide +kernel

private def box12112_24_gram785_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram785_run0 0 0 2 3 (37027059895470) true).map Grid.toRows)
private def box12112_24_gram785_right : Option (Grid 12) := box12112_24_gram785_rightRows.map Grid.ofRows
private theorem box12112_24_gram785_right_eq : splitChild? row12112Orientation.signs box12112_24_gram785_run0 0 0 2 3 (37027059895470) true = box12112_24_gram785_right := by decide +kernel

private def box12112_24_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram785_left.bind (run row12112Orientation.signs 30 0x51baa165a6b3b583b873b372b362a352a632b532b132a1325132a3b853b8a2b8a8b5a2857285b873b5637563b263516376b25382b372b36265322130))).map Grid.toRows)
private def box12112_24_gram786_run0 : Option (Grid 12) := box12112_24_gram786_run0Rows.map Grid.ofRows
private theorem box12112_24_gram786_run0_eq : (box12112_24_gram785_left.bind (run row12112Orientation.signs 30 0x51baa165a6b3b583b873b372b362a352a632b532b132a1325132a3b853b8a2b8a8b5a2857285b873b5637563b263516376b25382b372b36265322130)) = box12112_24_gram786_run0 := by decide +kernel

private theorem box12112_24_gram786_run : box12112_24_gram785_left.bind (run row12112Orientation.signs 30 0x51baa165a6b3b583b873b372b362a352a632b532b132a1325132a3b853b8a2b8a8b5a2857285b873b5637563b263516376b25382b372b36265322130) = box12112_24_gram786_run0 :=
  box12112_24_gram786_run0_eq

def box12112_24_gram786 : Tree 12 := .close 30 0x51baa165a6b3b583b873b372b362a352a632b532b132a1325132a3b853b8a2b8a8b5a2857285b873b5637563b263516376b25382b372b36265322130
private theorem box12112_24_gram786_checked : box12112_24_gram786.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram785_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram786_run (by decide +kernel)

private def box12112_24_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram785_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_24_gram787_run0 : Option (Grid 12) := box12112_24_gram787_run0Rows.map Grid.ofRows
private theorem box12112_24_gram787_run0_eq : (box12112_24_gram785_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_24_gram787_run0 := by decide +kernel

private theorem box12112_24_gram787_run : box12112_24_gram785_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_24_gram787_run0 :=
  box12112_24_gram787_run0_eq

def box12112_24_gram787 : Tree 12 := .close 1 0x8032
private theorem box12112_24_gram787_checked : box12112_24_gram787.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram785_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram787_run (by decide +kernel)

def box12112_24_gram785 : Tree 12 := .split 21 0xa3b772857563b26376b2b372b36272857563b263a7b276b2b372b362b263b372b36272857563b26376b2 2 3 (37027059895470) box12112_24_gram786 box12112_24_gram787
private theorem box12112_24_gram785_checked : box12112_24_gram785.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram783_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram785_run box12112_24_gram785_left_eq box12112_24_gram785_right_eq box12112_24_gram786_checked box12112_24_gram787_checked

def box12112_24_gram783 : Tree 12 := .split 1 0x6532 2 8 (-174315018758165) box12112_24_gram784 box12112_24_gram785
private theorem box12112_24_gram783_checked : box12112_24_gram783.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram782_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram783_run box12112_24_gram783_left_eq box12112_24_gram783_right_eq box12112_24_gram784_checked box12112_24_gram785_checked

private def box12112_24_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram782_right.bind (run row12112Orientation.signs 32 0xa3b853b8a8b5728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b876b3b873b563b263b372b362a3b772857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b263a7b276b2b36265326132))).map Grid.toRows)
private def box12112_24_gram788_run0 : Option (Grid 12) := box12112_24_gram788_run0Rows.map Grid.ofRows
private theorem box12112_24_gram788_run0_eq : (box12112_24_gram782_right.bind (run row12112Orientation.signs 32 0xa3b853b8a8b5728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b876b3b873b563b263b372b362a3b772857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b263a7b276b2b36265326132)) = box12112_24_gram788_run0 := by decide +kernel

private def box12112_24_gram788_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram788_run0.bind (run row12112Orientation.signs 32 0xa3b853b8a8b5728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b876b3))).map Grid.toRows)
private def box12112_24_gram788_run32 : Option (Grid 12) := box12112_24_gram788_run32Rows.map Grid.ofRows
private theorem box12112_24_gram788_run32_eq : (box12112_24_gram788_run0.bind (run row12112Orientation.signs 32 0xa3b853b8a8b5728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b876b3)) = box12112_24_gram788_run32 := by decide +kernel

private def box12112_24_gram788_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram788_run32.bind (run row12112Orientation.signs 32 0xa3b853b8a8b5728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b3626532))).map Grid.toRows)
private def box12112_24_gram788_run64 : Option (Grid 12) := box12112_24_gram788_run64Rows.map Grid.ofRows
private theorem box12112_24_gram788_run64_eq : (box12112_24_gram788_run32.bind (run row12112Orientation.signs 32 0xa3b853b8a8b5728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b3626532)) = box12112_24_gram788_run64 := by decide +kernel

private def box12112_24_gram788_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram788_run64.bind (run row12112Orientation.signs 10 0xa3b853b8a8b5728576b3b873b5637563b263b372))).map Grid.toRows)
private def box12112_24_gram788_run96 : Option (Grid 12) := box12112_24_gram788_run96Rows.map Grid.ofRows
private theorem box12112_24_gram788_run96_eq : (box12112_24_gram788_run64.bind (run row12112Orientation.signs 10 0xa3b853b8a8b5728576b3b873b5637563b263b372)) = box12112_24_gram788_run96 := by decide +kernel

private theorem box12112_24_gram788_run : box12112_24_gram782_right.bind (run row12112Orientation.signs 106 0xa3b853b8a8b5728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b876b3b873b563b263b372b362a3b772857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b263a7b276b2b36265326132) = box12112_24_gram788_run96 :=
  run_from_eq row12112Orientation.signs 32 74 0xa3b853b8a8b5728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b876b3b873b563b263b372b362a3b772857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b263a7b276b2b36265326132 box12112_24_gram788_run0_eq (run_from_eq row12112Orientation.signs 32 42 0xa3b853b8a8b5728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b876b3 box12112_24_gram788_run32_eq (run_from_eq row12112Orientation.signs 32 10 0xa3b853b8a8b5728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b3626532 box12112_24_gram788_run64_eq (box12112_24_gram788_run96_eq)))

private def box12112_24_gram788_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram788_run96 0 0 2 8 (-174315018758165) false).map Grid.toRows)
private def box12112_24_gram788_left : Option (Grid 12) := box12112_24_gram788_leftRows.map Grid.ofRows
private theorem box12112_24_gram788_left_eq : splitChild? row12112Orientation.signs box12112_24_gram788_run96 0 0 2 8 (-174315018758165) false = box12112_24_gram788_left := by decide +kernel

private def box12112_24_gram788_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram788_run96 0 0 2 8 (-174315018758165) true).map Grid.toRows)
private def box12112_24_gram788_right : Option (Grid 12) := box12112_24_gram788_rightRows.map Grid.ofRows
private theorem box12112_24_gram788_right_eq : splitChild? row12112Orientation.signs box12112_24_gram788_run96 0 0 2 8 (-174315018758165) true = box12112_24_gram788_right := by decide +kernel

private def box12112_24_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram788_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_24_gram789_run0 : Option (Grid 12) := box12112_24_gram789_run0Rows.map Grid.ofRows
private theorem box12112_24_gram789_run0_eq : (box12112_24_gram788_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_24_gram789_run0 := by decide +kernel

private theorem box12112_24_gram789_run : box12112_24_gram788_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_24_gram789_run0 :=
  box12112_24_gram789_run0_eq

def box12112_24_gram789 : Tree 12 := .close 1 0x8120
private theorem box12112_24_gram789_checked : box12112_24_gram789.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram788_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram789_run (by decide +kernel)

private def box12112_24_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram788_right.bind (run row12112Orientation.signs 32 0x80323251213051ba32b6a165b5632153b372b3626532b1325132213051ba53b832b67285a165b583b873b5637563b263b372b3626532b132a13251322130a6b853b832b6a8b5728576b3b583b8738673b5637563b263b372b362a6327632653253b8a2b8a3b5a285728576b3b873b5637563b2635163b372b3626532))).map Grid.toRows)
private def box12112_24_gram790_run0 : Option (Grid 12) := box12112_24_gram790_run0Rows.map Grid.ofRows
private theorem box12112_24_gram790_run0_eq : (box12112_24_gram788_right.bind (run row12112Orientation.signs 32 0x80323251213051ba32b6a165b5632153b372b3626532b1325132213051ba53b832b67285a165b583b873b5637563b263b372b3626532b132a13251322130a6b853b832b6a8b5728576b3b583b8738673b5637563b263b372b362a6327632653253b8a2b8a3b5a285728576b3b873b5637563b2635163b372b3626532)) = box12112_24_gram790_run0 := by decide +kernel

private def box12112_24_gram790_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram790_run0.bind (run row12112Orientation.signs 30 0x80323251213051ba32b6a165b5632153b372b3626532b1325132213051ba53b832b67285a165b583b873b5637563b263b372b3626532b132a1325132))).map Grid.toRows)
private def box12112_24_gram790_run32 : Option (Grid 12) := box12112_24_gram790_run32Rows.map Grid.ofRows
private theorem box12112_24_gram790_run32_eq : (box12112_24_gram790_run0.bind (run row12112Orientation.signs 30 0x80323251213051ba32b6a165b5632153b372b3626532b1325132213051ba53b832b67285a165b583b873b5637563b263b372b3626532b132a1325132)) = box12112_24_gram790_run32 := by decide +kernel

private theorem box12112_24_gram790_run : box12112_24_gram788_right.bind (run row12112Orientation.signs 62 0x80323251213051ba32b6a165b5632153b372b3626532b1325132213051ba53b832b67285a165b583b873b5637563b263b372b3626532b132a13251322130a6b853b832b6a8b5728576b3b583b8738673b5637563b263b372b362a6327632653253b8a2b8a3b5a285728576b3b873b5637563b2635163b372b3626532) = box12112_24_gram790_run32 :=
  run_from_eq row12112Orientation.signs 32 30 0x80323251213051ba32b6a165b5632153b372b3626532b1325132213051ba53b832b67285a165b583b873b5637563b263b372b3626532b132a13251322130a6b853b832b6a8b5728576b3b583b8738673b5637563b263b372b362a6327632653253b8a2b8a3b5a285728576b3b873b5637563b2635163b372b3626532 box12112_24_gram790_run0_eq (box12112_24_gram790_run32_eq)

def box12112_24_gram790 : Tree 12 := .close 62 0x80323251213051ba32b6a165b5632153b372b3626532b1325132213051ba53b832b67285a165b583b873b5637563b263b372b3626532b132a13251322130a6b853b832b6a8b5728576b3b583b8738673b5637563b263b372b362a6327632653253b8a2b8a3b5a285728576b3b873b5637563b2635163b372b3626532
private theorem box12112_24_gram790_checked : box12112_24_gram790.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram788_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram790_run (by decide +kernel)

def box12112_24_gram788 : Tree 12 := .split 106 0xa3b853b8a8b5728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b876b3b873b563b263b372b362a3b772857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b263a7b276b2b36265326132 2 8 (-174315018758165) box12112_24_gram789 box12112_24_gram790
private theorem box12112_24_gram788_checked : box12112_24_gram788.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram782_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram788_run box12112_24_gram788_left_eq box12112_24_gram788_right_eq box12112_24_gram789_checked box12112_24_gram790_checked

def box12112_24_gram782 : Tree 12 := .split 14 0xb263b3877285b873b173b362b3877283b873b263b362516261322130 3 6 (78370006716073) box12112_24_gram783 box12112_24_gram788
private theorem box12112_24_gram782_checked : box12112_24_gram782.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram781_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram782_run box12112_24_gram782_left_eq box12112_24_gram782_right_eq box12112_24_gram783_checked box12112_24_gram788_checked

private def box12112_24_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram781_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_24_gram791_run0 : Option (Grid 12) := box12112_24_gram791_run0Rows.map Grid.ofRows
private theorem box12112_24_gram791_run0_eq : (box12112_24_gram781_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_24_gram791_run0 := by decide +kernel

private theorem box12112_24_gram791_run : box12112_24_gram781_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_24_gram791_run0 :=
  box12112_24_gram791_run0_eq

def box12112_24_gram791 : Tree 12 := .close 1 0x8032
private theorem box12112_24_gram791_checked : box12112_24_gram791.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram781_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram791_run (by decide +kernel)

def box12112_24_gram781 : Tree 12 := .split 1 0xb263 2 3 (47465958306483) box12112_24_gram782 box12112_24_gram791
private theorem box12112_24_gram781_checked : box12112_24_gram781.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram779_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram781_run box12112_24_gram781_left_eq box12112_24_gram781_right_eq box12112_24_gram782_checked box12112_24_gram791_checked

def box12112_24_gram779 : Tree 12 := .split 3 0x756376836532 2 8 (-185678623163834) box12112_24_gram780 box12112_24_gram781
private theorem box12112_24_gram779_checked : box12112_24_gram779.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram778_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram779_run box12112_24_gram779_left_eq box12112_24_gram779_right_eq box12112_24_gram780_checked box12112_24_gram781_checked

private theorem box12112_24_gram792_run : box12112_24_gram778_right.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram778_right :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram778_right

private def box12112_24_gram792_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram778_right 0 0 2 8 (-185678623163834) false).map Grid.toRows)
private def box12112_24_gram792_left : Option (Grid 12) := box12112_24_gram792_leftRows.map Grid.ofRows
private theorem box12112_24_gram792_left_eq : splitChild? row12112Orientation.signs box12112_24_gram778_right 0 0 2 8 (-185678623163834) false = box12112_24_gram792_left := by decide +kernel

private def box12112_24_gram792_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram778_right 0 0 2 8 (-185678623163834) true).map Grid.toRows)
private def box12112_24_gram792_right : Option (Grid 12) := box12112_24_gram792_rightRows.map Grid.ofRows
private theorem box12112_24_gram792_right_eq : splitChild? row12112Orientation.signs box12112_24_gram778_right 0 0 2 8 (-185678623163834) true = box12112_24_gram792_right := by decide +kernel

private def box12112_24_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram792_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_24_gram793_run0 : Option (Grid 12) := box12112_24_gram793_run0Rows.map Grid.ofRows
private theorem box12112_24_gram793_run0_eq : (box12112_24_gram792_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_24_gram793_run0 := by decide +kernel

private theorem box12112_24_gram793_run : box12112_24_gram792_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_24_gram793_run0 :=
  box12112_24_gram793_run0_eq

def box12112_24_gram793 : Tree 12 := .close 1 0x8120
private theorem box12112_24_gram793_checked : box12112_24_gram793.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram792_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram793_run (by decide +kernel)

private theorem box12112_24_gram794_run : box12112_24_gram792_right.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram792_right :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram792_right

private def box12112_24_gram794_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram792_right 0 0 2 3 (47465958306483) false).map Grid.toRows)
private def box12112_24_gram794_left : Option (Grid 12) := box12112_24_gram794_leftRows.map Grid.ofRows
private theorem box12112_24_gram794_left_eq : splitChild? row12112Orientation.signs box12112_24_gram792_right 0 0 2 3 (47465958306483) false = box12112_24_gram794_left := by decide +kernel

private def box12112_24_gram794_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram792_right 0 0 2 3 (47465958306483) true).map Grid.toRows)
private def box12112_24_gram794_right : Option (Grid 12) := box12112_24_gram794_rightRows.map Grid.ofRows
private theorem box12112_24_gram794_right_eq : splitChild? row12112Orientation.signs box12112_24_gram792_right 0 0 2 3 (47465958306483) true = box12112_24_gram794_right := by decide +kernel

private def box12112_24_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram794_left.bind (run row12112Orientation.signs 32 0x53b87285b8737563b263b372b362653253b8728576b3b8737563b263b372b362b532653253b8728576b3b263b372b362b532b8737563b263b372b362653253b8728576b3b8737563b263b362b532653253b876b3b873b263b362b387b873b263b362b532b387b873b263b362b387b873b263b362b387b873b263b362b263))).map Grid.toRows)
private def box12112_24_gram795_run0 : Option (Grid 12) := box12112_24_gram795_run0Rows.map Grid.ofRows
private theorem box12112_24_gram795_run0_eq : (box12112_24_gram794_left.bind (run row12112Orientation.signs 32 0x53b87285b8737563b263b372b362653253b8728576b3b8737563b263b372b362b532653253b8728576b3b263b372b362b532b8737563b263b372b362653253b8728576b3b8737563b263b362b532653253b876b3b873b263b362b387b873b263b362b532b387b873b263b362b387b873b263b362b387b873b263b362b263)) = box12112_24_gram795_run0 := by decide +kernel

private def box12112_24_gram795_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram795_run0.bind (run row12112Orientation.signs 31 0x53b87285b8737563b263b372b362653253b8728576b3b8737563b263b372b362b532653253b8728576b3b263b372b362b532b8737563b263b372b3626532))).map Grid.toRows)
private def box12112_24_gram795_run32 : Option (Grid 12) := box12112_24_gram795_run32Rows.map Grid.ofRows
private theorem box12112_24_gram795_run32_eq : (box12112_24_gram795_run0.bind (run row12112Orientation.signs 31 0x53b87285b8737563b263b372b362653253b8728576b3b8737563b263b372b362b532653253b8728576b3b263b372b362b532b8737563b263b372b3626532)) = box12112_24_gram795_run32 := by decide +kernel

private theorem box12112_24_gram795_run : box12112_24_gram794_left.bind (run row12112Orientation.signs 63 0x53b87285b8737563b263b372b362653253b8728576b3b8737563b263b372b362b532653253b8728576b3b263b372b362b532b8737563b263b372b362653253b8728576b3b8737563b263b362b532653253b876b3b873b263b362b387b873b263b362b532b387b873b263b362b387b873b263b362b387b873b263b362b263) = box12112_24_gram795_run32 :=
  run_from_eq row12112Orientation.signs 32 31 0x53b87285b8737563b263b372b362653253b8728576b3b8737563b263b372b362b532653253b8728576b3b263b372b362b532b8737563b263b372b362653253b8728576b3b8737563b263b362b532653253b876b3b873b263b362b387b873b263b362b532b387b873b263b362b387b873b263b362b387b873b263b362b263 box12112_24_gram795_run0_eq (box12112_24_gram795_run32_eq)

private def box12112_24_gram795_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram795_run32 0 0 3 6 (102012884035909) false).map Grid.toRows)
private def box12112_24_gram795_left : Option (Grid 12) := box12112_24_gram795_leftRows.map Grid.ofRows
private theorem box12112_24_gram795_left_eq : splitChild? row12112Orientation.signs box12112_24_gram795_run32 0 0 3 6 (102012884035909) false = box12112_24_gram795_left := by decide +kernel

private def box12112_24_gram795_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram795_run32 0 0 3 6 (102012884035909) true).map Grid.toRows)
private def box12112_24_gram795_right : Option (Grid 12) := box12112_24_gram795_rightRows.map Grid.ofRows
private theorem box12112_24_gram795_right_eq : splitChild? row12112Orientation.signs box12112_24_gram795_run32 0 0 3 6 (102012884035909) true = box12112_24_gram795_right := by decide +kernel

private def box12112_24_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram795_left.bind (run row12112Orientation.signs 14 0x803232b6b37272857563b263b372b36253b8728576b3b5637563b263))).map Grid.toRows)
private def box12112_24_gram796_run0 : Option (Grid 12) := box12112_24_gram796_run0Rows.map Grid.ofRows
private theorem box12112_24_gram796_run0_eq : (box12112_24_gram795_left.bind (run row12112Orientation.signs 14 0x803232b6b37272857563b263b372b36253b8728576b3b5637563b263)) = box12112_24_gram796_run0 := by decide +kernel

private theorem box12112_24_gram796_run : box12112_24_gram795_left.bind (run row12112Orientation.signs 14 0x803232b6b37272857563b263b372b36253b8728576b3b5637563b263) = box12112_24_gram796_run0 :=
  box12112_24_gram796_run0_eq

def box12112_24_gram796 : Tree 12 := .close 14 0x803232b6b37272857563b263b372b36253b8728576b3b5637563b263
private theorem box12112_24_gram796_checked : box12112_24_gram796.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram795_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram796_run (by decide +kernel)

private def box12112_24_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram795_right.bind (run row12112Orientation.signs 8 0x32b6b285b583b873b563b372b3626532))).map Grid.toRows)
private def box12112_24_gram797_run0 : Option (Grid 12) := box12112_24_gram797_run0Rows.map Grid.ofRows
private theorem box12112_24_gram797_run0_eq : (box12112_24_gram795_right.bind (run row12112Orientation.signs 8 0x32b6b285b583b873b563b372b3626532)) = box12112_24_gram797_run0 := by decide +kernel

private theorem box12112_24_gram797_run : box12112_24_gram795_right.bind (run row12112Orientation.signs 8 0x32b6b285b583b873b563b372b3626532) = box12112_24_gram797_run0 :=
  box12112_24_gram797_run0_eq

def box12112_24_gram797 : Tree 12 := .close 8 0x32b6b285b583b873b563b372b3626532
private theorem box12112_24_gram797_checked : box12112_24_gram797.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram795_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram797_run (by decide +kernel)

def box12112_24_gram795 : Tree 12 := .split 63 0x53b87285b8737563b263b372b362653253b8728576b3b8737563b263b372b362b532653253b8728576b3b263b372b362b532b8737563b263b372b362653253b8728576b3b8737563b263b362b532653253b876b3b873b263b362b387b873b263b362b532b387b873b263b362b387b873b263b362b387b873b263b362b263 3 6 (102012884035909) box12112_24_gram796 box12112_24_gram797
private theorem box12112_24_gram795_checked : box12112_24_gram795.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram794_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram795_run box12112_24_gram795_left_eq box12112_24_gram795_right_eq box12112_24_gram796_checked box12112_24_gram797_checked

private def box12112_24_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram794_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_24_gram798_run0 : Option (Grid 12) := box12112_24_gram798_run0Rows.map Grid.ofRows
private theorem box12112_24_gram798_run0_eq : (box12112_24_gram794_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_24_gram798_run0 := by decide +kernel

private theorem box12112_24_gram798_run : box12112_24_gram794_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_24_gram798_run0 :=
  box12112_24_gram798_run0_eq

def box12112_24_gram798 : Tree 12 := .close 1 0x8032
private theorem box12112_24_gram798_checked : box12112_24_gram798.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram794_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram798_run (by decide +kernel)

def box12112_24_gram794 : Tree 12 := .split 0 0x0 2 3 (47465958306483) box12112_24_gram795 box12112_24_gram798
private theorem box12112_24_gram794_checked : box12112_24_gram794.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram792_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram794_run box12112_24_gram794_left_eq box12112_24_gram794_right_eq box12112_24_gram795_checked box12112_24_gram798_checked

def box12112_24_gram792 : Tree 12 := .split 0 0x0 2 8 (-185678623163834) box12112_24_gram793 box12112_24_gram794
private theorem box12112_24_gram792_checked : box12112_24_gram792.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram778_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram792_run box12112_24_gram792_left_eq box12112_24_gram792_right_eq box12112_24_gram793_checked box12112_24_gram794_checked

def box12112_24_gram778 : Tree 12 := .split 2 0x65828652 3 6 (90191445375991) box12112_24_gram779 box12112_24_gram792
theorem box12112_24_gram778_checked : box12112_24_gram778.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram777_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram778_run box12112_24_gram778_left_eq box12112_24_gram778_right_eq box12112_24_gram779_checked box12112_24_gram792_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
