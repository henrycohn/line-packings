module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17501 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17501_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17501Pattern row17501Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box17501_4_start : Option (Grid 12) := box17501_4_startRows.map Grid.ofRows
private theorem box17501_4_start_eq : (some (angleStart row17501Pattern row17501Cuts (205265626766245, 205635062673177))) = box17501_4_start := by decide +kernel

private def box17501_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_4_start.bind (run row17501Orientation.signs 4 0x97a5426573824031))).map Grid.toRows)
private def box17501_4_gram0_run0 : Option (Grid 12) := box17501_4_gram0_run0Rows.map Grid.ofRows
private theorem box17501_4_gram0_run0_eq : (box17501_4_start.bind (run row17501Orientation.signs 4 0x97a5426573824031)) = box17501_4_gram0_run0 := by decide +kernel

private theorem box17501_4_gram0_run : box17501_4_start.bind (run row17501Orientation.signs 4 0x97a5426573824031) = box17501_4_gram0_run0 :=
  box17501_4_gram0_run0_eq

private def box17501_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_4_gram0_run0 0 0 3 6 (-111770001300544) false).map Grid.toRows)
private def box17501_4_gram0_left : Option (Grid 12) := box17501_4_gram0_leftRows.map Grid.ofRows
private theorem box17501_4_gram0_left_eq : splitChild? row17501Orientation.signs box17501_4_gram0_run0 0 0 3 6 (-111770001300544) false = box17501_4_gram0_left := by decide +kernel

private def box17501_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_4_gram0_run0 0 0 3 6 (-111770001300544) true).map Grid.toRows)
private def box17501_4_gram0_right : Option (Grid 12) := box17501_4_gram0_rightRows.map Grid.ofRows
private theorem box17501_4_gram0_right_eq : splitChild? row17501Orientation.signs box17501_4_gram0_run0 0 0 3 6 (-111770001300544) true = box17501_4_gram0_right := by decide +kernel

private def box17501_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_4_gram0_left.bind (run row17501Orientation.signs 1 0x3260))).map Grid.toRows)
private def box17501_4_gram1_run0 : Option (Grid 12) := box17501_4_gram1_run0Rows.map Grid.ofRows
private theorem box17501_4_gram1_run0_eq : (box17501_4_gram0_left.bind (run row17501Orientation.signs 1 0x3260)) = box17501_4_gram1_run0 := by decide +kernel

private theorem box17501_4_gram1_run : box17501_4_gram0_left.bind (run row17501Orientation.signs 1 0x3260) = box17501_4_gram1_run0 :=
  box17501_4_gram1_run0_eq

private def box17501_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_4_gram1_run0 0 0 2 3 (77887043195766) false).map Grid.toRows)
private def box17501_4_gram1_left : Option (Grid 12) := box17501_4_gram1_leftRows.map Grid.ofRows
private theorem box17501_4_gram1_left_eq : splitChild? row17501Orientation.signs box17501_4_gram1_run0 0 0 2 3 (77887043195766) false = box17501_4_gram1_left := by decide +kernel

private def box17501_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_4_gram1_run0 0 0 2 3 (77887043195766) true).map Grid.toRows)
private def box17501_4_gram1_right : Option (Grid 12) := box17501_4_gram1_rightRows.map Grid.ofRows
private theorem box17501_4_gram1_right_eq : splitChild? row17501Orientation.signs box17501_4_gram1_run0 0 0 2 3 (77887043195766) true = box17501_4_gram1_right := by decide +kernel

private theorem box17501_4_gram2_run : box17501_4_gram1_left.bind (run row17501Orientation.signs 0 0x0) = box17501_4_gram1_left :=
  run_from_zero row17501Orientation.signs 0 box17501_4_gram1_left

private def box17501_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_4_gram1_left 0 0 3 6 (-158702531986861) false).map Grid.toRows)
private def box17501_4_gram2_left : Option (Grid 12) := box17501_4_gram2_leftRows.map Grid.ofRows
private theorem box17501_4_gram2_left_eq : splitChild? row17501Orientation.signs box17501_4_gram1_left 0 0 3 6 (-158702531986861) false = box17501_4_gram2_left := by decide +kernel

private def box17501_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_4_gram1_left 0 0 3 6 (-158702531986861) true).map Grid.toRows)
private def box17501_4_gram2_right : Option (Grid 12) := box17501_4_gram2_rightRows.map Grid.ofRows
private theorem box17501_4_gram2_right_eq : splitChild? row17501Orientation.signs box17501_4_gram1_left 0 0 3 6 (-158702531986861) true = box17501_4_gram2_right := by decide +kernel

private def box17501_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_4_gram2_left.bind (run row17501Orientation.signs 1 0x9863))).map Grid.toRows)
private def box17501_4_gram3_run0 : Option (Grid 12) := box17501_4_gram3_run0Rows.map Grid.ofRows
private theorem box17501_4_gram3_run0_eq : (box17501_4_gram2_left.bind (run row17501Orientation.signs 1 0x9863)) = box17501_4_gram3_run0 := by decide +kernel

private theorem box17501_4_gram3_run : box17501_4_gram2_left.bind (run row17501Orientation.signs 1 0x9863) = box17501_4_gram3_run0 :=
  box17501_4_gram3_run0_eq

private def box17501_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_4_gram3_run0 0 0 2 3 (47311264337523) false).map Grid.toRows)
private def box17501_4_gram3_left : Option (Grid 12) := box17501_4_gram3_leftRows.map Grid.ofRows
private theorem box17501_4_gram3_left_eq : splitChild? row17501Orientation.signs box17501_4_gram3_run0 0 0 2 3 (47311264337523) false = box17501_4_gram3_left := by decide +kernel

private def box17501_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_4_gram3_run0 0 0 2 3 (47311264337523) true).map Grid.toRows)
private def box17501_4_gram3_right : Option (Grid 12) := box17501_4_gram3_rightRows.map Grid.ofRows
private theorem box17501_4_gram3_right_eq : splitChild? row17501Orientation.signs box17501_4_gram3_run0 0 0 2 3 (47311264337523) true = box17501_4_gram3_right := by decide +kernel

private def box17501_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_4_gram3_left.bind (run row17501Orientation.signs 6 0x918053628132613280322130))).map Grid.toRows)
private def box17501_4_gram4_run0 : Option (Grid 12) := box17501_4_gram4_run0Rows.map Grid.ofRows
private theorem box17501_4_gram4_run0_eq : (box17501_4_gram3_left.bind (run row17501Orientation.signs 6 0x918053628132613280322130)) = box17501_4_gram4_run0 := by decide +kernel

private theorem box17501_4_gram4_run : box17501_4_gram3_left.bind (run row17501Orientation.signs 6 0x918053628132613280322130) = box17501_4_gram4_run0 :=
  box17501_4_gram4_run0_eq

private def box17501_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_4_gram4_run0 0 0 3 6 (-182168797330019) false).map Grid.toRows)
private def box17501_4_gram4_left : Option (Grid 12) := box17501_4_gram4_leftRows.map Grid.ofRows
private theorem box17501_4_gram4_left_eq : splitChild? row17501Orientation.signs box17501_4_gram4_run0 0 0 3 6 (-182168797330019) false = box17501_4_gram4_left := by decide +kernel

private def box17501_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_4_gram4_run0 0 0 3 6 (-182168797330019) true).map Grid.toRows)
private def box17501_4_gram4_right : Option (Grid 12) := box17501_4_gram4_rightRows.map Grid.ofRows
private theorem box17501_4_gram4_right_eq : splitChild? row17501Orientation.signs box17501_4_gram4_run0 0 0 3 6 (-182168797330019) true = box17501_4_gram4_right := by decide +kernel

private def box17501_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_4_gram4_left.bind (run row17501Orientation.signs 1 0x6130))).map Grid.toRows)
private def box17501_4_gram5_run0 : Option (Grid 12) := box17501_4_gram5_run0Rows.map Grid.ofRows
private theorem box17501_4_gram5_run0_eq : (box17501_4_gram4_left.bind (run row17501Orientation.signs 1 0x6130)) = box17501_4_gram5_run0 := by decide +kernel

private theorem box17501_4_gram5_run : box17501_4_gram4_left.bind (run row17501Orientation.signs 1 0x6130) = box17501_4_gram5_run0 :=
  box17501_4_gram5_run0_eq

def box17501_4_gram5 : Tree 12 := .close 1 0x6130
private theorem box17501_4_gram5_checked : box17501_4_gram5.checkToFrom row17501Orientation.signs (fun _ => false) box17501_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box17501_4_gram5_run (by decide +kernel)

private def box17501_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_4_gram4_right.bind (run row17501Orientation.signs 14 0x43b67395b321b28753868795b6819180859661938093928390839863))).map Grid.toRows)
private def box17501_4_gram6_run0 : Option (Grid 12) := box17501_4_gram6_run0Rows.map Grid.ofRows
private theorem box17501_4_gram6_run0_eq : (box17501_4_gram4_right.bind (run row17501Orientation.signs 14 0x43b67395b321b28753868795b6819180859661938093928390839863)) = box17501_4_gram6_run0 := by decide +kernel

private theorem box17501_4_gram6_run : box17501_4_gram4_right.bind (run row17501Orientation.signs 14 0x43b67395b321b28753868795b6819180859661938093928390839863) = box17501_4_gram6_run0 :=
  box17501_4_gram6_run0_eq

private def box17501_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_4_gram6_run0 0 0 2 3 (32608102132716) false).map Grid.toRows)
private def box17501_4_gram6_left : Option (Grid 12) := box17501_4_gram6_leftRows.map Grid.ofRows
private theorem box17501_4_gram6_left_eq : splitChild? row17501Orientation.signs box17501_4_gram6_run0 0 0 2 3 (32608102132716) false = box17501_4_gram6_left := by decide +kernel

private def box17501_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_4_gram6_run0 0 0 2 3 (32608102132716) true).map Grid.toRows)
private def box17501_4_gram6_right : Option (Grid 12) := box17501_4_gram6_rightRows.map Grid.ofRows
private theorem box17501_4_gram6_right_eq : splitChild? row17501Orientation.signs box17501_4_gram6_run0 0 0 2 3 (32608102132716) true = box17501_4_gram6_right := by decide +kernel

private def box17501_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_4_gram6_left.bind (run row17501Orientation.signs 30 0xb2a7ba7474a3b283a2737453a2537382b372743287b1b28143217120b2875386a3957395425387b2536287328532813271327032b281432121307320))).map Grid.toRows)
private def box17501_4_gram7_run0 : Option (Grid 12) := box17501_4_gram7_run0Rows.map Grid.ofRows
private theorem box17501_4_gram7_run0_eq : (box17501_4_gram6_left.bind (run row17501Orientation.signs 30 0xb2a7ba7474a3b283a2737453a2537382b372743287b1b28143217120b2875386a3957395425387b2536287328532813271327032b281432121307320)) = box17501_4_gram7_run0 := by decide +kernel

private theorem box17501_4_gram7_run : box17501_4_gram6_left.bind (run row17501Orientation.signs 30 0xb2a7ba7474a3b283a2737453a2537382b372743287b1b28143217120b2875386a3957395425387b2536287328532813271327032b281432121307320) = box17501_4_gram7_run0 :=
  box17501_4_gram7_run0_eq

def box17501_4_gram7 : Tree 12 := .close 30 0xb2a7ba7474a3b283a2737453a2537382b372743287b1b28143217120b2875386a3957395425387b2536287328532813271327032b281432121307320
private theorem box17501_4_gram7_checked : box17501_4_gram7.checkToFrom row17501Orientation.signs (fun _ => false) box17501_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box17501_4_gram7_run (by decide +kernel)

private def box17501_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_4_gram6_right.bind (run row17501Orientation.signs 10 0xb196b983b382b9726132b2819281b32182302130))).map Grid.toRows)
private def box17501_4_gram8_run0 : Option (Grid 12) := box17501_4_gram8_run0Rows.map Grid.ofRows
private theorem box17501_4_gram8_run0_eq : (box17501_4_gram6_right.bind (run row17501Orientation.signs 10 0xb196b983b382b9726132b2819281b32182302130)) = box17501_4_gram8_run0 := by decide +kernel

private theorem box17501_4_gram8_run : box17501_4_gram6_right.bind (run row17501Orientation.signs 10 0xb196b983b382b9726132b2819281b32182302130) = box17501_4_gram8_run0 :=
  box17501_4_gram8_run0_eq

def box17501_4_gram8 : Tree 12 := .close 10 0xb196b983b382b9726132b2819281b32182302130
private theorem box17501_4_gram8_checked : box17501_4_gram8.checkToFrom row17501Orientation.signs (fun _ => false) box17501_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box17501_4_gram8_run (by decide +kernel)

def box17501_4_gram6 : Tree 12 := .split 14 0x43b67395b321b28753868795b6819180859661938093928390839863 2 3 (32608102132716) box17501_4_gram7 box17501_4_gram8
private theorem box17501_4_gram6_checked : box17501_4_gram6.checkToFrom row17501Orientation.signs (fun _ => false) box17501_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box17501_4_gram6_run box17501_4_gram6_left_eq box17501_4_gram6_right_eq box17501_4_gram7_checked box17501_4_gram8_checked

def box17501_4_gram4 : Tree 12 := .split 6 0x918053628132613280322130 3 6 (-182168797330019) box17501_4_gram5 box17501_4_gram6
private theorem box17501_4_gram4_checked : box17501_4_gram4.checkToFrom row17501Orientation.signs (fun _ => false) box17501_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box17501_4_gram4_run box17501_4_gram4_left_eq box17501_4_gram4_right_eq box17501_4_gram5_checked box17501_4_gram6_checked

private def box17501_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_4_gram3_right.bind (run row17501Orientation.signs 1 0x6032))).map Grid.toRows)
private def box17501_4_gram9_run0 : Option (Grid 12) := box17501_4_gram9_run0Rows.map Grid.ofRows
private theorem box17501_4_gram9_run0_eq : (box17501_4_gram3_right.bind (run row17501Orientation.signs 1 0x6032)) = box17501_4_gram9_run0 := by decide +kernel

private theorem box17501_4_gram9_run : box17501_4_gram3_right.bind (run row17501Orientation.signs 1 0x6032) = box17501_4_gram9_run0 :=
  box17501_4_gram9_run0_eq

def box17501_4_gram9 : Tree 12 := .close 1 0x6032
private theorem box17501_4_gram9_checked : box17501_4_gram9.checkToFrom row17501Orientation.signs (fun _ => false) box17501_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box17501_4_gram9_run (by decide +kernel)

def box17501_4_gram3 : Tree 12 := .split 1 0x9863 2 3 (47311264337523) box17501_4_gram4 box17501_4_gram9
private theorem box17501_4_gram3_checked : box17501_4_gram3.checkToFrom row17501Orientation.signs (fun _ => false) box17501_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box17501_4_gram3_run box17501_4_gram3_left_eq box17501_4_gram3_right_eq box17501_4_gram4_checked box17501_4_gram9_checked

private theorem box17501_4_gram10_run : box17501_4_gram2_right.bind (run row17501Orientation.signs 0 0x0) = box17501_4_gram2_right :=
  run_from_zero row17501Orientation.signs 0 box17501_4_gram2_right

private def box17501_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_4_gram2_right 0 0 2 3 (47895991561838) false).map Grid.toRows)
private def box17501_4_gram10_left : Option (Grid 12) := box17501_4_gram10_leftRows.map Grid.ofRows
private theorem box17501_4_gram10_left_eq : splitChild? row17501Orientation.signs box17501_4_gram2_right 0 0 2 3 (47895991561838) false = box17501_4_gram10_left := by decide +kernel

private def box17501_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_4_gram2_right 0 0 2 3 (47895991561838) true).map Grid.toRows)
private def box17501_4_gram10_right : Option (Grid 12) := box17501_4_gram10_rightRows.map Grid.ofRows
private theorem box17501_4_gram10_right_eq : splitChild? row17501Orientation.signs box17501_4_gram2_right 0 0 2 3 (47895991561838) true = box17501_4_gram10_right := by decide +kernel

private def box17501_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_4_gram10_left.bind (run row17501Orientation.signs 3 0xb28121305320))).map Grid.toRows)
private def box17501_4_gram11_run0 : Option (Grid 12) := box17501_4_gram11_run0Rows.map Grid.ofRows
private theorem box17501_4_gram11_run0_eq : (box17501_4_gram10_left.bind (run row17501Orientation.signs 3 0xb28121305320)) = box17501_4_gram11_run0 := by decide +kernel

private theorem box17501_4_gram11_run : box17501_4_gram10_left.bind (run row17501Orientation.signs 3 0xb28121305320) = box17501_4_gram11_run0 :=
  box17501_4_gram11_run0_eq

private def box17501_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_4_gram11_run0 0 0 3 6 (-135236266643703) false).map Grid.toRows)
private def box17501_4_gram11_left : Option (Grid 12) := box17501_4_gram11_leftRows.map Grid.ofRows
private theorem box17501_4_gram11_left_eq : splitChild? row17501Orientation.signs box17501_4_gram11_run0 0 0 3 6 (-135236266643703) false = box17501_4_gram11_left := by decide +kernel

private def box17501_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_4_gram11_run0 0 0 3 6 (-135236266643703) true).map Grid.toRows)
private def box17501_4_gram11_right : Option (Grid 12) := box17501_4_gram11_rightRows.map Grid.ofRows
private theorem box17501_4_gram11_right_eq : splitChild? row17501Orientation.signs box17501_4_gram11_run0 0 0 3 6 (-135236266643703) true = box17501_4_gram11_right := by decide +kernel

private def box17501_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_4_gram11_left.bind (run row17501Orientation.signs 8 0x53867395619385965386928398635362))).map Grid.toRows)
private def box17501_4_gram12_run0 : Option (Grid 12) := box17501_4_gram12_run0Rows.map Grid.ofRows
private theorem box17501_4_gram12_run0_eq : (box17501_4_gram11_left.bind (run row17501Orientation.signs 8 0x53867395619385965386928398635362)) = box17501_4_gram12_run0 := by decide +kernel

private theorem box17501_4_gram12_run : box17501_4_gram11_left.bind (run row17501Orientation.signs 8 0x53867395619385965386928398635362) = box17501_4_gram12_run0 :=
  box17501_4_gram12_run0_eq

private def box17501_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_4_gram12_run0 0 0 2 3 (32900465744874) false).map Grid.toRows)
private def box17501_4_gram12_left : Option (Grid 12) := box17501_4_gram12_leftRows.map Grid.ofRows
private theorem box17501_4_gram12_left_eq : splitChild? row17501Orientation.signs box17501_4_gram12_run0 0 0 2 3 (32900465744874) false = box17501_4_gram12_left := by decide +kernel

private def box17501_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_4_gram12_run0 0 0 2 3 (32900465744874) true).map Grid.toRows)
private def box17501_4_gram12_right : Option (Grid 12) := box17501_4_gram12_rightRows.map Grid.ofRows
private theorem box17501_4_gram12_right_eq : splitChild? row17501Orientation.signs box17501_4_gram12_run0 0 0 2 3 (32900465744874) true = box17501_4_gram12_right := by decide +kernel

private def box17501_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_4_gram12_left.bind (run row17501Orientation.signs 21 0xa273a253738287b15397a37597837382718287b1712087b271327032b281b287a3957395536281322130))).map Grid.toRows)
private def box17501_4_gram13_run0 : Option (Grid 12) := box17501_4_gram13_run0Rows.map Grid.ofRows
private theorem box17501_4_gram13_run0_eq : (box17501_4_gram12_left.bind (run row17501Orientation.signs 21 0xa273a253738287b15397a37597837382718287b1712087b271327032b281b287a3957395536281322130)) = box17501_4_gram13_run0 := by decide +kernel

private theorem box17501_4_gram13_run : box17501_4_gram12_left.bind (run row17501Orientation.signs 21 0xa273a253738287b15397a37597837382718287b1712087b271327032b281b287a3957395536281322130) = box17501_4_gram13_run0 :=
  box17501_4_gram13_run0_eq

def box17501_4_gram13 : Tree 12 := .close 21 0xa273a253738287b15397a37597837382718287b1712087b271327032b281b287a3957395536281322130
private theorem box17501_4_gram13_checked : box17501_4_gram13.checkToFrom row17501Orientation.signs (fun _ => false) box17501_4_gram12_left = true :=
  Tree.checkToFrom_close_eq box17501_4_gram13_run (by decide +kernel)

private def box17501_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_4_gram12_right.bind (run row17501Orientation.signs 21 0xb972976276b1b981b681b281826192317120b287709581936193b98392839163918271326132b3212130))).map Grid.toRows)
private def box17501_4_gram14_run0 : Option (Grid 12) := box17501_4_gram14_run0Rows.map Grid.ofRows
private theorem box17501_4_gram14_run0_eq : (box17501_4_gram12_right.bind (run row17501Orientation.signs 21 0xb972976276b1b981b681b281826192317120b287709581936193b98392839163918271326132b3212130)) = box17501_4_gram14_run0 := by decide +kernel

private theorem box17501_4_gram14_run : box17501_4_gram12_right.bind (run row17501Orientation.signs 21 0xb972976276b1b981b681b281826192317120b287709581936193b98392839163918271326132b3212130) = box17501_4_gram14_run0 :=
  box17501_4_gram14_run0_eq

def box17501_4_gram14 : Tree 12 := .close 21 0xb972976276b1b981b681b281826192317120b287709581936193b98392839163918271326132b3212130
private theorem box17501_4_gram14_checked : box17501_4_gram14.checkToFrom row17501Orientation.signs (fun _ => false) box17501_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box17501_4_gram14_run (by decide +kernel)

def box17501_4_gram12 : Tree 12 := .split 8 0x53867395619385965386928398635362 2 3 (32900465744874) box17501_4_gram13 box17501_4_gram14
private theorem box17501_4_gram12_checked : box17501_4_gram12.checkToFrom row17501Orientation.signs (fun _ => false) box17501_4_gram11_left = true :=
  Tree.checkToFrom_split_eq box17501_4_gram12_run box17501_4_gram12_left_eq box17501_4_gram12_right_eq box17501_4_gram13_checked box17501_4_gram14_checked

private def box17501_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_4_gram11_right.bind (run row17501Orientation.signs 20 0xb2877395a89350327396a395928387b27692b38253628132b281b287829653869263859692839863))).map Grid.toRows)
private def box17501_4_gram15_run0 : Option (Grid 12) := box17501_4_gram15_run0Rows.map Grid.ofRows
private theorem box17501_4_gram15_run0_eq : (box17501_4_gram11_right.bind (run row17501Orientation.signs 20 0xb2877395a89350327396a395928387b27692b38253628132b281b287829653869263859692839863)) = box17501_4_gram15_run0 := by decide +kernel

private theorem box17501_4_gram15_run : box17501_4_gram11_right.bind (run row17501Orientation.signs 20 0xb2877395a89350327396a395928387b27692b38253628132b281b287829653869263859692839863) = box17501_4_gram15_run0 :=
  box17501_4_gram15_run0_eq

private def box17501_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_4_gram15_run0 0 0 2 3 (32900465744874) false).map Grid.toRows)
private def box17501_4_gram15_left : Option (Grid 12) := box17501_4_gram15_leftRows.map Grid.ofRows
private theorem box17501_4_gram15_left_eq : splitChild? row17501Orientation.signs box17501_4_gram15_run0 0 0 2 3 (32900465744874) false = box17501_4_gram15_left := by decide +kernel

private def box17501_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_4_gram15_run0 0 0 2 3 (32900465744874) true).map Grid.toRows)
private def box17501_4_gram15_right : Option (Grid 12) := box17501_4_gram15_rightRows.map Grid.ofRows
private theorem box17501_4_gram15_right_eq : splitChild? row17501Orientation.signs box17501_4_gram15_run0 0 0 2 3 (32900465744874) true = box17501_4_gram15_right := by decide +kernel

private def box17501_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_4_gram15_left.bind (run row17501Orientation.signs 32 0xa273a253a3b273b2ba82b3827382ba72a872a83287b1b2817120a2b7b2a78296ba95a39573957095b98392839263a253b382b972b3725362ba42b53281327132b281b321213073205320))).map Grid.toRows)
private def box17501_4_gram16_run0 : Option (Grid 12) := box17501_4_gram16_run0Rows.map Grid.ofRows
private theorem box17501_4_gram16_run0_eq : (box17501_4_gram15_left.bind (run row17501Orientation.signs 32 0xa273a253a3b273b2ba82b3827382ba72a872a83287b1b2817120a2b7b2a78296ba95a39573957095b98392839263a253b382b972b3725362ba42b53281327132b281b321213073205320)) = box17501_4_gram16_run0 := by decide +kernel

private def box17501_4_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_4_gram16_run0.bind (run row17501Orientation.signs 5 0xa273a253a3b273b2ba82))).map Grid.toRows)
private def box17501_4_gram16_run32 : Option (Grid 12) := box17501_4_gram16_run32Rows.map Grid.ofRows
private theorem box17501_4_gram16_run32_eq : (box17501_4_gram16_run0.bind (run row17501Orientation.signs 5 0xa273a253a3b273b2ba82)) = box17501_4_gram16_run32 := by decide +kernel

private theorem box17501_4_gram16_run : box17501_4_gram15_left.bind (run row17501Orientation.signs 37 0xa273a253a3b273b2ba82b3827382ba72a872a83287b1b2817120a2b7b2a78296ba95a39573957095b98392839263a253b382b972b3725362ba42b53281327132b281b321213073205320) = box17501_4_gram16_run32 :=
  run_from_eq row17501Orientation.signs 32 5 0xa273a253a3b273b2ba82b3827382ba72a872a83287b1b2817120a2b7b2a78296ba95a39573957095b98392839263a253b382b972b3725362ba42b53281327132b281b321213073205320 box17501_4_gram16_run0_eq (box17501_4_gram16_run32_eq)

def box17501_4_gram16 : Tree 12 := .close 37 0xa273a253a3b273b2ba82b3827382ba72a872a83287b1b2817120a2b7b2a78296ba95a39573957095b98392839263a253b382b972b3725362ba42b53281327132b281b321213073205320
private theorem box17501_4_gram16_checked : box17501_4_gram16.checkToFrom row17501Orientation.signs (fun _ => false) box17501_4_gram15_left = true :=
  Tree.checkToFrom_close_eq box17501_4_gram16_run (by decide +kernel)

private def box17501_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_4_gram15_right.bind (run row17501Orientation.signs 12 0xb2a7ba95b9839863a253b9726352b532b281b32121305320))).map Grid.toRows)
private def box17501_4_gram17_run0 : Option (Grid 12) := box17501_4_gram17_run0Rows.map Grid.ofRows
private theorem box17501_4_gram17_run0_eq : (box17501_4_gram15_right.bind (run row17501Orientation.signs 12 0xb2a7ba95b9839863a253b9726352b532b281b32121305320)) = box17501_4_gram17_run0 := by decide +kernel

private theorem box17501_4_gram17_run : box17501_4_gram15_right.bind (run row17501Orientation.signs 12 0xb2a7ba95b9839863a253b9726352b532b281b32121305320) = box17501_4_gram17_run0 :=
  box17501_4_gram17_run0_eq

def box17501_4_gram17 : Tree 12 := .close 12 0xb2a7ba95b9839863a253b9726352b532b281b32121305320
private theorem box17501_4_gram17_checked : box17501_4_gram17.checkToFrom row17501Orientation.signs (fun _ => false) box17501_4_gram15_right = true :=
  Tree.checkToFrom_close_eq box17501_4_gram17_run (by decide +kernel)

def box17501_4_gram15 : Tree 12 := .split 20 0xb2877395a89350327396a395928387b27692b38253628132b281b287829653869263859692839863 2 3 (32900465744874) box17501_4_gram16 box17501_4_gram17
private theorem box17501_4_gram15_checked : box17501_4_gram15.checkToFrom row17501Orientation.signs (fun _ => false) box17501_4_gram11_right = true :=
  Tree.checkToFrom_split_eq box17501_4_gram15_run box17501_4_gram15_left_eq box17501_4_gram15_right_eq box17501_4_gram16_checked box17501_4_gram17_checked

def box17501_4_gram11 : Tree 12 := .split 3 0xb28121305320 3 6 (-135236266643703) box17501_4_gram12 box17501_4_gram15
private theorem box17501_4_gram11_checked : box17501_4_gram11.checkToFrom row17501Orientation.signs (fun _ => false) box17501_4_gram10_left = true :=
  Tree.checkToFrom_split_eq box17501_4_gram11_run box17501_4_gram11_left_eq box17501_4_gram11_right_eq box17501_4_gram12_checked box17501_4_gram15_checked

private def box17501_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_4_gram10_right.bind (run row17501Orientation.signs 6 0x304140212130324143212130))).map Grid.toRows)
private def box17501_4_gram18_run0 : Option (Grid 12) := box17501_4_gram18_run0Rows.map Grid.ofRows
private theorem box17501_4_gram18_run0_eq : (box17501_4_gram10_right.bind (run row17501Orientation.signs 6 0x304140212130324143212130)) = box17501_4_gram18_run0 := by decide +kernel

private theorem box17501_4_gram18_run : box17501_4_gram10_right.bind (run row17501Orientation.signs 6 0x304140212130324143212130) = box17501_4_gram18_run0 :=
  box17501_4_gram18_run0_eq

def box17501_4_gram18 : Tree 12 := .close 6 0x304140212130324143212130
private theorem box17501_4_gram18_checked : box17501_4_gram18.checkToFrom row17501Orientation.signs (fun _ => false) box17501_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box17501_4_gram18_run (by decide +kernel)

def box17501_4_gram10 : Tree 12 := .split 0 0x0 2 3 (47895991561838) box17501_4_gram11 box17501_4_gram18
private theorem box17501_4_gram10_checked : box17501_4_gram10.checkToFrom row17501Orientation.signs (fun _ => false) box17501_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box17501_4_gram10_run box17501_4_gram10_left_eq box17501_4_gram10_right_eq box17501_4_gram11_checked box17501_4_gram18_checked

def box17501_4_gram2 : Tree 12 := .split 0 0x0 3 6 (-158702531986861) box17501_4_gram3 box17501_4_gram10
private theorem box17501_4_gram2_checked : box17501_4_gram2.checkToFrom row17501Orientation.signs (fun _ => false) box17501_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box17501_4_gram2_run box17501_4_gram2_left_eq box17501_4_gram2_right_eq box17501_4_gram3_checked box17501_4_gram10_checked

private def box17501_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_4_gram1_right.bind (run row17501Orientation.signs 4 0x3241432121304320))).map Grid.toRows)
private def box17501_4_gram19_run0 : Option (Grid 12) := box17501_4_gram19_run0Rows.map Grid.ofRows
private theorem box17501_4_gram19_run0_eq : (box17501_4_gram1_right.bind (run row17501Orientation.signs 4 0x3241432121304320)) = box17501_4_gram19_run0 := by decide +kernel

private theorem box17501_4_gram19_run : box17501_4_gram1_right.bind (run row17501Orientation.signs 4 0x3241432121304320) = box17501_4_gram19_run0 :=
  box17501_4_gram19_run0_eq

def box17501_4_gram19 : Tree 12 := .close 4 0x3241432121304320
private theorem box17501_4_gram19_checked : box17501_4_gram19.checkToFrom row17501Orientation.signs (fun _ => false) box17501_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box17501_4_gram19_run (by decide +kernel)

def box17501_4_gram1 : Tree 12 := .split 1 0x3260 2 3 (77887043195766) box17501_4_gram2 box17501_4_gram19
private theorem box17501_4_gram1_checked : box17501_4_gram1.checkToFrom row17501Orientation.signs (fun _ => false) box17501_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box17501_4_gram1_run box17501_4_gram1_left_eq box17501_4_gram1_right_eq box17501_4_gram2_checked box17501_4_gram19_checked

private def box17501_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_4_gram0_right.bind (run row17501Orientation.signs 3 0x539680969863))).map Grid.toRows)
private def box17501_4_gram20_run0 : Option (Grid 12) := box17501_4_gram20_run0Rows.map Grid.ofRows
private theorem box17501_4_gram20_run0_eq : (box17501_4_gram0_right.bind (run row17501Orientation.signs 3 0x539680969863)) = box17501_4_gram20_run0 := by decide +kernel

private theorem box17501_4_gram20_run : box17501_4_gram0_right.bind (run row17501Orientation.signs 3 0x539680969863) = box17501_4_gram20_run0 :=
  box17501_4_gram20_run0_eq

private def box17501_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_4_gram20_run0 0 0 2 3 (77033495913014) false).map Grid.toRows)
private def box17501_4_gram20_left : Option (Grid 12) := box17501_4_gram20_leftRows.map Grid.ofRows
private theorem box17501_4_gram20_left_eq : splitChild? row17501Orientation.signs box17501_4_gram20_run0 0 0 2 3 (77033495913014) false = box17501_4_gram20_left := by decide +kernel

private def box17501_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_4_gram20_run0 0 0 2 3 (77033495913014) true).map Grid.toRows)
private def box17501_4_gram20_right : Option (Grid 12) := box17501_4_gram20_rightRows.map Grid.ofRows
private theorem box17501_4_gram20_right_eq : splitChild? row17501Orientation.signs box17501_4_gram20_run0 0 0 2 3 (77033495913014) true = box17501_4_gram20_right := by decide +kernel

private def box17501_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_4_gram20_left.bind (run row17501Orientation.signs 2 0x61202130))).map Grid.toRows)
private def box17501_4_gram21_run0 : Option (Grid 12) := box17501_4_gram21_run0Rows.map Grid.ofRows
private theorem box17501_4_gram21_run0_eq : (box17501_4_gram20_left.bind (run row17501Orientation.signs 2 0x61202130)) = box17501_4_gram21_run0 := by decide +kernel

private theorem box17501_4_gram21_run : box17501_4_gram20_left.bind (run row17501Orientation.signs 2 0x61202130) = box17501_4_gram21_run0 :=
  box17501_4_gram21_run0_eq

private def box17501_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_4_gram21_run0 0 0 3 6 (-64837470614227) false).map Grid.toRows)
private def box17501_4_gram21_left : Option (Grid 12) := box17501_4_gram21_leftRows.map Grid.ofRows
private theorem box17501_4_gram21_left_eq : splitChild? row17501Orientation.signs box17501_4_gram21_run0 0 0 3 6 (-64837470614227) false = box17501_4_gram21_left := by decide +kernel

private def box17501_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_4_gram21_run0 0 0 3 6 (-64837470614227) true).map Grid.toRows)
private def box17501_4_gram21_right : Option (Grid 12) := box17501_4_gram21_rightRows.map Grid.ofRows
private theorem box17501_4_gram21_right_eq : splitChild? row17501Orientation.signs box17501_4_gram21_run0 0 0 3 6 (-64837470614227) true = box17501_4_gram21_right := by decide +kernel

private def box17501_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_4_gram21_left.bind (run row17501Orientation.signs 2 0x80969863))).map Grid.toRows)
private def box17501_4_gram22_run0 : Option (Grid 12) := box17501_4_gram22_run0Rows.map Grid.ofRows
private theorem box17501_4_gram22_run0_eq : (box17501_4_gram21_left.bind (run row17501Orientation.signs 2 0x80969863)) = box17501_4_gram22_run0 := by decide +kernel

private theorem box17501_4_gram22_run : box17501_4_gram21_left.bind (run row17501Orientation.signs 2 0x80969863) = box17501_4_gram22_run0 :=
  box17501_4_gram22_run0_eq

private def box17501_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_4_gram22_run0 0 0 2 3 (47469217920462) false).map Grid.toRows)
private def box17501_4_gram22_left : Option (Grid 12) := box17501_4_gram22_leftRows.map Grid.ofRows
private theorem box17501_4_gram22_left_eq : splitChild? row17501Orientation.signs box17501_4_gram22_run0 0 0 2 3 (47469217920462) false = box17501_4_gram22_left := by decide +kernel

private def box17501_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_4_gram22_run0 0 0 2 3 (47469217920462) true).map Grid.toRows)
private def box17501_4_gram22_right : Option (Grid 12) := box17501_4_gram22_rightRows.map Grid.ofRows
private theorem box17501_4_gram22_right_eq : splitChild? row17501Orientation.signs box17501_4_gram22_run0 0 0 2 3 (47469217920462) true = box17501_4_gram22_right := by decide +kernel

private def box17501_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_4_gram22_left.bind (run row17501Orientation.signs 22 0x1063615221606130619363529150503151305310503151305031513050315132518285325032536221305320))).map Grid.toRows)
private def box17501_4_gram23_run0 : Option (Grid 12) := box17501_4_gram23_run0Rows.map Grid.ofRows
private theorem box17501_4_gram23_run0_eq : (box17501_4_gram22_left.bind (run row17501Orientation.signs 22 0x1063615221606130619363529150503151305310503151305031513050315132518285325032536221305320)) = box17501_4_gram23_run0 := by decide +kernel

private theorem box17501_4_gram23_run : box17501_4_gram22_left.bind (run row17501Orientation.signs 22 0x1063615221606130619363529150503151305310503151305031513050315132518285325032536221305320) = box17501_4_gram23_run0 :=
  box17501_4_gram23_run0_eq

def box17501_4_gram23 : Tree 12 := .close 22 0x1063615221606130619363529150503151305310503151305031513050315132518285325032536221305320
private theorem box17501_4_gram23_checked : box17501_4_gram23.checkToFrom row17501Orientation.signs (fun _ => false) box17501_4_gram22_left = true :=
  Tree.checkToFrom_close_eq box17501_4_gram23_run (by decide +kernel)

private def box17501_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_4_gram22_right.bind (run row17501Orientation.signs 1 0x8230))).map Grid.toRows)
private def box17501_4_gram24_run0 : Option (Grid 12) := box17501_4_gram24_run0Rows.map Grid.ofRows
private theorem box17501_4_gram24_run0_eq : (box17501_4_gram22_right.bind (run row17501Orientation.signs 1 0x8230)) = box17501_4_gram24_run0 := by decide +kernel

private theorem box17501_4_gram24_run : box17501_4_gram22_right.bind (run row17501Orientation.signs 1 0x8230) = box17501_4_gram24_run0 :=
  box17501_4_gram24_run0_eq

def box17501_4_gram24 : Tree 12 := .close 1 0x8230
private theorem box17501_4_gram24_checked : box17501_4_gram24.checkToFrom row17501Orientation.signs (fun _ => false) box17501_4_gram22_right = true :=
  Tree.checkToFrom_close_eq box17501_4_gram24_run (by decide +kernel)

def box17501_4_gram22 : Tree 12 := .split 2 0x80969863 2 3 (47469217920462) box17501_4_gram23 box17501_4_gram24
private theorem box17501_4_gram22_checked : box17501_4_gram22.checkToFrom row17501Orientation.signs (fun _ => false) box17501_4_gram21_left = true :=
  Tree.checkToFrom_split_eq box17501_4_gram22_run box17501_4_gram22_left_eq box17501_4_gram22_right_eq box17501_4_gram23_checked box17501_4_gram24_checked

private def box17501_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_4_gram21_right.bind (run row17501Orientation.signs 3 0x603161306183))).map Grid.toRows)
private def box17501_4_gram25_run0 : Option (Grid 12) := box17501_4_gram25_run0Rows.map Grid.ofRows
private theorem box17501_4_gram25_run0_eq : (box17501_4_gram21_right.bind (run row17501Orientation.signs 3 0x603161306183)) = box17501_4_gram25_run0 := by decide +kernel

private theorem box17501_4_gram25_run : box17501_4_gram21_right.bind (run row17501Orientation.signs 3 0x603161306183) = box17501_4_gram25_run0 :=
  box17501_4_gram25_run0_eq

def box17501_4_gram25 : Tree 12 := .close 3 0x603161306183
private theorem box17501_4_gram25_checked : box17501_4_gram25.checkToFrom row17501Orientation.signs (fun _ => false) box17501_4_gram21_right = true :=
  Tree.checkToFrom_close_eq box17501_4_gram25_run (by decide +kernel)

def box17501_4_gram21 : Tree 12 := .split 2 0x61202130 3 6 (-64837470614227) box17501_4_gram22 box17501_4_gram25
private theorem box17501_4_gram21_checked : box17501_4_gram21.checkToFrom row17501Orientation.signs (fun _ => false) box17501_4_gram20_left = true :=
  Tree.checkToFrom_split_eq box17501_4_gram21_run box17501_4_gram21_left_eq box17501_4_gram21_right_eq box17501_4_gram22_checked box17501_4_gram25_checked

private def box17501_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_4_gram20_right.bind (run row17501Orientation.signs 1 0x8230))).map Grid.toRows)
private def box17501_4_gram26_run0 : Option (Grid 12) := box17501_4_gram26_run0Rows.map Grid.ofRows
private theorem box17501_4_gram26_run0_eq : (box17501_4_gram20_right.bind (run row17501Orientation.signs 1 0x8230)) = box17501_4_gram26_run0 := by decide +kernel

private theorem box17501_4_gram26_run : box17501_4_gram20_right.bind (run row17501Orientation.signs 1 0x8230) = box17501_4_gram26_run0 :=
  box17501_4_gram26_run0_eq

def box17501_4_gram26 : Tree 12 := .close 1 0x8230
private theorem box17501_4_gram26_checked : box17501_4_gram26.checkToFrom row17501Orientation.signs (fun _ => false) box17501_4_gram20_right = true :=
  Tree.checkToFrom_close_eq box17501_4_gram26_run (by decide +kernel)

def box17501_4_gram20 : Tree 12 := .split 3 0x539680969863 2 3 (77033495913014) box17501_4_gram21 box17501_4_gram26
private theorem box17501_4_gram20_checked : box17501_4_gram20.checkToFrom row17501Orientation.signs (fun _ => false) box17501_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box17501_4_gram20_run box17501_4_gram20_left_eq box17501_4_gram20_right_eq box17501_4_gram21_checked box17501_4_gram26_checked

def box17501_4_gram0 : Tree 12 := .split 4 0x97a5426573824031 3 6 (-111770001300544) box17501_4_gram1 box17501_4_gram20
private theorem box17501_4_gram0_checked : box17501_4_gram0.checkToFrom row17501Orientation.signs (fun _ => false) box17501_4_start = true :=
  Tree.checkToFrom_split_eq box17501_4_gram0_run box17501_4_gram0_left_eq box17501_4_gram0_right_eq box17501_4_gram1_checked box17501_4_gram20_checked

def box17501_4 : CoherenceTree 12 := .box box17501_4_gram0

theorem box17501_4_checked : box17501_4.withAngles row17501Pattern row17501Orientation.signs row17501Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17501Pattern) (s := row17501Orientation.signs) (cuts := row17501Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box17501_4_gram0)
    box17501_4_start_eq box17501_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
