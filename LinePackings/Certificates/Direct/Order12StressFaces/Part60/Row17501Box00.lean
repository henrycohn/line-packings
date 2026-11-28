module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17501 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17501_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17501Pattern row17501Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box17501_0_start : Option (Grid 12) := box17501_0_startRows.map Grid.ofRows
private theorem box17501_0_start_eq : (some (angleStart row17501Pattern row17501Cuts (203787883138514, 204157319045446))) = box17501_0_start := by decide +kernel

private def box17501_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_0_start.bind (run row17501Orientation.signs 5 0x7095509797a542654031))).map Grid.toRows)
private def box17501_0_gram0_run0 : Option (Grid 12) := box17501_0_gram0_run0Rows.map Grid.ofRows
private theorem box17501_0_gram0_run0_eq : (box17501_0_start.bind (run row17501Orientation.signs 5 0x7095509797a542654031)) = box17501_0_gram0_run0 := by decide +kernel

private theorem box17501_0_gram0_run : box17501_0_start.bind (run row17501Orientation.signs 5 0x7095509797a542654031) = box17501_0_gram0_run0 :=
  box17501_0_gram0_run0_eq

private def box17501_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_0_gram0_run0 0 0 3 6 (-108883598559678) false).map Grid.toRows)
private def box17501_0_gram0_left : Option (Grid 12) := box17501_0_gram0_leftRows.map Grid.ofRows
private theorem box17501_0_gram0_left_eq : splitChild? row17501Orientation.signs box17501_0_gram0_run0 0 0 3 6 (-108883598559678) false = box17501_0_gram0_left := by decide +kernel

private def box17501_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_0_gram0_run0 0 0 3 6 (-108883598559678) true).map Grid.toRows)
private def box17501_0_gram0_right : Option (Grid 12) := box17501_0_gram0_rightRows.map Grid.ofRows
private theorem box17501_0_gram0_right_eq : splitChild? row17501Orientation.signs box17501_0_gram0_run0 0 0 3 6 (-108883598559678) true = box17501_0_gram0_right := by decide +kernel

private def box17501_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_0_gram0_left.bind (run row17501Orientation.signs 1 0x3260))).map Grid.toRows)
private def box17501_0_gram1_run0 : Option (Grid 12) := box17501_0_gram1_run0Rows.map Grid.ofRows
private theorem box17501_0_gram1_run0_eq : (box17501_0_gram0_left.bind (run row17501Orientation.signs 1 0x3260)) = box17501_0_gram1_run0 := by decide +kernel

private theorem box17501_0_gram1_run : box17501_0_gram0_left.bind (run row17501Orientation.signs 1 0x3260) = box17501_0_gram1_run0 :=
  box17501_0_gram1_run0_eq

private def box17501_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_0_gram1_run0 0 0 2 3 (77580387341304) false).map Grid.toRows)
private def box17501_0_gram1_left : Option (Grid 12) := box17501_0_gram1_leftRows.map Grid.ofRows
private theorem box17501_0_gram1_left_eq : splitChild? row17501Orientation.signs box17501_0_gram1_run0 0 0 2 3 (77580387341304) false = box17501_0_gram1_left := by decide +kernel

private def box17501_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_0_gram1_run0 0 0 2 3 (77580387341304) true).map Grid.toRows)
private def box17501_0_gram1_right : Option (Grid 12) := box17501_0_gram1_rightRows.map Grid.ofRows
private theorem box17501_0_gram1_right_eq : splitChild? row17501Orientation.signs box17501_0_gram1_run0 0 0 2 3 (77580387341304) true = box17501_0_gram1_right := by decide +kernel

private theorem box17501_0_gram2_run : box17501_0_gram1_left.bind (run row17501Orientation.signs 0 0x0) = box17501_0_gram1_left :=
  run_from_zero row17501Orientation.signs 0 box17501_0_gram1_left

private def box17501_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_0_gram1_left 0 0 3 6 (-156520458802562) false).map Grid.toRows)
private def box17501_0_gram2_left : Option (Grid 12) := box17501_0_gram2_leftRows.map Grid.ofRows
private theorem box17501_0_gram2_left_eq : splitChild? row17501Orientation.signs box17501_0_gram1_left 0 0 3 6 (-156520458802562) false = box17501_0_gram2_left := by decide +kernel

private def box17501_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_0_gram1_left 0 0 3 6 (-156520458802562) true).map Grid.toRows)
private def box17501_0_gram2_right : Option (Grid 12) := box17501_0_gram2_rightRows.map Grid.ofRows
private theorem box17501_0_gram2_right_eq : splitChild? row17501Orientation.signs box17501_0_gram1_left 0 0 3 6 (-156520458802562) true = box17501_0_gram2_right := by decide +kernel

private def box17501_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_0_gram2_left.bind (run row17501Orientation.signs 3 0x809392839863))).map Grid.toRows)
private def box17501_0_gram3_run0 : Option (Grid 12) := box17501_0_gram3_run0Rows.map Grid.ofRows
private theorem box17501_0_gram3_run0_eq : (box17501_0_gram2_left.bind (run row17501Orientation.signs 3 0x809392839863)) = box17501_0_gram3_run0 := by decide +kernel

private theorem box17501_0_gram3_run : box17501_0_gram2_left.bind (run row17501Orientation.signs 3 0x809392839863) = box17501_0_gram3_run0 :=
  box17501_0_gram3_run0_eq

private def box17501_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_0_gram3_run0 0 0 2 3 (45595132707607) false).map Grid.toRows)
private def box17501_0_gram3_left : Option (Grid 12) := box17501_0_gram3_leftRows.map Grid.ofRows
private theorem box17501_0_gram3_left_eq : splitChild? row17501Orientation.signs box17501_0_gram3_run0 0 0 2 3 (45595132707607) false = box17501_0_gram3_left := by decide +kernel

private def box17501_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_0_gram3_run0 0 0 2 3 (45595132707607) true).map Grid.toRows)
private def box17501_0_gram3_right : Option (Grid 12) := box17501_0_gram3_rightRows.map Grid.ofRows
private theorem box17501_0_gram3_right_eq : splitChild? row17501Orientation.signs box17501_0_gram3_run0 0 0 2 3 (45595132707607) true = box17501_0_gram3_right := by decide +kernel

private def box17501_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_0_gram3_left.bind (run row17501Orientation.signs 13 0x87b285b6b597b986b972b681b281b28761939182813261322130))).map Grid.toRows)
private def box17501_0_gram4_run0 : Option (Grid 12) := box17501_0_gram4_run0Rows.map Grid.ofRows
private theorem box17501_0_gram4_run0_eq : (box17501_0_gram3_left.bind (run row17501Orientation.signs 13 0x87b285b6b597b986b972b681b281b28761939182813261322130)) = box17501_0_gram4_run0 := by decide +kernel

private theorem box17501_0_gram4_run : box17501_0_gram3_left.bind (run row17501Orientation.signs 13 0x87b285b6b597b986b972b681b281b28761939182813261322130) = box17501_0_gram4_run0 :=
  box17501_0_gram4_run0_eq

private def box17501_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_0_gram4_run0 0 0 3 6 (-180338888924004) false).map Grid.toRows)
private def box17501_0_gram4_left : Option (Grid 12) := box17501_0_gram4_leftRows.map Grid.ofRows
private theorem box17501_0_gram4_left_eq : splitChild? row17501Orientation.signs box17501_0_gram4_run0 0 0 3 6 (-180338888924004) false = box17501_0_gram4_left := by decide +kernel

private def box17501_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_0_gram4_run0 0 0 3 6 (-180338888924004) true).map Grid.toRows)
private def box17501_0_gram4_right : Option (Grid 12) := box17501_0_gram4_rightRows.map Grid.ofRows
private theorem box17501_0_gram4_right_eq : splitChild? row17501Orientation.signs box17501_0_gram4_run0 0 0 3 6 (-180338888924004) true = box17501_0_gram4_right := by decide +kernel

private def box17501_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_0_gram4_left.bind (run row17501Orientation.signs 3 0x82b787959863))).map Grid.toRows)
private def box17501_0_gram5_run0 : Option (Grid 12) := box17501_0_gram5_run0Rows.map Grid.ofRows
private theorem box17501_0_gram5_run0_eq : (box17501_0_gram4_left.bind (run row17501Orientation.signs 3 0x82b787959863)) = box17501_0_gram5_run0 := by decide +kernel

private theorem box17501_0_gram5_run : box17501_0_gram4_left.bind (run row17501Orientation.signs 3 0x82b787959863) = box17501_0_gram5_run0 :=
  box17501_0_gram5_run0_eq

def box17501_0_gram5 : Tree 12 := .close 3 0x82b787959863
private theorem box17501_0_gram5_checked : box17501_0_gram5.checkToFrom row17501Orientation.signs (fun _ => false) box17501_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box17501_0_gram5_run (by decide +kernel)

private def box17501_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_0_gram4_right.bind (run row17501Orientation.signs 9 0xb287879587b28562b28182b7b28787959863))).map Grid.toRows)
private def box17501_0_gram6_run0 : Option (Grid 12) := box17501_0_gram6_run0Rows.map Grid.ofRows
private theorem box17501_0_gram6_run0_eq : (box17501_0_gram4_right.bind (run row17501Orientation.signs 9 0xb287879587b28562b28182b7b28787959863)) = box17501_0_gram6_run0 := by decide +kernel

private theorem box17501_0_gram6_run : box17501_0_gram4_right.bind (run row17501Orientation.signs 9 0xb287879587b28562b28182b7b28787959863) = box17501_0_gram6_run0 :=
  box17501_0_gram6_run0_eq

def box17501_0_gram6 : Tree 12 := .close 9 0xb287879587b28562b28182b7b28787959863
private theorem box17501_0_gram6_checked : box17501_0_gram6.checkToFrom row17501Orientation.signs (fun _ => false) box17501_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box17501_0_gram6_run (by decide +kernel)

def box17501_0_gram4 : Tree 12 := .split 13 0x87b285b6b597b986b972b681b281b28761939182813261322130 3 6 (-180338888924004) box17501_0_gram5 box17501_0_gram6
private theorem box17501_0_gram4_checked : box17501_0_gram4.checkToFrom row17501Orientation.signs (fun _ => false) box17501_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box17501_0_gram4_run box17501_0_gram4_left_eq box17501_0_gram4_right_eq box17501_0_gram5_checked box17501_0_gram6_checked

private def box17501_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_0_gram3_right.bind (run row17501Orientation.signs 2 0x83628230))).map Grid.toRows)
private def box17501_0_gram7_run0 : Option (Grid 12) := box17501_0_gram7_run0Rows.map Grid.ofRows
private theorem box17501_0_gram7_run0_eq : (box17501_0_gram3_right.bind (run row17501Orientation.signs 2 0x83628230)) = box17501_0_gram7_run0 := by decide +kernel

private theorem box17501_0_gram7_run : box17501_0_gram3_right.bind (run row17501Orientation.signs 2 0x83628230) = box17501_0_gram7_run0 :=
  box17501_0_gram7_run0_eq

def box17501_0_gram7 : Tree 12 := .close 2 0x83628230
private theorem box17501_0_gram7_checked : box17501_0_gram7.checkToFrom row17501Orientation.signs (fun _ => false) box17501_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box17501_0_gram7_run (by decide +kernel)

def box17501_0_gram3 : Tree 12 := .split 3 0x809392839863 2 3 (45595132707607) box17501_0_gram4 box17501_0_gram7
private theorem box17501_0_gram3_checked : box17501_0_gram3.checkToFrom row17501Orientation.signs (fun _ => false) box17501_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box17501_0_gram3_run box17501_0_gram3_left_eq box17501_0_gram3_right_eq box17501_0_gram4_checked box17501_0_gram7_checked

private theorem box17501_0_gram8_run : box17501_0_gram2_right.bind (run row17501Orientation.signs 0 0x0) = box17501_0_gram2_right :=
  run_from_zero row17501Orientation.signs 0 box17501_0_gram2_right

private def box17501_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_0_gram2_right 0 0 2 3 (45595132707607) false).map Grid.toRows)
private def box17501_0_gram8_left : Option (Grid 12) := box17501_0_gram8_leftRows.map Grid.ofRows
private theorem box17501_0_gram8_left_eq : splitChild? row17501Orientation.signs box17501_0_gram2_right 0 0 2 3 (45595132707607) false = box17501_0_gram8_left := by decide +kernel

private def box17501_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_0_gram2_right 0 0 2 3 (45595132707607) true).map Grid.toRows)
private def box17501_0_gram8_right : Option (Grid 12) := box17501_0_gram8_rightRows.map Grid.ofRows
private theorem box17501_0_gram8_right_eq : splitChild? row17501Orientation.signs box17501_0_gram2_right 0 0 2 3 (45595132707607) true = box17501_0_gram8_right := by decide +kernel

private def box17501_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_0_gram8_left.bind (run row17501Orientation.signs 7 0xb281b28781328032213073205320))).map Grid.toRows)
private def box17501_0_gram9_run0 : Option (Grid 12) := box17501_0_gram9_run0Rows.map Grid.ofRows
private theorem box17501_0_gram9_run0_eq : (box17501_0_gram8_left.bind (run row17501Orientation.signs 7 0xb281b28781328032213073205320)) = box17501_0_gram9_run0 := by decide +kernel

private theorem box17501_0_gram9_run : box17501_0_gram8_left.bind (run row17501Orientation.signs 7 0xb281b28781328032213073205320) = box17501_0_gram9_run0 :=
  box17501_0_gram9_run0_eq

private def box17501_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_0_gram9_run0 0 0 3 6 (-132702028681120) false).map Grid.toRows)
private def box17501_0_gram9_left : Option (Grid 12) := box17501_0_gram9_leftRows.map Grid.ofRows
private theorem box17501_0_gram9_left_eq : splitChild? row17501Orientation.signs box17501_0_gram9_run0 0 0 3 6 (-132702028681120) false = box17501_0_gram9_left := by decide +kernel

private def box17501_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_0_gram9_run0 0 0 3 6 (-132702028681120) true).map Grid.toRows)
private def box17501_0_gram9_right : Option (Grid 12) := box17501_0_gram9_rightRows.map Grid.ofRows
private theorem box17501_0_gram9_right_eq : splitChild? row17501Orientation.signs box17501_0_gram9_run0 0 0 3 6 (-132702028681120) true = box17501_0_gram9_right := by decide +kernel

private def box17501_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_0_gram9_left.bind (run row17501Orientation.signs 25 0x32b7b3827382b372b28182b7b28787b28132b28182b7b287739587b28132b28182b7b2875386879085968093908398635362))).map Grid.toRows)
private def box17501_0_gram10_run0 : Option (Grid 12) := box17501_0_gram10_run0Rows.map Grid.ofRows
private theorem box17501_0_gram10_run0_eq : (box17501_0_gram9_left.bind (run row17501Orientation.signs 25 0x32b7b3827382b372b28182b7b28787b28132b28182b7b287739587b28132b28182b7b2875386879085968093908398635362)) = box17501_0_gram10_run0 := by decide +kernel

private theorem box17501_0_gram10_run : box17501_0_gram9_left.bind (run row17501Orientation.signs 25 0x32b7b3827382b372b28182b7b28787b28132b28182b7b287739587b28132b28182b7b2875386879085968093908398635362) = box17501_0_gram10_run0 :=
  box17501_0_gram10_run0_eq

def box17501_0_gram10 : Tree 12 := .close 25 0x32b7b3827382b372b28182b7b28787b28132b28182b7b287739587b28132b28182b7b2875386879085968093908398635362
private theorem box17501_0_gram10_checked : box17501_0_gram10.checkToFrom row17501Orientation.signs (fun _ => false) box17501_0_gram9_left = true :=
  Tree.checkToFrom_close_eq box17501_0_gram10_run (by decide +kernel)

private def box17501_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_0_gram9_right.bind (run row17501Orientation.signs 17 0x32b77395b38273825362b281b321b28782965386928387b2b2818596829692839863))).map Grid.toRows)
private def box17501_0_gram11_run0 : Option (Grid 12) := box17501_0_gram11_run0Rows.map Grid.ofRows
private theorem box17501_0_gram11_run0_eq : (box17501_0_gram9_right.bind (run row17501Orientation.signs 17 0x32b77395b38273825362b281b321b28782965386928387b2b2818596829692839863)) = box17501_0_gram11_run0 := by decide +kernel

private theorem box17501_0_gram11_run : box17501_0_gram9_right.bind (run row17501Orientation.signs 17 0x32b77395b38273825362b281b321b28782965386928387b2b2818596829692839863) = box17501_0_gram11_run0 :=
  box17501_0_gram11_run0_eq

def box17501_0_gram11 : Tree 12 := .close 17 0x32b77395b38273825362b281b321b28782965386928387b2b2818596829692839863
private theorem box17501_0_gram11_checked : box17501_0_gram11.checkToFrom row17501Orientation.signs (fun _ => false) box17501_0_gram9_right = true :=
  Tree.checkToFrom_close_eq box17501_0_gram11_run (by decide +kernel)

def box17501_0_gram9 : Tree 12 := .split 7 0xb281b28781328032213073205320 3 6 (-132702028681120) box17501_0_gram10 box17501_0_gram11
private theorem box17501_0_gram9_checked : box17501_0_gram9.checkToFrom row17501Orientation.signs (fun _ => false) box17501_0_gram8_left = true :=
  Tree.checkToFrom_split_eq box17501_0_gram9_run box17501_0_gram9_left_eq box17501_0_gram9_right_eq box17501_0_gram10_checked box17501_0_gram11_checked

private def box17501_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_0_gram8_right.bind (run row17501Orientation.signs 6 0x304140212130324143212130))).map Grid.toRows)
private def box17501_0_gram12_run0 : Option (Grid 12) := box17501_0_gram12_run0Rows.map Grid.ofRows
private theorem box17501_0_gram12_run0_eq : (box17501_0_gram8_right.bind (run row17501Orientation.signs 6 0x304140212130324143212130)) = box17501_0_gram12_run0 := by decide +kernel

private theorem box17501_0_gram12_run : box17501_0_gram8_right.bind (run row17501Orientation.signs 6 0x304140212130324143212130) = box17501_0_gram12_run0 :=
  box17501_0_gram12_run0_eq

def box17501_0_gram12 : Tree 12 := .close 6 0x304140212130324143212130
private theorem box17501_0_gram12_checked : box17501_0_gram12.checkToFrom row17501Orientation.signs (fun _ => false) box17501_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box17501_0_gram12_run (by decide +kernel)

def box17501_0_gram8 : Tree 12 := .split 0 0x0 2 3 (45595132707607) box17501_0_gram9 box17501_0_gram12
private theorem box17501_0_gram8_checked : box17501_0_gram8.checkToFrom row17501Orientation.signs (fun _ => false) box17501_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box17501_0_gram8_run box17501_0_gram8_left_eq box17501_0_gram8_right_eq box17501_0_gram9_checked box17501_0_gram12_checked

def box17501_0_gram2 : Tree 12 := .split 0 0x0 3 6 (-156520458802562) box17501_0_gram3 box17501_0_gram8
private theorem box17501_0_gram2_checked : box17501_0_gram2.checkToFrom row17501Orientation.signs (fun _ => false) box17501_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box17501_0_gram2_run box17501_0_gram2_left_eq box17501_0_gram2_right_eq box17501_0_gram3_checked box17501_0_gram8_checked

private def box17501_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_0_gram1_right.bind (run row17501Orientation.signs 3 0x324121304320))).map Grid.toRows)
private def box17501_0_gram13_run0 : Option (Grid 12) := box17501_0_gram13_run0Rows.map Grid.ofRows
private theorem box17501_0_gram13_run0_eq : (box17501_0_gram1_right.bind (run row17501Orientation.signs 3 0x324121304320)) = box17501_0_gram13_run0 := by decide +kernel

private theorem box17501_0_gram13_run : box17501_0_gram1_right.bind (run row17501Orientation.signs 3 0x324121304320) = box17501_0_gram13_run0 :=
  box17501_0_gram13_run0_eq

def box17501_0_gram13 : Tree 12 := .close 3 0x324121304320
private theorem box17501_0_gram13_checked : box17501_0_gram13.checkToFrom row17501Orientation.signs (fun _ => false) box17501_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box17501_0_gram13_run (by decide +kernel)

def box17501_0_gram1 : Tree 12 := .split 1 0x3260 2 3 (77580387341304) box17501_0_gram2 box17501_0_gram13
private theorem box17501_0_gram1_checked : box17501_0_gram1.checkToFrom row17501Orientation.signs (fun _ => false) box17501_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box17501_0_gram1_run box17501_0_gram1_left_eq box17501_0_gram1_right_eq box17501_0_gram2_checked box17501_0_gram13_checked

private def box17501_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_0_gram0_right.bind (run row17501Orientation.signs 3 0x809661839863))).map Grid.toRows)
private def box17501_0_gram14_run0 : Option (Grid 12) := box17501_0_gram14_run0Rows.map Grid.ofRows
private theorem box17501_0_gram14_run0_eq : (box17501_0_gram0_right.bind (run row17501Orientation.signs 3 0x809661839863)) = box17501_0_gram14_run0 := by decide +kernel

private theorem box17501_0_gram14_run : box17501_0_gram0_right.bind (run row17501Orientation.signs 3 0x809661839863) = box17501_0_gram14_run0 :=
  box17501_0_gram14_run0_eq

private def box17501_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_0_gram14_run0 0 0 2 3 (73032672539258) false).map Grid.toRows)
private def box17501_0_gram14_left : Option (Grid 12) := box17501_0_gram14_leftRows.map Grid.ofRows
private theorem box17501_0_gram14_left_eq : splitChild? row17501Orientation.signs box17501_0_gram14_run0 0 0 2 3 (73032672539258) false = box17501_0_gram14_left := by decide +kernel

private def box17501_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_0_gram14_run0 0 0 2 3 (73032672539258) true).map Grid.toRows)
private def box17501_0_gram14_right : Option (Grid 12) := box17501_0_gram14_rightRows.map Grid.ofRows
private theorem box17501_0_gram14_right_eq : splitChild? row17501Orientation.signs box17501_0_gram14_run0 0 0 2 3 (73032672539258) true = box17501_0_gram14_right := by decide +kernel

private def box17501_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_0_gram14_left.bind (run row17501Orientation.signs 3 0x612080322130))).map Grid.toRows)
private def box17501_0_gram15_run0 : Option (Grid 12) := box17501_0_gram15_run0Rows.map Grid.ofRows
private theorem box17501_0_gram15_run0_eq : (box17501_0_gram14_left.bind (run row17501Orientation.signs 3 0x612080322130)) = box17501_0_gram15_run0 := by decide +kernel

private theorem box17501_0_gram15_run : box17501_0_gram14_left.bind (run row17501Orientation.signs 3 0x612080322130) = box17501_0_gram15_run0 :=
  box17501_0_gram15_run0_eq

private def box17501_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_0_gram15_run0 0 0 3 6 (-67007917959851) false).map Grid.toRows)
private def box17501_0_gram15_left : Option (Grid 12) := box17501_0_gram15_leftRows.map Grid.ofRows
private theorem box17501_0_gram15_left_eq : splitChild? row17501Orientation.signs box17501_0_gram15_run0 0 0 3 6 (-67007917959851) false = box17501_0_gram15_left := by decide +kernel

private def box17501_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_0_gram15_run0 0 0 3 6 (-67007917959851) true).map Grid.toRows)
private def box17501_0_gram15_right : Option (Grid 12) := box17501_0_gram15_rightRows.map Grid.ofRows
private theorem box17501_0_gram15_right_eq : splitChild? row17501Orientation.signs box17501_0_gram15_run0 0 0 3 6 (-67007917959851) true = box17501_0_gram15_right := by decide +kernel

private def box17501_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_0_gram15_left.bind (run row17501Orientation.signs 7 0x5390509790838063809690839863))).map Grid.toRows)
private def box17501_0_gram16_run0 : Option (Grid 12) := box17501_0_gram16_run0Rows.map Grid.ofRows
private theorem box17501_0_gram16_run0_eq : (box17501_0_gram15_left.bind (run row17501Orientation.signs 7 0x5390509790838063809690839863)) = box17501_0_gram16_run0 := by decide +kernel

private theorem box17501_0_gram16_run : box17501_0_gram15_left.bind (run row17501Orientation.signs 7 0x5390509790838063809690839863) = box17501_0_gram16_run0 :=
  box17501_0_gram16_run0_eq

private def box17501_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_0_gram16_run0 0 0 2 3 (43321275306584) false).map Grid.toRows)
private def box17501_0_gram16_left : Option (Grid 12) := box17501_0_gram16_leftRows.map Grid.ofRows
private theorem box17501_0_gram16_left_eq : splitChild? row17501Orientation.signs box17501_0_gram16_run0 0 0 2 3 (43321275306584) false = box17501_0_gram16_left := by decide +kernel

private def box17501_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_0_gram16_run0 0 0 2 3 (43321275306584) true).map Grid.toRows)
private def box17501_0_gram16_right : Option (Grid 12) := box17501_0_gram16_rightRows.map Grid.ofRows
private theorem box17501_0_gram16_right_eq : splitChild? row17501Orientation.signs box17501_0_gram16_run0 0 0 2 3 (43321275306584) true = box17501_0_gram16_right := by decide +kernel

private def box17501_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_0_gram16_left.bind (run row17501Orientation.signs 10 0x6152216061306183608363528132803221305320))).map Grid.toRows)
private def box17501_0_gram17_run0 : Option (Grid 12) := box17501_0_gram17_run0Rows.map Grid.ofRows
private theorem box17501_0_gram17_run0_eq : (box17501_0_gram16_left.bind (run row17501Orientation.signs 10 0x6152216061306183608363528132803221305320)) = box17501_0_gram17_run0 := by decide +kernel

private theorem box17501_0_gram17_run : box17501_0_gram16_left.bind (run row17501Orientation.signs 10 0x6152216061306183608363528132803221305320) = box17501_0_gram17_run0 :=
  box17501_0_gram17_run0_eq

def box17501_0_gram17 : Tree 12 := .close 10 0x6152216061306183608363528132803221305320
private theorem box17501_0_gram17_checked : box17501_0_gram17.checkToFrom row17501Orientation.signs (fun _ => false) box17501_0_gram16_left = true :=
  Tree.checkToFrom_close_eq box17501_0_gram17_run (by decide +kernel)

private def box17501_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_0_gram16_right.bind (run row17501Orientation.signs 1 0x8230))).map Grid.toRows)
private def box17501_0_gram18_run0 : Option (Grid 12) := box17501_0_gram18_run0Rows.map Grid.ofRows
private theorem box17501_0_gram18_run0_eq : (box17501_0_gram16_right.bind (run row17501Orientation.signs 1 0x8230)) = box17501_0_gram18_run0 := by decide +kernel

private theorem box17501_0_gram18_run : box17501_0_gram16_right.bind (run row17501Orientation.signs 1 0x8230) = box17501_0_gram18_run0 :=
  box17501_0_gram18_run0_eq

def box17501_0_gram18 : Tree 12 := .close 1 0x8230
private theorem box17501_0_gram18_checked : box17501_0_gram18.checkToFrom row17501Orientation.signs (fun _ => false) box17501_0_gram16_right = true :=
  Tree.checkToFrom_close_eq box17501_0_gram18_run (by decide +kernel)

def box17501_0_gram16 : Tree 12 := .split 7 0x5390509790838063809690839863 2 3 (43321275306584) box17501_0_gram17 box17501_0_gram18
private theorem box17501_0_gram16_checked : box17501_0_gram16.checkToFrom row17501Orientation.signs (fun _ => false) box17501_0_gram15_left = true :=
  Tree.checkToFrom_split_eq box17501_0_gram16_run box17501_0_gram16_left_eq box17501_0_gram16_right_eq box17501_0_gram17_checked box17501_0_gram18_checked

private def box17501_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_0_gram15_right.bind (run row17501Orientation.signs 2 0x60316130))).map Grid.toRows)
private def box17501_0_gram19_run0 : Option (Grid 12) := box17501_0_gram19_run0Rows.map Grid.ofRows
private theorem box17501_0_gram19_run0_eq : (box17501_0_gram15_right.bind (run row17501Orientation.signs 2 0x60316130)) = box17501_0_gram19_run0 := by decide +kernel

private theorem box17501_0_gram19_run : box17501_0_gram15_right.bind (run row17501Orientation.signs 2 0x60316130) = box17501_0_gram19_run0 :=
  box17501_0_gram19_run0_eq

def box17501_0_gram19 : Tree 12 := .close 2 0x60316130
private theorem box17501_0_gram19_checked : box17501_0_gram19.checkToFrom row17501Orientation.signs (fun _ => false) box17501_0_gram15_right = true :=
  Tree.checkToFrom_close_eq box17501_0_gram19_run (by decide +kernel)

def box17501_0_gram15 : Tree 12 := .split 3 0x612080322130 3 6 (-67007917959851) box17501_0_gram16 box17501_0_gram19
private theorem box17501_0_gram15_checked : box17501_0_gram15.checkToFrom row17501Orientation.signs (fun _ => false) box17501_0_gram14_left = true :=
  Tree.checkToFrom_split_eq box17501_0_gram15_run box17501_0_gram15_left_eq box17501_0_gram15_right_eq box17501_0_gram16_checked box17501_0_gram19_checked

private def box17501_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_0_gram14_right.bind (run row17501Orientation.signs 1 0x8230))).map Grid.toRows)
private def box17501_0_gram20_run0 : Option (Grid 12) := box17501_0_gram20_run0Rows.map Grid.ofRows
private theorem box17501_0_gram20_run0_eq : (box17501_0_gram14_right.bind (run row17501Orientation.signs 1 0x8230)) = box17501_0_gram20_run0 := by decide +kernel

private theorem box17501_0_gram20_run : box17501_0_gram14_right.bind (run row17501Orientation.signs 1 0x8230) = box17501_0_gram20_run0 :=
  box17501_0_gram20_run0_eq

def box17501_0_gram20 : Tree 12 := .close 1 0x8230
private theorem box17501_0_gram20_checked : box17501_0_gram20.checkToFrom row17501Orientation.signs (fun _ => false) box17501_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box17501_0_gram20_run (by decide +kernel)

def box17501_0_gram14 : Tree 12 := .split 3 0x809661839863 2 3 (73032672539258) box17501_0_gram15 box17501_0_gram20
private theorem box17501_0_gram14_checked : box17501_0_gram14.checkToFrom row17501Orientation.signs (fun _ => false) box17501_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box17501_0_gram14_run box17501_0_gram14_left_eq box17501_0_gram14_right_eq box17501_0_gram15_checked box17501_0_gram20_checked

def box17501_0_gram0 : Tree 12 := .split 5 0x7095509797a542654031 3 6 (-108883598559678) box17501_0_gram1 box17501_0_gram14
private theorem box17501_0_gram0_checked : box17501_0_gram0.checkToFrom row17501Orientation.signs (fun _ => false) box17501_0_start = true :=
  Tree.checkToFrom_split_eq box17501_0_gram0_run box17501_0_gram0_left_eq box17501_0_gram0_right_eq box17501_0_gram1_checked box17501_0_gram14_checked

def box17501_0 : CoherenceTree 12 := .box box17501_0_gram0

theorem box17501_0_checked : box17501_0.withAngles row17501Pattern row17501Orientation.signs row17501Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17501Pattern) (s := row17501Orientation.signs) (cuts := row17501Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box17501_0_gram0)
    box17501_0_start_eq box17501_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
