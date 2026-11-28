module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row11070Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row11070Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11070 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11070_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11070Pattern row11070Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box11070_5_start : Option (Grid 12) := box11070_5_startRows.map Grid.ofRows
private theorem box11070_5_start_eq : (some (angleStart row11070Pattern row11070Cuts (205635062673177, 206004498580110))) = box11070_5_start := by decide +kernel

private def box11070_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_5_start.bind (run row11070Orientation.signs 3 0x2140a6b97452))).map Grid.toRows)
private def box11070_5_gram0_run0 : Option (Grid 12) := box11070_5_gram0_run0Rows.map Grid.ofRows
private theorem box11070_5_gram0_run0_eq : (box11070_5_start.bind (run row11070Orientation.signs 3 0x2140a6b97452)) = box11070_5_gram0_run0 := by decide +kernel

private theorem box11070_5_gram0_run : box11070_5_start.bind (run row11070Orientation.signs 3 0x2140a6b97452) = box11070_5_gram0_run0 :=
  box11070_5_gram0_run0_eq

private def box11070_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_5_gram0_run0 0 0 4 5 (112494026408898) false).map Grid.toRows)
private def box11070_5_gram0_left : Option (Grid 12) := box11070_5_gram0_leftRows.map Grid.ofRows
private theorem box11070_5_gram0_left_eq : splitChild? row11070Orientation.signs box11070_5_gram0_run0 0 0 4 5 (112494026408898) false = box11070_5_gram0_left := by decide +kernel

private def box11070_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_5_gram0_run0 0 0 4 5 (112494026408898) true).map Grid.toRows)
private def box11070_5_gram0_right : Option (Grid 12) := box11070_5_gram0_rightRows.map Grid.ofRows
private theorem box11070_5_gram0_right_eq : splitChild? row11070Orientation.signs box11070_5_gram0_run0 0 0 4 5 (112494026408898) true = box11070_5_gram0_right := by decide +kernel

private theorem box11070_5_gram1_run : box11070_5_gram0_left.bind (run row11070Orientation.signs 0 0x0) = box11070_5_gram0_left :=
  run_from_zero row11070Orientation.signs 0 box11070_5_gram0_left

private def box11070_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_5_gram0_left 0 0 6 10 (-125253412774623) false).map Grid.toRows)
private def box11070_5_gram1_left : Option (Grid 12) := box11070_5_gram1_leftRows.map Grid.ofRows
private theorem box11070_5_gram1_left_eq : splitChild? row11070Orientation.signs box11070_5_gram0_left 0 0 6 10 (-125253412774623) false = box11070_5_gram1_left := by decide +kernel

private def box11070_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_5_gram0_left 0 0 6 10 (-125253412774623) true).map Grid.toRows)
private def box11070_5_gram1_right : Option (Grid 12) := box11070_5_gram1_rightRows.map Grid.ofRows
private theorem box11070_5_gram1_right_eq : splitChild? row11070Orientation.signs box11070_5_gram0_left 0 0 6 10 (-125253412774623) true = box11070_5_gram1_right := by decide +kernel

private def box11070_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_5_gram1_left.bind (run row11070Orientation.signs 1 0xa264))).map Grid.toRows)
private def box11070_5_gram2_run0 : Option (Grid 12) := box11070_5_gram2_run0Rows.map Grid.ofRows
private theorem box11070_5_gram2_run0_eq : (box11070_5_gram1_left.bind (run row11070Orientation.signs 1 0xa264)) = box11070_5_gram2_run0 := by decide +kernel

private theorem box11070_5_gram2_run : box11070_5_gram1_left.bind (run row11070Orientation.signs 1 0xa264) = box11070_5_gram2_run0 :=
  box11070_5_gram2_run0_eq

private def box11070_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_5_gram2_run0 0 0 4 5 (65738790323292) false).map Grid.toRows)
private def box11070_5_gram2_left : Option (Grid 12) := box11070_5_gram2_leftRows.map Grid.ofRows
private theorem box11070_5_gram2_left_eq : splitChild? row11070Orientation.signs box11070_5_gram2_run0 0 0 4 5 (65738790323292) false = box11070_5_gram2_left := by decide +kernel

private def box11070_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_5_gram2_run0 0 0 4 5 (65738790323292) true).map Grid.toRows)
private def box11070_5_gram2_right : Option (Grid 12) := box11070_5_gram2_rightRows.map Grid.ofRows
private theorem box11070_5_gram2_right_eq : splitChild? row11070Orientation.signs box11070_5_gram2_run0 0 0 4 5 (65738790323292) true = box11070_5_gram2_right := by decide +kernel

private def box11070_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_5_gram2_left.bind (run row11070Orientation.signs 1 0x65a4))).map Grid.toRows)
private def box11070_5_gram3_run0 : Option (Grid 12) := box11070_5_gram3_run0Rows.map Grid.ofRows
private theorem box11070_5_gram3_run0_eq : (box11070_5_gram2_left.bind (run row11070Orientation.signs 1 0x65a4)) = box11070_5_gram3_run0 := by decide +kernel

private theorem box11070_5_gram3_run : box11070_5_gram2_left.bind (run row11070Orientation.signs 1 0x65a4) = box11070_5_gram3_run0 :=
  box11070_5_gram3_run0_eq

private def box11070_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_5_gram3_run0 0 0 6 10 (-165628955677367) false).map Grid.toRows)
private def box11070_5_gram3_left : Option (Grid 12) := box11070_5_gram3_leftRows.map Grid.ofRows
private theorem box11070_5_gram3_left_eq : splitChild? row11070Orientation.signs box11070_5_gram3_run0 0 0 6 10 (-165628955677367) false = box11070_5_gram3_left := by decide +kernel

private def box11070_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_5_gram3_run0 0 0 6 10 (-165628955677367) true).map Grid.toRows)
private def box11070_5_gram3_right : Option (Grid 12) := box11070_5_gram3_rightRows.map Grid.ofRows
private theorem box11070_5_gram3_right_eq : splitChild? row11070Orientation.signs box11070_5_gram3_run0 0 0 6 10 (-165628955677367) true = box11070_5_gram3_right := by decide +kernel

private def box11070_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_5_gram3_left.bind (run row11070Orientation.signs 10 0x86a5869484a26598849686a582a59564a26465a2))).map Grid.toRows)
private def box11070_5_gram4_run0 : Option (Grid 12) := box11070_5_gram4_run0Rows.map Grid.ofRows
private theorem box11070_5_gram4_run0_eq : (box11070_5_gram3_left.bind (run row11070Orientation.signs 10 0x86a5869484a26598849686a582a59564a26465a2)) = box11070_5_gram4_run0 := by decide +kernel

private theorem box11070_5_gram4_run : box11070_5_gram3_left.bind (run row11070Orientation.signs 10 0x86a5869484a26598849686a582a59564a26465a2) = box11070_5_gram4_run0 :=
  box11070_5_gram4_run0_eq

def box11070_5_gram4 : Tree 12 := .close 10 0x86a5869484a26598849686a582a59564a26465a2
private theorem box11070_5_gram4_checked : box11070_5_gram4.checkToFrom row11070Orientation.signs (fun _ => false) box11070_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box11070_5_gram4_run (by decide +kernel)

private def box11070_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_5_gram3_right.bind (run row11070Orientation.signs 5 0x869484a9b4a692a6a964))).map Grid.toRows)
private def box11070_5_gram5_run0 : Option (Grid 12) := box11070_5_gram5_run0Rows.map Grid.ofRows
private theorem box11070_5_gram5_run0_eq : (box11070_5_gram3_right.bind (run row11070Orientation.signs 5 0x869484a9b4a692a6a964)) = box11070_5_gram5_run0 := by decide +kernel

private theorem box11070_5_gram5_run : box11070_5_gram3_right.bind (run row11070Orientation.signs 5 0x869484a9b4a692a6a964) = box11070_5_gram5_run0 :=
  box11070_5_gram5_run0_eq

private def box11070_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_5_gram5_run0 0 0 4 5 (42361172280489) false).map Grid.toRows)
private def box11070_5_gram5_left : Option (Grid 12) := box11070_5_gram5_leftRows.map Grid.ofRows
private theorem box11070_5_gram5_left_eq : splitChild? row11070Orientation.signs box11070_5_gram5_run0 0 0 4 5 (42361172280489) false = box11070_5_gram5_left := by decide +kernel

private def box11070_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_5_gram5_run0 0 0 4 5 (42361172280489) true).map Grid.toRows)
private def box11070_5_gram5_right : Option (Grid 12) := box11070_5_gram5_rightRows.map Grid.ofRows
private theorem box11070_5_gram5_right_eq : splitChild? row11070Orientation.signs box11070_5_gram5_run0 0 0 4 5 (42361172280489) true = box11070_5_gram5_right := by decide +kernel

private def box11070_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_5_gram5_left.bind (run row11070Orientation.signs 4 0x975474baa7659564))).map Grid.toRows)
private def box11070_5_gram6_run0 : Option (Grid 12) := box11070_5_gram6_run0Rows.map Grid.ofRows
private theorem box11070_5_gram6_run0_eq : (box11070_5_gram5_left.bind (run row11070Orientation.signs 4 0x975474baa7659564)) = box11070_5_gram6_run0 := by decide +kernel

private theorem box11070_5_gram6_run : box11070_5_gram5_left.bind (run row11070Orientation.signs 4 0x975474baa7659564) = box11070_5_gram6_run0 :=
  box11070_5_gram6_run0_eq

private def box11070_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_5_gram6_run0 0 0 6 10 (-145441184225995) false).map Grid.toRows)
private def box11070_5_gram6_left : Option (Grid 12) := box11070_5_gram6_leftRows.map Grid.ofRows
private theorem box11070_5_gram6_left_eq : splitChild? row11070Orientation.signs box11070_5_gram6_run0 0 0 6 10 (-145441184225995) false = box11070_5_gram6_left := by decide +kernel

private def box11070_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_5_gram6_run0 0 0 6 10 (-145441184225995) true).map Grid.toRows)
private def box11070_5_gram6_right : Option (Grid 12) := box11070_5_gram6_rightRows.map Grid.ofRows
private theorem box11070_5_gram6_right_eq : splitChild? row11070Orientation.signs box11070_5_gram6_run0 0 0 6 10 (-145441184225995) true = box11070_5_gram6_right := by decide +kernel

private def box11070_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_5_gram6_left.bind (run row11070Orientation.signs 9 0x97859564876197ba76ba86a9a76565a4a964))).map Grid.toRows)
private def box11070_5_gram7_run0 : Option (Grid 12) := box11070_5_gram7_run0Rows.map Grid.ofRows
private theorem box11070_5_gram7_run0_eq : (box11070_5_gram6_left.bind (run row11070Orientation.signs 9 0x97859564876197ba76ba86a9a76565a4a964)) = box11070_5_gram7_run0 := by decide +kernel

private theorem box11070_5_gram7_run : box11070_5_gram6_left.bind (run row11070Orientation.signs 9 0x97859564876197ba76ba86a9a76565a4a964) = box11070_5_gram7_run0 :=
  box11070_5_gram7_run0_eq

def box11070_5_gram7 : Tree 12 := .close 9 0x97859564876197ba76ba86a9a76565a4a964
private theorem box11070_5_gram7_checked : box11070_5_gram7.checkToFrom row11070Orientation.signs (fun _ => false) box11070_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box11070_5_gram7_run (by decide +kernel)

private def box11070_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_5_gram6_right.bind (run row11070Orientation.signs 18 0xa897a8b6a7b6b89697857685b875b5a4b564876197ba76ba86a9b9a6b4a6a76565a4a964))).map Grid.toRows)
private def box11070_5_gram8_run0 : Option (Grid 12) := box11070_5_gram8_run0Rows.map Grid.ofRows
private theorem box11070_5_gram8_run0_eq : (box11070_5_gram6_right.bind (run row11070Orientation.signs 18 0xa897a8b6a7b6b89697857685b875b5a4b564876197ba76ba86a9b9a6b4a6a76565a4a964)) = box11070_5_gram8_run0 := by decide +kernel

private theorem box11070_5_gram8_run : box11070_5_gram6_right.bind (run row11070Orientation.signs 18 0xa897a8b6a7b6b89697857685b875b5a4b564876197ba76ba86a9b9a6b4a6a76565a4a964) = box11070_5_gram8_run0 :=
  box11070_5_gram8_run0_eq

def box11070_5_gram8 : Tree 12 := .close 18 0xa897a8b6a7b6b89697857685b875b5a4b564876197ba76ba86a9b9a6b4a6a76565a4a964
private theorem box11070_5_gram8_checked : box11070_5_gram8.checkToFrom row11070Orientation.signs (fun _ => false) box11070_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box11070_5_gram8_run (by decide +kernel)

def box11070_5_gram6 : Tree 12 := .split 4 0x975474baa7659564 6 10 (-145441184225995) box11070_5_gram7 box11070_5_gram8
private theorem box11070_5_gram6_checked : box11070_5_gram6.checkToFrom row11070Orientation.signs (fun _ => false) box11070_5_gram5_left = true :=
  Tree.checkToFrom_split_eq box11070_5_gram6_run box11070_5_gram6_left_eq box11070_5_gram6_right_eq box11070_5_gram7_checked box11070_5_gram8_checked

private def box11070_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_5_gram5_right.bind (run row11070Orientation.signs 32 0x312032a993a8a3b721a7a297a197a7b697857685a254a154a742b342514274328761a32143212130321097ba76ba86a9429674a591a486942174a15484a2a172a7425142a3417421432121304310321092a8b27621747654a2544372402121303210429674a5217495649754a75292a874a582a5a765746565a4a254))).map Grid.toRows)
private def box11070_5_gram9_run0 : Option (Grid 12) := box11070_5_gram9_run0Rows.map Grid.ofRows
private theorem box11070_5_gram9_run0_eq : (box11070_5_gram5_right.bind (run row11070Orientation.signs 32 0x312032a993a8a3b721a7a297a197a7b697857685a254a154a742b342514274328761a32143212130321097ba76ba86a9429674a591a486942174a15484a2a172a7425142a3417421432121304310321092a8b27621747654a2544372402121303210429674a5217495649754a75292a874a582a5a765746565a4a254)) = box11070_5_gram9_run0 := by decide +kernel

private def box11070_5_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_5_gram9_run0.bind (run row11070Orientation.signs 30 0x312032a993a8a3b721a7a297a197a7b697857685a254a154a742b342514274328761a32143212130321097ba76ba86a9429674a591a486942174a154))).map Grid.toRows)
private def box11070_5_gram9_run32 : Option (Grid 12) := box11070_5_gram9_run32Rows.map Grid.ofRows
private theorem box11070_5_gram9_run32_eq : (box11070_5_gram9_run0.bind (run row11070Orientation.signs 30 0x312032a993a8a3b721a7a297a197a7b697857685a254a154a742b342514274328761a32143212130321097ba76ba86a9429674a591a486942174a154)) = box11070_5_gram9_run32 := by decide +kernel

private theorem box11070_5_gram9_run : box11070_5_gram5_right.bind (run row11070Orientation.signs 62 0x312032a993a8a3b721a7a297a197a7b697857685a254a154a742b342514274328761a32143212130321097ba76ba86a9429674a591a486942174a15484a2a172a7425142a3417421432121304310321092a8b27621747654a2544372402121303210429674a5217495649754a75292a874a582a5a765746565a4a254) = box11070_5_gram9_run32 :=
  run_from_eq row11070Orientation.signs 32 30 0x312032a993a8a3b721a7a297a197a7b697857685a254a154a742b342514274328761a32143212130321097ba76ba86a9429674a591a486942174a15484a2a172a7425142a3417421432121304310321092a8b27621747654a2544372402121303210429674a5217495649754a75292a874a582a5a765746565a4a254 box11070_5_gram9_run0_eq (box11070_5_gram9_run32_eq)

def box11070_5_gram9 : Tree 12 := .close 62 0x312032a993a8a3b721a7a297a197a7b697857685a254a154a742b342514274328761a32143212130321097ba76ba86a9429674a591a486942174a15484a2a172a7425142a3417421432121304310321092a8b27621747654a2544372402121303210429674a5217495649754a75292a874a582a5a765746565a4a254
private theorem box11070_5_gram9_checked : box11070_5_gram9.checkToFrom row11070Orientation.signs (fun _ => false) box11070_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box11070_5_gram9_run (by decide +kernel)

def box11070_5_gram5 : Tree 12 := .split 5 0x869484a9b4a692a6a964 4 5 (42361172280489) box11070_5_gram6 box11070_5_gram9
private theorem box11070_5_gram5_checked : box11070_5_gram5.checkToFrom row11070Orientation.signs (fun _ => false) box11070_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box11070_5_gram5_run box11070_5_gram5_left_eq box11070_5_gram5_right_eq box11070_5_gram6_checked box11070_5_gram9_checked

def box11070_5_gram3 : Tree 12 := .split 1 0x65a4 6 10 (-165628955677367) box11070_5_gram4 box11070_5_gram5
private theorem box11070_5_gram3_checked : box11070_5_gram3.checkToFrom row11070Orientation.signs (fun _ => false) box11070_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box11070_5_gram3_run box11070_5_gram3_left_eq box11070_5_gram3_right_eq box11070_5_gram4_checked box11070_5_gram5_checked

private theorem box11070_5_gram10_run : box11070_5_gram2_right.bind (run row11070Orientation.signs 0 0x0) = box11070_5_gram2_right :=
  run_from_zero row11070Orientation.signs 0 box11070_5_gram2_right

private def box11070_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_5_gram2_right 0 0 6 10 (-165628955677367) false).map Grid.toRows)
private def box11070_5_gram10_left : Option (Grid 12) := box11070_5_gram10_leftRows.map Grid.ofRows
private theorem box11070_5_gram10_left_eq : splitChild? row11070Orientation.signs box11070_5_gram2_right 0 0 6 10 (-165628955677367) false = box11070_5_gram10_left := by decide +kernel

private def box11070_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_5_gram2_right 0 0 6 10 (-165628955677367) true).map Grid.toRows)
private def box11070_5_gram10_right : Option (Grid 12) := box11070_5_gram10_rightRows.map Grid.ofRows
private theorem box11070_5_gram10_right_eq : splitChild? row11070Orientation.signs box11070_5_gram2_right 0 0 6 10 (-165628955677367) true = box11070_5_gram10_right := by decide +kernel

private def box11070_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_5_gram10_left.bind (run row11070Orientation.signs 16 0xba76a785a6857685a865869484a2874276ba849686a574a582a5a76565a4a264))).map Grid.toRows)
private def box11070_5_gram11_run0 : Option (Grid 12) := box11070_5_gram11_run0Rows.map Grid.ofRows
private theorem box11070_5_gram11_run0_eq : (box11070_5_gram10_left.bind (run row11070Orientation.signs 16 0xba76a785a6857685a865869484a2874276ba849686a574a582a5a76565a4a264)) = box11070_5_gram11_run0 := by decide +kernel

private theorem box11070_5_gram11_run : box11070_5_gram10_left.bind (run row11070Orientation.signs 16 0xba76a785a6857685a865869484a2874276ba849686a574a582a5a76565a4a264) = box11070_5_gram11_run0 :=
  box11070_5_gram11_run0_eq

def box11070_5_gram11 : Tree 12 := .close 16 0xba76a785a6857685a865869484a2874276ba849686a574a582a5a76565a4a264
private theorem box11070_5_gram11_checked : box11070_5_gram11.checkToFrom row11070Orientation.signs (fun _ => false) box11070_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box11070_5_gram11_run (by decide +kernel)

private def box11070_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_5_gram10_right.bind (run row11070Orientation.signs 2 0x92a6a964))).map Grid.toRows)
private def box11070_5_gram12_run0 : Option (Grid 12) := box11070_5_gram12_run0Rows.map Grid.ofRows
private theorem box11070_5_gram12_run0_eq : (box11070_5_gram10_right.bind (run row11070Orientation.signs 2 0x92a6a964)) = box11070_5_gram12_run0 := by decide +kernel

private theorem box11070_5_gram12_run : box11070_5_gram10_right.bind (run row11070Orientation.signs 2 0x92a6a964) = box11070_5_gram12_run0 :=
  box11070_5_gram12_run0_eq

private def box11070_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_5_gram12_run0 0 0 4 5 (89116408366095) false).map Grid.toRows)
private def box11070_5_gram12_left : Option (Grid 12) := box11070_5_gram12_leftRows.map Grid.ofRows
private theorem box11070_5_gram12_left_eq : splitChild? row11070Orientation.signs box11070_5_gram12_run0 0 0 4 5 (89116408366095) false = box11070_5_gram12_left := by decide +kernel

private def box11070_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_5_gram12_run0 0 0 4 5 (89116408366095) true).map Grid.toRows)
private def box11070_5_gram12_right : Option (Grid 12) := box11070_5_gram12_rightRows.map Grid.ofRows
private theorem box11070_5_gram12_right_eq : splitChild? row11070Orientation.signs box11070_5_gram12_run0 0 0 4 5 (89116408366095) true = box11070_5_gram12_right := by decide +kernel

private def box11070_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_5_gram12_left.bind (run row11070Orientation.signs 5 0x812082a992a882a5a254))).map Grid.toRows)
private def box11070_5_gram13_run0 : Option (Grid 12) := box11070_5_gram13_run0Rows.map Grid.ofRows
private theorem box11070_5_gram13_run0_eq : (box11070_5_gram12_left.bind (run row11070Orientation.signs 5 0x812082a992a882a5a254)) = box11070_5_gram13_run0 := by decide +kernel

private theorem box11070_5_gram13_run : box11070_5_gram12_left.bind (run row11070Orientation.signs 5 0x812082a992a882a5a254) = box11070_5_gram13_run0 :=
  box11070_5_gram13_run0_eq

def box11070_5_gram13 : Tree 12 := .close 5 0x812082a992a882a5a254
private theorem box11070_5_gram13_checked : box11070_5_gram13.checkToFrom row11070Orientation.signs (fun _ => false) box11070_5_gram12_left = true :=
  Tree.checkToFrom_close_eq box11070_5_gram13_run (by decide +kernel)

private def box11070_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_5_gram12_right.bind (run row11070Orientation.signs 5 0x812082a992a882a5a254))).map Grid.toRows)
private def box11070_5_gram14_run0 : Option (Grid 12) := box11070_5_gram14_run0Rows.map Grid.ofRows
private theorem box11070_5_gram14_run0_eq : (box11070_5_gram12_right.bind (run row11070Orientation.signs 5 0x812082a992a882a5a254)) = box11070_5_gram14_run0 := by decide +kernel

private theorem box11070_5_gram14_run : box11070_5_gram12_right.bind (run row11070Orientation.signs 5 0x812082a992a882a5a254) = box11070_5_gram14_run0 :=
  box11070_5_gram14_run0_eq

def box11070_5_gram14 : Tree 12 := .close 5 0x812082a992a882a5a254
private theorem box11070_5_gram14_checked : box11070_5_gram14.checkToFrom row11070Orientation.signs (fun _ => false) box11070_5_gram12_right = true :=
  Tree.checkToFrom_close_eq box11070_5_gram14_run (by decide +kernel)

def box11070_5_gram12 : Tree 12 := .split 2 0x92a6a964 4 5 (89116408366095) box11070_5_gram13 box11070_5_gram14
private theorem box11070_5_gram12_checked : box11070_5_gram12.checkToFrom row11070Orientation.signs (fun _ => false) box11070_5_gram10_right = true :=
  Tree.checkToFrom_split_eq box11070_5_gram12_run box11070_5_gram12_left_eq box11070_5_gram12_right_eq box11070_5_gram13_checked box11070_5_gram14_checked

def box11070_5_gram10 : Tree 12 := .split 0 0x0 6 10 (-165628955677367) box11070_5_gram11 box11070_5_gram12
private theorem box11070_5_gram10_checked : box11070_5_gram10.checkToFrom row11070Orientation.signs (fun _ => false) box11070_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box11070_5_gram10_run box11070_5_gram10_left_eq box11070_5_gram10_right_eq box11070_5_gram11_checked box11070_5_gram12_checked

def box11070_5_gram2 : Tree 12 := .split 1 0xa264 4 5 (65738790323292) box11070_5_gram3 box11070_5_gram10
private theorem box11070_5_gram2_checked : box11070_5_gram2.checkToFrom row11070Orientation.signs (fun _ => false) box11070_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box11070_5_gram2_run box11070_5_gram2_left_eq box11070_5_gram2_right_eq box11070_5_gram3_checked box11070_5_gram10_checked

private def box11070_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_5_gram1_right.bind (run row11070Orientation.signs 1 0xb4a6))).map Grid.toRows)
private def box11070_5_gram15_run0 : Option (Grid 12) := box11070_5_gram15_run0Rows.map Grid.ofRows
private theorem box11070_5_gram15_run0_eq : (box11070_5_gram1_right.bind (run row11070Orientation.signs 1 0xb4a6)) = box11070_5_gram15_run0 := by decide +kernel

private theorem box11070_5_gram15_run : box11070_5_gram1_right.bind (run row11070Orientation.signs 1 0xb4a6) = box11070_5_gram15_run0 :=
  box11070_5_gram15_run0_eq

private def box11070_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_5_gram15_run0 0 0 4 5 (65738790323292) false).map Grid.toRows)
private def box11070_5_gram15_left : Option (Grid 12) := box11070_5_gram15_leftRows.map Grid.ofRows
private theorem box11070_5_gram15_left_eq : splitChild? row11070Orientation.signs box11070_5_gram15_run0 0 0 4 5 (65738790323292) false = box11070_5_gram15_left := by decide +kernel

private def box11070_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_5_gram15_run0 0 0 4 5 (65738790323292) true).map Grid.toRows)
private def box11070_5_gram15_right : Option (Grid 12) := box11070_5_gram15_rightRows.map Grid.ofRows
private theorem box11070_5_gram15_right_eq : splitChild? row11070Orientation.signs box11070_5_gram15_run0 0 0 4 5 (65738790323292) true = box11070_5_gram15_right := by decide +kernel

private def box11070_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_5_gram15_left.bind (run row11070Orientation.signs 3 0x74a582a5a254))).map Grid.toRows)
private def box11070_5_gram16_run0 : Option (Grid 12) := box11070_5_gram16_run0Rows.map Grid.ofRows
private theorem box11070_5_gram16_run0_eq : (box11070_5_gram15_left.bind (run row11070Orientation.signs 3 0x74a582a5a254)) = box11070_5_gram16_run0 := by decide +kernel

private theorem box11070_5_gram16_run : box11070_5_gram15_left.bind (run row11070Orientation.signs 3 0x74a582a5a254) = box11070_5_gram16_run0 :=
  box11070_5_gram16_run0_eq

private def box11070_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_5_gram16_run0 0 0 6 10 (-84877869871879) false).map Grid.toRows)
private def box11070_5_gram16_left : Option (Grid 12) := box11070_5_gram16_leftRows.map Grid.ofRows
private theorem box11070_5_gram16_left_eq : splitChild? row11070Orientation.signs box11070_5_gram16_run0 0 0 6 10 (-84877869871879) false = box11070_5_gram16_left := by decide +kernel

private def box11070_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_5_gram16_run0 0 0 6 10 (-84877869871879) true).map Grid.toRows)
private def box11070_5_gram16_right : Option (Grid 12) := box11070_5_gram16_rightRows.map Grid.ofRows
private theorem box11070_5_gram16_right_eq : splitChild? row11070Orientation.signs box11070_5_gram16_run0 0 0 6 10 (-84877869871879) true = box11070_5_gram16_right := by decide +kernel

private def box11070_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_5_gram16_left.bind (run row11070Orientation.signs 32 0x65a8a8b6b875b5a487ba86a9a6b8b5a8b486b875a765b5a4a8b9b9a8b5a8b4867685b8758742b5a8b87582548742b8a9b5a865a8b8a6b8968496826586a965a88694b8a984a9a964))).map Grid.toRows)
private def box11070_5_gram17_run0 : Option (Grid 12) := box11070_5_gram17_run0Rows.map Grid.ofRows
private theorem box11070_5_gram17_run0_eq : (box11070_5_gram16_left.bind (run row11070Orientation.signs 32 0x65a8a8b6b875b5a487ba86a9a6b8b5a8b486b875a765b5a4a8b9b9a8b5a8b4867685b8758742b5a8b87582548742b8a9b5a865a8b8a6b8968496826586a965a88694b8a984a9a964)) = box11070_5_gram17_run0 := by decide +kernel

private def box11070_5_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_5_gram17_run0.bind (run row11070Orientation.signs 4 0x65a8a8b6b875b5a4))).map Grid.toRows)
private def box11070_5_gram17_run32 : Option (Grid 12) := box11070_5_gram17_run32Rows.map Grid.ofRows
private theorem box11070_5_gram17_run32_eq : (box11070_5_gram17_run0.bind (run row11070Orientation.signs 4 0x65a8a8b6b875b5a4)) = box11070_5_gram17_run32 := by decide +kernel

private theorem box11070_5_gram17_run : box11070_5_gram16_left.bind (run row11070Orientation.signs 36 0x65a8a8b6b875b5a487ba86a9a6b8b5a8b486b875a765b5a4a8b9b9a8b5a8b4867685b8758742b5a8b87582548742b8a9b5a865a8b8a6b8968496826586a965a88694b8a984a9a964) = box11070_5_gram17_run32 :=
  run_from_eq row11070Orientation.signs 32 4 0x65a8a8b6b875b5a487ba86a9a6b8b5a8b486b875a765b5a4a8b9b9a8b5a8b4867685b8758742b5a8b87582548742b8a9b5a865a8b8a6b8968496826586a965a88694b8a984a9a964 box11070_5_gram17_run0_eq (box11070_5_gram17_run32_eq)

def box11070_5_gram17 : Tree 12 := .close 36 0x65a8a8b6b875b5a487ba86a9a6b8b5a8b486b875a765b5a4a8b9b9a8b5a8b4867685b8758742b5a8b87582548742b8a9b5a865a8b8a6b8968496826586a965a88694b8a984a9a964
private theorem box11070_5_gram17_checked : box11070_5_gram17.checkToFrom row11070Orientation.signs (fun _ => false) box11070_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box11070_5_gram17_run (by decide +kernel)

private def box11070_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_5_gram16_right.bind (run row11070Orientation.signs 25 0xa9b8b875b5a4874254bab5a8b4a68496b8758265b5a48761a6b9b8a9b5a865a8b9a6b8a6b4a681a6b896a6b986a965a4a964))).map Grid.toRows)
private def box11070_5_gram18_run0 : Option (Grid 12) := box11070_5_gram18_run0Rows.map Grid.ofRows
private theorem box11070_5_gram18_run0_eq : (box11070_5_gram16_right.bind (run row11070Orientation.signs 25 0xa9b8b875b5a4874254bab5a8b4a68496b8758265b5a48761a6b9b8a9b5a865a8b9a6b8a6b4a681a6b896a6b986a965a4a964)) = box11070_5_gram18_run0 := by decide +kernel

private theorem box11070_5_gram18_run : box11070_5_gram16_right.bind (run row11070Orientation.signs 25 0xa9b8b875b5a4874254bab5a8b4a68496b8758265b5a48761a6b9b8a9b5a865a8b9a6b8a6b4a681a6b896a6b986a965a4a964) = box11070_5_gram18_run0 :=
  box11070_5_gram18_run0_eq

def box11070_5_gram18 : Tree 12 := .close 25 0xa9b8b875b5a4874254bab5a8b4a68496b8758265b5a48761a6b9b8a9b5a865a8b9a6b8a6b4a681a6b896a6b986a965a4a964
private theorem box11070_5_gram18_checked : box11070_5_gram18.checkToFrom row11070Orientation.signs (fun _ => false) box11070_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box11070_5_gram18_run (by decide +kernel)

def box11070_5_gram16 : Tree 12 := .split 3 0x74a582a5a254 6 10 (-84877869871879) box11070_5_gram17 box11070_5_gram18
private theorem box11070_5_gram16_checked : box11070_5_gram16.checkToFrom row11070Orientation.signs (fun _ => false) box11070_5_gram15_left = true :=
  Tree.checkToFrom_split_eq box11070_5_gram16_run box11070_5_gram16_left_eq box11070_5_gram16_right_eq box11070_5_gram17_checked box11070_5_gram18_checked

private def box11070_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_5_gram15_right.bind (run row11070Orientation.signs 5 0x657474a5a7b5b5a47452))).map Grid.toRows)
private def box11070_5_gram19_run0 : Option (Grid 12) := box11070_5_gram19_run0Rows.map Grid.ofRows
private theorem box11070_5_gram19_run0_eq : (box11070_5_gram15_right.bind (run row11070Orientation.signs 5 0x657474a5a7b5b5a47452)) = box11070_5_gram19_run0 := by decide +kernel

private theorem box11070_5_gram19_run : box11070_5_gram15_right.bind (run row11070Orientation.signs 5 0x657474a5a7b5b5a47452) = box11070_5_gram19_run0 :=
  box11070_5_gram19_run0_eq

private def box11070_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_5_gram19_run0 0 0 6 10 (-84877869871879) false).map Grid.toRows)
private def box11070_5_gram19_left : Option (Grid 12) := box11070_5_gram19_leftRows.map Grid.ofRows
private theorem box11070_5_gram19_left_eq : splitChild? row11070Orientation.signs box11070_5_gram19_run0 0 0 6 10 (-84877869871879) false = box11070_5_gram19_left := by decide +kernel

private def box11070_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_5_gram19_run0 0 0 6 10 (-84877869871879) true).map Grid.toRows)
private def box11070_5_gram19_right : Option (Grid 12) := box11070_5_gram19_rightRows.map Grid.ofRows
private theorem box11070_5_gram19_right_eq : splitChild? row11070Orientation.signs box11070_5_gram19_run0 0 0 6 10 (-84877869871879) true = box11070_5_gram19_right := by decide +kernel

private def box11070_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_5_gram19_left.bind (run row11070Orientation.signs 15 0xb875b5a454bab8a9b5a8b8a6b896876186a986947654b8a984a9b4a6a964))).map Grid.toRows)
private def box11070_5_gram20_run0 : Option (Grid 12) := box11070_5_gram20_run0Rows.map Grid.ofRows
private theorem box11070_5_gram20_run0_eq : (box11070_5_gram19_left.bind (run row11070Orientation.signs 15 0xb875b5a454bab8a9b5a8b8a6b896876186a986947654b8a984a9b4a6a964)) = box11070_5_gram20_run0 := by decide +kernel

private theorem box11070_5_gram20_run : box11070_5_gram19_left.bind (run row11070Orientation.signs 15 0xb875b5a454bab8a9b5a8b8a6b896876186a986947654b8a984a9b4a6a964) = box11070_5_gram20_run0 :=
  box11070_5_gram20_run0_eq

def box11070_5_gram20 : Tree 12 := .close 15 0xb875b5a454bab8a9b5a8b8a6b896876186a986947654b8a984a9b4a6a964
private theorem box11070_5_gram20_checked : box11070_5_gram20.checkToFrom row11070Orientation.signs (fun _ => false) box11070_5_gram19_left = true :=
  Tree.checkToFrom_close_eq box11070_5_gram20_run (by decide +kernel)

private def box11070_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_5_gram19_right.bind (run row11070Orientation.signs 12 0xb598b8a6b8969586b8a5b5a49564a6b986a9b4a665a4a964))).map Grid.toRows)
private def box11070_5_gram21_run0 : Option (Grid 12) := box11070_5_gram21_run0Rows.map Grid.ofRows
private theorem box11070_5_gram21_run0_eq : (box11070_5_gram19_right.bind (run row11070Orientation.signs 12 0xb598b8a6b8969586b8a5b5a49564a6b986a9b4a665a4a964)) = box11070_5_gram21_run0 := by decide +kernel

private theorem box11070_5_gram21_run : box11070_5_gram19_right.bind (run row11070Orientation.signs 12 0xb598b8a6b8969586b8a5b5a49564a6b986a9b4a665a4a964) = box11070_5_gram21_run0 :=
  box11070_5_gram21_run0_eq

def box11070_5_gram21 : Tree 12 := .close 12 0xb598b8a6b8969586b8a5b5a49564a6b986a9b4a665a4a964
private theorem box11070_5_gram21_checked : box11070_5_gram21.checkToFrom row11070Orientation.signs (fun _ => false) box11070_5_gram19_right = true :=
  Tree.checkToFrom_close_eq box11070_5_gram21_run (by decide +kernel)

def box11070_5_gram19 : Tree 12 := .split 5 0x657474a5a7b5b5a47452 6 10 (-84877869871879) box11070_5_gram20 box11070_5_gram21
private theorem box11070_5_gram19_checked : box11070_5_gram19.checkToFrom row11070Orientation.signs (fun _ => false) box11070_5_gram15_right = true :=
  Tree.checkToFrom_split_eq box11070_5_gram19_run box11070_5_gram19_left_eq box11070_5_gram19_right_eq box11070_5_gram20_checked box11070_5_gram21_checked

def box11070_5_gram15 : Tree 12 := .split 1 0xb4a6 4 5 (65738790323292) box11070_5_gram16 box11070_5_gram19
private theorem box11070_5_gram15_checked : box11070_5_gram15.checkToFrom row11070Orientation.signs (fun _ => false) box11070_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box11070_5_gram15_run box11070_5_gram15_left_eq box11070_5_gram15_right_eq box11070_5_gram16_checked box11070_5_gram19_checked

def box11070_5_gram1 : Tree 12 := .split 0 0x0 6 10 (-125253412774623) box11070_5_gram2 box11070_5_gram15
private theorem box11070_5_gram1_checked : box11070_5_gram1.checkToFrom row11070Orientation.signs (fun _ => false) box11070_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box11070_5_gram1_run box11070_5_gram1_left_eq box11070_5_gram1_right_eq box11070_5_gram2_checked box11070_5_gram15_checked

private def box11070_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_5_gram0_right.bind (run row11070Orientation.signs 1 0x42a5))).map Grid.toRows)
private def box11070_5_gram22_run0 : Option (Grid 12) := box11070_5_gram22_run0Rows.map Grid.ofRows
private theorem box11070_5_gram22_run0_eq : (box11070_5_gram0_right.bind (run row11070Orientation.signs 1 0x42a5)) = box11070_5_gram22_run0 := by decide +kernel

private theorem box11070_5_gram22_run : box11070_5_gram0_right.bind (run row11070Orientation.signs 1 0x42a5) = box11070_5_gram22_run0 :=
  box11070_5_gram22_run0_eq

def box11070_5_gram22 : Tree 12 := .close 1 0x42a5
private theorem box11070_5_gram22_checked : box11070_5_gram22.checkToFrom row11070Orientation.signs (fun _ => false) box11070_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box11070_5_gram22_run (by decide +kernel)

def box11070_5_gram0 : Tree 12 := .split 3 0x2140a6b97452 4 5 (112494026408898) box11070_5_gram1 box11070_5_gram22
private theorem box11070_5_gram0_checked : box11070_5_gram0.checkToFrom row11070Orientation.signs (fun _ => false) box11070_5_start = true :=
  Tree.checkToFrom_split_eq box11070_5_gram0_run box11070_5_gram0_left_eq box11070_5_gram0_right_eq box11070_5_gram1_checked box11070_5_gram22_checked

def box11070_5 : CoherenceTree 12 := .box box11070_5_gram0

theorem box11070_5_checked : box11070_5.withAngles row11070Pattern row11070Orientation.signs row11070Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11070Pattern) (s := row11070Orientation.signs) (cuts := row11070Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box11070_5_gram0)
    box11070_5_start_eq box11070_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
