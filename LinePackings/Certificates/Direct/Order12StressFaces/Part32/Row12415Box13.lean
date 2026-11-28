module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12415Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12415Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12415 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12415_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12415Pattern row12415Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box12415_13_start : Option (Grid 12) := box12415_13_startRows.map Grid.ofRows
private theorem box12415_13_start_eq : (some (angleStart row12415Pattern row12415Cuts (208590549928640, 208959985835573))) = box12415_13_start := by decide +kernel

private def box12415_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_13_start.bind (run row12415Orientation.signs 7 0x61a48143a37263724381a2712130))).map Grid.toRows)
private def box12415_13_gram0_run0 : Option (Grid 12) := box12415_13_gram0_run0Rows.map Grid.ofRows
private theorem box12415_13_gram0_run0_eq : (box12415_13_start.bind (run row12415Orientation.signs 7 0x61a48143a37263724381a2712130)) = box12415_13_gram0_run0 := by decide +kernel

private theorem box12415_13_gram0_run : box12415_13_start.bind (run row12415Orientation.signs 7 0x61a48143a37263724381a2712130) = box12415_13_gram0_run0 :=
  box12415_13_gram0_run0_eq

private def box12415_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_13_gram0_run0 0 0 3 5 (-112764449407112) false).map Grid.toRows)
private def box12415_13_gram0_left : Option (Grid 12) := box12415_13_gram0_leftRows.map Grid.ofRows
private theorem box12415_13_gram0_left_eq : splitChild? row12415Orientation.signs box12415_13_gram0_run0 0 0 3 5 (-112764449407112) false = box12415_13_gram0_left := by decide +kernel

private def box12415_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_13_gram0_run0 0 0 3 5 (-112764449407112) true).map Grid.toRows)
private def box12415_13_gram0_right : Option (Grid 12) := box12415_13_gram0_rightRows.map Grid.ofRows
private theorem box12415_13_gram0_right_eq : splitChild? row12415Orientation.signs box12415_13_gram0_run0 0 0 3 5 (-112764449407112) true = box12415_13_gram0_right := by decide +kernel

private def box12415_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_13_gram0_left.bind (run row12415Orientation.signs 9 0x53a7a543a3212130321021a4a2544253a543))).map Grid.toRows)
private def box12415_13_gram1_run0 : Option (Grid 12) := box12415_13_gram1_run0Rows.map Grid.ofRows
private theorem box12415_13_gram1_run0_eq : (box12415_13_gram0_left.bind (run row12415Orientation.signs 9 0x53a7a543a3212130321021a4a2544253a543)) = box12415_13_gram1_run0 := by decide +kernel

private theorem box12415_13_gram1_run : box12415_13_gram0_left.bind (run row12415Orientation.signs 9 0x53a7a543a3212130321021a4a2544253a543) = box12415_13_gram1_run0 :=
  box12415_13_gram1_run0_eq

def box12415_13_gram1 : Tree 12 := .close 9 0x53a7a543a3212130321021a4a2544253a543
private theorem box12415_13_gram1_checked : box12415_13_gram1.checkToFrom row12415Orientation.signs (fun _ => false) box12415_13_gram0_left = true :=
  Tree.checkToFrom_close_eq box12415_13_gram1_run (by decide +kernel)

private def box12415_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_13_gram0_right.bind (run row12415Orientation.signs 18 0xb4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba64b4a9))).map Grid.toRows)
private def box12415_13_gram2_run0 : Option (Grid 12) := box12415_13_gram2_run0Rows.map Grid.ofRows
private theorem box12415_13_gram2_run0_eq : (box12415_13_gram0_right.bind (run row12415Orientation.signs 18 0xb4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba64b4a9)) = box12415_13_gram2_run0 := by decide +kernel

private theorem box12415_13_gram2_run : box12415_13_gram0_right.bind (run row12415Orientation.signs 18 0xb4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba64b4a9) = box12415_13_gram2_run0 :=
  box12415_13_gram2_run0_eq

private def box12415_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_13_gram2_run0 0 0 1 5 (115808682528918) false).map Grid.toRows)
private def box12415_13_gram2_left : Option (Grid 12) := box12415_13_gram2_leftRows.map Grid.ofRows
private theorem box12415_13_gram2_left_eq : splitChild? row12415Orientation.signs box12415_13_gram2_run0 0 0 1 5 (115808682528918) false = box12415_13_gram2_left := by decide +kernel

private def box12415_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_13_gram2_run0 0 0 1 5 (115808682528918) true).map Grid.toRows)
private def box12415_13_gram2_right : Option (Grid 12) := box12415_13_gram2_rightRows.map Grid.ofRows
private theorem box12415_13_gram2_right_eq : splitChild? row12415Orientation.signs box12415_13_gram2_run0 0 0 1 5 (115808682528918) true = box12415_13_gram2_right := by decide +kernel

private def box12415_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_13_gram2_left.bind (run row12415Orientation.signs 9 0x96baba94b4a9ba94ba64b4a9ba94b4a9ba64))).map Grid.toRows)
private def box12415_13_gram3_run0 : Option (Grid 12) := box12415_13_gram3_run0Rows.map Grid.ofRows
private theorem box12415_13_gram3_run0_eq : (box12415_13_gram2_left.bind (run row12415Orientation.signs 9 0x96baba94b4a9ba94ba64b4a9ba94b4a9ba64)) = box12415_13_gram3_run0 := by decide +kernel

private theorem box12415_13_gram3_run : box12415_13_gram2_left.bind (run row12415Orientation.signs 9 0x96baba94b4a9ba94ba64b4a9ba94b4a9ba64) = box12415_13_gram3_run0 :=
  box12415_13_gram3_run0_eq

private def box12415_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_13_gram3_run0 0 0 3 5 (-70223370754720) false).map Grid.toRows)
private def box12415_13_gram3_left : Option (Grid 12) := box12415_13_gram3_leftRows.map Grid.ofRows
private theorem box12415_13_gram3_left_eq : splitChild? row12415Orientation.signs box12415_13_gram3_run0 0 0 3 5 (-70223370754720) false = box12415_13_gram3_left := by decide +kernel

private def box12415_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_13_gram3_run0 0 0 3 5 (-70223370754720) true).map Grid.toRows)
private def box12415_13_gram3_right : Option (Grid 12) := box12415_13_gram3_rightRows.map Grid.ofRows
private theorem box12415_13_gram3_right_eq : splitChild? row12415Orientation.signs box12415_13_gram3_run0 0 0 3 5 (-70223370754720) true = box12415_13_gram3_right := by decide +kernel

private def box12415_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_13_gram3_left.bind (run row12415Orientation.signs 4 0x65a987534253a543))).map Grid.toRows)
private def box12415_13_gram4_run0 : Option (Grid 12) := box12415_13_gram4_run0Rows.map Grid.ofRows
private theorem box12415_13_gram4_run0_eq : (box12415_13_gram3_left.bind (run row12415Orientation.signs 4 0x65a987534253a543)) = box12415_13_gram4_run0 := by decide +kernel

private theorem box12415_13_gram4_run : box12415_13_gram3_left.bind (run row12415Orientation.signs 4 0x65a987534253a543) = box12415_13_gram4_run0 :=
  box12415_13_gram4_run0_eq

private def box12415_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_13_gram4_run0 0 0 1 5 (73746222335493) false).map Grid.toRows)
private def box12415_13_gram4_left : Option (Grid 12) := box12415_13_gram4_leftRows.map Grid.ofRows
private theorem box12415_13_gram4_left_eq : splitChild? row12415Orientation.signs box12415_13_gram4_run0 0 0 1 5 (73746222335493) false = box12415_13_gram4_left := by decide +kernel

private def box12415_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_13_gram4_run0 0 0 1 5 (73746222335493) true).map Grid.toRows)
private def box12415_13_gram4_right : Option (Grid 12) := box12415_13_gram4_rightRows.map Grid.ofRows
private theorem box12415_13_gram4_right_eq : splitChild? row12415Orientation.signs box12415_13_gram4_run0 0 0 1 5 (73746222335493) true = box12415_13_gram4_right := by decide +kernel

private def box12415_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_13_gram4_left.bind (run row12415Orientation.signs 15 0x98b495a44051a5415031403184b943a8a875987595a451a4a154a571a541))).map Grid.toRows)
private def box12415_13_gram5_run0 : Option (Grid 12) := box12415_13_gram5_run0Rows.map Grid.ofRows
private theorem box12415_13_gram5_run0_eq : (box12415_13_gram4_left.bind (run row12415Orientation.signs 15 0x98b495a44051a5415031403184b943a8a875987595a451a4a154a571a541)) = box12415_13_gram5_run0 := by decide +kernel

private theorem box12415_13_gram5_run : box12415_13_gram4_left.bind (run row12415Orientation.signs 15 0x98b495a44051a5415031403184b943a8a875987595a451a4a154a571a541) = box12415_13_gram5_run0 :=
  box12415_13_gram5_run0_eq

private def box12415_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_13_gram5_run0 0 0 3 5 (-91493910080916) false).map Grid.toRows)
private def box12415_13_gram5_left : Option (Grid 12) := box12415_13_gram5_leftRows.map Grid.ofRows
private theorem box12415_13_gram5_left_eq : splitChild? row12415Orientation.signs box12415_13_gram5_run0 0 0 3 5 (-91493910080916) false = box12415_13_gram5_left := by decide +kernel

private def box12415_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_13_gram5_run0 0 0 3 5 (-91493910080916) true).map Grid.toRows)
private def box12415_13_gram5_right : Option (Grid 12) := box12415_13_gram5_rightRows.map Grid.ofRows
private theorem box12415_13_gram5_right_eq : splitChild? row12415Orientation.signs box12415_13_gram5_run0 0 0 3 5 (-91493910080916) true = box12415_13_gram5_right := by decide +kernel

private def box12415_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_13_gram5_left.bind (run row12415Orientation.signs 7 0x84b998a4a89484b9a87598758753))).map Grid.toRows)
private def box12415_13_gram6_run0 : Option (Grid 12) := box12415_13_gram6_run0Rows.map Grid.ofRows
private theorem box12415_13_gram6_run0_eq : (box12415_13_gram5_left.bind (run row12415Orientation.signs 7 0x84b998a4a89484b9a87598758753)) = box12415_13_gram6_run0 := by decide +kernel

private theorem box12415_13_gram6_run : box12415_13_gram5_left.bind (run row12415Orientation.signs 7 0x84b998a4a89484b9a87598758753) = box12415_13_gram6_run0 :=
  box12415_13_gram6_run0_eq

def box12415_13_gram6 : Tree 12 := .close 7 0x84b998a4a89484b9a87598758753
private theorem box12415_13_gram6_checked : box12415_13_gram6.checkToFrom row12415Orientation.signs (fun _ => false) box12415_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box12415_13_gram6_run (by decide +kernel)

private def box12415_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_13_gram5_right.bind (run row12415Orientation.signs 10 0x105350414031431053a7a3514051503140314310))).map Grid.toRows)
private def box12415_13_gram7_run0 : Option (Grid 12) := box12415_13_gram7_run0Rows.map Grid.ofRows
private theorem box12415_13_gram7_run0_eq : (box12415_13_gram5_right.bind (run row12415Orientation.signs 10 0x105350414031431053a7a3514051503140314310)) = box12415_13_gram7_run0 := by decide +kernel

private theorem box12415_13_gram7_run : box12415_13_gram5_right.bind (run row12415Orientation.signs 10 0x105350414031431053a7a3514051503140314310) = box12415_13_gram7_run0 :=
  box12415_13_gram7_run0_eq

def box12415_13_gram7 : Tree 12 := .close 10 0x105350414031431053a7a3514051503140314310
private theorem box12415_13_gram7_checked : box12415_13_gram7.checkToFrom row12415Orientation.signs (fun _ => false) box12415_13_gram5_right = true :=
  Tree.checkToFrom_close_eq box12415_13_gram7_run (by decide +kernel)

def box12415_13_gram5 : Tree 12 := .split 15 0x98b495a44051a5415031403184b943a8a875987595a451a4a154a571a541 3 5 (-91493910080916) box12415_13_gram6 box12415_13_gram7
private theorem box12415_13_gram5_checked : box12415_13_gram5.checkToFrom row12415Orientation.signs (fun _ => false) box12415_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box12415_13_gram5_run box12415_13_gram5_left_eq box12415_13_gram5_right_eq box12415_13_gram6_checked box12415_13_gram7_checked

private def box12415_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_13_gram4_right.bind (run row12415Orientation.signs 5 0x21303210213032102153))).map Grid.toRows)
private def box12415_13_gram8_run0 : Option (Grid 12) := box12415_13_gram8_run0Rows.map Grid.ofRows
private theorem box12415_13_gram8_run0_eq : (box12415_13_gram4_right.bind (run row12415Orientation.signs 5 0x21303210213032102153)) = box12415_13_gram8_run0 := by decide +kernel

private theorem box12415_13_gram8_run : box12415_13_gram4_right.bind (run row12415Orientation.signs 5 0x21303210213032102153) = box12415_13_gram8_run0 :=
  box12415_13_gram8_run0_eq

private def box12415_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_13_gram8_run0 0 0 3 5 (-91493910080916) false).map Grid.toRows)
private def box12415_13_gram8_left : Option (Grid 12) := box12415_13_gram8_leftRows.map Grid.ofRows
private theorem box12415_13_gram8_left_eq : splitChild? row12415Orientation.signs box12415_13_gram8_run0 0 0 3 5 (-91493910080916) false = box12415_13_gram8_left := by decide +kernel

private def box12415_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_13_gram8_run0 0 0 3 5 (-91493910080916) true).map Grid.toRows)
private def box12415_13_gram8_right : Option (Grid 12) := box12415_13_gram8_rightRows.map Grid.ofRows
private theorem box12415_13_gram8_right_eq : splitChild? row12415Orientation.signs box12415_13_gram8_run0 0 0 3 5 (-91493910080916) true = box12415_13_gram8_right := by decide +kernel

private def box12415_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_13_gram8_left.bind (run row12415Orientation.signs 32 0x81a78197a187a8b698b67186917681767685a875987586b495a4ba94ba848673a5438143637261726532713276a1a571a8619641a32184b9b4a996b87285987598b486b463b495a4ba84b384b36486738273a54363726172713276a1a871a571a861a261a321432181702130321084b97285987586b463b495a491a4b384a1548273a5438143617271325132703276a17081a571a26142517621a321432121306120321072858475827382538643814374327132513242516051a241503165216321432150218170213061203210728563b4b384827382535132425160515031652143215021213032107285915482536152513270328271425121303210a875875342532153))).map Grid.toRows)
private def box12415_13_gram9_run0 : Option (Grid 12) := box12415_13_gram9_run0Rows.map Grid.ofRows
private theorem box12415_13_gram9_run0_eq : (box12415_13_gram8_left.bind (run row12415Orientation.signs 32 0x81a78197a187a8b698b67186917681767685a875987586b495a4ba94ba848673a5438143637261726532713276a1a571a8619641a32184b9b4a996b87285987598b486b463b495a4ba84b384b36486738273a54363726172713276a1a871a571a861a261a321432181702130321084b97285987586b463b495a491a4b384a1548273a5438143617271325132703276a17081a571a26142517621a321432121306120321072858475827382538643814374327132513242516051a241503165216321432150218170213061203210728563b4b384827382535132425160515031652143215021213032107285915482536152513270328271425121303210a875875342532153)) = box12415_13_gram9_run0 := by decide +kernel

private def box12415_13_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_13_gram9_run0.bind (run row12415Orientation.signs 32 0x81a78197a187a8b698b67186917681767685a875987586b495a4ba94ba848673a5438143637261726532713276a1a571a8619641a32184b9b4a996b87285987598b486b463b495a4ba84b384b36486738273a54363726172713276a1a871a571a861a261a321432181702130321084b97285987586b463b495a491a4b384a1548273a5438143617271325132703276a17081a571a26142517621a321432121306120321072858475827382538643814374327132513242516051a24150316521632143215021))).map Grid.toRows)
private def box12415_13_gram9_run32 : Option (Grid 12) := box12415_13_gram9_run32Rows.map Grid.ofRows
private theorem box12415_13_gram9_run32_eq : (box12415_13_gram9_run0.bind (run row12415Orientation.signs 32 0x81a78197a187a8b698b67186917681767685a875987586b495a4ba94ba848673a5438143637261726532713276a1a571a8619641a32184b9b4a996b87285987598b486b463b495a4ba84b384b36486738273a54363726172713276a1a871a571a861a261a321432181702130321084b97285987586b463b495a491a4b384a1548273a5438143617271325132703276a17081a571a26142517621a321432121306120321072858475827382538643814374327132513242516051a24150316521632143215021)) = box12415_13_gram9_run32 := by decide +kernel

private def box12415_13_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_13_gram9_run32.bind (run row12415Orientation.signs 32 0x81a78197a187a8b698b67186917681767685a875987586b495a4ba94ba848673a5438143637261726532713276a1a571a8619641a32184b9b4a996b87285987598b486b463b495a4ba84b384b36486738273a54363726172713276a1a871a571a861a261a321432181702130321084b97285987586b463b495a491a4b384a1548273a5438143))).map Grid.toRows)
private def box12415_13_gram9_run64 : Option (Grid 12) := box12415_13_gram9_run64Rows.map Grid.ofRows
private theorem box12415_13_gram9_run64_eq : (box12415_13_gram9_run32.bind (run row12415Orientation.signs 32 0x81a78197a187a8b698b67186917681767685a875987586b495a4ba94ba848673a5438143637261726532713276a1a571a8619641a32184b9b4a996b87285987598b486b463b495a4ba84b384b36486738273a54363726172713276a1a871a571a861a261a321432181702130321084b97285987586b463b495a491a4b384a1548273a5438143)) = box12415_13_gram9_run64 := by decide +kernel

private def box12415_13_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_13_gram9_run64.bind (run row12415Orientation.signs 32 0x81a78197a187a8b698b67186917681767685a875987586b495a4ba94ba848673a5438143637261726532713276a1a571a8619641a32184b9b4a996b87285987598b486b463b4))).map Grid.toRows)
private def box12415_13_gram9_run96 : Option (Grid 12) := box12415_13_gram9_run96Rows.map Grid.ofRows
private theorem box12415_13_gram9_run96_eq : (box12415_13_gram9_run64.bind (run row12415Orientation.signs 32 0x81a78197a187a8b698b67186917681767685a875987586b495a4ba94ba848673a5438143637261726532713276a1a571a8619641a32184b9b4a996b87285987598b486b463b4)) = box12415_13_gram9_run96 := by decide +kernel

private def box12415_13_gram9_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_13_gram9_run96.bind (run row12415Orientation.signs 3 0x81a78197a187))).map Grid.toRows)
private def box12415_13_gram9_run128 : Option (Grid 12) := box12415_13_gram9_run128Rows.map Grid.ofRows
private theorem box12415_13_gram9_run128_eq : (box12415_13_gram9_run96.bind (run row12415Orientation.signs 3 0x81a78197a187)) = box12415_13_gram9_run128 := by decide +kernel

private theorem box12415_13_gram9_run : box12415_13_gram8_left.bind (run row12415Orientation.signs 131 0x81a78197a187a8b698b67186917681767685a875987586b495a4ba94ba848673a5438143637261726532713276a1a571a8619641a32184b9b4a996b87285987598b486b463b495a4ba84b384b36486738273a54363726172713276a1a871a571a861a261a321432181702130321084b97285987586b463b495a491a4b384a1548273a5438143617271325132703276a17081a571a26142517621a321432121306120321072858475827382538643814374327132513242516051a241503165216321432150218170213061203210728563b4b384827382535132425160515031652143215021213032107285915482536152513270328271425121303210a875875342532153) = box12415_13_gram9_run128 :=
  run_from_eq row12415Orientation.signs 32 99 0x81a78197a187a8b698b67186917681767685a875987586b495a4ba94ba848673a5438143637261726532713276a1a571a8619641a32184b9b4a996b87285987598b486b463b495a4ba84b384b36486738273a54363726172713276a1a871a571a861a261a321432181702130321084b97285987586b463b495a491a4b384a1548273a5438143617271325132703276a17081a571a26142517621a321432121306120321072858475827382538643814374327132513242516051a241503165216321432150218170213061203210728563b4b384827382535132425160515031652143215021213032107285915482536152513270328271425121303210a875875342532153 box12415_13_gram9_run0_eq (run_from_eq row12415Orientation.signs 32 67 0x81a78197a187a8b698b67186917681767685a875987586b495a4ba94ba848673a5438143637261726532713276a1a571a8619641a32184b9b4a996b87285987598b486b463b495a4ba84b384b36486738273a54363726172713276a1a871a571a861a261a321432181702130321084b97285987586b463b495a491a4b384a1548273a5438143617271325132703276a17081a571a26142517621a321432121306120321072858475827382538643814374327132513242516051a24150316521632143215021 box12415_13_gram9_run32_eq (run_from_eq row12415Orientation.signs 32 35 0x81a78197a187a8b698b67186917681767685a875987586b495a4ba94ba848673a5438143637261726532713276a1a571a8619641a32184b9b4a996b87285987598b486b463b495a4ba84b384b36486738273a54363726172713276a1a871a571a861a261a321432181702130321084b97285987586b463b495a491a4b384a1548273a5438143 box12415_13_gram9_run64_eq (run_from_eq row12415Orientation.signs 32 3 0x81a78197a187a8b698b67186917681767685a875987586b495a4ba94ba848673a5438143637261726532713276a1a571a8619641a32184b9b4a996b87285987598b486b463b4 box12415_13_gram9_run96_eq (box12415_13_gram9_run128_eq))))

def box12415_13_gram9 : Tree 12 := .close 131 0x81a78197a187a8b698b67186917681767685a875987586b495a4ba94ba848673a5438143637261726532713276a1a571a8619641a32184b9b4a996b87285987598b486b463b495a4ba84b384b36486738273a54363726172713276a1a871a571a861a261a321432181702130321084b97285987586b463b495a491a4b384a1548273a5438143617271325132703276a17081a571a26142517621a321432121306120321072858475827382538643814374327132513242516051a241503165216321432150218170213061203210728563b4b384827382535132425160515031652143215021213032107285915482536152513270328271425121303210a875875342532153
private theorem box12415_13_gram9_checked : box12415_13_gram9.checkToFrom row12415Orientation.signs (fun _ => false) box12415_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box12415_13_gram9_run (by decide +kernel)

private theorem box12415_13_gram10_run : box12415_13_gram8_right.bind (run row12415Orientation.signs 0 0x0) = box12415_13_gram8_right :=
  run_from_zero row12415Orientation.signs 0 box12415_13_gram8_right

private def box12415_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_13_gram8_right 0 0 1 5 (94777452432205) false).map Grid.toRows)
private def box12415_13_gram10_left : Option (Grid 12) := box12415_13_gram10_leftRows.map Grid.ofRows
private theorem box12415_13_gram10_left_eq : splitChild? row12415Orientation.signs box12415_13_gram8_right 0 0 1 5 (94777452432205) false = box12415_13_gram10_left := by decide +kernel

private def box12415_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_13_gram8_right 0 0 1 5 (94777452432205) true).map Grid.toRows)
private def box12415_13_gram10_right : Option (Grid 12) := box12415_13_gram10_rightRows.map Grid.ofRows
private theorem box12415_13_gram10_right_eq : splitChild? row12415Orientation.signs box12415_13_gram8_right 0 0 1 5 (94777452432205) true = box12415_13_gram10_right := by decide +kernel

private def box12415_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_13_gram10_left.bind (run row12415Orientation.signs 7 0x749595a4a57171534051a5415031))).map Grid.toRows)
private def box12415_13_gram11_run0 : Option (Grid 12) := box12415_13_gram11_run0Rows.map Grid.ofRows
private theorem box12415_13_gram11_run0_eq : (box12415_13_gram10_left.bind (run row12415Orientation.signs 7 0x749595a4a57171534051a5415031)) = box12415_13_gram11_run0 := by decide +kernel

private theorem box12415_13_gram11_run : box12415_13_gram10_left.bind (run row12415Orientation.signs 7 0x749595a4a57171534051a5415031) = box12415_13_gram11_run0 :=
  box12415_13_gram11_run0_eq

private def box12415_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_13_gram11_run0 0 0 3 5 (-80858640417818) false).map Grid.toRows)
private def box12415_13_gram11_left : Option (Grid 12) := box12415_13_gram11_leftRows.map Grid.ofRows
private theorem box12415_13_gram11_left_eq : splitChild? row12415Orientation.signs box12415_13_gram11_run0 0 0 3 5 (-80858640417818) false = box12415_13_gram11_left := by decide +kernel

private def box12415_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_13_gram11_run0 0 0 3 5 (-80858640417818) true).map Grid.toRows)
private def box12415_13_gram11_right : Option (Grid 12) := box12415_13_gram11_rightRows.map Grid.ofRows
private theorem box12415_13_gram11_right_eq : splitChild? row12415Orientation.signs box12415_13_gram11_run0 0 0 3 5 (-80858640417818) true = box12415_13_gram11_right := by decide +kernel

private def box12415_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_13_gram11_left.bind (run row12415Orientation.signs 31 0x4321213032107285a87586b47183825342512130321084b9987595a4a5412130321086b9987598b495a4a1548153a5718271817587537153215381434310))).map Grid.toRows)
private def box12415_13_gram12_run0 : Option (Grid 12) := box12415_13_gram12_run0Rows.map Grid.ofRows
private theorem box12415_13_gram12_run0_eq : (box12415_13_gram11_left.bind (run row12415Orientation.signs 31 0x4321213032107285a87586b47183825342512130321084b9987595a4a5412130321086b9987598b495a4a1548153a5718271817587537153215381434310)) = box12415_13_gram12_run0 := by decide +kernel

private theorem box12415_13_gram12_run : box12415_13_gram11_left.bind (run row12415Orientation.signs 31 0x4321213032107285a87586b47183825342512130321084b9987595a4a5412130321086b9987598b495a4a1548153a5718271817587537153215381434310) = box12415_13_gram12_run0 :=
  box12415_13_gram12_run0_eq

private def box12415_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_13_gram12_run0 0 0 1 5 (84261837383849) false).map Grid.toRows)
private def box12415_13_gram12_left : Option (Grid 12) := box12415_13_gram12_leftRows.map Grid.ofRows
private theorem box12415_13_gram12_left_eq : splitChild? row12415Orientation.signs box12415_13_gram12_run0 0 0 1 5 (84261837383849) false = box12415_13_gram12_left := by decide +kernel

private def box12415_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_13_gram12_run0 0 0 1 5 (84261837383849) true).map Grid.toRows)
private def box12415_13_gram12_right : Option (Grid 12) := box12415_13_gram12_rightRows.map Grid.ofRows
private theorem box12415_13_gram12_right_eq : splitChild? row12415Orientation.signs box12415_13_gram12_run0 0 0 1 5 (84261837383849) true = box12415_13_gram12_right := by decide +kernel

private def box12415_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_13_gram12_left.bind (run row12415Orientation.signs 25 0x32a6a37563b4b3846384a571a271a351a54184b9b4a9987597a495a4ba84a154718374538153a8438143a571a3514351a541))).map Grid.toRows)
private def box12415_13_gram13_run0 : Option (Grid 12) := box12415_13_gram13_run0Rows.map Grid.ofRows
private theorem box12415_13_gram13_run0_eq : (box12415_13_gram12_left.bind (run row12415Orientation.signs 25 0x32a6a37563b4b3846384a571a271a351a54184b9b4a9987597a495a4ba84a154718374538153a8438143a571a3514351a541)) = box12415_13_gram13_run0 := by decide +kernel

private theorem box12415_13_gram13_run : box12415_13_gram12_left.bind (run row12415Orientation.signs 25 0x32a6a37563b4b3846384a571a271a351a54184b9b4a9987597a495a4ba84a154718374538153a8438143a571a3514351a541) = box12415_13_gram13_run0 :=
  box12415_13_gram13_run0_eq

def box12415_13_gram13 : Tree 12 := .close 25 0x32a6a37563b4b3846384a571a271a351a54184b9b4a9987597a495a4ba84a154718374538153a8438143a571a3514351a541
private theorem box12415_13_gram13_checked : box12415_13_gram13.checkToFrom row12415Orientation.signs (fun _ => false) box12415_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box12415_13_gram13_run (by decide +kernel)

private def box12415_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_13_gram12_right.bind (run row12415Orientation.signs 32 0x7386768586b463b4b384b364867363726532643276a1425176212130321084b9b4a97285987597a495a4ba8482536372617276a1a871a571a861213061203210847563b4b3846084745381537153215343514051a541))).map Grid.toRows)
private def box12415_13_gram14_run0 : Option (Grid 12) := box12415_13_gram14_run0Rows.map Grid.ofRows
private theorem box12415_13_gram14_run0_eq : (box12415_13_gram12_right.bind (run row12415Orientation.signs 32 0x7386768586b463b4b384b364867363726532643276a1425176212130321084b9b4a97285987597a495a4ba8482536372617276a1a871a571a861213061203210847563b4b3846084745381537153215343514051a541)) = box12415_13_gram14_run0 := by decide +kernel

private def box12415_13_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_13_gram14_run0.bind (run row12415Orientation.signs 11 0x7386768586b463b4b384b364867363726532643276a1))).map Grid.toRows)
private def box12415_13_gram14_run32 : Option (Grid 12) := box12415_13_gram14_run32Rows.map Grid.ofRows
private theorem box12415_13_gram14_run32_eq : (box12415_13_gram14_run0.bind (run row12415Orientation.signs 11 0x7386768586b463b4b384b364867363726532643276a1)) = box12415_13_gram14_run32 := by decide +kernel

private theorem box12415_13_gram14_run : box12415_13_gram12_right.bind (run row12415Orientation.signs 43 0x7386768586b463b4b384b364867363726532643276a1425176212130321084b9b4a97285987597a495a4ba8482536372617276a1a871a571a861213061203210847563b4b3846084745381537153215343514051a541) = box12415_13_gram14_run32 :=
  run_from_eq row12415Orientation.signs 32 11 0x7386768586b463b4b384b364867363726532643276a1425176212130321084b9b4a97285987597a495a4ba8482536372617276a1a871a571a861213061203210847563b4b3846084745381537153215343514051a541 box12415_13_gram14_run0_eq (box12415_13_gram14_run32_eq)

def box12415_13_gram14 : Tree 12 := .close 43 0x7386768586b463b4b384b364867363726532643276a1425176212130321084b9b4a97285987597a495a4ba8482536372617276a1a871a571a861213061203210847563b4b3846084745381537153215343514051a541
private theorem box12415_13_gram14_checked : box12415_13_gram14.checkToFrom row12415Orientation.signs (fun _ => false) box12415_13_gram12_right = true :=
  Tree.checkToFrom_close_eq box12415_13_gram14_run (by decide +kernel)

def box12415_13_gram12 : Tree 12 := .split 31 0x4321213032107285a87586b47183825342512130321084b9987595a4a5412130321086b9987598b495a4a1548153a5718271817587537153215381434310 1 5 (84261837383849) box12415_13_gram13 box12415_13_gram14
private theorem box12415_13_gram12_checked : box12415_13_gram12.checkToFrom row12415Orientation.signs (fun _ => false) box12415_13_gram11_left = true :=
  Tree.checkToFrom_split_eq box12415_13_gram12_run box12415_13_gram12_left_eq box12415_13_gram12_right_eq box12415_13_gram13_checked box12415_13_gram14_checked

private def box12415_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_13_gram11_right.bind (run row12415Orientation.signs 32 0xa587a8b4ba94b4a9ba94ba84a8b984b9b4a9a875987598b495a4ba94ba84a871a541b4a9ba84a154a871a571a8758475a1547183745381538143a571435143108175875371534051503140314310))).map Grid.toRows)
private def box12415_13_gram15_run0 : Option (Grid 12) := box12415_13_gram15_run0Rows.map Grid.ofRows
private theorem box12415_13_gram15_run0_eq : (box12415_13_gram11_right.bind (run row12415Orientation.signs 32 0xa587a8b4ba94b4a9ba94ba84a8b984b9b4a9a875987598b495a4ba94ba84a871a541b4a9ba84a154a871a571a8758475a1547183745381538143a571435143108175875371534051503140314310)) = box12415_13_gram15_run0 := by decide +kernel

private def box12415_13_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_13_gram15_run0.bind (run row12415Orientation.signs 7 0xa587a8b4ba94b4a9ba94ba84a8b9))).map Grid.toRows)
private def box12415_13_gram15_run32 : Option (Grid 12) := box12415_13_gram15_run32Rows.map Grid.ofRows
private theorem box12415_13_gram15_run32_eq : (box12415_13_gram15_run0.bind (run row12415Orientation.signs 7 0xa587a8b4ba94b4a9ba94ba84a8b9)) = box12415_13_gram15_run32 := by decide +kernel

private theorem box12415_13_gram15_run : box12415_13_gram11_right.bind (run row12415Orientation.signs 39 0xa587a8b4ba94b4a9ba94ba84a8b984b9b4a9a875987598b495a4ba94ba84a871a541b4a9ba84a154a871a571a8758475a1547183745381538143a571435143108175875371534051503140314310) = box12415_13_gram15_run32 :=
  run_from_eq row12415Orientation.signs 32 7 0xa587a8b4ba94b4a9ba94ba84a8b984b9b4a9a875987598b495a4ba94ba84a871a541b4a9ba84a154a871a571a8758475a1547183745381538143a571435143108175875371534051503140314310 box12415_13_gram15_run0_eq (box12415_13_gram15_run32_eq)

def box12415_13_gram15 : Tree 12 := .close 39 0xa587a8b4ba94b4a9ba94ba84a8b984b9b4a9a875987598b495a4ba94ba84a871a541b4a9ba84a154a871a571a8758475a1547183745381538143a571435143108175875371534051503140314310
private theorem box12415_13_gram15_checked : box12415_13_gram15.checkToFrom row12415Orientation.signs (fun _ => false) box12415_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box12415_13_gram15_run (by decide +kernel)

def box12415_13_gram11 : Tree 12 := .split 7 0x749595a4a57171534051a5415031 3 5 (-80858640417818) box12415_13_gram12 box12415_13_gram15
private theorem box12415_13_gram11_checked : box12415_13_gram11.checkToFrom row12415Orientation.signs (fun _ => false) box12415_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box12415_13_gram11_run box12415_13_gram11_left_eq box12415_13_gram11_right_eq box12415_13_gram12_checked box12415_13_gram15_checked

private def box12415_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_13_gram10_right.bind (run row12415Orientation.signs 32 0x917276a192b663427132a2616351425196414321213061203210728560842130321082538043917271322130321092b67285847586b44251213032106521402121303210745382538643b24374326321432121306120321063b4b3848271425160514031432150212130321081532153615242515031))).map Grid.toRows)
private def box12415_13_gram16_run0 : Option (Grid 12) := box12415_13_gram16_run0Rows.map Grid.ofRows
private theorem box12415_13_gram16_run0_eq : (box12415_13_gram10_right.bind (run row12415Orientation.signs 32 0x917276a192b663427132a2616351425196414321213061203210728560842130321082538043917271322130321092b67285847586b44251213032106521402121303210745382538643b24374326321432121306120321063b4b3848271425160514031432150212130321081532153615242515031)) = box12415_13_gram16_run0 := by decide +kernel

private def box12415_13_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_13_gram16_run0.bind (run row12415Orientation.signs 27 0x917276a192b663427132a2616351425196414321213061203210728560842130321082538043917271322130321092b67285847586b4))).map Grid.toRows)
private def box12415_13_gram16_run32 : Option (Grid 12) := box12415_13_gram16_run32Rows.map Grid.ofRows
private theorem box12415_13_gram16_run32_eq : (box12415_13_gram16_run0.bind (run row12415Orientation.signs 27 0x917276a192b663427132a2616351425196414321213061203210728560842130321082538043917271322130321092b67285847586b4)) = box12415_13_gram16_run32 := by decide +kernel

private theorem box12415_13_gram16_run : box12415_13_gram10_right.bind (run row12415Orientation.signs 59 0x917276a192b663427132a2616351425196414321213061203210728560842130321082538043917271322130321092b67285847586b44251213032106521402121303210745382538643b24374326321432121306120321063b4b3848271425160514031432150212130321081532153615242515031) = box12415_13_gram16_run32 :=
  run_from_eq row12415Orientation.signs 32 27 0x917276a192b663427132a2616351425196414321213061203210728560842130321082538043917271322130321092b67285847586b44251213032106521402121303210745382538643b24374326321432121306120321063b4b3848271425160514031432150212130321081532153615242515031 box12415_13_gram16_run0_eq (box12415_13_gram16_run32_eq)

private def box12415_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_13_gram16_run32 0 0 3 5 (-80858640417818) false).map Grid.toRows)
private def box12415_13_gram16_left : Option (Grid 12) := box12415_13_gram16_leftRows.map Grid.ofRows
private theorem box12415_13_gram16_left_eq : splitChild? row12415Orientation.signs box12415_13_gram16_run32 0 0 3 5 (-80858640417818) false = box12415_13_gram16_left := by decide +kernel

private def box12415_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_13_gram16_run32 0 0 3 5 (-80858640417818) true).map Grid.toRows)
private def box12415_13_gram16_right : Option (Grid 12) := box12415_13_gram16_rightRows.map Grid.ofRows
private theorem box12415_13_gram16_right_eq : splitChild? row12415Orientation.signs box12415_13_gram16_run32 0 0 3 5 (-80858640417818) true = box12415_13_gram16_right := by decide +kernel

private def box12415_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_13_gram16_left.bind (run row12415Orientation.signs 32 0x6421612064a996b898b6987586b497a496a495a421548673426376537453a543a3726372634261426532643276a1a26163514251a32143212130612032107285847561548753745382534253215365326351))).map Grid.toRows)
private def box12415_13_gram17_run0 : Option (Grid 12) := box12415_13_gram17_run0Rows.map Grid.ofRows
private theorem box12415_13_gram17_run0_eq : (box12415_13_gram16_left.bind (run row12415Orientation.signs 32 0x6421612064a996b898b6987586b497a496a495a421548673426376537453a543a3726372634261426532643276a1a26163514251a32143212130612032107285847561548753745382534253215365326351)) = box12415_13_gram17_run0 := by decide +kernel

private def box12415_13_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_13_gram17_run0.bind (run row12415Orientation.signs 9 0x6421612064a996b898b6987586b497a496a4))).map Grid.toRows)
private def box12415_13_gram17_run32 : Option (Grid 12) := box12415_13_gram17_run32Rows.map Grid.ofRows
private theorem box12415_13_gram17_run32_eq : (box12415_13_gram17_run0.bind (run row12415Orientation.signs 9 0x6421612064a996b898b6987586b497a496a4)) = box12415_13_gram17_run32 := by decide +kernel

private theorem box12415_13_gram17_run : box12415_13_gram16_left.bind (run row12415Orientation.signs 41 0x6421612064a996b898b6987586b497a496a495a421548673426376537453a543a3726372634261426532643276a1a26163514251a32143212130612032107285847561548753745382534253215365326351) = box12415_13_gram17_run32 :=
  run_from_eq row12415Orientation.signs 32 9 0x6421612064a996b898b6987586b497a496a495a421548673426376537453a543a3726372634261426532643276a1a26163514251a32143212130612032107285847561548753745382534253215365326351 box12415_13_gram17_run0_eq (box12415_13_gram17_run32_eq)

def box12415_13_gram17 : Tree 12 := .close 41 0x6421612064a996b898b6987586b497a496a495a421548673426376537453a543a3726372634261426532643276a1a26163514251a32143212130612032107285847561548753745382534253215365326351
private theorem box12415_13_gram17_checked : box12415_13_gram17.checkToFrom row12415Orientation.signs (fun _ => false) box12415_13_gram16_left = true :=
  Tree.checkToFrom_close_eq box12415_13_gram17_run (by decide +kernel)

private def box12415_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_13_gram16_right.bind (run row12415Orientation.signs 32 0xb4a9ba94ba84b384a871b4a9ba94a194ba849172a871b4a992b6ba94a194ba849172a8719651b4a992b695a4ba94a194ba846154a543b24391726532a8719651a3216321b4a992b695a4ba94a194ba846154a54391726532a871a2619651a3216321b4a992b6ba94a194ba84b384615491726532a871a26196516321b4a992b695a4ba94a194ba84615491726532a871a571a86196516321b4a992b686b4ba94a194ba64615491726532965163218170b4a992b6ba94ba646154917265326432708196518170b4a992b695a4615463729172653276a17081a871a5719651817092b67153637291727132703270819651728584756154b78387537453825381536532))).map Grid.toRows)
private def box12415_13_gram18_run0 : Option (Grid 12) := box12415_13_gram18_run0Rows.map Grid.ofRows
private theorem box12415_13_gram18_run0_eq : (box12415_13_gram16_right.bind (run row12415Orientation.signs 32 0xb4a9ba94ba84b384a871b4a9ba94a194ba849172a871b4a992b6ba94a194ba849172a8719651b4a992b695a4ba94a194ba846154a543b24391726532a8719651a3216321b4a992b695a4ba94a194ba846154a54391726532a871a2619651a3216321b4a992b6ba94a194ba84b384615491726532a871a26196516321b4a992b695a4ba94a194ba84615491726532a871a571a86196516321b4a992b686b4ba94a194ba64615491726532965163218170b4a992b6ba94ba646154917265326432708196518170b4a992b695a4615463729172653276a17081a871a5719651817092b67153637291727132703270819651728584756154b78387537453825381536532)) = box12415_13_gram18_run0 := by decide +kernel

private def box12415_13_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_13_gram18_run0.bind (run row12415Orientation.signs 32 0xb4a9ba94ba84b384a871b4a9ba94a194ba849172a871b4a992b6ba94a194ba849172a8719651b4a992b695a4ba94a194ba846154a543b24391726532a8719651a3216321b4a992b695a4ba94a194ba846154a54391726532a871a2619651a3216321b4a992b6ba94a194ba84b384615491726532a871a26196516321b4a992b695a4ba94a194ba84615491726532a871a571a86196516321b4a992b686b4ba94a194ba64615491726532965163218170b4a992b6ba94ba6461549172653264327081))).map Grid.toRows)
private def box12415_13_gram18_run32 : Option (Grid 12) := box12415_13_gram18_run32Rows.map Grid.ofRows
private theorem box12415_13_gram18_run32_eq : (box12415_13_gram18_run0.bind (run row12415Orientation.signs 32 0xb4a9ba94ba84b384a871b4a9ba94a194ba849172a871b4a992b6ba94a194ba849172a8719651b4a992b695a4ba94a194ba846154a543b24391726532a8719651a3216321b4a992b695a4ba94a194ba846154a54391726532a871a2619651a3216321b4a992b6ba94a194ba84b384615491726532a871a26196516321b4a992b695a4ba94a194ba84615491726532a871a571a86196516321b4a992b686b4ba94a194ba64615491726532965163218170b4a992b6ba94ba6461549172653264327081)) = box12415_13_gram18_run32 := by decide +kernel

private def box12415_13_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_13_gram18_run32.bind (run row12415Orientation.signs 32 0xb4a9ba94ba84b384a871b4a9ba94a194ba849172a871b4a992b6ba94a194ba849172a8719651b4a992b695a4ba94a194ba846154a543b24391726532a8719651a3216321b4a992b695a4ba94a194ba846154a54391726532a871a2619651a3216321b4a992b6ba94a194ba84b384615491726532a871a26196516321b4a992b695a4))).map Grid.toRows)
private def box12415_13_gram18_run64 : Option (Grid 12) := box12415_13_gram18_run64Rows.map Grid.ofRows
private theorem box12415_13_gram18_run64_eq : (box12415_13_gram18_run32.bind (run row12415Orientation.signs 32 0xb4a9ba94ba84b384a871b4a9ba94a194ba849172a871b4a992b6ba94a194ba849172a8719651b4a992b695a4ba94a194ba846154a543b24391726532a8719651a3216321b4a992b695a4ba94a194ba846154a54391726532a871a2619651a3216321b4a992b6ba94a194ba84b384615491726532a871a26196516321b4a992b695a4)) = box12415_13_gram18_run64 := by decide +kernel

private def box12415_13_gram18_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_13_gram18_run64.bind (run row12415Orientation.signs 32 0xb4a9ba94ba84b384a871b4a9ba94a194ba849172a871b4a992b6ba94a194ba849172a8719651b4a992b695a4ba94a194ba846154a543b24391726532a8719651a321))).map Grid.toRows)
private def box12415_13_gram18_run96 : Option (Grid 12) := box12415_13_gram18_run96Rows.map Grid.ofRows
private theorem box12415_13_gram18_run96_eq : (box12415_13_gram18_run64.bind (run row12415Orientation.signs 32 0xb4a9ba94ba84b384a871b4a9ba94a194ba849172a871b4a992b6ba94a194ba849172a8719651b4a992b695a4ba94a194ba846154a543b24391726532a8719651a321)) = box12415_13_gram18_run96 := by decide +kernel

private def box12415_13_gram18_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_13_gram18_run96.bind (run row12415Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12415_13_gram18_run128 : Option (Grid 12) := box12415_13_gram18_run128Rows.map Grid.ofRows
private theorem box12415_13_gram18_run128_eq : (box12415_13_gram18_run96.bind (run row12415Orientation.signs 1 0xb4a9)) = box12415_13_gram18_run128 := by decide +kernel

private theorem box12415_13_gram18_run : box12415_13_gram16_right.bind (run row12415Orientation.signs 129 0xb4a9ba94ba84b384a871b4a9ba94a194ba849172a871b4a992b6ba94a194ba849172a8719651b4a992b695a4ba94a194ba846154a543b24391726532a8719651a3216321b4a992b695a4ba94a194ba846154a54391726532a871a2619651a3216321b4a992b6ba94a194ba84b384615491726532a871a26196516321b4a992b695a4ba94a194ba84615491726532a871a571a86196516321b4a992b686b4ba94a194ba64615491726532965163218170b4a992b6ba94ba646154917265326432708196518170b4a992b695a4615463729172653276a17081a871a5719651817092b67153637291727132703270819651728584756154b78387537453825381536532) = box12415_13_gram18_run128 :=
  run_from_eq row12415Orientation.signs 32 97 0xb4a9ba94ba84b384a871b4a9ba94a194ba849172a871b4a992b6ba94a194ba849172a8719651b4a992b695a4ba94a194ba846154a543b24391726532a8719651a3216321b4a992b695a4ba94a194ba846154a54391726532a871a2619651a3216321b4a992b6ba94a194ba84b384615491726532a871a26196516321b4a992b695a4ba94a194ba84615491726532a871a571a86196516321b4a992b686b4ba94a194ba64615491726532965163218170b4a992b6ba94ba646154917265326432708196518170b4a992b695a4615463729172653276a17081a871a5719651817092b67153637291727132703270819651728584756154b78387537453825381536532 box12415_13_gram18_run0_eq (run_from_eq row12415Orientation.signs 32 65 0xb4a9ba94ba84b384a871b4a9ba94a194ba849172a871b4a992b6ba94a194ba849172a8719651b4a992b695a4ba94a194ba846154a543b24391726532a8719651a3216321b4a992b695a4ba94a194ba846154a54391726532a871a2619651a3216321b4a992b6ba94a194ba84b384615491726532a871a26196516321b4a992b695a4ba94a194ba84615491726532a871a571a86196516321b4a992b686b4ba94a194ba64615491726532965163218170b4a992b6ba94ba6461549172653264327081 box12415_13_gram18_run32_eq (run_from_eq row12415Orientation.signs 32 33 0xb4a9ba94ba84b384a871b4a9ba94a194ba849172a871b4a992b6ba94a194ba849172a8719651b4a992b695a4ba94a194ba846154a543b24391726532a8719651a3216321b4a992b695a4ba94a194ba846154a54391726532a871a2619651a3216321b4a992b6ba94a194ba84b384615491726532a871a26196516321b4a992b695a4 box12415_13_gram18_run64_eq (run_from_eq row12415Orientation.signs 32 1 0xb4a9ba94ba84b384a871b4a9ba94a194ba849172a871b4a992b6ba94a194ba849172a8719651b4a992b695a4ba94a194ba846154a543b24391726532a8719651a321 box12415_13_gram18_run96_eq (box12415_13_gram18_run128_eq))))

private def box12415_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_13_gram18_run128 0 0 1 5 (105293067480561) false).map Grid.toRows)
private def box12415_13_gram18_left : Option (Grid 12) := box12415_13_gram18_leftRows.map Grid.ofRows
private theorem box12415_13_gram18_left_eq : splitChild? row12415Orientation.signs box12415_13_gram18_run128 0 0 1 5 (105293067480561) false = box12415_13_gram18_left := by decide +kernel

private def box12415_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_13_gram18_run128 0 0 1 5 (105293067480561) true).map Grid.toRows)
private def box12415_13_gram18_right : Option (Grid 12) := box12415_13_gram18_rightRows.map Grid.ofRows
private theorem box12415_13_gram18_right_eq : splitChild? row12415Orientation.signs box12415_13_gram18_run128 0 0 1 5 (105293067480561) true = box12415_13_gram18_right := by decide +kernel

private def box12415_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_13_gram18_left.bind (run row12415Orientation.signs 24 0x32a663a5a37565a3a573a273a543a3726372a3626342653276a1a271a2b642b6ba94ba847153b2436342643243514251))).map Grid.toRows)
private def box12415_13_gram19_run0 : Option (Grid 12) := box12415_13_gram19_run0Rows.map Grid.ofRows
private theorem box12415_13_gram19_run0_eq : (box12415_13_gram18_left.bind (run row12415Orientation.signs 24 0x32a663a5a37565a3a573a273a543a3726372a3626342653276a1a271a2b642b6ba94ba847153b2436342643243514251)) = box12415_13_gram19_run0 := by decide +kernel

private theorem box12415_13_gram19_run : box12415_13_gram18_left.bind (run row12415Orientation.signs 24 0x32a663a5a37565a3a573a273a543a3726372a3626342653276a1a271a2b642b6ba94ba847153b2436342643243514251) = box12415_13_gram19_run0 :=
  box12415_13_gram19_run0_eq

def box12415_13_gram19 : Tree 12 := .close 24 0x32a663a5a37565a3a573a273a543a3726372a3626342653276a1a271a2b642b6ba94ba847153b2436342643243514251
private theorem box12415_13_gram19_checked : box12415_13_gram19.checkToFrom row12415Orientation.signs (fun _ => false) box12415_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box12415_13_gram19_run (by decide +kernel)

private def box12415_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_13_gram18_right.bind (run row12415Orientation.signs 12 0xb187b1a6b7a4ba94b194ba84615481537153b46264324251))).map Grid.toRows)
private def box12415_13_gram20_run0 : Option (Grid 12) := box12415_13_gram20_run0Rows.map Grid.ofRows
private theorem box12415_13_gram20_run0_eq : (box12415_13_gram18_right.bind (run row12415Orientation.signs 12 0xb187b1a6b7a4ba94b194ba84615481537153b46264324251)) = box12415_13_gram20_run0 := by decide +kernel

private theorem box12415_13_gram20_run : box12415_13_gram18_right.bind (run row12415Orientation.signs 12 0xb187b1a6b7a4ba94b194ba84615481537153b46264324251) = box12415_13_gram20_run0 :=
  box12415_13_gram20_run0_eq

def box12415_13_gram20 : Tree 12 := .close 12 0xb187b1a6b7a4ba94b194ba84615481537153b46264324251
private theorem box12415_13_gram20_checked : box12415_13_gram20.checkToFrom row12415Orientation.signs (fun _ => false) box12415_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box12415_13_gram20_run (by decide +kernel)

def box12415_13_gram18 : Tree 12 := .split 129 0xb4a9ba94ba84b384a871b4a9ba94a194ba849172a871b4a992b6ba94a194ba849172a8719651b4a992b695a4ba94a194ba846154a543b24391726532a8719651a3216321b4a992b695a4ba94a194ba846154a54391726532a871a2619651a3216321b4a992b6ba94a194ba84b384615491726532a871a26196516321b4a992b695a4ba94a194ba84615491726532a871a571a86196516321b4a992b686b4ba94a194ba64615491726532965163218170b4a992b6ba94ba646154917265326432708196518170b4a992b695a4615463729172653276a17081a871a5719651817092b67153637291727132703270819651728584756154b78387537453825381536532 1 5 (105293067480561) box12415_13_gram19 box12415_13_gram20
private theorem box12415_13_gram18_checked : box12415_13_gram18.checkToFrom row12415Orientation.signs (fun _ => false) box12415_13_gram16_right = true :=
  Tree.checkToFrom_split_eq box12415_13_gram18_run box12415_13_gram18_left_eq box12415_13_gram18_right_eq box12415_13_gram19_checked box12415_13_gram20_checked

def box12415_13_gram16 : Tree 12 := .split 59 0x917276a192b663427132a2616351425196414321213061203210728560842130321082538043917271322130321092b67285847586b44251213032106521402121303210745382538643b24374326321432121306120321063b4b3848271425160514031432150212130321081532153615242515031 3 5 (-80858640417818) box12415_13_gram17 box12415_13_gram18
private theorem box12415_13_gram16_checked : box12415_13_gram16.checkToFrom row12415Orientation.signs (fun _ => false) box12415_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box12415_13_gram16_run box12415_13_gram16_left_eq box12415_13_gram16_right_eq box12415_13_gram17_checked box12415_13_gram18_checked

def box12415_13_gram10 : Tree 12 := .split 0 0x0 1 5 (94777452432205) box12415_13_gram11 box12415_13_gram16
private theorem box12415_13_gram10_checked : box12415_13_gram10.checkToFrom row12415Orientation.signs (fun _ => false) box12415_13_gram8_right = true :=
  Tree.checkToFrom_split_eq box12415_13_gram10_run box12415_13_gram10_left_eq box12415_13_gram10_right_eq box12415_13_gram11_checked box12415_13_gram16_checked

def box12415_13_gram8 : Tree 12 := .split 5 0x21303210213032102153 3 5 (-91493910080916) box12415_13_gram9 box12415_13_gram10
private theorem box12415_13_gram8_checked : box12415_13_gram8.checkToFrom row12415Orientation.signs (fun _ => false) box12415_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box12415_13_gram8_run box12415_13_gram8_left_eq box12415_13_gram8_right_eq box12415_13_gram9_checked box12415_13_gram10_checked

def box12415_13_gram4 : Tree 12 := .split 4 0x65a987534253a543 1 5 (73746222335493) box12415_13_gram5 box12415_13_gram8
private theorem box12415_13_gram4_checked : box12415_13_gram4.checkToFrom row12415Orientation.signs (fun _ => false) box12415_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box12415_13_gram4_run box12415_13_gram4_left_eq box12415_13_gram4_right_eq box12415_13_gram5_checked box12415_13_gram8_checked

private def box12415_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_13_gram3_right.bind (run row12415Orientation.signs 3 0x875353878753))).map Grid.toRows)
private def box12415_13_gram21_run0 : Option (Grid 12) := box12415_13_gram21_run0Rows.map Grid.ofRows
private theorem box12415_13_gram21_run0_eq : (box12415_13_gram3_right.bind (run row12415Orientation.signs 3 0x875353878753)) = box12415_13_gram21_run0 := by decide +kernel

private theorem box12415_13_gram21_run : box12415_13_gram3_right.bind (run row12415Orientation.signs 3 0x875353878753) = box12415_13_gram21_run0 :=
  box12415_13_gram21_run0_eq

def box12415_13_gram21 : Tree 12 := .close 3 0x875353878753
private theorem box12415_13_gram21_checked : box12415_13_gram21.checkToFrom row12415Orientation.signs (fun _ => false) box12415_13_gram3_right = true :=
  Tree.checkToFrom_close_eq box12415_13_gram21_run (by decide +kernel)

def box12415_13_gram3 : Tree 12 := .split 9 0x96baba94b4a9ba94ba64b4a9ba94b4a9ba64 3 5 (-70223370754720) box12415_13_gram4 box12415_13_gram21
private theorem box12415_13_gram3_checked : box12415_13_gram3.checkToFrom row12415Orientation.signs (fun _ => false) box12415_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box12415_13_gram3_run box12415_13_gram3_left_eq box12415_13_gram3_right_eq box12415_13_gram4_checked box12415_13_gram21_checked

private theorem box12415_13_gram22_run : box12415_13_gram2_right.bind (run row12415Orientation.signs 0 0x0) = box12415_13_gram2_right :=
  run_from_zero row12415Orientation.signs 0 box12415_13_gram2_right

private def box12415_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_13_gram2_right 0 0 3 5 (-68712222614917) false).map Grid.toRows)
private def box12415_13_gram22_left : Option (Grid 12) := box12415_13_gram22_leftRows.map Grid.ofRows
private theorem box12415_13_gram22_left_eq : splitChild? row12415Orientation.signs box12415_13_gram2_right 0 0 3 5 (-68712222614917) false = box12415_13_gram22_left := by decide +kernel

private def box12415_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_13_gram2_right 0 0 3 5 (-68712222614917) true).map Grid.toRows)
private def box12415_13_gram22_right : Option (Grid 12) := box12415_13_gram22_rightRows.map Grid.ofRows
private theorem box12415_13_gram22_right_eq : splitChild? row12415Orientation.signs box12415_13_gram2_right 0 0 3 5 (-68712222614917) true = box12415_13_gram22_right := by decide +kernel

private def box12415_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_13_gram22_left.bind (run row12415Orientation.signs 2 0x31202153))).map Grid.toRows)
private def box12415_13_gram23_run0 : Option (Grid 12) := box12415_13_gram23_run0Rows.map Grid.ofRows
private theorem box12415_13_gram23_run0_eq : (box12415_13_gram22_left.bind (run row12415Orientation.signs 2 0x31202153)) = box12415_13_gram23_run0 := by decide +kernel

private theorem box12415_13_gram23_run : box12415_13_gram22_left.bind (run row12415Orientation.signs 2 0x31202153) = box12415_13_gram23_run0 :=
  box12415_13_gram23_run0_eq

def box12415_13_gram23 : Tree 12 := .close 2 0x31202153
private theorem box12415_13_gram23_checked : box12415_13_gram23.checkToFrom row12415Orientation.signs (fun _ => false) box12415_13_gram22_left = true :=
  Tree.checkToFrom_close_eq box12415_13_gram23_run (by decide +kernel)

private def box12415_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_13_gram22_right.bind (run row12415Orientation.signs 3 0x875353878753))).map Grid.toRows)
private def box12415_13_gram24_run0 : Option (Grid 12) := box12415_13_gram24_run0Rows.map Grid.ofRows
private theorem box12415_13_gram24_run0_eq : (box12415_13_gram22_right.bind (run row12415Orientation.signs 3 0x875353878753)) = box12415_13_gram24_run0 := by decide +kernel

private theorem box12415_13_gram24_run : box12415_13_gram22_right.bind (run row12415Orientation.signs 3 0x875353878753) = box12415_13_gram24_run0 :=
  box12415_13_gram24_run0_eq

def box12415_13_gram24 : Tree 12 := .close 3 0x875353878753
private theorem box12415_13_gram24_checked : box12415_13_gram24.checkToFrom row12415Orientation.signs (fun _ => false) box12415_13_gram22_right = true :=
  Tree.checkToFrom_close_eq box12415_13_gram24_run (by decide +kernel)

def box12415_13_gram22 : Tree 12 := .split 0 0x0 3 5 (-68712222614917) box12415_13_gram23 box12415_13_gram24
private theorem box12415_13_gram22_checked : box12415_13_gram22.checkToFrom row12415Orientation.signs (fun _ => false) box12415_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box12415_13_gram22_run box12415_13_gram22_left_eq box12415_13_gram22_right_eq box12415_13_gram23_checked box12415_13_gram24_checked

def box12415_13_gram2 : Tree 12 := .split 18 0xb4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba64b4a9 1 5 (115808682528918) box12415_13_gram3 box12415_13_gram22
private theorem box12415_13_gram2_checked : box12415_13_gram2.checkToFrom row12415Orientation.signs (fun _ => false) box12415_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box12415_13_gram2_run box12415_13_gram2_left_eq box12415_13_gram2_right_eq box12415_13_gram3_checked box12415_13_gram22_checked

def box12415_13_gram0 : Tree 12 := .split 7 0x61a48143a37263724381a2712130 3 5 (-112764449407112) box12415_13_gram1 box12415_13_gram2
private theorem box12415_13_gram0_checked : box12415_13_gram0.checkToFrom row12415Orientation.signs (fun _ => false) box12415_13_start = true :=
  Tree.checkToFrom_split_eq box12415_13_gram0_run box12415_13_gram0_left_eq box12415_13_gram0_right_eq box12415_13_gram1_checked box12415_13_gram2_checked

def box12415_13 : CoherenceTree 12 := .box box12415_13_gram0

theorem box12415_13_checked : box12415_13.withAngles row12415Pattern row12415Orientation.signs row12415Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12415Pattern) (s := row12415Orientation.signs) (cuts := row12415Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box12415_13_gram0)
    box12415_13_start_eq box12415_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
