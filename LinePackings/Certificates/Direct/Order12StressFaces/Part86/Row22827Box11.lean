module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22827Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22827Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22827 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22827_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22827Pattern row22827Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box22827_11_start : Option (Grid 12) := box22827_11_startRows.map Grid.ofRows
private theorem box22827_11_start_eq : (some (angleStart row22827Pattern row22827Cuts (208590549928640, 208959985835573))) = box22827_11_start := by decide +kernel

private def box22827_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_11_start.bind (run row22827Orientation.signs 26 0x215321303210215321303210215321303210b3752153543164902130321064b9b3a9b096b1752153a38273824382735132802130))).map Grid.toRows)
private def box22827_11_gram0_run0 : Option (Grid 12) := box22827_11_gram0_run0Rows.map Grid.ofRows
private theorem box22827_11_gram0_run0_eq : (box22827_11_start.bind (run row22827Orientation.signs 26 0x215321303210215321303210215321303210b3752153543164902130321064b9b3a9b096b1752153a38273824382735132802130)) = box22827_11_gram0_run0 := by decide +kernel

private theorem box22827_11_gram0_run : box22827_11_start.bind (run row22827Orientation.signs 26 0x215321303210215321303210215321303210b3752153543164902130321064b9b3a9b096b1752153a38273824382735132802130) = box22827_11_gram0_run0 :=
  box22827_11_gram0_run0_eq

private def box22827_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_11_gram0_run0 0 0 6 10 (97193801743840) false).map Grid.toRows)
private def box22827_11_gram0_left : Option (Grid 12) := box22827_11_gram0_leftRows.map Grid.ofRows
private theorem box22827_11_gram0_left_eq : splitChild? row22827Orientation.signs box22827_11_gram0_run0 0 0 6 10 (97193801743840) false = box22827_11_gram0_left := by decide +kernel

private def box22827_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_11_gram0_run0 0 0 6 10 (97193801743840) true).map Grid.toRows)
private def box22827_11_gram0_right : Option (Grid 12) := box22827_11_gram0_rightRows.map Grid.ofRows
private theorem box22827_11_gram0_right_eq : splitChild? row22827Orientation.signs box22827_11_gram0_run0 0 0 6 10 (97193801743840) true = box22827_11_gram0_right := by decide +kernel

private def box22827_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_11_gram0_left.bind (run row22827Orientation.signs 11 0x32102153502121303210215321303210215321303210))).map Grid.toRows)
private def box22827_11_gram1_run0 : Option (Grid 12) := box22827_11_gram1_run0Rows.map Grid.ofRows
private theorem box22827_11_gram1_run0_eq : (box22827_11_gram0_left.bind (run row22827Orientation.signs 11 0x32102153502121303210215321303210215321303210)) = box22827_11_gram1_run0 := by decide +kernel

private theorem box22827_11_gram1_run : box22827_11_gram0_left.bind (run row22827Orientation.signs 11 0x32102153502121303210215321303210215321303210) = box22827_11_gram1_run0 :=
  box22827_11_gram1_run0_eq

private def box22827_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_11_gram1_run0 0 0 6 10 (62438046923084) false).map Grid.toRows)
private def box22827_11_gram1_left : Option (Grid 12) := box22827_11_gram1_leftRows.map Grid.ofRows
private theorem box22827_11_gram1_left_eq : splitChild? row22827Orientation.signs box22827_11_gram1_run0 0 0 6 10 (62438046923084) false = box22827_11_gram1_left := by decide +kernel

private def box22827_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_11_gram1_run0 0 0 6 10 (62438046923084) true).map Grid.toRows)
private def box22827_11_gram1_right : Option (Grid 12) := box22827_11_gram1_rightRows.map Grid.ofRows
private theorem box22827_11_gram1_right_eq : splitChild? row22827Orientation.signs box22827_11_gram1_run0 0 0 6 10 (62438046923084) true = box22827_11_gram1_right := by decide +kernel

private def box22827_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_11_gram1_left.bind (run row22827Orientation.signs 1 0xb8a6))).map Grid.toRows)
private def box22827_11_gram2_run0 : Option (Grid 12) := box22827_11_gram2_run0Rows.map Grid.ofRows
private theorem box22827_11_gram2_run0_eq : (box22827_11_gram1_left.bind (run row22827Orientation.signs 1 0xb8a6)) = box22827_11_gram2_run0 := by decide +kernel

private theorem box22827_11_gram2_run : box22827_11_gram1_left.bind (run row22827Orientation.signs 1 0xb8a6) = box22827_11_gram2_run0 :=
  box22827_11_gram2_run0_eq

def box22827_11_gram2 : Tree 12 := .close 1 0xb8a6
private theorem box22827_11_gram2_checked : box22827_11_gram2.checkToFrom row22827Orientation.signs (fun _ => false) box22827_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box22827_11_gram2_run (by decide +kernel)

private def box22827_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_11_gram1_right.bind (run row22827Orientation.signs 1 0x63a8))).map Grid.toRows)
private def box22827_11_gram3_run0 : Option (Grid 12) := box22827_11_gram3_run0Rows.map Grid.ofRows
private theorem box22827_11_gram3_run0_eq : (box22827_11_gram1_right.bind (run row22827Orientation.signs 1 0x63a8)) = box22827_11_gram3_run0 := by decide +kernel

private theorem box22827_11_gram3_run : box22827_11_gram1_right.bind (run row22827Orientation.signs 1 0x63a8) = box22827_11_gram3_run0 :=
  box22827_11_gram3_run0_eq

private def box22827_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_11_gram3_run0 0 0 4 6 (-60484837859807) false).map Grid.toRows)
private def box22827_11_gram3_left : Option (Grid 12) := box22827_11_gram3_leftRows.map Grid.ofRows
private theorem box22827_11_gram3_left_eq : splitChild? row22827Orientation.signs box22827_11_gram3_run0 0 0 4 6 (-60484837859807) false = box22827_11_gram3_left := by decide +kernel

private def box22827_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_11_gram3_run0 0 0 4 6 (-60484837859807) true).map Grid.toRows)
private def box22827_11_gram3_right : Option (Grid 12) := box22827_11_gram3_rightRows.map Grid.ofRows
private theorem box22827_11_gram3_right_eq : splitChild? row22827Orientation.signs box22827_11_gram3_run0 0 0 4 6 (-60484837859807) true = box22827_11_gram3_right := by decide +kernel

private theorem box22827_11_gram4_run : box22827_11_gram3_left.bind (run row22827Orientation.signs 0 0x0) = box22827_11_gram3_left :=
  run_from_zero row22827Orientation.signs 0 box22827_11_gram3_left

private def box22827_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_11_gram3_left 0 0 6 10 (79815924333462) false).map Grid.toRows)
private def box22827_11_gram4_left : Option (Grid 12) := box22827_11_gram4_leftRows.map Grid.ofRows
private theorem box22827_11_gram4_left_eq : splitChild? row22827Orientation.signs box22827_11_gram3_left 0 0 6 10 (79815924333462) false = box22827_11_gram4_left := by decide +kernel

private def box22827_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_11_gram3_left 0 0 6 10 (79815924333462) true).map Grid.toRows)
private def box22827_11_gram4_right : Option (Grid 12) := box22827_11_gram4_rightRows.map Grid.ofRows
private theorem box22827_11_gram4_right_eq : splitChild? row22827Orientation.signs box22827_11_gram3_left 0 0 6 10 (79815924333462) true = box22827_11_gram4_right := by decide +kernel

private def box22827_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_11_gram4_left.bind (run row22827Orientation.signs 2 0xb8a698a6))).map Grid.toRows)
private def box22827_11_gram5_run0 : Option (Grid 12) := box22827_11_gram5_run0Rows.map Grid.ofRows
private theorem box22827_11_gram5_run0_eq : (box22827_11_gram4_left.bind (run row22827Orientation.signs 2 0xb8a698a6)) = box22827_11_gram5_run0 := by decide +kernel

private theorem box22827_11_gram5_run : box22827_11_gram4_left.bind (run row22827Orientation.signs 2 0xb8a698a6) = box22827_11_gram5_run0 :=
  box22827_11_gram5_run0_eq

private def box22827_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_11_gram5_run0 0 0 4 6 (-76886110738546) false).map Grid.toRows)
private def box22827_11_gram5_left : Option (Grid 12) := box22827_11_gram5_leftRows.map Grid.ofRows
private theorem box22827_11_gram5_left_eq : splitChild? row22827Orientation.signs box22827_11_gram5_run0 0 0 4 6 (-76886110738546) false = box22827_11_gram5_left := by decide +kernel

private def box22827_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_11_gram5_run0 0 0 4 6 (-76886110738546) true).map Grid.toRows)
private def box22827_11_gram5_right : Option (Grid 12) := box22827_11_gram5_rightRows.map Grid.ofRows
private theorem box22827_11_gram5_right_eq : splitChild? row22827Orientation.signs box22827_11_gram5_run0 0 0 4 6 (-76886110738546) true = box22827_11_gram5_right := by decide +kernel

private def box22827_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_11_gram5_left.bind (run row22827Orientation.signs 9 0x647264904260409676a46094649040966094))).map Grid.toRows)
private def box22827_11_gram6_run0 : Option (Grid 12) := box22827_11_gram6_run0Rows.map Grid.ofRows
private theorem box22827_11_gram6_run0_eq : (box22827_11_gram5_left.bind (run row22827Orientation.signs 9 0x647264904260409676a46094649040966094)) = box22827_11_gram6_run0 := by decide +kernel

private theorem box22827_11_gram6_run : box22827_11_gram5_left.bind (run row22827Orientation.signs 9 0x647264904260409676a46094649040966094) = box22827_11_gram6_run0 :=
  box22827_11_gram6_run0_eq

def box22827_11_gram6 : Tree 12 := .close 9 0x647264904260409676a46094649040966094
private theorem box22827_11_gram6_checked : box22827_11_gram6.checkToFrom row22827Orientation.signs (fun _ => false) box22827_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box22827_11_gram6_run (by decide +kernel)

private def box22827_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_11_gram5_right.bind (run row22827Orientation.signs 32 0x54b885b784a7548787b5b785859375329541321073b9b3a895b785b7a38673852185b3752153853275325481857187619541321073b963b9b3a885b7a3862185b37571949164819375328571876173b963b9b3a885b7b9869186b37561947164819375328761a3b973b9b3a885b698a6b98691866194a3849184618498649764439098ba84ba65b7b4a6b48676a4a9649064))).map Grid.toRows)
private def box22827_11_gram7_run0 : Option (Grid 12) := box22827_11_gram7_run0Rows.map Grid.ofRows
private theorem box22827_11_gram7_run0_eq : (box22827_11_gram5_right.bind (run row22827Orientation.signs 32 0x54b885b784a7548787b5b785859375329541321073b9b3a895b785b7a38673852185b3752153853275325481857187619541321073b963b9b3a885b7a3862185b37571949164819375328571876173b963b9b3a885b7b9869186b37561947164819375328761a3b973b9b3a885b698a6b98691866194a3849184618498649764439098ba84ba65b7b4a6b48676a4a9649064)) = box22827_11_gram7_run0 := by decide +kernel

private def box22827_11_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_11_gram7_run0.bind (run row22827Orientation.signs 32 0x54b885b784a7548787b5b785859375329541321073b9b3a895b785b7a38673852185b3752153853275325481857187619541321073b963b9b3a885b7a3862185b37571949164819375328571876173b963b9))).map Grid.toRows)
private def box22827_11_gram7_run32 : Option (Grid 12) := box22827_11_gram7_run32Rows.map Grid.ofRows
private theorem box22827_11_gram7_run32_eq : (box22827_11_gram7_run0.bind (run row22827Orientation.signs 32 0x54b885b784a7548787b5b785859375329541321073b9b3a895b785b7a38673852185b3752153853275325481857187619541321073b963b9b3a885b7a3862185b37571949164819375328571876173b963b9)) = box22827_11_gram7_run32 := by decide +kernel

private def box22827_11_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_11_gram7_run32.bind (run row22827Orientation.signs 9 0x54b885b784a7548787b5b785859375329541))).map Grid.toRows)
private def box22827_11_gram7_run64 : Option (Grid 12) := box22827_11_gram7_run64Rows.map Grid.ofRows
private theorem box22827_11_gram7_run64_eq : (box22827_11_gram7_run32.bind (run row22827Orientation.signs 9 0x54b885b784a7548787b5b785859375329541)) = box22827_11_gram7_run64 := by decide +kernel

private theorem box22827_11_gram7_run : box22827_11_gram5_right.bind (run row22827Orientation.signs 73 0x54b885b784a7548787b5b785859375329541321073b9b3a895b785b7a38673852185b3752153853275325481857187619541321073b963b9b3a885b7a3862185b37571949164819375328571876173b963b9b3a885b7b9869186b37561947164819375328761a3b973b9b3a885b698a6b98691866194a3849184618498649764439098ba84ba65b7b4a6b48676a4a9649064) = box22827_11_gram7_run64 :=
  run_from_eq row22827Orientation.signs 32 41 0x54b885b784a7548787b5b785859375329541321073b9b3a895b785b7a38673852185b3752153853275325481857187619541321073b963b9b3a885b7a3862185b37571949164819375328571876173b963b9b3a885b7b9869186b37561947164819375328761a3b973b9b3a885b698a6b98691866194a3849184618498649764439098ba84ba65b7b4a6b48676a4a9649064 box22827_11_gram7_run0_eq (run_from_eq row22827Orientation.signs 32 9 0x54b885b784a7548787b5b785859375329541321073b9b3a895b785b7a38673852185b3752153853275325481857187619541321073b963b9b3a885b7a3862185b37571949164819375328571876173b963b9 box22827_11_gram7_run32_eq (box22827_11_gram7_run64_eq))

def box22827_11_gram7 : Tree 12 := .close 73 0x54b885b784a7548787b5b785859375329541321073b9b3a895b785b7a38673852185b3752153853275325481857187619541321073b963b9b3a885b7a3862185b37571949164819375328571876173b963b9b3a885b7b9869186b37561947164819375328761a3b973b9b3a885b698a6b98691866194a3849184618498649764439098ba84ba65b7b4a6b48676a4a9649064
private theorem box22827_11_gram7_checked : box22827_11_gram7.checkToFrom row22827Orientation.signs (fun _ => false) box22827_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box22827_11_gram7_run (by decide +kernel)

def box22827_11_gram5 : Tree 12 := .split 2 0xb8a698a6 4 6 (-76886110738546) box22827_11_gram6 box22827_11_gram7
private theorem box22827_11_gram5_checked : box22827_11_gram5.checkToFrom row22827Orientation.signs (fun _ => false) box22827_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box22827_11_gram5_run box22827_11_gram5_left_eq box22827_11_gram5_right_eq box22827_11_gram6_checked box22827_11_gram7_checked

private def box22827_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_11_gram4_right.bind (run row22827Orientation.signs 10 0xb37573b9b3a8a3969764983263a8b8a692a676a4))).map Grid.toRows)
private def box22827_11_gram8_run0 : Option (Grid 12) := box22827_11_gram8_run0Rows.map Grid.ofRows
private theorem box22827_11_gram8_run0_eq : (box22827_11_gram4_right.bind (run row22827Orientation.signs 10 0xb37573b9b3a8a3969764983263a8b8a692a676a4)) = box22827_11_gram8_run0 := by decide +kernel

private theorem box22827_11_gram8_run : box22827_11_gram4_right.bind (run row22827Orientation.signs 10 0xb37573b9b3a8a3969764983263a8b8a692a676a4) = box22827_11_gram8_run0 :=
  box22827_11_gram8_run0_eq

private def box22827_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_11_gram8_run0 0 0 4 6 (-76886110738546) false).map Grid.toRows)
private def box22827_11_gram8_left : Option (Grid 12) := box22827_11_gram8_leftRows.map Grid.ofRows
private theorem box22827_11_gram8_left_eq : splitChild? row22827Orientation.signs box22827_11_gram8_run0 0 0 4 6 (-76886110738546) false = box22827_11_gram8_left := by decide +kernel

private def box22827_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_11_gram8_run0 0 0 4 6 (-76886110738546) true).map Grid.toRows)
private def box22827_11_gram8_right : Option (Grid 12) := box22827_11_gram8_rightRows.map Grid.ofRows
private theorem box22827_11_gram8_right_eq : splitChild? row22827Orientation.signs box22827_11_gram8_run0 0 0 4 6 (-76886110738546) true = box22827_11_gram8_right := by decide +kernel

private def box22827_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_11_gram8_left.bind (run row22827Orientation.signs 24 0x613063baa3b9b3a9a3b8b3a8a3b6b986a386b37560946384a96475326490439073b9b9a698a640966094a96497649064))).map Grid.toRows)
private def box22827_11_gram9_run0 : Option (Grid 12) := box22827_11_gram9_run0Rows.map Grid.ofRows
private theorem box22827_11_gram9_run0_eq : (box22827_11_gram8_left.bind (run row22827Orientation.signs 24 0x613063baa3b9b3a9a3b8b3a8a3b6b986a386b37560946384a96475326490439073b9b9a698a640966094a96497649064)) = box22827_11_gram9_run0 := by decide +kernel

private theorem box22827_11_gram9_run : box22827_11_gram8_left.bind (run row22827Orientation.signs 24 0x613063baa3b9b3a9a3b8b3a8a3b6b986a386b37560946384a96475326490439073b9b9a698a640966094a96497649064) = box22827_11_gram9_run0 :=
  box22827_11_gram9_run0_eq

def box22827_11_gram9 : Tree 12 := .close 24 0x613063baa3b9b3a9a3b8b3a8a3b6b986a386b37560946384a96475326490439073b9b9a698a640966094a96497649064
private theorem box22827_11_gram9_checked : box22827_11_gram9.checkToFrom row22827Orientation.signs (fun _ => false) box22827_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box22827_11_gram9_run (by decide +kernel)

private def box22827_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_11_gram8_right.bind (run row22827Orientation.signs 20 0xb983986363baa3b9a3b8b386a386b375753273b963b9b986b375976473b9b9a698a676a4a9649764))).map Grid.toRows)
private def box22827_11_gram10_run0 : Option (Grid 12) := box22827_11_gram10_run0Rows.map Grid.ofRows
private theorem box22827_11_gram10_run0_eq : (box22827_11_gram8_right.bind (run row22827Orientation.signs 20 0xb983986363baa3b9a3b8b386a386b375753273b963b9b986b375976473b9b9a698a676a4a9649764)) = box22827_11_gram10_run0 := by decide +kernel

private theorem box22827_11_gram10_run : box22827_11_gram8_right.bind (run row22827Orientation.signs 20 0xb983986363baa3b9a3b8b386a386b375753273b963b9b986b375976473b9b9a698a676a4a9649764) = box22827_11_gram10_run0 :=
  box22827_11_gram10_run0_eq

def box22827_11_gram10 : Tree 12 := .close 20 0xb983986363baa3b9a3b8b386a386b375753273b963b9b986b375976473b9b9a698a676a4a9649764
private theorem box22827_11_gram10_checked : box22827_11_gram10.checkToFrom row22827Orientation.signs (fun _ => false) box22827_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box22827_11_gram10_run (by decide +kernel)

def box22827_11_gram8 : Tree 12 := .split 10 0xb37573b9b3a8a3969764983263a8b8a692a676a4 4 6 (-76886110738546) box22827_11_gram9 box22827_11_gram10
private theorem box22827_11_gram8_checked : box22827_11_gram8.checkToFrom row22827Orientation.signs (fun _ => false) box22827_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box22827_11_gram8_run box22827_11_gram8_left_eq box22827_11_gram8_right_eq box22827_11_gram9_checked box22827_11_gram10_checked

def box22827_11_gram4 : Tree 12 := .split 0 0x0 6 10 (79815924333462) box22827_11_gram5 box22827_11_gram8
private theorem box22827_11_gram4_checked : box22827_11_gram4.checkToFrom row22827Orientation.signs (fun _ => false) box22827_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box22827_11_gram4_run box22827_11_gram4_left_eq box22827_11_gram4_right_eq box22827_11_gram5_checked box22827_11_gram8_checked

private theorem box22827_11_gram11_run : box22827_11_gram3_right.bind (run row22827Orientation.signs 0 0x0) = box22827_11_gram3_right :=
  run_from_zero row22827Orientation.signs 0 box22827_11_gram3_right

private def box22827_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_11_gram3_right 0 0 6 10 (79815924333462) false).map Grid.toRows)
private def box22827_11_gram11_left : Option (Grid 12) := box22827_11_gram11_leftRows.map Grid.ofRows
private theorem box22827_11_gram11_left_eq : splitChild? row22827Orientation.signs box22827_11_gram3_right 0 0 6 10 (79815924333462) false = box22827_11_gram11_left := by decide +kernel

private def box22827_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_11_gram3_right 0 0 6 10 (79815924333462) true).map Grid.toRows)
private def box22827_11_gram11_right : Option (Grid 12) := box22827_11_gram11_rightRows.map Grid.ofRows
private theorem box22827_11_gram11_right_eq : splitChild? row22827Orientation.signs box22827_11_gram3_right 0 0 6 10 (79815924333462) true = box22827_11_gram11_right := by decide +kernel

private def box22827_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_11_gram11_left.bind (run row22827Orientation.signs 4 0x85b665b7b8a676a4))).map Grid.toRows)
private def box22827_11_gram12_run0 : Option (Grid 12) := box22827_11_gram12_run0Rows.map Grid.ofRows
private theorem box22827_11_gram12_run0_eq : (box22827_11_gram11_left.bind (run row22827Orientation.signs 4 0x85b665b7b8a676a4)) = box22827_11_gram12_run0 := by decide +kernel

private theorem box22827_11_gram12_run : box22827_11_gram11_left.bind (run row22827Orientation.signs 4 0x85b665b7b8a676a4) = box22827_11_gram12_run0 :=
  box22827_11_gram12_run0_eq

private def box22827_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_11_gram12_run0 0 0 4 6 (-44083564981068) false).map Grid.toRows)
private def box22827_11_gram12_left : Option (Grid 12) := box22827_11_gram12_leftRows.map Grid.ofRows
private theorem box22827_11_gram12_left_eq : splitChild? row22827Orientation.signs box22827_11_gram12_run0 0 0 4 6 (-44083564981068) false = box22827_11_gram12_left := by decide +kernel

private def box22827_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_11_gram12_run0 0 0 4 6 (-44083564981068) true).map Grid.toRows)
private def box22827_11_gram12_right : Option (Grid 12) := box22827_11_gram12_rightRows.map Grid.ofRows
private theorem box22827_11_gram12_right_eq : splitChild? row22827Orientation.signs box22827_11_gram12_run0 0 0 4 6 (-44083564981068) true = box22827_11_gram12_right := by decide +kernel

private def box22827_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_11_gram12_left.bind (run row22827Orientation.signs 1 0xb486))).map Grid.toRows)
private def box22827_11_gram13_run0 : Option (Grid 12) := box22827_11_gram13_run0Rows.map Grid.ofRows
private theorem box22827_11_gram13_run0_eq : (box22827_11_gram12_left.bind (run row22827Orientation.signs 1 0xb486)) = box22827_11_gram13_run0 := by decide +kernel

private theorem box22827_11_gram13_run : box22827_11_gram12_left.bind (run row22827Orientation.signs 1 0xb486) = box22827_11_gram13_run0 :=
  box22827_11_gram13_run0_eq

private def box22827_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_11_gram13_run0 0 0 6 10 (71126985628273) false).map Grid.toRows)
private def box22827_11_gram13_left : Option (Grid 12) := box22827_11_gram13_leftRows.map Grid.ofRows
private theorem box22827_11_gram13_left_eq : splitChild? row22827Orientation.signs box22827_11_gram13_run0 0 0 6 10 (71126985628273) false = box22827_11_gram13_left := by decide +kernel

private def box22827_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_11_gram13_run0 0 0 6 10 (71126985628273) true).map Grid.toRows)
private def box22827_11_gram13_right : Option (Grid 12) := box22827_11_gram13_rightRows.map Grid.ofRows
private theorem box22827_11_gram13_right_eq : splitChild? row22827Orientation.signs box22827_11_gram13_run0 0 0 6 10 (71126985628273) true = box22827_11_gram13_right := by decide +kernel

private def box22827_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_11_gram13_left.bind (run row22827Orientation.signs 1 0xb8a6))).map Grid.toRows)
private def box22827_11_gram14_run0 : Option (Grid 12) := box22827_11_gram14_run0Rows.map Grid.ofRows
private theorem box22827_11_gram14_run0_eq : (box22827_11_gram13_left.bind (run row22827Orientation.signs 1 0xb8a6)) = box22827_11_gram14_run0 := by decide +kernel

private theorem box22827_11_gram14_run : box22827_11_gram13_left.bind (run row22827Orientation.signs 1 0xb8a6) = box22827_11_gram14_run0 :=
  box22827_11_gram14_run0_eq

def box22827_11_gram14 : Tree 12 := .close 1 0xb8a6
private theorem box22827_11_gram14_checked : box22827_11_gram14.checkToFrom row22827Orientation.signs (fun _ => false) box22827_11_gram13_left = true :=
  Tree.checkToFrom_close_eq box22827_11_gram14_run (by decide +kernel)

private def box22827_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_11_gram13_right.bind (run row22827Orientation.signs 13 0x825353828532857185b7b7a471848764826484bab4a6427676a4))).map Grid.toRows)
private def box22827_11_gram15_run0 : Option (Grid 12) := box22827_11_gram15_run0Rows.map Grid.ofRows
private theorem box22827_11_gram15_run0_eq : (box22827_11_gram13_right.bind (run row22827Orientation.signs 13 0x825353828532857185b7b7a471848764826484bab4a6427676a4)) = box22827_11_gram15_run0 := by decide +kernel

private theorem box22827_11_gram15_run : box22827_11_gram13_right.bind (run row22827Orientation.signs 13 0x825353828532857185b7b7a471848764826484bab4a6427676a4) = box22827_11_gram15_run0 :=
  box22827_11_gram15_run0_eq

def box22827_11_gram15 : Tree 12 := .close 13 0x825353828532857185b7b7a471848764826484bab4a6427676a4
private theorem box22827_11_gram15_checked : box22827_11_gram15.checkToFrom row22827Orientation.signs (fun _ => false) box22827_11_gram13_right = true :=
  Tree.checkToFrom_close_eq box22827_11_gram15_run (by decide +kernel)

def box22827_11_gram13 : Tree 12 := .split 1 0xb486 6 10 (71126985628273) box22827_11_gram14 box22827_11_gram15
private theorem box22827_11_gram13_checked : box22827_11_gram13.checkToFrom row22827Orientation.signs (fun _ => false) box22827_11_gram12_left = true :=
  Tree.checkToFrom_split_eq box22827_11_gram13_run box22827_11_gram13_left_eq box22827_11_gram13_right_eq box22827_11_gram14_checked box22827_11_gram15_checked

private def box22827_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_11_gram12_right.bind (run row22827Orientation.signs 25 0x32b8b2a8b387a28787b53285b375825353827562321065b82153658253828532857185b78764826484bab4a6b486427676a4))).map Grid.toRows)
private def box22827_11_gram16_run0 : Option (Grid 12) := box22827_11_gram16_run0Rows.map Grid.ofRows
private theorem box22827_11_gram16_run0_eq : (box22827_11_gram12_right.bind (run row22827Orientation.signs 25 0x32b8b2a8b387a28787b53285b375825353827562321065b82153658253828532857185b78764826484bab4a6b486427676a4)) = box22827_11_gram16_run0 := by decide +kernel

private theorem box22827_11_gram16_run : box22827_11_gram12_right.bind (run row22827Orientation.signs 25 0x32b8b2a8b387a28787b53285b375825353827562321065b82153658253828532857185b78764826484bab4a6b486427676a4) = box22827_11_gram16_run0 :=
  box22827_11_gram16_run0_eq

def box22827_11_gram16 : Tree 12 := .close 25 0x32b8b2a8b387a28787b53285b375825353827562321065b82153658253828532857185b78764826484bab4a6b486427676a4
private theorem box22827_11_gram16_checked : box22827_11_gram16.checkToFrom row22827Orientation.signs (fun _ => false) box22827_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box22827_11_gram16_run (by decide +kernel)

def box22827_11_gram12 : Tree 12 := .split 4 0x85b665b7b8a676a4 4 6 (-44083564981068) box22827_11_gram13 box22827_11_gram16
private theorem box22827_11_gram12_checked : box22827_11_gram12.checkToFrom row22827Orientation.signs (fun _ => false) box22827_11_gram11_left = true :=
  Tree.checkToFrom_split_eq box22827_11_gram12_run box22827_11_gram12_left_eq box22827_11_gram12_right_eq box22827_11_gram13_checked box22827_11_gram16_checked

private def box22827_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_11_gram11_right.bind (run row22827Orientation.signs 4 0x983263a8b8a692a6))).map Grid.toRows)
private def box22827_11_gram17_run0 : Option (Grid 12) := box22827_11_gram17_run0Rows.map Grid.ofRows
private theorem box22827_11_gram17_run0_eq : (box22827_11_gram11_right.bind (run row22827Orientation.signs 4 0x983263a8b8a692a6)) = box22827_11_gram17_run0 := by decide +kernel

private theorem box22827_11_gram17_run : box22827_11_gram11_right.bind (run row22827Orientation.signs 4 0x983263a8b8a692a6) = box22827_11_gram17_run0 :=
  box22827_11_gram17_run0_eq

private def box22827_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_11_gram17_run0 0 0 4 6 (-44083564981068) false).map Grid.toRows)
private def box22827_11_gram17_left : Option (Grid 12) := box22827_11_gram17_leftRows.map Grid.ofRows
private theorem box22827_11_gram17_left_eq : splitChild? row22827Orientation.signs box22827_11_gram17_run0 0 0 4 6 (-44083564981068) false = box22827_11_gram17_left := by decide +kernel

private def box22827_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_11_gram17_run0 0 0 4 6 (-44083564981068) true).map Grid.toRows)
private def box22827_11_gram17_right : Option (Grid 12) := box22827_11_gram17_rightRows.map Grid.ofRows
private theorem box22827_11_gram17_right_eq : splitChild? row22827Orientation.signs box22827_11_gram17_run0 0 0 4 6 (-44083564981068) true = box22827_11_gram17_right := by decide +kernel

private def box22827_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_11_gram17_left.bind (run row22827Orientation.signs 12 0x73b9b37573b9b38663a9b9869764657298a6b48676a4a964))).map Grid.toRows)
private def box22827_11_gram18_run0 : Option (Grid 12) := box22827_11_gram18_run0Rows.map Grid.ofRows
private theorem box22827_11_gram18_run0_eq : (box22827_11_gram17_left.bind (run row22827Orientation.signs 12 0x73b9b37573b9b38663a9b9869764657298a6b48676a4a964)) = box22827_11_gram18_run0 := by decide +kernel

private theorem box22827_11_gram18_run : box22827_11_gram17_left.bind (run row22827Orientation.signs 12 0x73b9b37573b9b38663a9b9869764657298a6b48676a4a964) = box22827_11_gram18_run0 :=
  box22827_11_gram18_run0_eq

private def box22827_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_11_gram18_run0 0 0 6 10 (88504863038651) false).map Grid.toRows)
private def box22827_11_gram18_left : Option (Grid 12) := box22827_11_gram18_leftRows.map Grid.ofRows
private theorem box22827_11_gram18_left_eq : splitChild? row22827Orientation.signs box22827_11_gram18_run0 0 0 6 10 (88504863038651) false = box22827_11_gram18_left := by decide +kernel

private def box22827_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_11_gram18_run0 0 0 6 10 (88504863038651) true).map Grid.toRows)
private def box22827_11_gram18_right : Option (Grid 12) := box22827_11_gram18_rightRows.map Grid.ofRows
private theorem box22827_11_gram18_right_eq : splitChild? row22827Orientation.signs box22827_11_gram18_run0 0 0 6 10 (88504863038651) true = box22827_11_gram18_right := by decide +kernel

private def box22827_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_11_gram18_left.bind (run row22827Orientation.signs 18 0x825353828532857185b7b7a47194918497648764826485b6b8a698a6b4a684a6427676a4))).map Grid.toRows)
private def box22827_11_gram19_run0 : Option (Grid 12) := box22827_11_gram19_run0Rows.map Grid.ofRows
private theorem box22827_11_gram19_run0_eq : (box22827_11_gram18_left.bind (run row22827Orientation.signs 18 0x825353828532857185b7b7a47194918497648764826485b6b8a698a6b4a684a6427676a4)) = box22827_11_gram19_run0 := by decide +kernel

private theorem box22827_11_gram19_run : box22827_11_gram18_left.bind (run row22827Orientation.signs 18 0x825353828532857185b7b7a47194918497648764826485b6b8a698a6b4a684a6427676a4) = box22827_11_gram19_run0 :=
  box22827_11_gram19_run0_eq

def box22827_11_gram19 : Tree 12 := .close 18 0x825353828532857185b7b7a47194918497648764826485b6b8a698a6b4a684a6427676a4
private theorem box22827_11_gram19_checked : box22827_11_gram19.checkToFrom row22827Orientation.signs (fun _ => false) box22827_11_gram18_left = true :=
  Tree.checkToFrom_close_eq box22827_11_gram19_run (by decide +kernel)

private def box22827_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_11_gram18_right.bind (run row22827Orientation.signs 15 0x63b8b386b375b7a4b89373b963b963a8b398b9a6b8a698a6b4a6b375a964))).map Grid.toRows)
private def box22827_11_gram20_run0 : Option (Grid 12) := box22827_11_gram20_run0Rows.map Grid.ofRows
private theorem box22827_11_gram20_run0_eq : (box22827_11_gram18_right.bind (run row22827Orientation.signs 15 0x63b8b386b375b7a4b89373b963b963a8b398b9a6b8a698a6b4a6b375a964)) = box22827_11_gram20_run0 := by decide +kernel

private theorem box22827_11_gram20_run : box22827_11_gram18_right.bind (run row22827Orientation.signs 15 0x63b8b386b375b7a4b89373b963b963a8b398b9a6b8a698a6b4a6b375a964) = box22827_11_gram20_run0 :=
  box22827_11_gram20_run0_eq

def box22827_11_gram20 : Tree 12 := .close 15 0x63b8b386b375b7a4b89373b963b963a8b398b9a6b8a698a6b4a6b375a964
private theorem box22827_11_gram20_checked : box22827_11_gram20.checkToFrom row22827Orientation.signs (fun _ => false) box22827_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box22827_11_gram20_run (by decide +kernel)

def box22827_11_gram18 : Tree 12 := .split 12 0x73b9b37573b9b38663a9b9869764657298a6b48676a4a964 6 10 (88504863038651) box22827_11_gram19 box22827_11_gram20
private theorem box22827_11_gram18_checked : box22827_11_gram18.checkToFrom row22827Orientation.signs (fun _ => false) box22827_11_gram17_left = true :=
  Tree.checkToFrom_split_eq box22827_11_gram18_run box22827_11_gram18_left_eq box22827_11_gram18_right_eq box22827_11_gram19_checked box22827_11_gram20_checked

private def box22827_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_11_gram17_right.bind (run row22827Orientation.signs 12 0x8510803285b687648264806484ba65b7b4a6b486427676a4))).map Grid.toRows)
private def box22827_11_gram21_run0 : Option (Grid 12) := box22827_11_gram21_run0Rows.map Grid.ofRows
private theorem box22827_11_gram21_run0_eq : (box22827_11_gram17_right.bind (run row22827Orientation.signs 12 0x8510803285b687648264806484ba65b7b4a6b486427676a4)) = box22827_11_gram21_run0 := by decide +kernel

private theorem box22827_11_gram21_run : box22827_11_gram17_right.bind (run row22827Orientation.signs 12 0x8510803285b687648264806484ba65b7b4a6b486427676a4) = box22827_11_gram21_run0 :=
  box22827_11_gram21_run0_eq

private def box22827_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_11_gram21_run0 0 0 6 10 (88504863038651) false).map Grid.toRows)
private def box22827_11_gram21_left : Option (Grid 12) := box22827_11_gram21_leftRows.map Grid.ofRows
private theorem box22827_11_gram21_left_eq : splitChild? row22827Orientation.signs box22827_11_gram21_run0 0 0 6 10 (88504863038651) false = box22827_11_gram21_left := by decide +kernel

private def box22827_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_11_gram21_run0 0 0 6 10 (88504863038651) true).map Grid.toRows)
private def box22827_11_gram21_right : Option (Grid 12) := box22827_11_gram21_rightRows.map Grid.ofRows
private theorem box22827_11_gram21_right_eq : splitChild? row22827Orientation.signs box22827_11_gram21_run0 0 0 6 10 (88504863038651) true = box22827_11_gram21_right := by decide +kernel

private def box22827_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_11_gram21_left.bind (run row22827Orientation.signs 11 0x82535382853285b7b7a487648264b4a684a6427676a4))).map Grid.toRows)
private def box22827_11_gram22_run0 : Option (Grid 12) := box22827_11_gram22_run0Rows.map Grid.ofRows
private theorem box22827_11_gram22_run0_eq : (box22827_11_gram21_left.bind (run row22827Orientation.signs 11 0x82535382853285b7b7a487648264b4a684a6427676a4)) = box22827_11_gram22_run0 := by decide +kernel

private theorem box22827_11_gram22_run : box22827_11_gram21_left.bind (run row22827Orientation.signs 11 0x82535382853285b7b7a487648264b4a684a6427676a4) = box22827_11_gram22_run0 :=
  box22827_11_gram22_run0_eq

def box22827_11_gram22 : Tree 12 := .close 11 0x82535382853285b7b7a487648264b4a684a6427676a4
private theorem box22827_11_gram22_checked : box22827_11_gram22.checkToFrom row22827Orientation.signs (fun _ => false) box22827_11_gram21_left = true :=
  Tree.checkToFrom_close_eq box22827_11_gram22_run (by decide +kernel)

private def box22827_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_11_gram21_right.bind (run row22827Orientation.signs 8 0x3120328582642153538284ba85b7b8a6))).map Grid.toRows)
private def box22827_11_gram23_run0 : Option (Grid 12) := box22827_11_gram23_run0Rows.map Grid.ofRows
private theorem box22827_11_gram23_run0_eq : (box22827_11_gram21_right.bind (run row22827Orientation.signs 8 0x3120328582642153538284ba85b7b8a6)) = box22827_11_gram23_run0 := by decide +kernel

private theorem box22827_11_gram23_run : box22827_11_gram21_right.bind (run row22827Orientation.signs 8 0x3120328582642153538284ba85b7b8a6) = box22827_11_gram23_run0 :=
  box22827_11_gram23_run0_eq

def box22827_11_gram23 : Tree 12 := .close 8 0x3120328582642153538284ba85b7b8a6
private theorem box22827_11_gram23_checked : box22827_11_gram23.checkToFrom row22827Orientation.signs (fun _ => false) box22827_11_gram21_right = true :=
  Tree.checkToFrom_close_eq box22827_11_gram23_run (by decide +kernel)

def box22827_11_gram21 : Tree 12 := .split 12 0x8510803285b687648264806484ba65b7b4a6b486427676a4 6 10 (88504863038651) box22827_11_gram22 box22827_11_gram23
private theorem box22827_11_gram21_checked : box22827_11_gram21.checkToFrom row22827Orientation.signs (fun _ => false) box22827_11_gram17_right = true :=
  Tree.checkToFrom_split_eq box22827_11_gram21_run box22827_11_gram21_left_eq box22827_11_gram21_right_eq box22827_11_gram22_checked box22827_11_gram23_checked

def box22827_11_gram17 : Tree 12 := .split 4 0x983263a8b8a692a6 4 6 (-44083564981068) box22827_11_gram18 box22827_11_gram21
private theorem box22827_11_gram17_checked : box22827_11_gram17.checkToFrom row22827Orientation.signs (fun _ => false) box22827_11_gram11_right = true :=
  Tree.checkToFrom_split_eq box22827_11_gram17_run box22827_11_gram17_left_eq box22827_11_gram17_right_eq box22827_11_gram18_checked box22827_11_gram21_checked

def box22827_11_gram11 : Tree 12 := .split 0 0x0 6 10 (79815924333462) box22827_11_gram12 box22827_11_gram17
private theorem box22827_11_gram11_checked : box22827_11_gram11.checkToFrom row22827Orientation.signs (fun _ => false) box22827_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box22827_11_gram11_run box22827_11_gram11_left_eq box22827_11_gram11_right_eq box22827_11_gram12_checked box22827_11_gram17_checked

def box22827_11_gram3 : Tree 12 := .split 1 0x63a8 4 6 (-60484837859807) box22827_11_gram4 box22827_11_gram11
private theorem box22827_11_gram3_checked : box22827_11_gram3.checkToFrom row22827Orientation.signs (fun _ => false) box22827_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box22827_11_gram3_run box22827_11_gram3_left_eq box22827_11_gram3_right_eq box22827_11_gram4_checked box22827_11_gram11_checked

def box22827_11_gram1 : Tree 12 := .split 11 0x32102153502121303210215321303210215321303210 6 10 (62438046923084) box22827_11_gram2 box22827_11_gram3
private theorem box22827_11_gram1_checked : box22827_11_gram1.checkToFrom row22827Orientation.signs (fun _ => false) box22827_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box22827_11_gram1_run box22827_11_gram1_left_eq box22827_11_gram1_right_eq box22827_11_gram2_checked box22827_11_gram3_checked

private def box22827_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_11_gram0_right.bind (run row22827Orientation.signs 32 0xb2538253215353828510321085b6a0b62185215365b2b0628052803250818510321085b62185b253215365b2805280325081a6408510321085b62185b253215365b280325081851032102185b25321538052803285103210b0a9218580525081a0b985b6856465b2b06280323210b253215321303210b375b2732153502121303210b38673b5b893215321303210b38698632153b8712130321063a963a8a0642153a062873221303210))).map Grid.toRows)
private def box22827_11_gram24_run0 : Option (Grid 12) := box22827_11_gram24_run0Rows.map Grid.ofRows
private theorem box22827_11_gram24_run0_eq : (box22827_11_gram0_right.bind (run row22827Orientation.signs 32 0xb2538253215353828510321085b6a0b62185215365b2b0628052803250818510321085b62185b253215365b2805280325081a6408510321085b62185b253215365b280325081851032102185b25321538052803285103210b0a9218580525081a0b985b6856465b2b06280323210b253215321303210b375b2732153502121303210b38673b5b893215321303210b38698632153b8712130321063a963a8a0642153a062873221303210)) = box22827_11_gram24_run0 := by decide +kernel

private def box22827_11_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_11_gram24_run0.bind (run row22827Orientation.signs 32 0xb2538253215353828510321085b6a0b62185215365b2b0628052803250818510321085b62185b253215365b2805280325081a6408510321085b62185b253215365b280325081851032102185b25321538052803285103210b0a9218580525081a0b985b6856465b2b062))).map Grid.toRows)
private def box22827_11_gram24_run32 : Option (Grid 12) := box22827_11_gram24_run32Rows.map Grid.ofRows
private theorem box22827_11_gram24_run32_eq : (box22827_11_gram24_run0.bind (run row22827Orientation.signs 32 0xb2538253215353828510321085b6a0b62185215365b2b0628052803250818510321085b62185b253215365b2805280325081a6408510321085b62185b253215365b280325081851032102185b25321538052803285103210b0a9218580525081a0b985b6856465b2b062)) = box22827_11_gram24_run32 := by decide +kernel

private def box22827_11_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_11_gram24_run32.bind (run row22827Orientation.signs 21 0xb2538253215353828510321085b6a0b62185215365b2b0628052803250818510321085b62185b2532153))).map Grid.toRows)
private def box22827_11_gram24_run64 : Option (Grid 12) := box22827_11_gram24_run64Rows.map Grid.ofRows
private theorem box22827_11_gram24_run64_eq : (box22827_11_gram24_run32.bind (run row22827Orientation.signs 21 0xb2538253215353828510321085b6a0b62185215365b2b0628052803250818510321085b62185b2532153)) = box22827_11_gram24_run64 := by decide +kernel

private theorem box22827_11_gram24_run : box22827_11_gram0_right.bind (run row22827Orientation.signs 85 0xb2538253215353828510321085b6a0b62185215365b2b0628052803250818510321085b62185b253215365b2805280325081a6408510321085b62185b253215365b280325081851032102185b25321538052803285103210b0a9218580525081a0b985b6856465b2b06280323210b253215321303210b375b2732153502121303210b38673b5b893215321303210b38698632153b8712130321063a963a8a0642153a062873221303210) = box22827_11_gram24_run64 :=
  run_from_eq row22827Orientation.signs 32 53 0xb2538253215353828510321085b6a0b62185215365b2b0628052803250818510321085b62185b253215365b2805280325081a6408510321085b62185b253215365b280325081851032102185b25321538052803285103210b0a9218580525081a0b985b6856465b2b06280323210b253215321303210b375b2732153502121303210b38673b5b893215321303210b38698632153b8712130321063a963a8a0642153a062873221303210 box22827_11_gram24_run0_eq (run_from_eq row22827Orientation.signs 32 21 0xb2538253215353828510321085b6a0b62185215365b2b0628052803250818510321085b62185b253215365b2805280325081a6408510321085b62185b253215365b280325081851032102185b25321538052803285103210b0a9218580525081a0b985b6856465b2b062 box22827_11_gram24_run32_eq (box22827_11_gram24_run64_eq))

private def box22827_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_11_gram24_run64 0 0 6 10 (131088839928478) false).map Grid.toRows)
private def box22827_11_gram24_left : Option (Grid 12) := box22827_11_gram24_leftRows.map Grid.ofRows
private theorem box22827_11_gram24_left_eq : splitChild? row22827Orientation.signs box22827_11_gram24_run64 0 0 6 10 (131088839928478) false = box22827_11_gram24_left := by decide +kernel

private def box22827_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_11_gram24_run64 0 0 6 10 (131088839928478) true).map Grid.toRows)
private def box22827_11_gram24_right : Option (Grid 12) := box22827_11_gram24_rightRows.map Grid.ofRows
private theorem box22827_11_gram24_right_eq : splitChild? row22827Orientation.signs box22827_11_gram24_run64 0 0 6 10 (131088839928478) true = box22827_11_gram24_right := by decide +kernel

private def box22827_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_11_gram24_left.bind (run row22827Orientation.signs 8 0xa296a286928692838253538285323210))).map Grid.toRows)
private def box22827_11_gram25_run0 : Option (Grid 12) := box22827_11_gram25_run0Rows.map Grid.ofRows
private theorem box22827_11_gram25_run0_eq : (box22827_11_gram24_left.bind (run row22827Orientation.signs 8 0xa296a286928692838253538285323210)) = box22827_11_gram25_run0 := by decide +kernel

private theorem box22827_11_gram25_run : box22827_11_gram24_left.bind (run row22827Orientation.signs 8 0xa296a286928692838253538285323210) = box22827_11_gram25_run0 :=
  box22827_11_gram25_run0_eq

def box22827_11_gram25 : Tree 12 := .close 8 0xa296a286928692838253538285323210
private theorem box22827_11_gram25_checked : box22827_11_gram25.checkToFrom row22827Orientation.signs (fun _ => false) box22827_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box22827_11_gram25_run (by decide +kernel)

private def box22827_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_11_gram24_right.bind (run row22827Orientation.signs 11 0x4286427676b576a4825365b253828532428164a03210))).map Grid.toRows)
private def box22827_11_gram26_run0 : Option (Grid 12) := box22827_11_gram26_run0Rows.map Grid.ofRows
private theorem box22827_11_gram26_run0_eq : (box22827_11_gram24_right.bind (run row22827Orientation.signs 11 0x4286427676b576a4825365b253828532428164a03210)) = box22827_11_gram26_run0 := by decide +kernel

private theorem box22827_11_gram26_run : box22827_11_gram24_right.bind (run row22827Orientation.signs 11 0x4286427676b576a4825365b253828532428164a03210) = box22827_11_gram26_run0 :=
  box22827_11_gram26_run0_eq

def box22827_11_gram26 : Tree 12 := .close 11 0x4286427676b576a4825365b253828532428164a03210
private theorem box22827_11_gram26_checked : box22827_11_gram26.checkToFrom row22827Orientation.signs (fun _ => false) box22827_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box22827_11_gram26_run (by decide +kernel)

def box22827_11_gram24 : Tree 12 := .split 85 0xb2538253215353828510321085b6a0b62185215365b2b0628052803250818510321085b62185b253215365b2805280325081a6408510321085b62185b253215365b280325081851032102185b25321538052803285103210b0a9218580525081a0b985b6856465b2b06280323210b253215321303210b375b2732153502121303210b38673b5b893215321303210b38698632153b8712130321063a963a8a0642153a062873221303210 6 10 (131088839928478) box22827_11_gram25 box22827_11_gram26
private theorem box22827_11_gram24_checked : box22827_11_gram24.checkToFrom row22827Orientation.signs (fun _ => false) box22827_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box22827_11_gram24_run box22827_11_gram24_left_eq box22827_11_gram24_right_eq box22827_11_gram25_checked box22827_11_gram26_checked

def box22827_11_gram0 : Tree 12 := .split 26 0x215321303210215321303210215321303210b3752153543164902130321064b9b3a9b096b1752153a38273824382735132802130 6 10 (97193801743840) box22827_11_gram1 box22827_11_gram24
private theorem box22827_11_gram0_checked : box22827_11_gram0.checkToFrom row22827Orientation.signs (fun _ => false) box22827_11_start = true :=
  Tree.checkToFrom_split_eq box22827_11_gram0_run box22827_11_gram0_left_eq box22827_11_gram0_right_eq box22827_11_gram1_checked box22827_11_gram24_checked

def box22827_11 : CoherenceTree 12 := .box box22827_11_gram0

theorem box22827_11_checked : box22827_11.withAngles row22827Pattern row22827Orientation.signs row22827Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22827Pattern) (s := row22827Orientation.signs) (cuts := row22827Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box22827_11_gram0)
    box22827_11_start_eq box22827_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
