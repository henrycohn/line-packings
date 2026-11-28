module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23072 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23072_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23072Pattern row23072Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box23072_7_start : Option (Grid 12) := box23072_7_startRows.map Grid.ofRows
private theorem box23072_7_start_eq : (some (angleStart row23072Pattern row23072Cuts (206373934487043, 206743370393976))) = box23072_7_start := by decide +kernel

private def box23072_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_7_start.bind (run row23072Orientation.signs 10 0x215376a2a2767385a06476a2a062649021303210))).map Grid.toRows)
private def box23072_7_gram0_run0 : Option (Grid 12) := box23072_7_gram0_run0Rows.map Grid.ofRows
private theorem box23072_7_gram0_run0_eq : (box23072_7_start.bind (run row23072Orientation.signs 10 0x215376a2a2767385a06476a2a062649021303210)) = box23072_7_gram0_run0 := by decide +kernel

private theorem box23072_7_gram0_run : box23072_7_start.bind (run row23072Orientation.signs 10 0x215376a2a2767385a06476a2a062649021303210) = box23072_7_gram0_run0 :=
  box23072_7_gram0_run0_eq

private def box23072_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_7_gram0_run0 0 0 1 11 (113944985933378) false).map Grid.toRows)
private def box23072_7_gram0_left : Option (Grid 12) := box23072_7_gram0_leftRows.map Grid.ofRows
private theorem box23072_7_gram0_left_eq : splitChild? row23072Orientation.signs box23072_7_gram0_run0 0 0 1 11 (113944985933378) false = box23072_7_gram0_left := by decide +kernel

private def box23072_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_7_gram0_run0 0 0 1 11 (113944985933378) true).map Grid.toRows)
private def box23072_7_gram0_right : Option (Grid 12) := box23072_7_gram0_rightRows.map Grid.ofRows
private theorem box23072_7_gram0_right_eq : splitChild? row23072Orientation.signs box23072_7_gram0_run0 0 0 1 11 (113944985933378) true = box23072_7_gram0_right := by decide +kernel

private def box23072_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_7_gram0_left.bind (run row23072Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box23072_7_gram1_run0 : Option (Grid 12) := box23072_7_gram1_run0Rows.map Grid.ofRows
private theorem box23072_7_gram1_run0_eq : (box23072_7_gram0_left.bind (run row23072Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210)) = box23072_7_gram1_run0 := by decide +kernel

private theorem box23072_7_gram1_run : box23072_7_gram0_left.bind (run row23072Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210) = box23072_7_gram1_run0 :=
  box23072_7_gram1_run0_eq

private def box23072_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_7_gram1_run0 0 0 1 11 (67545793703079) false).map Grid.toRows)
private def box23072_7_gram1_left : Option (Grid 12) := box23072_7_gram1_leftRows.map Grid.ofRows
private theorem box23072_7_gram1_left_eq : splitChild? row23072Orientation.signs box23072_7_gram1_run0 0 0 1 11 (67545793703079) false = box23072_7_gram1_left := by decide +kernel

private def box23072_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_7_gram1_run0 0 0 1 11 (67545793703079) true).map Grid.toRows)
private def box23072_7_gram1_right : Option (Grid 12) := box23072_7_gram1_rightRows.map Grid.ofRows
private theorem box23072_7_gram1_right_eq : splitChild? row23072Orientation.signs box23072_7_gram1_run0 0 0 1 11 (67545793703079) true = box23072_7_gram1_right := by decide +kernel

private def box23072_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_7_gram1_left.bind (run row23072Orientation.signs 1 0x7062))).map Grid.toRows)
private def box23072_7_gram2_run0 : Option (Grid 12) := box23072_7_gram2_run0Rows.map Grid.ofRows
private theorem box23072_7_gram2_run0_eq : (box23072_7_gram1_left.bind (run row23072Orientation.signs 1 0x7062)) = box23072_7_gram2_run0 := by decide +kernel

private theorem box23072_7_gram2_run : box23072_7_gram1_left.bind (run row23072Orientation.signs 1 0x7062) = box23072_7_gram2_run0 :=
  box23072_7_gram2_run0_eq

private def box23072_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_7_gram2_run0 0 0 0 5 (163724394007018) false).map Grid.toRows)
private def box23072_7_gram2_left : Option (Grid 12) := box23072_7_gram2_leftRows.map Grid.ofRows
private theorem box23072_7_gram2_left_eq : splitChild? row23072Orientation.signs box23072_7_gram2_run0 0 0 0 5 (163724394007018) false = box23072_7_gram2_left := by decide +kernel

private def box23072_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_7_gram2_run0 0 0 0 5 (163724394007018) true).map Grid.toRows)
private def box23072_7_gram2_right : Option (Grid 12) := box23072_7_gram2_rightRows.map Grid.ofRows
private theorem box23072_7_gram2_right_eq : splitChild? row23072Orientation.signs box23072_7_gram2_run0 0 0 0 5 (163724394007018) true = box23072_7_gram2_right := by decide +kernel

private def box23072_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_7_gram2_left.bind (run row23072Orientation.signs 32 0x61a461b2b261b2516490215021303210a1b8a8b761a461526052b7815021215021303210a1b8a8b7715365727532b781b7515021213053207120321073857153705376a2a2b1b25121505310))).map Grid.toRows)
private def box23072_7_gram3_run0 : Option (Grid 12) := box23072_7_gram3_run0Rows.map Grid.ofRows
private theorem box23072_7_gram3_run0_eq : (box23072_7_gram2_left.bind (run row23072Orientation.signs 32 0x61a461b2b261b2516490215021303210a1b8a8b761a461526052b7815021215021303210a1b8a8b7715365727532b781b7515021213053207120321073857153705376a2a2b1b25121505310)) = box23072_7_gram3_run0 := by decide +kernel

private def box23072_7_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_7_gram3_run0.bind (run row23072Orientation.signs 6 0x61a461b2b261b25164902150))).map Grid.toRows)
private def box23072_7_gram3_run32 : Option (Grid 12) := box23072_7_gram3_run32Rows.map Grid.ofRows
private theorem box23072_7_gram3_run32_eq : (box23072_7_gram3_run0.bind (run row23072Orientation.signs 6 0x61a461b2b261b25164902150)) = box23072_7_gram3_run32 := by decide +kernel

private theorem box23072_7_gram3_run : box23072_7_gram2_left.bind (run row23072Orientation.signs 38 0x61a461b2b261b2516490215021303210a1b8a8b761a461526052b7815021215021303210a1b8a8b7715365727532b781b7515021213053207120321073857153705376a2a2b1b25121505310) = box23072_7_gram3_run32 :=
  run_from_eq row23072Orientation.signs 32 6 0x61a461b2b261b2516490215021303210a1b8a8b761a461526052b7815021215021303210a1b8a8b7715365727532b781b7515021213053207120321073857153705376a2a2b1b25121505310 box23072_7_gram3_run0_eq (box23072_7_gram3_run32_eq)

def box23072_7_gram3 : Tree 12 := .close 38 0x61a461b2b261b2516490215021303210a1b8a8b761a461526052b7815021215021303210a1b8a8b7715365727532b781b7515021213053207120321073857153705376a2a2b1b25121505310
private theorem box23072_7_gram3_checked : box23072_7_gram3.checkToFrom row23072Orientation.signs (fun _ => false) box23072_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box23072_7_gram3_run (by decide +kernel)

private def box23072_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_7_gram2_right.bind (run row23072Orientation.signs 2 0x73855310))).map Grid.toRows)
private def box23072_7_gram4_run0 : Option (Grid 12) := box23072_7_gram4_run0Rows.map Grid.ofRows
private theorem box23072_7_gram4_run0_eq : (box23072_7_gram2_right.bind (run row23072Orientation.signs 2 0x73855310)) = box23072_7_gram4_run0 := by decide +kernel

private theorem box23072_7_gram4_run : box23072_7_gram2_right.bind (run row23072Orientation.signs 2 0x73855310) = box23072_7_gram4_run0 :=
  box23072_7_gram4_run0_eq

private def box23072_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_7_gram4_run0 0 0 1 11 (44346197587929) false).map Grid.toRows)
private def box23072_7_gram4_left : Option (Grid 12) := box23072_7_gram4_leftRows.map Grid.ofRows
private theorem box23072_7_gram4_left_eq : splitChild? row23072Orientation.signs box23072_7_gram4_run0 0 0 1 11 (44346197587929) false = box23072_7_gram4_left := by decide +kernel

private def box23072_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_7_gram4_run0 0 0 1 11 (44346197587929) true).map Grid.toRows)
private def box23072_7_gram4_right : Option (Grid 12) := box23072_7_gram4_rightRows.map Grid.ofRows
private theorem box23072_7_gram4_right_eq : splitChild? row23072Orientation.signs box23072_7_gram4_run0 0 0 1 11 (44346197587929) true = box23072_7_gram4_right := by decide +kernel

private def box23072_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_7_gram4_left.bind (run row23072Orientation.signs 6 0xb1a4b460a1b8a8b2b251b051))).map Grid.toRows)
private def box23072_7_gram5_run0 : Option (Grid 12) := box23072_7_gram5_run0Rows.map Grid.ofRows
private theorem box23072_7_gram5_run0_eq : (box23072_7_gram4_left.bind (run row23072Orientation.signs 6 0xb1a4b460a1b8a8b2b251b051)) = box23072_7_gram5_run0 := by decide +kernel

private theorem box23072_7_gram5_run : box23072_7_gram4_left.bind (run row23072Orientation.signs 6 0xb1a4b460a1b8a8b2b251b051) = box23072_7_gram5_run0 :=
  box23072_7_gram5_run0_eq

def box23072_7_gram5 : Tree 12 := .close 6 0xb1a4b460a1b8a8b2b251b051
private theorem box23072_7_gram5_checked : box23072_7_gram5.checkToFrom row23072Orientation.signs (fun _ => false) box23072_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box23072_7_gram5_run (by decide +kernel)

private def box23072_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_7_gram4_right.bind (run row23072Orientation.signs 1 0x61b5))).map Grid.toRows)
private def box23072_7_gram6_run0 : Option (Grid 12) := box23072_7_gram6_run0Rows.map Grid.ofRows
private theorem box23072_7_gram6_run0_eq : (box23072_7_gram4_right.bind (run row23072Orientation.signs 1 0x61b5)) = box23072_7_gram6_run0 := by decide +kernel

private theorem box23072_7_gram6_run : box23072_7_gram4_right.bind (run row23072Orientation.signs 1 0x61b5) = box23072_7_gram6_run0 :=
  box23072_7_gram6_run0_eq

private def box23072_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_7_gram6_run0 0 0 0 5 (185233882200497) false).map Grid.toRows)
private def box23072_7_gram6_left : Option (Grid 12) := box23072_7_gram6_leftRows.map Grid.ofRows
private theorem box23072_7_gram6_left_eq : splitChild? row23072Orientation.signs box23072_7_gram6_run0 0 0 0 5 (185233882200497) false = box23072_7_gram6_left := by decide +kernel

private def box23072_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_7_gram6_run0 0 0 0 5 (185233882200497) true).map Grid.toRows)
private def box23072_7_gram6_right : Option (Grid 12) := box23072_7_gram6_rightRows.map Grid.ofRows
private theorem box23072_7_gram6_right_eq : splitChild? row23072Orientation.signs box23072_7_gram6_run0 0 0 0 5 (185233882200497) true = box23072_7_gram6_right := by decide +kernel

private def box23072_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_7_gram6_left.bind (run row23072Orientation.signs 24 0xb261b2512130321021b661a4b25121303210a1b8a8b7b781b75161b0213071203210715370537032b051325021505310))).map Grid.toRows)
private def box23072_7_gram7_run0 : Option (Grid 12) := box23072_7_gram7_run0Rows.map Grid.ofRows
private theorem box23072_7_gram7_run0_eq : (box23072_7_gram6_left.bind (run row23072Orientation.signs 24 0xb261b2512130321021b661a4b25121303210a1b8a8b7b781b75161b0213071203210715370537032b051325021505310)) = box23072_7_gram7_run0 := by decide +kernel

private theorem box23072_7_gram7_run : box23072_7_gram6_left.bind (run row23072Orientation.signs 24 0xb261b2512130321021b661a4b25121303210a1b8a8b7b781b75161b0213071203210715370537032b051325021505310) = box23072_7_gram7_run0 :=
  box23072_7_gram7_run0_eq

def box23072_7_gram7 : Tree 12 := .close 24 0xb261b2512130321021b661a4b25121303210a1b8a8b7b781b75161b0213071203210715370537032b051325021505310
private theorem box23072_7_gram7_checked : box23072_7_gram7.checkToFrom row23072Orientation.signs (fun _ => false) box23072_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box23072_7_gram7_run (by decide +kernel)

private def box23072_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_7_gram6_right.bind (run row23072Orientation.signs 9 0x81baa1b8a8b1a861a164a1b461b0b460b051))).map Grid.toRows)
private def box23072_7_gram8_run0 : Option (Grid 12) := box23072_7_gram8_run0Rows.map Grid.ofRows
private theorem box23072_7_gram8_run0_eq : (box23072_7_gram6_right.bind (run row23072Orientation.signs 9 0x81baa1b8a8b1a861a164a1b461b0b460b051)) = box23072_7_gram8_run0 := by decide +kernel

private theorem box23072_7_gram8_run : box23072_7_gram6_right.bind (run row23072Orientation.signs 9 0x81baa1b8a8b1a861a164a1b461b0b460b051) = box23072_7_gram8_run0 :=
  box23072_7_gram8_run0_eq

def box23072_7_gram8 : Tree 12 := .close 9 0x81baa1b8a8b1a861a164a1b461b0b460b051
private theorem box23072_7_gram8_checked : box23072_7_gram8.checkToFrom row23072Orientation.signs (fun _ => false) box23072_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box23072_7_gram8_run (by decide +kernel)

def box23072_7_gram6 : Tree 12 := .split 1 0x61b5 0 5 (185233882200497) box23072_7_gram7 box23072_7_gram8
private theorem box23072_7_gram6_checked : box23072_7_gram6.checkToFrom row23072Orientation.signs (fun _ => false) box23072_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box23072_7_gram6_run box23072_7_gram6_left_eq box23072_7_gram6_right_eq box23072_7_gram7_checked box23072_7_gram8_checked

def box23072_7_gram4 : Tree 12 := .split 2 0x73855310 1 11 (44346197587929) box23072_7_gram5 box23072_7_gram6
private theorem box23072_7_gram4_checked : box23072_7_gram4.checkToFrom row23072Orientation.signs (fun _ => false) box23072_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box23072_7_gram4_run box23072_7_gram4_left_eq box23072_7_gram4_right_eq box23072_7_gram5_checked box23072_7_gram6_checked

def box23072_7_gram2 : Tree 12 := .split 1 0x7062 0 5 (163724394007018) box23072_7_gram3 box23072_7_gram4
private theorem box23072_7_gram2_checked : box23072_7_gram2.checkToFrom row23072Orientation.signs (fun _ => false) box23072_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box23072_7_gram2_run box23072_7_gram2_left_eq box23072_7_gram2_right_eq box23072_7_gram3_checked box23072_7_gram4_checked

private theorem box23072_7_gram9_run : box23072_7_gram1_right.bind (run row23072Orientation.signs 0 0x0) = box23072_7_gram1_right :=
  run_from_zero row23072Orientation.signs 0 box23072_7_gram1_right

private def box23072_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_7_gram1_right 0 0 0 5 (163724394007018) false).map Grid.toRows)
private def box23072_7_gram9_left : Option (Grid 12) := box23072_7_gram9_leftRows.map Grid.ofRows
private theorem box23072_7_gram9_left_eq : splitChild? row23072Orientation.signs box23072_7_gram1_right 0 0 0 5 (163724394007018) false = box23072_7_gram9_left := by decide +kernel

private def box23072_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_7_gram1_right 0 0 0 5 (163724394007018) true).map Grid.toRows)
private def box23072_7_gram9_right : Option (Grid 12) := box23072_7_gram9_rightRows.map Grid.ofRows
private theorem box23072_7_gram9_right_eq : splitChild? row23072Orientation.signs box23072_7_gram1_right 0 0 0 5 (163724394007018) true = box23072_7_gram9_right := by decide +kernel

private def box23072_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_7_gram9_left.bind (run row23072Orientation.signs 24 0x503150212150213053203210215332515321502121502130532032105021215021303210502121502130321050212150))).map Grid.toRows)
private def box23072_7_gram10_run0 : Option (Grid 12) := box23072_7_gram10_run0Rows.map Grid.ofRows
private theorem box23072_7_gram10_run0_eq : (box23072_7_gram9_left.bind (run row23072Orientation.signs 24 0x503150212150213053203210215332515321502121502130532032105021215021303210502121502130321050212150)) = box23072_7_gram10_run0 := by decide +kernel

private theorem box23072_7_gram10_run : box23072_7_gram9_left.bind (run row23072Orientation.signs 24 0x503150212150213053203210215332515321502121502130532032105021215021303210502121502130321050212150) = box23072_7_gram10_run0 :=
  box23072_7_gram10_run0_eq

def box23072_7_gram10 : Tree 12 := .close 24 0x503150212150213053203210215332515321502121502130532032105021215021303210502121502130321050212150
private theorem box23072_7_gram10_checked : box23072_7_gram10.checkToFrom row23072Orientation.signs (fun _ => false) box23072_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box23072_7_gram10_run (by decide +kernel)

private theorem box23072_7_gram11_run : box23072_7_gram9_right.bind (run row23072Orientation.signs 0 0x0) = box23072_7_gram9_right :=
  run_from_zero row23072Orientation.signs 0 box23072_7_gram9_right

private def box23072_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_7_gram9_right 0 0 1 11 (90745389818228) false).map Grid.toRows)
private def box23072_7_gram11_left : Option (Grid 12) := box23072_7_gram11_leftRows.map Grid.ofRows
private theorem box23072_7_gram11_left_eq : splitChild? row23072Orientation.signs box23072_7_gram9_right 0 0 1 11 (90745389818228) false = box23072_7_gram11_left := by decide +kernel

private def box23072_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_7_gram9_right 0 0 1 11 (90745389818228) true).map Grid.toRows)
private def box23072_7_gram11_right : Option (Grid 12) := box23072_7_gram11_rightRows.map Grid.ofRows
private theorem box23072_7_gram11_right_eq : splitChild? row23072Orientation.signs box23072_7_gram9_right 0 0 1 11 (90745389818228) true = box23072_7_gram11_right := by decide +kernel

private theorem box23072_7_gram12_run : box23072_7_gram11_left.bind (run row23072Orientation.signs 0 0x0) = box23072_7_gram11_left :=
  run_from_zero row23072Orientation.signs 0 box23072_7_gram11_left

private def box23072_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_7_gram11_left 0 0 0 5 (185233882200497) false).map Grid.toRows)
private def box23072_7_gram12_left : Option (Grid 12) := box23072_7_gram12_leftRows.map Grid.ofRows
private theorem box23072_7_gram12_left_eq : splitChild? row23072Orientation.signs box23072_7_gram11_left 0 0 0 5 (185233882200497) false = box23072_7_gram12_left := by decide +kernel

private def box23072_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_7_gram11_left 0 0 0 5 (185233882200497) true).map Grid.toRows)
private def box23072_7_gram12_right : Option (Grid 12) := box23072_7_gram12_rightRows.map Grid.ofRows
private theorem box23072_7_gram12_right_eq : splitChild? row23072Orientation.signs box23072_7_gram11_left 0 0 0 5 (185233882200497) true = box23072_7_gram12_right := by decide +kernel

private def box23072_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_7_gram12_left.bind (run row23072Orientation.signs 9 0xa861a1646490a16061b5605265b061b0b051))).map Grid.toRows)
private def box23072_7_gram13_run0 : Option (Grid 12) := box23072_7_gram13_run0Rows.map Grid.ofRows
private theorem box23072_7_gram13_run0_eq : (box23072_7_gram12_left.bind (run row23072Orientation.signs 9 0xa861a1646490a16061b5605265b061b0b051)) = box23072_7_gram13_run0 := by decide +kernel

private theorem box23072_7_gram13_run : box23072_7_gram12_left.bind (run row23072Orientation.signs 9 0xa861a1646490a16061b5605265b061b0b051) = box23072_7_gram13_run0 :=
  box23072_7_gram13_run0_eq

private def box23072_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_7_gram13_run0 0 0 1 11 (79145591760653) false).map Grid.toRows)
private def box23072_7_gram13_left : Option (Grid 12) := box23072_7_gram13_leftRows.map Grid.ofRows
private theorem box23072_7_gram13_left_eq : splitChild? row23072Orientation.signs box23072_7_gram13_run0 0 0 1 11 (79145591760653) false = box23072_7_gram13_left := by decide +kernel

private def box23072_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_7_gram13_run0 0 0 1 11 (79145591760653) true).map Grid.toRows)
private def box23072_7_gram13_right : Option (Grid 12) := box23072_7_gram13_rightRows.map Grid.ofRows
private theorem box23072_7_gram13_right_eq : splitChild? row23072Orientation.signs box23072_7_gram13_run0 0 0 1 11 (79145591760653) true = box23072_7_gram13_right := by decide +kernel

private def box23072_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_7_gram13_left.bind (run row23072Orientation.signs 3 0xba81a1b8a8b1))).map Grid.toRows)
private def box23072_7_gram14_run0 : Option (Grid 12) := box23072_7_gram14_run0Rows.map Grid.ofRows
private theorem box23072_7_gram14_run0_eq : (box23072_7_gram13_left.bind (run row23072Orientation.signs 3 0xba81a1b8a8b1)) = box23072_7_gram14_run0 := by decide +kernel

private theorem box23072_7_gram14_run : box23072_7_gram13_left.bind (run row23072Orientation.signs 3 0xba81a1b8a8b1) = box23072_7_gram14_run0 :=
  box23072_7_gram14_run0_eq

def box23072_7_gram14 : Tree 12 := .close 3 0xba81a1b8a8b1
private theorem box23072_7_gram14_checked : box23072_7_gram14.checkToFrom row23072Orientation.signs (fun _ => false) box23072_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box23072_7_gram14_run (by decide +kernel)

private def box23072_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_7_gram13_right.bind (run row23072Orientation.signs 11 0xb16464b1b4a161b0b460a1b861b5a8b1a861b05161b0))).map Grid.toRows)
private def box23072_7_gram15_run0 : Option (Grid 12) := box23072_7_gram15_run0Rows.map Grid.ofRows
private theorem box23072_7_gram15_run0_eq : (box23072_7_gram13_right.bind (run row23072Orientation.signs 11 0xb16464b1b4a161b0b460a1b861b5a8b1a861b05161b0)) = box23072_7_gram15_run0 := by decide +kernel

private theorem box23072_7_gram15_run : box23072_7_gram13_right.bind (run row23072Orientation.signs 11 0xb16464b1b4a161b0b460a1b861b5a8b1a861b05161b0) = box23072_7_gram15_run0 :=
  box23072_7_gram15_run0_eq

def box23072_7_gram15 : Tree 12 := .close 11 0xb16464b1b4a161b0b460a1b861b5a8b1a861b05161b0
private theorem box23072_7_gram15_checked : box23072_7_gram15.checkToFrom row23072Orientation.signs (fun _ => false) box23072_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box23072_7_gram15_run (by decide +kernel)

def box23072_7_gram13 : Tree 12 := .split 9 0xa861a1646490a16061b5605265b061b0b051 1 11 (79145591760653) box23072_7_gram14 box23072_7_gram15
private theorem box23072_7_gram13_checked : box23072_7_gram13.checkToFrom row23072Orientation.signs (fun _ => false) box23072_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box23072_7_gram13_run box23072_7_gram13_left_eq box23072_7_gram13_right_eq box23072_7_gram14_checked box23072_7_gram15_checked

private def box23072_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_7_gram12_right.bind (run row23072Orientation.signs 7 0xa164a16061b0b490b96061b5b051))).map Grid.toRows)
private def box23072_7_gram16_run0 : Option (Grid 12) := box23072_7_gram16_run0Rows.map Grid.ofRows
private theorem box23072_7_gram16_run0_eq : (box23072_7_gram12_right.bind (run row23072Orientation.signs 7 0xa164a16061b0b490b96061b5b051)) = box23072_7_gram16_run0 := by decide +kernel

private theorem box23072_7_gram16_run : box23072_7_gram12_right.bind (run row23072Orientation.signs 7 0xa164a16061b0b490b96061b5b051) = box23072_7_gram16_run0 :=
  box23072_7_gram16_run0_eq

private def box23072_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_7_gram16_run0 0 0 1 11 (79145591760653) false).map Grid.toRows)
private def box23072_7_gram16_left : Option (Grid 12) := box23072_7_gram16_leftRows.map Grid.ofRows
private theorem box23072_7_gram16_left_eq : splitChild? row23072Orientation.signs box23072_7_gram16_run0 0 0 1 11 (79145591760653) false = box23072_7_gram16_left := by decide +kernel

private def box23072_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_7_gram16_run0 0 0 1 11 (79145591760653) true).map Grid.toRows)
private def box23072_7_gram16_right : Option (Grid 12) := box23072_7_gram16_rightRows.map Grid.ofRows
private theorem box23072_7_gram16_right_eq : splitChild? row23072Orientation.signs box23072_7_gram16_run0 0 0 1 11 (79145591760653) true = box23072_7_gram16_right := by decide +kernel

private def box23072_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_7_gram16_left.bind (run row23072Orientation.signs 6 0x41baa1b8a164a8b1a86161b0))).map Grid.toRows)
private def box23072_7_gram17_run0 : Option (Grid 12) := box23072_7_gram17_run0Rows.map Grid.ofRows
private theorem box23072_7_gram17_run0_eq : (box23072_7_gram16_left.bind (run row23072Orientation.signs 6 0x41baa1b8a164a8b1a86161b0)) = box23072_7_gram17_run0 := by decide +kernel

private theorem box23072_7_gram17_run : box23072_7_gram16_left.bind (run row23072Orientation.signs 6 0x41baa1b8a164a8b1a86161b0) = box23072_7_gram17_run0 :=
  box23072_7_gram17_run0_eq

def box23072_7_gram17 : Tree 12 := .close 6 0x41baa1b8a164a8b1a86161b0
private theorem box23072_7_gram17_checked : box23072_7_gram17.checkToFrom row23072Orientation.signs (fun _ => false) box23072_7_gram16_left = true :=
  Tree.checkToFrom_close_eq box23072_7_gram17_run (by decide +kernel)

private def box23072_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_7_gram16_right.bind (run row23072Orientation.signs 9 0x41baa1b8a8b1a861a16461b0b490b960b051))).map Grid.toRows)
private def box23072_7_gram18_run0 : Option (Grid 12) := box23072_7_gram18_run0Rows.map Grid.ofRows
private theorem box23072_7_gram18_run0_eq : (box23072_7_gram16_right.bind (run row23072Orientation.signs 9 0x41baa1b8a8b1a861a16461b0b490b960b051)) = box23072_7_gram18_run0 := by decide +kernel

private theorem box23072_7_gram18_run : box23072_7_gram16_right.bind (run row23072Orientation.signs 9 0x41baa1b8a8b1a861a16461b0b490b960b051) = box23072_7_gram18_run0 :=
  box23072_7_gram18_run0_eq

def box23072_7_gram18 : Tree 12 := .close 9 0x41baa1b8a8b1a861a16461b0b490b960b051
private theorem box23072_7_gram18_checked : box23072_7_gram18.checkToFrom row23072Orientation.signs (fun _ => false) box23072_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box23072_7_gram18_run (by decide +kernel)

def box23072_7_gram16 : Tree 12 := .split 7 0xa164a16061b0b490b96061b5b051 1 11 (79145591760653) box23072_7_gram17 box23072_7_gram18
private theorem box23072_7_gram16_checked : box23072_7_gram16.checkToFrom row23072Orientation.signs (fun _ => false) box23072_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box23072_7_gram16_run box23072_7_gram16_left_eq box23072_7_gram16_right_eq box23072_7_gram17_checked box23072_7_gram18_checked

def box23072_7_gram12 : Tree 12 := .split 0 0x0 0 5 (185233882200497) box23072_7_gram13 box23072_7_gram16
private theorem box23072_7_gram12_checked : box23072_7_gram12.checkToFrom row23072Orientation.signs (fun _ => false) box23072_7_gram11_left = true :=
  Tree.checkToFrom_split_eq box23072_7_gram12_run box23072_7_gram12_left_eq box23072_7_gram12_right_eq box23072_7_gram13_checked box23072_7_gram16_checked

private def box23072_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_7_gram11_right.bind (run row23072Orientation.signs 6 0xa16061b5651061b061b5b051))).map Grid.toRows)
private def box23072_7_gram19_run0 : Option (Grid 12) := box23072_7_gram19_run0Rows.map Grid.ofRows
private theorem box23072_7_gram19_run0_eq : (box23072_7_gram11_right.bind (run row23072Orientation.signs 6 0xa16061b5651061b061b5b051)) = box23072_7_gram19_run0 := by decide +kernel

private theorem box23072_7_gram19_run : box23072_7_gram11_right.bind (run row23072Orientation.signs 6 0xa16061b5651061b061b5b051) = box23072_7_gram19_run0 :=
  box23072_7_gram19_run0_eq

private def box23072_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_7_gram19_run0 0 0 0 5 (185233882200497) false).map Grid.toRows)
private def box23072_7_gram19_left : Option (Grid 12) := box23072_7_gram19_leftRows.map Grid.ofRows
private theorem box23072_7_gram19_left_eq : splitChild? row23072Orientation.signs box23072_7_gram19_run0 0 0 0 5 (185233882200497) false = box23072_7_gram19_left := by decide +kernel

private def box23072_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_7_gram19_run0 0 0 0 5 (185233882200497) true).map Grid.toRows)
private def box23072_7_gram19_right : Option (Grid 12) := box23072_7_gram19_rightRows.map Grid.ofRows
private theorem box23072_7_gram19_right_eq : splitChild? row23072Orientation.signs box23072_7_gram19_run0 0 0 0 5 (185233882200497) true = box23072_7_gram19_right := by decide +kernel

private def box23072_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_7_gram19_left.bind (run row23072Orientation.signs 32 0x10a3a372a072a281a871a821a3212130321082a7a164a273a253a372a5b1a281a861a3216490a164a273a253a5b186a14061a321a3b061b0649021303210a3b8a287a18761b57385a164a064825360527532a86140616490213071206510321061b5a1647153705365b260524061b351b251b32165b061b02130321061b5738565b27032b251b05121505310))).map Grid.toRows)
private def box23072_7_gram20_run0 : Option (Grid 12) := box23072_7_gram20_run0Rows.map Grid.ofRows
private theorem box23072_7_gram20_run0_eq : (box23072_7_gram19_left.bind (run row23072Orientation.signs 32 0x10a3a372a072a281a871a821a3212130321082a7a164a273a253a372a5b1a281a861a3216490a164a273a253a5b186a14061a321a3b061b0649021303210a3b8a287a18761b57385a164a064825360527532a86140616490213071206510321061b5a1647153705365b260524061b351b251b32165b061b02130321061b5738565b27032b251b05121505310)) = box23072_7_gram20_run0 := by decide +kernel

private def box23072_7_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_7_gram20_run0.bind (run row23072Orientation.signs 32 0x10a3a372a072a281a871a821a3212130321082a7a164a273a253a372a5b1a281a861a3216490a164a273a253a5b186a14061a321a3b061b0649021303210a3b8a287a18761b57385a164a064))).map Grid.toRows)
private def box23072_7_gram20_run32 : Option (Grid 12) := box23072_7_gram20_run32Rows.map Grid.ofRows
private theorem box23072_7_gram20_run32_eq : (box23072_7_gram20_run0.bind (run row23072Orientation.signs 32 0x10a3a372a072a281a871a821a3212130321082a7a164a273a253a372a5b1a281a861a3216490a164a273a253a5b186a14061a321a3b061b0649021303210a3b8a287a18761b57385a164a064)) = box23072_7_gram20_run32 := by decide +kernel

private def box23072_7_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_7_gram20_run32.bind (run row23072Orientation.signs 6 0x10a3a372a072a281a871a821))).map Grid.toRows)
private def box23072_7_gram20_run64 : Option (Grid 12) := box23072_7_gram20_run64Rows.map Grid.ofRows
private theorem box23072_7_gram20_run64_eq : (box23072_7_gram20_run32.bind (run row23072Orientation.signs 6 0x10a3a372a072a281a871a821)) = box23072_7_gram20_run64 := by decide +kernel

private theorem box23072_7_gram20_run : box23072_7_gram19_left.bind (run row23072Orientation.signs 70 0x10a3a372a072a281a871a821a3212130321082a7a164a273a253a372a5b1a281a861a3216490a164a273a253a5b186a14061a321a3b061b0649021303210a3b8a287a18761b57385a164a064825360527532a86140616490213071206510321061b5a1647153705365b260524061b351b251b32165b061b02130321061b5738565b27032b251b05121505310) = box23072_7_gram20_run64 :=
  run_from_eq row23072Orientation.signs 32 38 0x10a3a372a072a281a871a821a3212130321082a7a164a273a253a372a5b1a281a861a3216490a164a273a253a5b186a14061a321a3b061b0649021303210a3b8a287a18761b57385a164a064825360527532a86140616490213071206510321061b5a1647153705365b260524061b351b251b32165b061b02130321061b5738565b27032b251b05121505310 box23072_7_gram20_run0_eq (run_from_eq row23072Orientation.signs 32 6 0x10a3a372a072a281a871a821a3212130321082a7a164a273a253a372a5b1a281a861a3216490a164a273a253a5b186a14061a321a3b061b0649021303210a3b8a287a18761b57385a164a064 box23072_7_gram20_run32_eq (box23072_7_gram20_run64_eq))

def box23072_7_gram20 : Tree 12 := .close 70 0x10a3a372a072a281a871a821a3212130321082a7a164a273a253a372a5b1a281a861a3216490a164a273a253a5b186a14061a321a3b061b0649021303210a3b8a287a18761b57385a164a064825360527532a86140616490213071206510321061b5a1647153705365b260524061b351b251b32165b061b02130321061b5738565b27032b251b05121505310
private theorem box23072_7_gram20_checked : box23072_7_gram20.checkToFrom row23072Orientation.signs (fun _ => false) box23072_7_gram19_left = true :=
  Tree.checkToFrom_close_eq box23072_7_gram20_run (by decide +kernel)

private def box23072_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_7_gram19_right.bind (run row23072Orientation.signs 10 0x7120703265103210a16473852153b05121505310))).map Grid.toRows)
private def box23072_7_gram21_run0 : Option (Grid 12) := box23072_7_gram21_run0Rows.map Grid.ofRows
private theorem box23072_7_gram21_run0_eq : (box23072_7_gram19_right.bind (run row23072Orientation.signs 10 0x7120703265103210a16473852153b05121505310)) = box23072_7_gram21_run0 := by decide +kernel

private theorem box23072_7_gram21_run : box23072_7_gram19_right.bind (run row23072Orientation.signs 10 0x7120703265103210a16473852153b05121505310) = box23072_7_gram21_run0 :=
  box23072_7_gram21_run0_eq

private def box23072_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_7_gram21_run0 0 0 1 11 (102345187875803) false).map Grid.toRows)
private def box23072_7_gram21_left : Option (Grid 12) := box23072_7_gram21_leftRows.map Grid.ofRows
private theorem box23072_7_gram21_left_eq : splitChild? row23072Orientation.signs box23072_7_gram21_run0 0 0 1 11 (102345187875803) false = box23072_7_gram21_left := by decide +kernel

private def box23072_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_7_gram21_run0 0 0 1 11 (102345187875803) true).map Grid.toRows)
private def box23072_7_gram21_right : Option (Grid 12) := box23072_7_gram21_rightRows.map Grid.ofRows
private theorem box23072_7_gram21_right_eq : splitChild? row23072Orientation.signs box23072_7_gram21_run0 0 0 1 11 (102345187875803) true = box23072_7_gram21_right := by decide +kernel

private def box23072_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_7_gram21_left.bind (run row23072Orientation.signs 32 0x5481405184ba54b15481b4906490b46084baa8614051b460a16454b1b4906490405186a1548184baa861a16486a161b56510a16486b154b161b0b490b960b46061b5b051))).map Grid.toRows)
private def box23072_7_gram22_run0 : Option (Grid 12) := box23072_7_gram22_run0Rows.map Grid.ofRows
private theorem box23072_7_gram22_run0_eq : (box23072_7_gram21_left.bind (run row23072Orientation.signs 32 0x5481405184ba54b15481b4906490b46084baa8614051b460a16454b1b4906490405186a1548184baa861a16486a161b56510a16486b154b161b0b490b960b46061b5b051)) = box23072_7_gram22_run0 := by decide +kernel

private def box23072_7_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_7_gram22_run0.bind (run row23072Orientation.signs 2 0x54814051))).map Grid.toRows)
private def box23072_7_gram22_run32 : Option (Grid 12) := box23072_7_gram22_run32Rows.map Grid.ofRows
private theorem box23072_7_gram22_run32_eq : (box23072_7_gram22_run0.bind (run row23072Orientation.signs 2 0x54814051)) = box23072_7_gram22_run32 := by decide +kernel

private theorem box23072_7_gram22_run : box23072_7_gram21_left.bind (run row23072Orientation.signs 34 0x5481405184ba54b15481b4906490b46084baa8614051b460a16454b1b4906490405186a1548184baa861a16486a161b56510a16486b154b161b0b490b960b46061b5b051) = box23072_7_gram22_run32 :=
  run_from_eq row23072Orientation.signs 32 2 0x5481405184ba54b15481b4906490b46084baa8614051b460a16454b1b4906490405186a1548184baa861a16486a161b56510a16486b154b161b0b490b960b46061b5b051 box23072_7_gram22_run0_eq (box23072_7_gram22_run32_eq)

private def box23072_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_7_gram22_run32 0 0 0 5 (195988626297236) false).map Grid.toRows)
private def box23072_7_gram22_left : Option (Grid 12) := box23072_7_gram22_leftRows.map Grid.ofRows
private theorem box23072_7_gram22_left_eq : splitChild? row23072Orientation.signs box23072_7_gram22_run32 0 0 0 5 (195988626297236) false = box23072_7_gram22_left := by decide +kernel

private def box23072_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_7_gram22_run32 0 0 0 5 (195988626297236) true).map Grid.toRows)
private def box23072_7_gram22_right : Option (Grid 12) := box23072_7_gram22_rightRows.map Grid.ofRows
private theorem box23072_7_gram22_right_eq : splitChild? row23072Orientation.signs box23072_7_gram22_run32 0 0 0 5 (195988626297236) true = box23072_7_gram22_right := by decide +kernel

private def box23072_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_7_gram22_left.bind (run row23072Orientation.signs 25 0x41baa1b8a164a132a861a3b061b0b4906490b9603210a3b8a28761b5825365b26052a0b1b351b251b0514051215065405310))).map Grid.toRows)
private def box23072_7_gram23_run0 : Option (Grid 12) := box23072_7_gram23_run0Rows.map Grid.ofRows
private theorem box23072_7_gram23_run0_eq : (box23072_7_gram22_left.bind (run row23072Orientation.signs 25 0x41baa1b8a164a132a861a3b061b0b4906490b9603210a3b8a28761b5825365b26052a0b1b351b251b0514051215065405310)) = box23072_7_gram23_run0 := by decide +kernel

private theorem box23072_7_gram23_run : box23072_7_gram22_left.bind (run row23072Orientation.signs 25 0x41baa1b8a164a132a861a3b061b0b4906490b9603210a3b8a28761b5825365b26052a0b1b351b251b0514051215065405310) = box23072_7_gram23_run0 :=
  box23072_7_gram23_run0_eq

def box23072_7_gram23 : Tree 12 := .close 25 0x41baa1b8a164a132a861a3b061b0b4906490b9603210a3b8a28761b5825365b26052a0b1b351b251b0514051215065405310
private theorem box23072_7_gram23_checked : box23072_7_gram23.checkToFrom row23072Orientation.signs (fun _ => false) box23072_7_gram22_left = true :=
  Tree.checkToFrom_close_eq box23072_7_gram23_run (by decide +kernel)

private def box23072_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_7_gram22_right.bind (run row23072Orientation.signs 32 0xa271a2317120a1b871a671a461a4a16421a3a273a153705376a2a672a372a132a5b1a2b17461b251a231a3b061b03210a3b87385a16471532153a0b1b351b0516490325021505310))).map Grid.toRows)
private def box23072_7_gram24_run0 : Option (Grid 12) := box23072_7_gram24_run0Rows.map Grid.ofRows
private theorem box23072_7_gram24_run0_eq : (box23072_7_gram22_right.bind (run row23072Orientation.signs 32 0xa271a2317120a1b871a671a461a4a16421a3a273a153705376a2a672a372a132a5b1a2b17461b251a231a3b061b03210a3b87385a16471532153a0b1b351b0516490325021505310)) = box23072_7_gram24_run0 := by decide +kernel

private def box23072_7_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_7_gram24_run0.bind (run row23072Orientation.signs 4 0xa271a2317120a1b8))).map Grid.toRows)
private def box23072_7_gram24_run32 : Option (Grid 12) := box23072_7_gram24_run32Rows.map Grid.ofRows
private theorem box23072_7_gram24_run32_eq : (box23072_7_gram24_run0.bind (run row23072Orientation.signs 4 0xa271a2317120a1b8)) = box23072_7_gram24_run32 := by decide +kernel

private theorem box23072_7_gram24_run : box23072_7_gram22_right.bind (run row23072Orientation.signs 36 0xa271a2317120a1b871a671a461a4a16421a3a273a153705376a2a672a372a132a5b1a2b17461b251a231a3b061b03210a3b87385a16471532153a0b1b351b0516490325021505310) = box23072_7_gram24_run32 :=
  run_from_eq row23072Orientation.signs 32 4 0xa271a2317120a1b871a671a461a4a16421a3a273a153705376a2a672a372a132a5b1a2b17461b251a231a3b061b03210a3b87385a16471532153a0b1b351b0516490325021505310 box23072_7_gram24_run0_eq (box23072_7_gram24_run32_eq)

def box23072_7_gram24 : Tree 12 := .close 36 0xa271a2317120a1b871a671a461a4a16421a3a273a153705376a2a672a372a132a5b1a2b17461b251a231a3b061b03210a3b87385a16471532153a0b1b351b0516490325021505310
private theorem box23072_7_gram24_checked : box23072_7_gram24.checkToFrom row23072Orientation.signs (fun _ => false) box23072_7_gram22_right = true :=
  Tree.checkToFrom_close_eq box23072_7_gram24_run (by decide +kernel)

def box23072_7_gram22 : Tree 12 := .split 34 0x5481405184ba54b15481b4906490b46084baa8614051b460a16454b1b4906490405186a1548184baa861a16486a161b56510a16486b154b161b0b490b960b46061b5b051 0 5 (195988626297236) box23072_7_gram23 box23072_7_gram24
private theorem box23072_7_gram22_checked : box23072_7_gram22.checkToFrom row23072Orientation.signs (fun _ => false) box23072_7_gram21_left = true :=
  Tree.checkToFrom_split_eq box23072_7_gram22_run box23072_7_gram22_left_eq box23072_7_gram22_right_eq box23072_7_gram23_checked box23072_7_gram24_checked

private def box23072_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_7_gram21_right.bind (run row23072Orientation.signs 32 0xa18771a6a875a164715376a2a672a5b1a231a3b0a587a1b5a375a164a5b1a861a2616490a587a1b586a1a86140616490a587a16486a1a8614061649061b5a16486a14061651061b5a16461b06510a3b861b5a861b351b05161b0))).map Grid.toRows)
private def box23072_7_gram25_run0 : Option (Grid 12) := box23072_7_gram25_run0Rows.map Grid.ofRows
private theorem box23072_7_gram25_run0_eq : (box23072_7_gram21_right.bind (run row23072Orientation.signs 32 0xa18771a6a875a164715376a2a672a5b1a231a3b0a587a1b5a375a164a5b1a861a2616490a587a1b586a1a86140616490a587a16486a1a8614061649061b5a16486a14061651061b5a16461b06510a3b861b5a861b351b05161b0)) = box23072_7_gram25_run0 := by decide +kernel

private def box23072_7_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_7_gram25_run0.bind (run row23072Orientation.signs 13 0xa18771a6a875a164715376a2a672a5b1a231a3b0a587a1b5a375))).map Grid.toRows)
private def box23072_7_gram25_run32 : Option (Grid 12) := box23072_7_gram25_run32Rows.map Grid.ofRows
private theorem box23072_7_gram25_run32_eq : (box23072_7_gram25_run0.bind (run row23072Orientation.signs 13 0xa18771a6a875a164715376a2a672a5b1a231a3b0a587a1b5a375)) = box23072_7_gram25_run32 := by decide +kernel

private theorem box23072_7_gram25_run : box23072_7_gram21_right.bind (run row23072Orientation.signs 45 0xa18771a6a875a164715376a2a672a5b1a231a3b0a587a1b5a375a164a5b1a861a2616490a587a1b586a1a86140616490a587a16486a1a8614061649061b5a16486a14061651061b5a16461b06510a3b861b5a861b351b05161b0) = box23072_7_gram25_run32 :=
  run_from_eq row23072Orientation.signs 32 13 0xa18771a6a875a164715376a2a672a5b1a231a3b0a587a1b5a375a164a5b1a861a2616490a587a1b586a1a86140616490a587a16486a1a8614061649061b5a16486a14061651061b5a16461b06510a3b861b5a861b351b05161b0 box23072_7_gram25_run0_eq (box23072_7_gram25_run32_eq)

def box23072_7_gram25 : Tree 12 := .close 45 0xa18771a6a875a164715376a2a672a5b1a231a3b0a587a1b5a375a164a5b1a861a2616490a587a1b586a1a86140616490a587a16486a1a8614061649061b5a16486a14061651061b5a16461b06510a3b861b5a861b351b05161b0
private theorem box23072_7_gram25_checked : box23072_7_gram25.checkToFrom row23072Orientation.signs (fun _ => false) box23072_7_gram21_right = true :=
  Tree.checkToFrom_close_eq box23072_7_gram25_run (by decide +kernel)

def box23072_7_gram21 : Tree 12 := .split 10 0x7120703265103210a16473852153b05121505310 1 11 (102345187875803) box23072_7_gram22 box23072_7_gram25
private theorem box23072_7_gram21_checked : box23072_7_gram21.checkToFrom row23072Orientation.signs (fun _ => false) box23072_7_gram19_right = true :=
  Tree.checkToFrom_split_eq box23072_7_gram21_run box23072_7_gram21_left_eq box23072_7_gram21_right_eq box23072_7_gram22_checked box23072_7_gram25_checked

def box23072_7_gram19 : Tree 12 := .split 6 0xa16061b5651061b061b5b051 0 5 (185233882200497) box23072_7_gram20 box23072_7_gram21
private theorem box23072_7_gram19_checked : box23072_7_gram19.checkToFrom row23072Orientation.signs (fun _ => false) box23072_7_gram11_right = true :=
  Tree.checkToFrom_split_eq box23072_7_gram19_run box23072_7_gram19_left_eq box23072_7_gram19_right_eq box23072_7_gram20_checked box23072_7_gram21_checked

def box23072_7_gram11 : Tree 12 := .split 0 0x0 1 11 (90745389818228) box23072_7_gram12 box23072_7_gram19
private theorem box23072_7_gram11_checked : box23072_7_gram11.checkToFrom row23072Orientation.signs (fun _ => false) box23072_7_gram9_right = true :=
  Tree.checkToFrom_split_eq box23072_7_gram11_run box23072_7_gram11_left_eq box23072_7_gram11_right_eq box23072_7_gram12_checked box23072_7_gram19_checked

def box23072_7_gram9 : Tree 12 := .split 0 0x0 0 5 (163724394007018) box23072_7_gram10 box23072_7_gram11
private theorem box23072_7_gram9_checked : box23072_7_gram9.checkToFrom row23072Orientation.signs (fun _ => false) box23072_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box23072_7_gram9_run box23072_7_gram9_left_eq box23072_7_gram9_right_eq box23072_7_gram10_checked box23072_7_gram11_checked

def box23072_7_gram1 : Tree 12 := .split 15 0x502121303210215321303210215321303210215321303210215321303210 1 11 (67545793703079) box23072_7_gram2 box23072_7_gram9
private theorem box23072_7_gram1_checked : box23072_7_gram1.checkToFrom row23072Orientation.signs (fun _ => false) box23072_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box23072_7_gram1_run box23072_7_gram1_left_eq box23072_7_gram1_right_eq box23072_7_gram2_checked box23072_7_gram9_checked

private def box23072_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_7_gram0_right.bind (run row23072Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box23072_7_gram26_run0 : Option (Grid 12) := box23072_7_gram26_run0Rows.map Grid.ofRows
private theorem box23072_7_gram26_run0_eq : (box23072_7_gram0_right.bind (run row23072Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210)) = box23072_7_gram26_run0 := by decide +kernel

private theorem box23072_7_gram26_run : box23072_7_gram0_right.bind (run row23072Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210) = box23072_7_gram26_run0 :=
  box23072_7_gram26_run0_eq

private def box23072_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_7_gram26_run0 0 0 1 11 (160344178163677) false).map Grid.toRows)
private def box23072_7_gram26_left : Option (Grid 12) := box23072_7_gram26_leftRows.map Grid.ofRows
private theorem box23072_7_gram26_left_eq : splitChild? row23072Orientation.signs box23072_7_gram26_run0 0 0 1 11 (160344178163677) false = box23072_7_gram26_left := by decide +kernel

private def box23072_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_7_gram26_run0 0 0 1 11 (160344178163677) true).map Grid.toRows)
private def box23072_7_gram26_right : Option (Grid 12) := box23072_7_gram26_rightRows.map Grid.ofRows
private theorem box23072_7_gram26_right_eq : splitChild? row23072Orientation.signs box23072_7_gram26_run0 0 0 1 11 (160344178163677) true = box23072_7_gram26_right := by decide +kernel

private def box23072_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_7_gram26_left.bind (run row23072Orientation.signs 3 0x54b1b460b051))).map Grid.toRows)
private def box23072_7_gram27_run0 : Option (Grid 12) := box23072_7_gram27_run0Rows.map Grid.ofRows
private theorem box23072_7_gram27_run0_eq : (box23072_7_gram26_left.bind (run row23072Orientation.signs 3 0x54b1b460b051)) = box23072_7_gram27_run0 := by decide +kernel

private theorem box23072_7_gram27_run : box23072_7_gram26_left.bind (run row23072Orientation.signs 3 0x54b1b460b051) = box23072_7_gram27_run0 :=
  box23072_7_gram27_run0_eq

private def box23072_7_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_7_gram27_run0 0 0 0 5 (163724394007018) false).map Grid.toRows)
private def box23072_7_gram27_left : Option (Grid 12) := box23072_7_gram27_leftRows.map Grid.ofRows
private theorem box23072_7_gram27_left_eq : splitChild? row23072Orientation.signs box23072_7_gram27_run0 0 0 0 5 (163724394007018) false = box23072_7_gram27_left := by decide +kernel

private def box23072_7_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_7_gram27_run0 0 0 0 5 (163724394007018) true).map Grid.toRows)
private def box23072_7_gram27_right : Option (Grid 12) := box23072_7_gram27_rightRows.map Grid.ofRows
private theorem box23072_7_gram27_right_eq : splitChild? row23072Orientation.signs box23072_7_gram27_run0 0 0 0 5 (163724394007018) true = box23072_7_gram27_right := by decide +kernel

private def box23072_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_7_gram27_left.bind (run row23072Orientation.signs 32 0xa1b5a164a573a3727532a2b1b251a3216490a360a260b160a1602150213053206120631053103210a0877385a164a0648053705360527532a8614061b051502161b06490a160215021305320321061b57385a06465b26052b251b05180515021215065405310))).map Grid.toRows)
private def box23072_7_gram28_run0 : Option (Grid 12) := box23072_7_gram28_run0Rows.map Grid.ofRows
private theorem box23072_7_gram28_run0_eq : (box23072_7_gram27_left.bind (run row23072Orientation.signs 32 0xa1b5a164a573a3727532a2b1b251a3216490a360a260b160a1602150213053206120631053103210a0877385a164a0648053705360527532a8614061b051502161b06490a160215021305320321061b57385a06465b26052b251b05180515021215065405310)) = box23072_7_gram28_run0 := by decide +kernel

private def box23072_7_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_7_gram28_run0.bind (run row23072Orientation.signs 19 0xa1b5a164a573a3727532a2b1b251a3216490a360a260b160a160215021305320612063105310))).map Grid.toRows)
private def box23072_7_gram28_run32 : Option (Grid 12) := box23072_7_gram28_run32Rows.map Grid.ofRows
private theorem box23072_7_gram28_run32_eq : (box23072_7_gram28_run0.bind (run row23072Orientation.signs 19 0xa1b5a164a573a3727532a2b1b251a3216490a360a260b160a160215021305320612063105310)) = box23072_7_gram28_run32 := by decide +kernel

private theorem box23072_7_gram28_run : box23072_7_gram27_left.bind (run row23072Orientation.signs 51 0xa1b5a164a573a3727532a2b1b251a3216490a360a260b160a1602150213053206120631053103210a0877385a164a0648053705360527532a8614061b051502161b06490a160215021305320321061b57385a06465b26052b251b05180515021215065405310) = box23072_7_gram28_run32 :=
  run_from_eq row23072Orientation.signs 32 19 0xa1b5a164a573a3727532a2b1b251a3216490a360a260b160a1602150213053206120631053103210a0877385a164a0648053705360527532a8614061b051502161b06490a160215021305320321061b57385a06465b26052b251b05180515021215065405310 box23072_7_gram28_run0_eq (box23072_7_gram28_run32_eq)

def box23072_7_gram28 : Tree 12 := .close 51 0xa1b5a164a573a3727532a2b1b251a3216490a360a260b160a1602150213053206120631053103210a0877385a164a0648053705360527532a8614061b051502161b06490a160215021305320321061b57385a06465b26052b251b05180515021215065405310
private theorem box23072_7_gram28_checked : box23072_7_gram28.checkToFrom row23072Orientation.signs (fun _ => false) box23072_7_gram27_left = true :=
  Tree.checkToFrom_close_eq box23072_7_gram28_run (by decide +kernel)

private def box23072_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_7_gram27_right.bind (run row23072Orientation.signs 5 0x21532130321021535310))).map Grid.toRows)
private def box23072_7_gram29_run0 : Option (Grid 12) := box23072_7_gram29_run0Rows.map Grid.ofRows
private theorem box23072_7_gram29_run0_eq : (box23072_7_gram27_right.bind (run row23072Orientation.signs 5 0x21532130321021535310)) = box23072_7_gram29_run0 := by decide +kernel

private theorem box23072_7_gram29_run : box23072_7_gram27_right.bind (run row23072Orientation.signs 5 0x21532130321021535310) = box23072_7_gram29_run0 :=
  box23072_7_gram29_run0_eq

private def box23072_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_7_gram29_run0 0 0 1 11 (137144582048527) false).map Grid.toRows)
private def box23072_7_gram29_left : Option (Grid 12) := box23072_7_gram29_leftRows.map Grid.ofRows
private theorem box23072_7_gram29_left_eq : splitChild? row23072Orientation.signs box23072_7_gram29_run0 0 0 1 11 (137144582048527) false = box23072_7_gram29_left := by decide +kernel

private def box23072_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_7_gram29_run0 0 0 1 11 (137144582048527) true).map Grid.toRows)
private def box23072_7_gram29_right : Option (Grid 12) := box23072_7_gram29_rightRows.map Grid.ofRows
private theorem box23072_7_gram29_right_eq : splitChild? row23072Orientation.signs box23072_7_gram29_run0 0 0 1 11 (137144582048527) true = box23072_7_gram29_right := by decide +kernel

private def box23072_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_7_gram29_left.bind (run row23072Orientation.signs 9 0xa1b5a587a861a16461b5651061b061b5b051))).map Grid.toRows)
private def box23072_7_gram30_run0 : Option (Grid 12) := box23072_7_gram30_run0Rows.map Grid.ofRows
private theorem box23072_7_gram30_run0_eq : (box23072_7_gram29_left.bind (run row23072Orientation.signs 9 0xa1b5a587a861a16461b5651061b061b5b051)) = box23072_7_gram30_run0 := by decide +kernel

private theorem box23072_7_gram30_run : box23072_7_gram29_left.bind (run row23072Orientation.signs 9 0xa1b5a587a861a16461b5651061b061b5b051) = box23072_7_gram30_run0 :=
  box23072_7_gram30_run0_eq

private def box23072_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_7_gram30_run0 0 0 0 5 (185233882200497) false).map Grid.toRows)
private def box23072_7_gram30_left : Option (Grid 12) := box23072_7_gram30_leftRows.map Grid.ofRows
private theorem box23072_7_gram30_left_eq : splitChild? row23072Orientation.signs box23072_7_gram30_run0 0 0 0 5 (185233882200497) false = box23072_7_gram30_left := by decide +kernel

private def box23072_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_7_gram30_run0 0 0 0 5 (185233882200497) true).map Grid.toRows)
private def box23072_7_gram30_right : Option (Grid 12) := box23072_7_gram30_rightRows.map Grid.ofRows
private theorem box23072_7_gram30_right_eq : splitChild? row23072Orientation.signs box23072_7_gram30_run0 0 0 0 5 (185233882200497) true = box23072_7_gram30_right := by decide +kernel

private def box23072_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_7_gram30_left.bind (run row23072Orientation.signs 30 0xa187a875716476a2a5b176a1a8617461a261712074ba71a4a164b78161b0b4906490b960746021307120321061b5705370626052b051215065105310))).map Grid.toRows)
private def box23072_7_gram31_run0 : Option (Grid 12) := box23072_7_gram31_run0Rows.map Grid.ofRows
private theorem box23072_7_gram31_run0_eq : (box23072_7_gram30_left.bind (run row23072Orientation.signs 30 0xa187a875716476a2a5b176a1a8617461a261712074ba71a4a164b78161b0b4906490b960746021307120321061b5705370626052b051215065105310)) = box23072_7_gram31_run0 := by decide +kernel

private theorem box23072_7_gram31_run : box23072_7_gram30_left.bind (run row23072Orientation.signs 30 0xa187a875716476a2a5b176a1a8617461a261712074ba71a4a164b78161b0b4906490b960746021307120321061b5705370626052b051215065105310) = box23072_7_gram31_run0 :=
  box23072_7_gram31_run0_eq

def box23072_7_gram31 : Tree 12 := .close 30 0xa187a875716476a2a5b176a1a8617461a261712074ba71a4a164b78161b0b4906490b960746021307120321061b5705370626052b051215065105310
private theorem box23072_7_gram31_checked : box23072_7_gram31.checkToFrom row23072Orientation.signs (fun _ => false) box23072_7_gram30_left = true :=
  Tree.checkToFrom_close_eq box23072_7_gram31_run (by decide +kernel)

private def box23072_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_7_gram30_right.bind (run row23072Orientation.signs 32 0x76a2a1b5a253a5b1a261a587a1b5a8617120a587a38521537032a5b186a1a8613210a1642153a3b0b490649032102153406164904061b9603210a3b861b573852153b351b051215065105310))).map Grid.toRows)
private def box23072_7_gram32_run0 : Option (Grid 12) := box23072_7_gram32_run0Rows.map Grid.ofRows
private theorem box23072_7_gram32_run0_eq : (box23072_7_gram30_right.bind (run row23072Orientation.signs 32 0x76a2a1b5a253a5b1a261a587a1b5a8617120a587a38521537032a5b186a1a8613210a1642153a3b0b490649032102153406164904061b9603210a3b861b573852153b351b051215065105310)) = box23072_7_gram32_run0 := by decide +kernel

private def box23072_7_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_7_gram32_run0.bind (run row23072Orientation.signs 6 0x76a2a1b5a253a5b1a261a587))).map Grid.toRows)
private def box23072_7_gram32_run32 : Option (Grid 12) := box23072_7_gram32_run32Rows.map Grid.ofRows
private theorem box23072_7_gram32_run32_eq : (box23072_7_gram32_run0.bind (run row23072Orientation.signs 6 0x76a2a1b5a253a5b1a261a587)) = box23072_7_gram32_run32 := by decide +kernel

private theorem box23072_7_gram32_run : box23072_7_gram30_right.bind (run row23072Orientation.signs 38 0x76a2a1b5a253a5b1a261a587a1b5a8617120a587a38521537032a5b186a1a8613210a1642153a3b0b490649032102153406164904061b9603210a3b861b573852153b351b051215065105310) = box23072_7_gram32_run32 :=
  run_from_eq row23072Orientation.signs 32 6 0x76a2a1b5a253a5b1a261a587a1b5a8617120a587a38521537032a5b186a1a8613210a1642153a3b0b490649032102153406164904061b9603210a3b861b573852153b351b051215065105310 box23072_7_gram32_run0_eq (box23072_7_gram32_run32_eq)

private def box23072_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_7_gram32_run32 0 0 1 11 (125544783990952) false).map Grid.toRows)
private def box23072_7_gram32_left : Option (Grid 12) := box23072_7_gram32_leftRows.map Grid.ofRows
private theorem box23072_7_gram32_left_eq : splitChild? row23072Orientation.signs box23072_7_gram32_run32 0 0 1 11 (125544783990952) false = box23072_7_gram32_left := by decide +kernel

private def box23072_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_7_gram32_run32 0 0 1 11 (125544783990952) true).map Grid.toRows)
private def box23072_7_gram32_right : Option (Grid 12) := box23072_7_gram32_rightRows.map Grid.ofRows
private theorem box23072_7_gram32_right_eq : splitChild? row23072Orientation.signs box23072_7_gram32_run32 0 0 1 11 (125544783990952) true = box23072_7_gram32_right := by decide +kernel

private def box23072_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_7_gram32_left.bind (run row23072Orientation.signs 13 0xa681a6717641762174ba71bab7a861a886a761b5a185a875a5b1))).map Grid.toRows)
private def box23072_7_gram33_run0 : Option (Grid 12) := box23072_7_gram33_run0Rows.map Grid.ofRows
private theorem box23072_7_gram33_run0_eq : (box23072_7_gram32_left.bind (run row23072Orientation.signs 13 0xa681a6717641762174ba71bab7a861a886a761b5a185a875a5b1)) = box23072_7_gram33_run0 := by decide +kernel

private theorem box23072_7_gram33_run : box23072_7_gram32_left.bind (run row23072Orientation.signs 13 0xa681a6717641762174ba71bab7a861a886a761b5a185a875a5b1) = box23072_7_gram33_run0 :=
  box23072_7_gram33_run0_eq

def box23072_7_gram33 : Tree 12 := .close 13 0xa681a6717641762174ba71bab7a861a886a761b5a185a875a5b1
private theorem box23072_7_gram33_checked : box23072_7_gram33.checkToFrom row23072Orientation.signs (fun _ => false) box23072_7_gram32_left = true :=
  Tree.checkToFrom_close_eq box23072_7_gram33_run (by decide +kernel)

private def box23072_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_7_gram32_right.bind (run row23072Orientation.signs 8 0x61a886a761b576a5a875a5b165b161b0))).map Grid.toRows)
private def box23072_7_gram34_run0 : Option (Grid 12) := box23072_7_gram34_run0Rows.map Grid.ofRows
private theorem box23072_7_gram34_run0_eq : (box23072_7_gram32_right.bind (run row23072Orientation.signs 8 0x61a886a761b576a5a875a5b165b161b0)) = box23072_7_gram34_run0 := by decide +kernel

private theorem box23072_7_gram34_run : box23072_7_gram32_right.bind (run row23072Orientation.signs 8 0x61a886a761b576a5a875a5b165b161b0) = box23072_7_gram34_run0 :=
  box23072_7_gram34_run0_eq

def box23072_7_gram34 : Tree 12 := .close 8 0x61a886a761b576a5a875a5b165b161b0
private theorem box23072_7_gram34_checked : box23072_7_gram34.checkToFrom row23072Orientation.signs (fun _ => false) box23072_7_gram32_right = true :=
  Tree.checkToFrom_close_eq box23072_7_gram34_run (by decide +kernel)

def box23072_7_gram32 : Tree 12 := .split 38 0x76a2a1b5a253a5b1a261a587a1b5a8617120a587a38521537032a5b186a1a8613210a1642153a3b0b490649032102153406164904061b9603210a3b861b573852153b351b051215065105310 1 11 (125544783990952) box23072_7_gram33 box23072_7_gram34
private theorem box23072_7_gram32_checked : box23072_7_gram32.checkToFrom row23072Orientation.signs (fun _ => false) box23072_7_gram30_right = true :=
  Tree.checkToFrom_split_eq box23072_7_gram32_run box23072_7_gram32_left_eq box23072_7_gram32_right_eq box23072_7_gram33_checked box23072_7_gram34_checked

def box23072_7_gram30 : Tree 12 := .split 9 0xa1b5a587a861a16461b5651061b061b5b051 0 5 (185233882200497) box23072_7_gram31 box23072_7_gram32
private theorem box23072_7_gram30_checked : box23072_7_gram30.checkToFrom row23072Orientation.signs (fun _ => false) box23072_7_gram29_left = true :=
  Tree.checkToFrom_split_eq box23072_7_gram30_run box23072_7_gram30_left_eq box23072_7_gram30_right_eq box23072_7_gram31_checked box23072_7_gram32_checked

private def box23072_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_7_gram29_right.bind (run row23072Orientation.signs 32 0xa87676a5a8756574a5b154b186a1b4a1a681a86174617621712074ba71bab7a861a886a7a587a18761b521b586a5a87571a4a1647064215365b276a2a5b1a8617461b261a2616490b4607120321074ba71baa1b561b521b5a1647064b253215365b276a286b1b261a261b0614061b4906490b960321074baa58761b521b565b2a861b261b0614061b490649061b5a16465b286b1b261406161b0b960a1b561b5b753b253215365b2b351b251b0513210))).map Grid.toRows)
private def box23072_7_gram35_run0 : Option (Grid 12) := box23072_7_gram35_run0Rows.map Grid.ofRows
private theorem box23072_7_gram35_run0_eq : (box23072_7_gram29_right.bind (run row23072Orientation.signs 32 0xa87676a5a8756574a5b154b186a1b4a1a681a86174617621712074ba71bab7a861a886a7a587a18761b521b586a5a87571a4a1647064215365b276a2a5b1a8617461b261a2616490b4607120321074ba71baa1b561b521b5a1647064b253215365b276a286b1b261a261b0614061b4906490b960321074baa58761b521b565b2a861b261b0614061b490649061b5a16465b286b1b261406161b0b960a1b561b5b753b253215365b2b351b251b0513210)) = box23072_7_gram35_run0 := by decide +kernel

private def box23072_7_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_7_gram35_run0.bind (run row23072Orientation.signs 32 0xa87676a5a8756574a5b154b186a1b4a1a681a86174617621712074ba71bab7a861a886a7a587a18761b521b586a5a87571a4a1647064215365b276a2a5b1a8617461b261a2616490b4607120321074ba71baa1b561b521b5a1647064b253215365b276a286b1b261a261b0614061b490))).map Grid.toRows)
private def box23072_7_gram35_run32 : Option (Grid 12) := box23072_7_gram35_run32Rows.map Grid.ofRows
private theorem box23072_7_gram35_run32_eq : (box23072_7_gram35_run0.bind (run row23072Orientation.signs 32 0xa87676a5a8756574a5b154b186a1b4a1a681a86174617621712074ba71bab7a861a886a7a587a18761b521b586a5a87571a4a1647064215365b276a2a5b1a8617461b261a2616490b4607120321074ba71baa1b561b521b5a1647064b253215365b276a286b1b261a261b0614061b490)) = box23072_7_gram35_run32 := by decide +kernel

private def box23072_7_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_7_gram35_run32.bind (run row23072Orientation.signs 24 0xa87676a5a8756574a5b154b186a1b4a1a681a86174617621712074ba71bab7a861a886a7a587a18761b521b586a5a875))).map Grid.toRows)
private def box23072_7_gram35_run64 : Option (Grid 12) := box23072_7_gram35_run64Rows.map Grid.ofRows
private theorem box23072_7_gram35_run64_eq : (box23072_7_gram35_run32.bind (run row23072Orientation.signs 24 0xa87676a5a8756574a5b154b186a1b4a1a681a86174617621712074ba71bab7a861a886a7a587a18761b521b586a5a875)) = box23072_7_gram35_run64 := by decide +kernel

private theorem box23072_7_gram35_run : box23072_7_gram29_right.bind (run row23072Orientation.signs 88 0xa87676a5a8756574a5b154b186a1b4a1a681a86174617621712074ba71bab7a861a886a7a587a18761b521b586a5a87571a4a1647064215365b276a2a5b1a8617461b261a2616490b4607120321074ba71baa1b561b521b5a1647064b253215365b276a286b1b261a261b0614061b4906490b960321074baa58761b521b565b2a861b261b0614061b490649061b5a16465b286b1b261406161b0b960a1b561b5b753b253215365b2b351b251b0513210) = box23072_7_gram35_run64 :=
  run_from_eq row23072Orientation.signs 32 56 0xa87676a5a8756574a5b154b186a1b4a1a681a86174617621712074ba71bab7a861a886a7a587a18761b521b586a5a87571a4a1647064215365b276a2a5b1a8617461b261a2616490b4607120321074ba71baa1b561b521b5a1647064b253215365b276a286b1b261a261b0614061b4906490b960321074baa58761b521b565b2a861b261b0614061b490649061b5a16465b286b1b261406161b0b960a1b561b5b753b253215365b2b351b251b0513210 box23072_7_gram35_run0_eq (run_from_eq row23072Orientation.signs 32 24 0xa87676a5a8756574a5b154b186a1b4a1a681a86174617621712074ba71bab7a861a886a7a587a18761b521b586a5a87571a4a1647064215365b276a2a5b1a8617461b261a2616490b4607120321074ba71baa1b561b521b5a1647064b253215365b276a286b1b261a261b0614061b490 box23072_7_gram35_run32_eq (box23072_7_gram35_run64_eq))

def box23072_7_gram35 : Tree 12 := .close 88 0xa87676a5a8756574a5b154b186a1b4a1a681a86174617621712074ba71bab7a861a886a7a587a18761b521b586a5a87571a4a1647064215365b276a2a5b1a8617461b261a2616490b4607120321074ba71baa1b561b521b5a1647064b253215365b276a286b1b261a261b0614061b4906490b960321074baa58761b521b565b2a861b261b0614061b490649061b5a16465b286b1b261406161b0b960a1b561b5b753b253215365b2b351b251b0513210
private theorem box23072_7_gram35_checked : box23072_7_gram35.checkToFrom row23072Orientation.signs (fun _ => false) box23072_7_gram29_right = true :=
  Tree.checkToFrom_close_eq box23072_7_gram35_run (by decide +kernel)

def box23072_7_gram29 : Tree 12 := .split 5 0x21532130321021535310 1 11 (137144582048527) box23072_7_gram30 box23072_7_gram35
private theorem box23072_7_gram29_checked : box23072_7_gram29.checkToFrom row23072Orientation.signs (fun _ => false) box23072_7_gram27_right = true :=
  Tree.checkToFrom_split_eq box23072_7_gram29_run box23072_7_gram29_left_eq box23072_7_gram29_right_eq box23072_7_gram30_checked box23072_7_gram35_checked

def box23072_7_gram27 : Tree 12 := .split 3 0x54b1b460b051 0 5 (163724394007018) box23072_7_gram28 box23072_7_gram29
private theorem box23072_7_gram27_checked : box23072_7_gram27.checkToFrom row23072Orientation.signs (fun _ => false) box23072_7_gram26_left = true :=
  Tree.checkToFrom_split_eq box23072_7_gram27_run box23072_7_gram27_left_eq box23072_7_gram27_right_eq box23072_7_gram28_checked box23072_7_gram29_checked

private def box23072_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_7_gram26_right.bind (run row23072Orientation.signs 32 0x764074bab4a740767064b4517621746074ba547661757164b45176217460712074ba54767164706421537621b46074ba7164b061b460746061b571a4a164706465b2b0617460712074ba61b5b265706465b2b46074baa1b5b753b253b451b351b051))).map Grid.toRows)
private def box23072_7_gram36_run0 : Option (Grid 12) := box23072_7_gram36_run0Rows.map Grid.ofRows
private theorem box23072_7_gram36_run0_eq : (box23072_7_gram26_right.bind (run row23072Orientation.signs 32 0x764074bab4a740767064b4517621746074ba547661757164b45176217460712074ba54767164706421537621b46074ba7164b061b460746061b571a4a164706465b2b0617460712074ba61b5b265706465b2b46074baa1b5b753b253b451b351b051)) = box23072_7_gram36_run0 := by decide +kernel

private def box23072_7_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_7_gram36_run0.bind (run row23072Orientation.signs 17 0x764074bab4a740767064b4517621746074ba547661757164b45176217460712074ba))).map Grid.toRows)
private def box23072_7_gram36_run32 : Option (Grid 12) := box23072_7_gram36_run32Rows.map Grid.ofRows
private theorem box23072_7_gram36_run32_eq : (box23072_7_gram36_run0.bind (run row23072Orientation.signs 17 0x764074bab4a740767064b4517621746074ba547661757164b45176217460712074ba)) = box23072_7_gram36_run32 := by decide +kernel

private theorem box23072_7_gram36_run : box23072_7_gram26_right.bind (run row23072Orientation.signs 49 0x764074bab4a740767064b4517621746074ba547661757164b45176217460712074ba54767164706421537621b46074ba7164b061b460746061b571a4a164706465b2b0617460712074ba61b5b265706465b2b46074baa1b5b753b253b451b351b051) = box23072_7_gram36_run32 :=
  run_from_eq row23072Orientation.signs 32 17 0x764074bab4a740767064b4517621746074ba547661757164b45176217460712074ba54767164706421537621b46074ba7164b061b460746061b571a4a164706465b2b0617460712074ba61b5b265706465b2b46074baa1b5b753b253b451b351b051 box23072_7_gram36_run0_eq (box23072_7_gram36_run32_eq)

def box23072_7_gram36 : Tree 12 := .close 49 0x764074bab4a740767064b4517621746074ba547661757164b45176217460712074ba54767164706421537621b46074ba7164b061b460746061b571a4a164706465b2b0617460712074ba61b5b265706465b2b46074baa1b5b753b253b451b351b051
private theorem box23072_7_gram36_checked : box23072_7_gram36.checkToFrom row23072Orientation.signs (fun _ => false) box23072_7_gram26_right = true :=
  Tree.checkToFrom_close_eq box23072_7_gram36_run (by decide +kernel)

def box23072_7_gram26 : Tree 12 := .split 15 0x502121303210215321303210215321303210215321303210215321303210 1 11 (160344178163677) box23072_7_gram27 box23072_7_gram36
private theorem box23072_7_gram26_checked : box23072_7_gram26.checkToFrom row23072Orientation.signs (fun _ => false) box23072_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box23072_7_gram26_run box23072_7_gram26_left_eq box23072_7_gram26_right_eq box23072_7_gram27_checked box23072_7_gram36_checked

def box23072_7_gram0 : Tree 12 := .split 10 0x215376a2a2767385a06476a2a062649021303210 1 11 (113944985933378) box23072_7_gram1 box23072_7_gram26
private theorem box23072_7_gram0_checked : box23072_7_gram0.checkToFrom row23072Orientation.signs (fun _ => false) box23072_7_start = true :=
  Tree.checkToFrom_split_eq box23072_7_gram0_run box23072_7_gram0_left_eq box23072_7_gram0_right_eq box23072_7_gram1_checked box23072_7_gram26_checked

def box23072_7 : CoherenceTree 12 := .box box23072_7_gram0

theorem box23072_7_checked : box23072_7.withAngles row23072Pattern row23072Orientation.signs row23072Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23072Pattern) (s := row23072Orientation.signs) (cuts := row23072Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box23072_7_gram0)
    box23072_7_start_eq box23072_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
