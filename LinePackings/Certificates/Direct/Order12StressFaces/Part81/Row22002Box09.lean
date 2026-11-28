module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22002Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22002Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22002 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22002_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22002Pattern row22002Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box22002_9_start : Option (Grid 12) := box22002_9_startRows.map Grid.ofRows
private theorem box22002_9_start_eq : (some (angleStart row22002Pattern row22002Cuts (208590549928640, 208959985835573))) = box22002_9_start := by decide +kernel

private def box22002_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_9_start.bind (run row22002Orientation.signs 23 0x73b9a3b8b3a8a3b8b3a8a3b8b3a873a887b9a3b8b3a898b3a3b8b3a8a3b8b3a8a5972153b3a9a3b8b3a895b75481))).map Grid.toRows)
private def box22002_9_gram0_run0 : Option (Grid 12) := box22002_9_gram0_run0Rows.map Grid.ofRows
private theorem box22002_9_gram0_run0_eq : (box22002_9_start.bind (run row22002Orientation.signs 23 0x73b9a3b8b3a8a3b8b3a8a3b8b3a873a887b9a3b8b3a898b3a3b8b3a8a3b8b3a8a5972153b3a9a3b8b3a895b75481)) = box22002_9_gram0_run0 := by decide +kernel

private theorem box22002_9_gram0_run : box22002_9_start.bind (run row22002Orientation.signs 23 0x73b9a3b8b3a8a3b8b3a8a3b8b3a873a887b9a3b8b3a898b3a3b8b3a8a3b8b3a8a5972153b3a9a3b8b3a895b75481) = box22002_9_gram0_run0 :=
  box22002_9_gram0_run0_eq

private def box22002_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_9_gram0_run0 0 0 1 6 (-118321138968951) false).map Grid.toRows)
private def box22002_9_gram0_left : Option (Grid 12) := box22002_9_gram0_leftRows.map Grid.ofRows
private theorem box22002_9_gram0_left_eq : splitChild? row22002Orientation.signs box22002_9_gram0_run0 0 0 1 6 (-118321138968951) false = box22002_9_gram0_left := by decide +kernel

private def box22002_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_9_gram0_run0 0 0 1 6 (-118321138968951) true).map Grid.toRows)
private def box22002_9_gram0_right : Option (Grid 12) := box22002_9_gram0_rightRows.map Grid.ofRows
private theorem box22002_9_gram0_right_eq : splitChild? row22002Orientation.signs box22002_9_gram0_run0 0 0 1 6 (-118321138968951) true = box22002_9_gram0_right := by decide +kernel

private def box22002_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_9_gram0_left.bind (run row22002Orientation.signs 11 0x82a321533210869321532130321098b3215363513210))).map Grid.toRows)
private def box22002_9_gram1_run0 : Option (Grid 12) := box22002_9_gram1_run0Rows.map Grid.ofRows
private theorem box22002_9_gram1_run0_eq : (box22002_9_gram0_left.bind (run row22002Orientation.signs 11 0x82a321533210869321532130321098b3215363513210)) = box22002_9_gram1_run0 := by decide +kernel

private theorem box22002_9_gram1_run : box22002_9_gram0_left.bind (run row22002Orientation.signs 11 0x82a321533210869321532130321098b3215363513210) = box22002_9_gram1_run0 :=
  box22002_9_gram1_run0_eq

private def box22002_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_9_gram1_run0 0 0 1 6 (-163640562402262) false).map Grid.toRows)
private def box22002_9_gram1_left : Option (Grid 12) := box22002_9_gram1_leftRows.map Grid.ofRows
private theorem box22002_9_gram1_left_eq : splitChild? row22002Orientation.signs box22002_9_gram1_run0 0 0 1 6 (-163640562402262) false = box22002_9_gram1_left := by decide +kernel

private def box22002_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_9_gram1_run0 0 0 1 6 (-163640562402262) true).map Grid.toRows)
private def box22002_9_gram1_right : Option (Grid 12) := box22002_9_gram1_rightRows.map Grid.ofRows
private theorem box22002_9_gram1_right_eq : splitChild? row22002Orientation.signs box22002_9_gram1_run0 0 0 1 6 (-163640562402262) true = box22002_9_gram1_right := by decide +kernel

private def box22002_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_9_gram1_left.bind (run row22002Orientation.signs 1 0x6510))).map Grid.toRows)
private def box22002_9_gram2_run0 : Option (Grid 12) := box22002_9_gram2_run0Rows.map Grid.ofRows
private theorem box22002_9_gram2_run0_eq : (box22002_9_gram1_left.bind (run row22002Orientation.signs 1 0x6510)) = box22002_9_gram2_run0 := by decide +kernel

private theorem box22002_9_gram2_run : box22002_9_gram1_left.bind (run row22002Orientation.signs 1 0x6510) = box22002_9_gram2_run0 :=
  box22002_9_gram2_run0_eq

def box22002_9_gram2 : Tree 12 := .close 1 0x6510
private theorem box22002_9_gram2_checked : box22002_9_gram2.checkToFrom row22002Orientation.signs (fun _ => false) box22002_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box22002_9_gram2_run (by decide +kernel)

private def box22002_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_9_gram1_right.bind (run row22002Orientation.signs 2 0x82648641))).map Grid.toRows)
private def box22002_9_gram3_run0 : Option (Grid 12) := box22002_9_gram3_run0Rows.map Grid.ofRows
private theorem box22002_9_gram3_run0_eq : (box22002_9_gram1_right.bind (run row22002Orientation.signs 2 0x82648641)) = box22002_9_gram3_run0 := by decide +kernel

private theorem box22002_9_gram3_run : box22002_9_gram1_right.bind (run row22002Orientation.signs 2 0x82648641) = box22002_9_gram3_run0 :=
  box22002_9_gram3_run0_eq

private def box22002_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_9_gram3_run0 0 0 1 2 (86627611000738) false).map Grid.toRows)
private def box22002_9_gram3_left : Option (Grid 12) := box22002_9_gram3_leftRows.map Grid.ofRows
private theorem box22002_9_gram3_left_eq : splitChild? row22002Orientation.signs box22002_9_gram3_run0 0 0 1 2 (86627611000738) false = box22002_9_gram3_left := by decide +kernel

private def box22002_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_9_gram3_run0 0 0 1 2 (86627611000738) true).map Grid.toRows)
private def box22002_9_gram3_right : Option (Grid 12) := box22002_9_gram3_rightRows.map Grid.ofRows
private theorem box22002_9_gram3_right_eq : splitChild? row22002Orientation.signs box22002_9_gram3_run0 0 0 1 2 (86627611000738) true = box22002_9_gram3_right := by decide +kernel

private def box22002_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_9_gram3_left.bind (run row22002Orientation.signs 14 0x42a3a283428382538543a24382434351325182415431532143213210))).map Grid.toRows)
private def box22002_9_gram4_run0 : Option (Grid 12) := box22002_9_gram4_run0Rows.map Grid.ofRows
private theorem box22002_9_gram4_run0_eq : (box22002_9_gram3_left.bind (run row22002Orientation.signs 14 0x42a3a283428382538543a24382434351325182415431532143213210)) = box22002_9_gram4_run0 := by decide +kernel

private theorem box22002_9_gram4_run : box22002_9_gram3_left.bind (run row22002Orientation.signs 14 0x42a3a283428382538543a24382434351325182415431532143213210) = box22002_9_gram4_run0 :=
  box22002_9_gram4_run0_eq

def box22002_9_gram4 : Tree 12 := .close 14 0x42a3a283428382538543a24382434351325182415431532143213210
private theorem box22002_9_gram4_checked : box22002_9_gram4.checkToFrom row22002Orientation.signs (fun _ => false) box22002_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box22002_9_gram4_run (by decide +kernel)

private def box22002_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_9_gram3_right.bind (run row22002Orientation.signs 1 0x6021))).map Grid.toRows)
private def box22002_9_gram5_run0 : Option (Grid 12) := box22002_9_gram5_run0Rows.map Grid.ofRows
private theorem box22002_9_gram5_run0_eq : (box22002_9_gram3_right.bind (run row22002Orientation.signs 1 0x6021)) = box22002_9_gram5_run0 := by decide +kernel

private theorem box22002_9_gram5_run : box22002_9_gram3_right.bind (run row22002Orientation.signs 1 0x6021) = box22002_9_gram5_run0 :=
  box22002_9_gram5_run0_eq

def box22002_9_gram5 : Tree 12 := .close 1 0x6021
private theorem box22002_9_gram5_checked : box22002_9_gram5.checkToFrom row22002Orientation.signs (fun _ => false) box22002_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box22002_9_gram5_run (by decide +kernel)

def box22002_9_gram3 : Tree 12 := .split 2 0x82648641 1 2 (86627611000738) box22002_9_gram4 box22002_9_gram5
private theorem box22002_9_gram3_checked : box22002_9_gram3.checkToFrom row22002Orientation.signs (fun _ => false) box22002_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box22002_9_gram3_run box22002_9_gram3_left_eq box22002_9_gram3_right_eq box22002_9_gram4_checked box22002_9_gram5_checked

def box22002_9_gram1 : Tree 12 := .split 11 0x82a321533210869321532130321098b3215363513210 1 6 (-163640562402262) box22002_9_gram2 box22002_9_gram3
private theorem box22002_9_gram1_checked : box22002_9_gram1.checkToFrom row22002Orientation.signs (fun _ => false) box22002_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box22002_9_gram1_run box22002_9_gram1_left_eq box22002_9_gram1_right_eq box22002_9_gram2_checked box22002_9_gram3_checked

private def box22002_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_9_gram0_right.bind (run row22002Orientation.signs 16 0x82a3215321303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box22002_9_gram6_run0 : Option (Grid 12) := box22002_9_gram6_run0Rows.map Grid.ofRows
private theorem box22002_9_gram6_run0_eq : (box22002_9_gram0_right.bind (run row22002Orientation.signs 16 0x82a3215321303210215321303210215321303210215321303210215321303210)) = box22002_9_gram6_run0 := by decide +kernel

private theorem box22002_9_gram6_run : box22002_9_gram0_right.bind (run row22002Orientation.signs 16 0x82a3215321303210215321303210215321303210215321303210215321303210) = box22002_9_gram6_run0 :=
  box22002_9_gram6_run0_eq

private def box22002_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_9_gram6_run0 0 0 1 6 (-73001715535640) false).map Grid.toRows)
private def box22002_9_gram6_left : Option (Grid 12) := box22002_9_gram6_leftRows.map Grid.ofRows
private theorem box22002_9_gram6_left_eq : splitChild? row22002Orientation.signs box22002_9_gram6_run0 0 0 1 6 (-73001715535640) false = box22002_9_gram6_left := by decide +kernel

private def box22002_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_9_gram6_run0 0 0 1 6 (-73001715535640) true).map Grid.toRows)
private def box22002_9_gram6_right : Option (Grid 12) := box22002_9_gram6_rightRows.map Grid.ofRows
private theorem box22002_9_gram6_right_eq : splitChild? row22002Orientation.signs box22002_9_gram6_run0 0 0 1 6 (-73001715535640) true = box22002_9_gram6_right := by decide +kernel

private theorem box22002_9_gram7_run : box22002_9_gram6_left.bind (run row22002Orientation.signs 0 0x0) = box22002_9_gram6_left :=
  run_from_zero row22002Orientation.signs 0 box22002_9_gram6_left

private def box22002_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_9_gram6_left 0 0 1 2 (86627611000738) false).map Grid.toRows)
private def box22002_9_gram7_left : Option (Grid 12) := box22002_9_gram7_leftRows.map Grid.ofRows
private theorem box22002_9_gram7_left_eq : splitChild? row22002Orientation.signs box22002_9_gram6_left 0 0 1 2 (86627611000738) false = box22002_9_gram7_left := by decide +kernel

private def box22002_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_9_gram6_left 0 0 1 2 (86627611000738) true).map Grid.toRows)
private def box22002_9_gram7_right : Option (Grid 12) := box22002_9_gram7_rightRows.map Grid.ofRows
private theorem box22002_9_gram7_right_eq : splitChild? row22002Orientation.signs box22002_9_gram6_left 0 0 1 2 (86627611000738) true = box22002_9_gram7_right := by decide +kernel

private def box22002_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_9_gram7_left.bind (run row22002Orientation.signs 16 0x3284825442a3548342838453a25382538543a243435132515431532143213210))).map Grid.toRows)
private def box22002_9_gram8_run0 : Option (Grid 12) := box22002_9_gram8_run0Rows.map Grid.ofRows
private theorem box22002_9_gram8_run0_eq : (box22002_9_gram7_left.bind (run row22002Orientation.signs 16 0x3284825442a3548342838453a25382538543a243435132515431532143213210)) = box22002_9_gram8_run0 := by decide +kernel

private theorem box22002_9_gram8_run : box22002_9_gram7_left.bind (run row22002Orientation.signs 16 0x3284825442a3548342838453a25382538543a243435132515431532143213210) = box22002_9_gram8_run0 :=
  box22002_9_gram8_run0_eq

def box22002_9_gram8 : Tree 12 := .close 16 0x3284825442a3548342838453a25382538543a243435132515431532143213210
private theorem box22002_9_gram8_checked : box22002_9_gram8.checkToFrom row22002Orientation.signs (fun _ => false) box22002_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box22002_9_gram8_run (by decide +kernel)

private def box22002_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_9_gram7_right.bind (run row22002Orientation.signs 32 0x82414321213071203210825343a22130321021303210a2732130321073a9213073203210706421307420321070647432405154215021213032105432432121303210))).map Grid.toRows)
private def box22002_9_gram9_run0 : Option (Grid 12) := box22002_9_gram9_run0Rows.map Grid.ofRows
private theorem box22002_9_gram9_run0_eq : (box22002_9_gram7_right.bind (run row22002Orientation.signs 32 0x82414321213071203210825343a22130321021303210a2732130321073a9213073203210706421307420321070647432405154215021213032105432432121303210)) = box22002_9_gram9_run0 := by decide +kernel

private def box22002_9_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_9_gram9_run0.bind (run row22002Orientation.signs 1 0x8241))).map Grid.toRows)
private def box22002_9_gram9_run32 : Option (Grid 12) := box22002_9_gram9_run32Rows.map Grid.ofRows
private theorem box22002_9_gram9_run32_eq : (box22002_9_gram9_run0.bind (run row22002Orientation.signs 1 0x8241)) = box22002_9_gram9_run32 := by decide +kernel

private theorem box22002_9_gram9_run : box22002_9_gram7_right.bind (run row22002Orientation.signs 33 0x82414321213071203210825343a22130321021303210a2732130321073a9213073203210706421307420321070647432405154215021213032105432432121303210) = box22002_9_gram9_run32 :=
  run_from_eq row22002Orientation.signs 32 1 0x82414321213071203210825343a22130321021303210a2732130321073a9213073203210706421307420321070647432405154215021213032105432432121303210 box22002_9_gram9_run0_eq (box22002_9_gram9_run32_eq)

private def box22002_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_9_gram9_run32 0 0 1 6 (-95661427252296) false).map Grid.toRows)
private def box22002_9_gram9_left : Option (Grid 12) := box22002_9_gram9_leftRows.map Grid.ofRows
private theorem box22002_9_gram9_left_eq : splitChild? row22002Orientation.signs box22002_9_gram9_run32 0 0 1 6 (-95661427252296) false = box22002_9_gram9_left := by decide +kernel

private def box22002_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_9_gram9_run32 0 0 1 6 (-95661427252296) true).map Grid.toRows)
private def box22002_9_gram9_right : Option (Grid 12) := box22002_9_gram9_rightRows.map Grid.ofRows
private theorem box22002_9_gram9_right_eq : splitChild? row22002Orientation.signs box22002_9_gram9_run32 0 0 1 6 (-95661427252296) true = box22002_9_gram9_right := by decide +kernel

private def box22002_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_9_gram9_left.bind (run row22002Orientation.signs 18 0xb2a3b253a243a3b8b3a8b2a3a2737362a34263414231a27343a273217164a27373626341))).map Grid.toRows)
private def box22002_9_gram10_run0 : Option (Grid 12) := box22002_9_gram10_run0Rows.map Grid.ofRows
private theorem box22002_9_gram10_run0_eq : (box22002_9_gram9_left.bind (run row22002Orientation.signs 18 0xb2a3b253a243a3b8b3a8b2a3a2737362a34263414231a27343a273217164a27373626341)) = box22002_9_gram10_run0 := by decide +kernel

private theorem box22002_9_gram10_run : box22002_9_gram9_left.bind (run row22002Orientation.signs 18 0xb2a3b253a243a3b8b3a8b2a3a2737362a34263414231a27343a273217164a27373626341) = box22002_9_gram10_run0 :=
  box22002_9_gram10_run0_eq

def box22002_9_gram10 : Tree 12 := .close 18 0xb2a3b253a243a3b8b3a8b2a3a2737362a34263414231a27343a273217164a27373626341
private theorem box22002_9_gram10_checked : box22002_9_gram10.checkToFrom row22002Orientation.signs (fun _ => false) box22002_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box22002_9_gram10_run (by decide +kernel)

private def box22002_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_9_gram9_right.bind (run row22002Orientation.signs 32 0xb3a9a3b8b3a8a29792a3928343a2a3424231b3a9a3b8b3a8a29798b392a343a2a3424231b3a9a3b8b3a8a29792a3928343a2a3424231a3b8a29798b392a343a2b3a9a3b8a3424231b3a9b3a8a29792a343a2a3424231a29792a3928343a298b373217164a27373626310))).map Grid.toRows)
private def box22002_9_gram11_run0 : Option (Grid 12) := box22002_9_gram11_run0Rows.map Grid.ofRows
private theorem box22002_9_gram11_run0_eq : (box22002_9_gram9_right.bind (run row22002Orientation.signs 32 0xb3a9a3b8b3a8a29792a3928343a2a3424231b3a9a3b8b3a8a29798b392a343a2a3424231b3a9a3b8b3a8a29792a3928343a2a3424231a3b8a29798b392a343a2b3a9a3b8a3424231b3a9b3a8a29792a343a2a3424231a29792a3928343a298b373217164a27373626310)) = box22002_9_gram11_run0 := by decide +kernel

private def box22002_9_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_9_gram11_run0.bind (run row22002Orientation.signs 21 0xb3a9a3b8b3a8a29792a3928343a2a3424231b3a9a3b8b3a8a29798b392a343a2a3424231b3a9a3b8b3a8))).map Grid.toRows)
private def box22002_9_gram11_run32 : Option (Grid 12) := box22002_9_gram11_run32Rows.map Grid.ofRows
private theorem box22002_9_gram11_run32_eq : (box22002_9_gram11_run0.bind (run row22002Orientation.signs 21 0xb3a9a3b8b3a8a29792a3928343a2a3424231b3a9a3b8b3a8a29798b392a343a2a3424231b3a9a3b8b3a8)) = box22002_9_gram11_run32 := by decide +kernel

private theorem box22002_9_gram11_run : box22002_9_gram9_right.bind (run row22002Orientation.signs 53 0xb3a9a3b8b3a8a29792a3928343a2a3424231b3a9a3b8b3a8a29798b392a343a2a3424231b3a9a3b8b3a8a29792a3928343a2a3424231a3b8a29798b392a343a2b3a9a3b8a3424231b3a9b3a8a29792a343a2a3424231a29792a3928343a298b373217164a27373626310) = box22002_9_gram11_run32 :=
  run_from_eq row22002Orientation.signs 32 21 0xb3a9a3b8b3a8a29792a3928343a2a3424231b3a9a3b8b3a8a29798b392a343a2a3424231b3a9a3b8b3a8a29792a3928343a2a3424231a3b8a29798b392a343a2b3a9a3b8a3424231b3a9b3a8a29792a343a2a3424231a29792a3928343a298b373217164a27373626310 box22002_9_gram11_run0_eq (box22002_9_gram11_run32_eq)

private def box22002_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_9_gram11_run32 0 0 1 6 (-84331571393968) false).map Grid.toRows)
private def box22002_9_gram11_left : Option (Grid 12) := box22002_9_gram11_leftRows.map Grid.ofRows
private theorem box22002_9_gram11_left_eq : splitChild? row22002Orientation.signs box22002_9_gram11_run32 0 0 1 6 (-84331571393968) false = box22002_9_gram11_left := by decide +kernel

private def box22002_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_9_gram11_run32 0 0 1 6 (-84331571393968) true).map Grid.toRows)
private def box22002_9_gram11_right : Option (Grid 12) := box22002_9_gram11_rightRows.map Grid.ofRows
private theorem box22002_9_gram11_right_eq : splitChild? row22002Orientation.signs box22002_9_gram11_run32 0 0 1 6 (-84331571393968) true = box22002_9_gram11_right := by decide +kernel

private def box22002_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_9_gram11_left.bind (run row22002Orientation.signs 27 0x32a4a2b3a273b25343a2a342423173b9b3a9a3b8b3a8b2a3a27343a2a34242317321b3a9a3b8b3a87164a27343a27362a34242316310))).map Grid.toRows)
private def box22002_9_gram12_run0 : Option (Grid 12) := box22002_9_gram12_run0Rows.map Grid.ofRows
private theorem box22002_9_gram12_run0_eq : (box22002_9_gram11_left.bind (run row22002Orientation.signs 27 0x32a4a2b3a273b25343a2a342423173b9b3a9a3b8b3a8b2a3a27343a2a34242317321b3a9a3b8b3a87164a27343a27362a34242316310)) = box22002_9_gram12_run0 := by decide +kernel

private theorem box22002_9_gram12_run : box22002_9_gram11_left.bind (run row22002Orientation.signs 27 0x32a4a2b3a273b25343a2a342423173b9b3a9a3b8b3a8b2a3a27343a2a34242317321b3a9a3b8b3a87164a27343a27362a34242316310) = box22002_9_gram12_run0 :=
  box22002_9_gram12_run0_eq

def box22002_9_gram12 : Tree 12 := .close 27 0x32a4a2b3a273b25343a2a342423173b9b3a9a3b8b3a8b2a3a27343a2a34242317321b3a9a3b8b3a87164a27343a27362a34242316310
private theorem box22002_9_gram12_checked : box22002_9_gram12.checkToFrom row22002Orientation.signs (fun _ => false) box22002_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box22002_9_gram12_run (by decide +kernel)

private def box22002_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_9_gram11_right.bind (run row22002Orientation.signs 7 0xa176a164a6937162a34263416321))).map Grid.toRows)
private def box22002_9_gram13_run0 : Option (Grid 12) := box22002_9_gram13_run0Rows.map Grid.ofRows
private theorem box22002_9_gram13_run0_eq : (box22002_9_gram11_right.bind (run row22002Orientation.signs 7 0xa176a164a6937162a34263416321)) = box22002_9_gram13_run0 := by decide +kernel

private theorem box22002_9_gram13_run : box22002_9_gram11_right.bind (run row22002Orientation.signs 7 0xa176a164a6937162a34263416321) = box22002_9_gram13_run0 :=
  box22002_9_gram13_run0_eq

def box22002_9_gram13 : Tree 12 := .close 7 0xa176a164a6937162a34263416321
private theorem box22002_9_gram13_checked : box22002_9_gram13.checkToFrom row22002Orientation.signs (fun _ => false) box22002_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box22002_9_gram13_run (by decide +kernel)

def box22002_9_gram11 : Tree 12 := .split 53 0xb3a9a3b8b3a8a29792a3928343a2a3424231b3a9a3b8b3a8a29798b392a343a2a3424231b3a9a3b8b3a8a29792a3928343a2a3424231a3b8a29798b392a343a2b3a9a3b8a3424231b3a9b3a8a29792a343a2a3424231a29792a3928343a298b373217164a27373626310 1 6 (-84331571393968) box22002_9_gram12 box22002_9_gram13
private theorem box22002_9_gram11_checked : box22002_9_gram11.checkToFrom row22002Orientation.signs (fun _ => false) box22002_9_gram9_right = true :=
  Tree.checkToFrom_split_eq box22002_9_gram11_run box22002_9_gram11_left_eq box22002_9_gram11_right_eq box22002_9_gram12_checked box22002_9_gram13_checked

def box22002_9_gram9 : Tree 12 := .split 33 0x82414321213071203210825343a22130321021303210a2732130321073a9213073203210706421307420321070647432405154215021213032105432432121303210 1 6 (-95661427252296) box22002_9_gram10 box22002_9_gram11
private theorem box22002_9_gram9_checked : box22002_9_gram9.checkToFrom row22002Orientation.signs (fun _ => false) box22002_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box22002_9_gram9_run box22002_9_gram9_left_eq box22002_9_gram9_right_eq box22002_9_gram10_checked box22002_9_gram11_checked

def box22002_9_gram7 : Tree 12 := .split 0 0x0 1 2 (86627611000738) box22002_9_gram8 box22002_9_gram9
private theorem box22002_9_gram7_checked : box22002_9_gram7.checkToFrom row22002Orientation.signs (fun _ => false) box22002_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box22002_9_gram7_run box22002_9_gram7_left_eq box22002_9_gram7_right_eq box22002_9_gram8_checked box22002_9_gram9_checked

private def box22002_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_9_gram6_right.bind (run row22002Orientation.signs 1 0x6310))).map Grid.toRows)
private def box22002_9_gram14_run0 : Option (Grid 12) := box22002_9_gram14_run0Rows.map Grid.ofRows
private theorem box22002_9_gram14_run0_eq : (box22002_9_gram6_right.bind (run row22002Orientation.signs 1 0x6310)) = box22002_9_gram14_run0 := by decide +kernel

private theorem box22002_9_gram14_run : box22002_9_gram6_right.bind (run row22002Orientation.signs 1 0x6310) = box22002_9_gram14_run0 :=
  box22002_9_gram14_run0_eq

private def box22002_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_9_gram14_run0 0 0 1 2 (86627611000738) false).map Grid.toRows)
private def box22002_9_gram14_left : Option (Grid 12) := box22002_9_gram14_leftRows.map Grid.ofRows
private theorem box22002_9_gram14_left_eq : splitChild? row22002Orientation.signs box22002_9_gram14_run0 0 0 1 2 (86627611000738) false = box22002_9_gram14_left := by decide +kernel

private def box22002_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_9_gram14_run0 0 0 1 2 (86627611000738) true).map Grid.toRows)
private def box22002_9_gram14_right : Option (Grid 12) := box22002_9_gram14_rightRows.map Grid.ofRows
private theorem box22002_9_gram14_right_eq : splitChild? row22002Orientation.signs box22002_9_gram14_run0 0 0 1 2 (86627611000738) true = box22002_9_gram14_right := by decide +kernel

private def box22002_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_9_gram14_left.bind (run row22002Orientation.signs 3 0x643143213210))).map Grid.toRows)
private def box22002_9_gram15_run0 : Option (Grid 12) := box22002_9_gram15_run0Rows.map Grid.ofRows
private theorem box22002_9_gram15_run0_eq : (box22002_9_gram14_left.bind (run row22002Orientation.signs 3 0x643143213210)) = box22002_9_gram15_run0 := by decide +kernel

private theorem box22002_9_gram15_run : box22002_9_gram14_left.bind (run row22002Orientation.signs 3 0x643143213210) = box22002_9_gram15_run0 :=
  box22002_9_gram15_run0_eq

def box22002_9_gram15 : Tree 12 := .close 3 0x643143213210
private theorem box22002_9_gram15_checked : box22002_9_gram15.checkToFrom row22002Orientation.signs (fun _ => false) box22002_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box22002_9_gram15_run (by decide +kernel)

private def box22002_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_9_gram14_right.bind (run row22002Orientation.signs 13 0x3162613263416321432121303210613263416321432121303210))).map Grid.toRows)
private def box22002_9_gram16_run0 : Option (Grid 12) := box22002_9_gram16_run0Rows.map Grid.ofRows
private theorem box22002_9_gram16_run0_eq : (box22002_9_gram14_right.bind (run row22002Orientation.signs 13 0x3162613263416321432121303210613263416321432121303210)) = box22002_9_gram16_run0 := by decide +kernel

private theorem box22002_9_gram16_run : box22002_9_gram14_right.bind (run row22002Orientation.signs 13 0x3162613263416321432121303210613263416321432121303210) = box22002_9_gram16_run0 :=
  box22002_9_gram16_run0_eq

def box22002_9_gram16 : Tree 12 := .close 13 0x3162613263416321432121303210613263416321432121303210
private theorem box22002_9_gram16_checked : box22002_9_gram16.checkToFrom row22002Orientation.signs (fun _ => false) box22002_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box22002_9_gram16_run (by decide +kernel)

def box22002_9_gram14 : Tree 12 := .split 1 0x6310 1 2 (86627611000738) box22002_9_gram15 box22002_9_gram16
private theorem box22002_9_gram14_checked : box22002_9_gram14.checkToFrom row22002Orientation.signs (fun _ => false) box22002_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box22002_9_gram14_run box22002_9_gram14_left_eq box22002_9_gram14_right_eq box22002_9_gram15_checked box22002_9_gram16_checked

def box22002_9_gram6 : Tree 12 := .split 16 0x82a3215321303210215321303210215321303210215321303210215321303210 1 6 (-73001715535640) box22002_9_gram7 box22002_9_gram14
private theorem box22002_9_gram6_checked : box22002_9_gram6.checkToFrom row22002Orientation.signs (fun _ => false) box22002_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box22002_9_gram6_run box22002_9_gram6_left_eq box22002_9_gram6_right_eq box22002_9_gram7_checked box22002_9_gram14_checked

def box22002_9_gram0 : Tree 12 := .split 23 0x73b9a3b8b3a8a3b8b3a8a3b8b3a873a887b9a3b8b3a898b3a3b8b3a8a3b8b3a8a5972153b3a9a3b8b3a895b75481 1 6 (-118321138968951) box22002_9_gram1 box22002_9_gram6
private theorem box22002_9_gram0_checked : box22002_9_gram0.checkToFrom row22002Orientation.signs (fun _ => false) box22002_9_start = true :=
  Tree.checkToFrom_split_eq box22002_9_gram0_run box22002_9_gram0_left_eq box22002_9_gram0_right_eq box22002_9_gram1_checked box22002_9_gram6_checked

def box22002_9 : CoherenceTree 12 := .box box22002_9_gram0

theorem box22002_9_checked : box22002_9.withAngles row22002Pattern row22002Orientation.signs row22002Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22002Pattern) (s := row22002Orientation.signs) (cuts := row22002Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box22002_9_gram0)
    box22002_9_start_eq box22002_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
