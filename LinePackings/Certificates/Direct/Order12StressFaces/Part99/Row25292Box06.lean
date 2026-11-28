module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25292Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25292Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 25292 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box25292_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row25292Pattern row25292Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box25292_6_start : Option (Grid 12) := box25292_6_startRows.map Grid.ofRows
private theorem box25292_6_start_eq : (some (angleStart row25292Pattern row25292Cuts (206004498580110, 206373934487043))) = box25292_6_start := by decide +kernel

private def box25292_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_6_start.bind (run row25292Orientation.signs 14 0x50813271924021303210428074838073985390438271327187612160))).map Grid.toRows)
private def box25292_6_gram0_run0 : Option (Grid 12) := box25292_6_gram0_run0Rows.map Grid.ofRows
private theorem box25292_6_gram0_run0_eq : (box25292_6_start.bind (run row25292Orientation.signs 14 0x50813271924021303210428074838073985390438271327187612160)) = box25292_6_gram0_run0 := by decide +kernel

private theorem box25292_6_gram0_run : box25292_6_start.bind (run row25292Orientation.signs 14 0x50813271924021303210428074838073985390438271327187612160) = box25292_6_gram0_run0 :=
  box25292_6_gram0_run0_eq

private def box25292_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_6_gram0_run0 0 0 0 9 (-57244915112020) false).map Grid.toRows)
private def box25292_6_gram0_left : Option (Grid 12) := box25292_6_gram0_leftRows.map Grid.ofRows
private theorem box25292_6_gram0_left_eq : splitChild? row25292Orientation.signs box25292_6_gram0_run0 0 0 0 9 (-57244915112020) false = box25292_6_gram0_left := by decide +kernel

private def box25292_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_6_gram0_run0 0 0 0 9 (-57244915112020) true).map Grid.toRows)
private def box25292_6_gram0_right : Option (Grid 12) := box25292_6_gram0_rightRows.map Grid.ofRows
private theorem box25292_6_gram0_right_eq : splitChild? row25292Orientation.signs box25292_6_gram0_run0 0 0 0 9 (-57244915112020) true = box25292_6_gram0_right := by decide +kernel

private def box25292_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_6_gram0_left.bind (run row25292Orientation.signs 17 0x98646074826176219640213032106074327176212130321060823271924021303210))).map Grid.toRows)
private def box25292_6_gram1_run0 : Option (Grid 12) := box25292_6_gram1_run0Rows.map Grid.ofRows
private theorem box25292_6_gram1_run0_eq : (box25292_6_gram0_left.bind (run row25292Orientation.signs 17 0x98646074826176219640213032106074327176212130321060823271924021303210)) = box25292_6_gram1_run0 := by decide +kernel

private theorem box25292_6_gram1_run : box25292_6_gram0_left.bind (run row25292Orientation.signs 17 0x98646074826176219640213032106074327176212130321060823271924021303210) = box25292_6_gram1_run0 :=
  box25292_6_gram1_run0_eq

private def box25292_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_6_gram1_run0 0 0 0 9 (-100012349496227) false).map Grid.toRows)
private def box25292_6_gram1_left : Option (Grid 12) := box25292_6_gram1_leftRows.map Grid.ofRows
private theorem box25292_6_gram1_left_eq : splitChild? row25292Orientation.signs box25292_6_gram1_run0 0 0 0 9 (-100012349496227) false = box25292_6_gram1_left := by decide +kernel

private def box25292_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_6_gram1_run0 0 0 0 9 (-100012349496227) true).map Grid.toRows)
private def box25292_6_gram1_right : Option (Grid 12) := box25292_6_gram1_rightRows.map Grid.ofRows
private theorem box25292_6_gram1_right_eq : splitChild? row25292Orientation.signs box25292_6_gram1_run0 0 0 0 9 (-100012349496227) true = box25292_6_gram1_right := by decide +kernel

private def box25292_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_6_gram1_left.bind (run row25292Orientation.signs 5 0x90629281964091409830))).map Grid.toRows)
private def box25292_6_gram2_run0 : Option (Grid 12) := box25292_6_gram2_run0Rows.map Grid.ofRows
private theorem box25292_6_gram2_run0_eq : (box25292_6_gram1_left.bind (run row25292Orientation.signs 5 0x90629281964091409830)) = box25292_6_gram2_run0 := by decide +kernel

private theorem box25292_6_gram2_run : box25292_6_gram1_left.bind (run row25292Orientation.signs 5 0x90629281964091409830) = box25292_6_gram2_run0 :=
  box25292_6_gram2_run0_eq

def box25292_6_gram2 : Tree 12 := .close 5 0x90629281964091409830
private theorem box25292_6_gram2_checked : box25292_6_gram2.checkToFrom row25292Orientation.signs (fun _ => false) box25292_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box25292_6_gram2_run (by decide +kernel)

private def box25292_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_6_gram1_right.bind (run row25292Orientation.signs 2 0x91409180))).map Grid.toRows)
private def box25292_6_gram3_run0 : Option (Grid 12) := box25292_6_gram3_run0Rows.map Grid.ofRows
private theorem box25292_6_gram3_run0_eq : (box25292_6_gram1_right.bind (run row25292Orientation.signs 2 0x91409180)) = box25292_6_gram3_run0 := by decide +kernel

private theorem box25292_6_gram3_run : box25292_6_gram1_right.bind (run row25292Orientation.signs 2 0x91409180) = box25292_6_gram3_run0 :=
  box25292_6_gram3_run0_eq

private def box25292_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_6_gram3_run0 0 0 2 4 (-93714840184138) false).map Grid.toRows)
private def box25292_6_gram3_left : Option (Grid 12) := box25292_6_gram3_leftRows.map Grid.ofRows
private theorem box25292_6_gram3_left_eq : splitChild? row25292Orientation.signs box25292_6_gram3_run0 0 0 2 4 (-93714840184138) false = box25292_6_gram3_left := by decide +kernel

private def box25292_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_6_gram3_run0 0 0 2 4 (-93714840184138) true).map Grid.toRows)
private def box25292_6_gram3_right : Option (Grid 12) := box25292_6_gram3_rightRows.map Grid.ofRows
private theorem box25292_6_gram3_right_eq : splitChild? row25292Orientation.signs box25292_6_gram3_run0 0 0 2 4 (-93714840184138) true = box25292_6_gram3_right := by decide +kernel

private def box25292_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_6_gram3_left.bind (run row25292Orientation.signs 28 0x8073876182616194964292809640213098204276607474833271826176219280984021308073704332718761826121306194327196403240))).map Grid.toRows)
private def box25292_6_gram4_run0 : Option (Grid 12) := box25292_6_gram4_run0Rows.map Grid.ofRows
private theorem box25292_6_gram4_run0_eq : (box25292_6_gram3_left.bind (run row25292Orientation.signs 28 0x8073876182616194964292809640213098204276607474833271826176219280984021308073704332718761826121306194327196403240)) = box25292_6_gram4_run0 := by decide +kernel

private theorem box25292_6_gram4_run : box25292_6_gram3_left.bind (run row25292Orientation.signs 28 0x8073876182616194964292809640213098204276607474833271826176219280984021308073704332718761826121306194327196403240) = box25292_6_gram4_run0 :=
  box25292_6_gram4_run0_eq

private def box25292_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_6_gram4_run0 0 0 0 9 (-78628632304124) false).map Grid.toRows)
private def box25292_6_gram4_left : Option (Grid 12) := box25292_6_gram4_leftRows.map Grid.ofRows
private theorem box25292_6_gram4_left_eq : splitChild? row25292Orientation.signs box25292_6_gram4_run0 0 0 0 9 (-78628632304124) false = box25292_6_gram4_left := by decide +kernel

private def box25292_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_6_gram4_run0 0 0 0 9 (-78628632304124) true).map Grid.toRows)
private def box25292_6_gram4_right : Option (Grid 12) := box25292_6_gram4_rightRows.map Grid.ofRows
private theorem box25292_6_gram4_right_eq : splitChild? row25292Orientation.signs box25292_6_gram4_run0 0 0 0 9 (-78628632304124) true = box25292_6_gram4_right := by decide +kernel

private def box25292_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_6_gram4_left.bind (run row25292Orientation.signs 9 0x219321733271329092809840934091409820))).map Grid.toRows)
private def box25292_6_gram5_run0 : Option (Grid 12) := box25292_6_gram5_run0Rows.map Grid.ofRows
private theorem box25292_6_gram5_run0_eq : (box25292_6_gram4_left.bind (run row25292Orientation.signs 9 0x219321733271329092809840934091409820)) = box25292_6_gram5_run0 := by decide +kernel

private theorem box25292_6_gram5_run : box25292_6_gram4_left.bind (run row25292Orientation.signs 9 0x219321733271329092809840934091409820) = box25292_6_gram5_run0 :=
  box25292_6_gram5_run0_eq

def box25292_6_gram5 : Tree 12 := .close 9 0x219321733271329092809840934091409820
private theorem box25292_6_gram5_checked : box25292_6_gram5.checkToFrom row25292Orientation.signs (fun _ => false) box25292_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box25292_6_gram5_run (by decide +kernel)

private def box25292_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_6_gram4_right.bind (run row25292Orientation.signs 5 0x74b99720703232909740))).map Grid.toRows)
private def box25292_6_gram6_run0 : Option (Grid 12) := box25292_6_gram6_run0Rows.map Grid.ofRows
private theorem box25292_6_gram6_run0_eq : (box25292_6_gram4_right.bind (run row25292Orientation.signs 5 0x74b99720703232909740)) = box25292_6_gram6_run0 := by decide +kernel

private theorem box25292_6_gram6_run : box25292_6_gram4_right.bind (run row25292Orientation.signs 5 0x74b99720703232909740) = box25292_6_gram6_run0 :=
  box25292_6_gram6_run0_eq

def box25292_6_gram6 : Tree 12 := .close 5 0x74b99720703232909740
private theorem box25292_6_gram6_checked : box25292_6_gram6.checkToFrom row25292Orientation.signs (fun _ => false) box25292_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box25292_6_gram6_run (by decide +kernel)

def box25292_6_gram4 : Tree 12 := .split 28 0x8073876182616194964292809640213098204276607474833271826176219280984021308073704332718761826121306194327196403240 0 9 (-78628632304124) box25292_6_gram5 box25292_6_gram6
private theorem box25292_6_gram4_checked : box25292_6_gram4.checkToFrom row25292Orientation.signs (fun _ => false) box25292_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box25292_6_gram4_run box25292_6_gram4_left_eq box25292_6_gram4_right_eq box25292_6_gram5_checked box25292_6_gram6_checked

private def box25292_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_6_gram3_right.bind (run row25292Orientation.signs 2 0x82408420))).map Grid.toRows)
private def box25292_6_gram7_run0 : Option (Grid 12) := box25292_6_gram7_run0Rows.map Grid.ofRows
private theorem box25292_6_gram7_run0_eq : (box25292_6_gram3_right.bind (run row25292Orientation.signs 2 0x82408420)) = box25292_6_gram7_run0 := by decide +kernel

private theorem box25292_6_gram7_run : box25292_6_gram3_right.bind (run row25292Orientation.signs 2 0x82408420) = box25292_6_gram7_run0 :=
  box25292_6_gram7_run0_eq

def box25292_6_gram7 : Tree 12 := .close 2 0x82408420
private theorem box25292_6_gram7_checked : box25292_6_gram7.checkToFrom row25292Orientation.signs (fun _ => false) box25292_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box25292_6_gram7_run (by decide +kernel)

def box25292_6_gram3 : Tree 12 := .split 2 0x91409180 2 4 (-93714840184138) box25292_6_gram4 box25292_6_gram7
private theorem box25292_6_gram3_checked : box25292_6_gram3.checkToFrom row25292Orientation.signs (fun _ => false) box25292_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box25292_6_gram3_run box25292_6_gram3_left_eq box25292_6_gram3_right_eq box25292_6_gram4_checked box25292_6_gram7_checked

def box25292_6_gram1 : Tree 12 := .split 17 0x98646074826176219640213032106074327176212130321060823271924021303210 0 9 (-100012349496227) box25292_6_gram2 box25292_6_gram3
private theorem box25292_6_gram1_checked : box25292_6_gram1.checkToFrom row25292Orientation.signs (fun _ => false) box25292_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box25292_6_gram1_run box25292_6_gram1_left_eq box25292_6_gram1_right_eq box25292_6_gram2_checked box25292_6_gram3_checked

private def box25292_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_6_gram0_right.bind (run row25292Orientation.signs 8 0x92809281826190419180984021303210))).map Grid.toRows)
private def box25292_6_gram8_run0 : Option (Grid 12) := box25292_6_gram8_run0Rows.map Grid.ofRows
private theorem box25292_6_gram8_run0_eq : (box25292_6_gram0_right.bind (run row25292Orientation.signs 8 0x92809281826190419180984021303210)) = box25292_6_gram8_run0 := by decide +kernel

private theorem box25292_6_gram8_run : box25292_6_gram0_right.bind (run row25292Orientation.signs 8 0x92809281826190419180984021303210) = box25292_6_gram8_run0 :=
  box25292_6_gram8_run0_eq

private def box25292_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_6_gram8_run0 0 0 0 9 (-14890199434851) false).map Grid.toRows)
private def box25292_6_gram8_left : Option (Grid 12) := box25292_6_gram8_leftRows.map Grid.ofRows
private theorem box25292_6_gram8_left_eq : splitChild? row25292Orientation.signs box25292_6_gram8_run0 0 0 0 9 (-14890199434851) false = box25292_6_gram8_left := by decide +kernel

private def box25292_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_6_gram8_run0 0 0 0 9 (-14890199434851) true).map Grid.toRows)
private def box25292_6_gram8_right : Option (Grid 12) := box25292_6_gram8_rightRows.map Grid.ofRows
private theorem box25292_6_gram8_right_eq : splitChild? row25292Orientation.signs box25292_6_gram8_run0 0 0 0 9 (-14890199434851) true = box25292_6_gram8_right := by decide +kernel

private def box25292_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_6_gram8_left.bind (run row25292Orientation.signs 4 0x4280521050939140))).map Grid.toRows)
private def box25292_6_gram9_run0 : Option (Grid 12) := box25292_6_gram9_run0Rows.map Grid.ofRows
private theorem box25292_6_gram9_run0_eq : (box25292_6_gram8_left.bind (run row25292Orientation.signs 4 0x4280521050939140)) = box25292_6_gram9_run0 := by decide +kernel

private theorem box25292_6_gram9_run : box25292_6_gram8_left.bind (run row25292Orientation.signs 4 0x4280521050939140) = box25292_6_gram9_run0 :=
  box25292_6_gram9_run0_eq

private def box25292_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_6_gram9_run0 0 0 2 4 (-92986111461204) false).map Grid.toRows)
private def box25292_6_gram9_left : Option (Grid 12) := box25292_6_gram9_leftRows.map Grid.ofRows
private theorem box25292_6_gram9_left_eq : splitChild? row25292Orientation.signs box25292_6_gram9_run0 0 0 2 4 (-92986111461204) false = box25292_6_gram9_left := by decide +kernel

private def box25292_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_6_gram9_run0 0 0 2 4 (-92986111461204) true).map Grid.toRows)
private def box25292_6_gram9_right : Option (Grid 12) := box25292_6_gram9_rightRows.map Grid.ofRows
private theorem box25292_6_gram9_right_eq : splitChild? row25292Orientation.signs box25292_6_gram9_run0 0 0 2 4 (-92986111461204) true = box25292_6_gram9_right := by decide +kernel

private def box25292_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_6_gram9_left.bind (run row25292Orientation.signs 23 0x7483608287616194964060747483876182617621619496402130607432717621b19021307043b0723271b2743240))).map Grid.toRows)
private def box25292_6_gram10_run0 : Option (Grid 12) := box25292_6_gram10_run0Rows.map Grid.ofRows
private theorem box25292_6_gram10_run0_eq : (box25292_6_gram9_left.bind (run row25292Orientation.signs 23 0x7483608287616194964060747483876182617621619496402130607432717621b19021307043b0723271b2743240)) = box25292_6_gram10_run0 := by decide +kernel

private theorem box25292_6_gram10_run : box25292_6_gram9_left.bind (run row25292Orientation.signs 23 0x7483608287616194964060747483876182617621619496402130607432717621b19021307043b0723271b2743240) = box25292_6_gram10_run0 :=
  box25292_6_gram10_run0_eq

private def box25292_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_6_gram10_run0 0 0 0 9 (-36067557273436) false).map Grid.toRows)
private def box25292_6_gram10_left : Option (Grid 12) := box25292_6_gram10_leftRows.map Grid.ofRows
private theorem box25292_6_gram10_left_eq : splitChild? row25292Orientation.signs box25292_6_gram10_run0 0 0 0 9 (-36067557273436) false = box25292_6_gram10_left := by decide +kernel

private def box25292_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_6_gram10_run0 0 0 0 9 (-36067557273436) true).map Grid.toRows)
private def box25292_6_gram10_right : Option (Grid 12) := box25292_6_gram10_rightRows.map Grid.ofRows
private theorem box25292_6_gram10_right_eq : splitChild? row25292Orientation.signs box25292_6_gram10_run0 0 0 0 9 (-36067557273436) true = box25292_6_gram10_right := by decide +kernel

private def box25292_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_6_gram10_left.bind (run row25292Orientation.signs 32 0xb195b541b490b540b0a8b497b176b1a5b694619497648073b681a0818761974150417621b890984096402140982074b94276a1856194549380736082b17287618261974153417621852196402140523074b942766194607454935293748360827032327187618261a0519741534150417621329096409230213074b9619460745493b093703254919741762132909640934091409230))).map Grid.toRows)
private def box25292_6_gram11_run0 : Option (Grid 12) := box25292_6_gram11_run0Rows.map Grid.ofRows
private theorem box25292_6_gram11_run0_eq : (box25292_6_gram10_left.bind (run row25292Orientation.signs 32 0xb195b541b490b540b0a8b497b176b1a5b694619497648073b681a0818761974150417621b890984096402140982074b94276a1856194549380736082b17287618261974153417621852196402140523074b942766194607454935293748360827032327187618261a0519741534150417621329096409230213074b9619460745493b093703254919741762132909640934091409230)) = box25292_6_gram11_run0 := by decide +kernel

private def box25292_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_6_gram11_run0.bind (run row25292Orientation.signs 32 0xb195b541b490b540b0a8b497b176b1a5b694619497648073b681a0818761974150417621b890984096402140982074b94276a1856194549380736082b17287618261974153417621852196402140523074b942766194))).map Grid.toRows)
private def box25292_6_gram11_run32 : Option (Grid 12) := box25292_6_gram11_run32Rows.map Grid.ofRows
private theorem box25292_6_gram11_run32_eq : (box25292_6_gram11_run0.bind (run row25292Orientation.signs 32 0xb195b541b490b540b0a8b497b176b1a5b694619497648073b681a0818761974150417621b890984096402140982074b94276a1856194549380736082b17287618261974153417621852196402140523074b942766194)) = box25292_6_gram11_run32 := by decide +kernel

private def box25292_6_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_6_gram11_run32.bind (run row25292Orientation.signs 11 0xb195b541b490b540b0a8b497b176b1a5b69461949764))).map Grid.toRows)
private def box25292_6_gram11_run64 : Option (Grid 12) := box25292_6_gram11_run64Rows.map Grid.ofRows
private theorem box25292_6_gram11_run64_eq : (box25292_6_gram11_run32.bind (run row25292Orientation.signs 11 0xb195b541b490b540b0a8b497b176b1a5b69461949764)) = box25292_6_gram11_run64 := by decide +kernel

private theorem box25292_6_gram11_run : box25292_6_gram10_left.bind (run row25292Orientation.signs 75 0xb195b541b490b540b0a8b497b176b1a5b694619497648073b681a0818761974150417621b890984096402140982074b94276a1856194549380736082b17287618261974153417621852196402140523074b942766194607454935293748360827032327187618261a0519741534150417621329096409230213074b9619460745493b093703254919741762132909640934091409230) = box25292_6_gram11_run64 :=
  run_from_eq row25292Orientation.signs 32 43 0xb195b541b490b540b0a8b497b176b1a5b694619497648073b681a0818761974150417621b890984096402140982074b94276a1856194549380736082b17287618261974153417621852196402140523074b942766194607454935293748360827032327187618261a0519741534150417621329096409230213074b9619460745493b093703254919741762132909640934091409230 box25292_6_gram11_run0_eq (run_from_eq row25292Orientation.signs 32 11 0xb195b541b490b540b0a8b497b176b1a5b694619497648073b681a0818761974150417621b890984096402140982074b94276a1856194549380736082b17287618261974153417621852196402140523074b942766194 box25292_6_gram11_run32_eq (box25292_6_gram11_run64_eq))

def box25292_6_gram11 : Tree 12 := .close 75 0xb195b541b490b540b0a8b497b176b1a5b694619497648073b681a0818761974150417621b890984096402140982074b94276a1856194549380736082b17287618261974153417621852196402140523074b942766194607454935293748360827032327187618261a0519741534150417621329096409230213074b9619460745493b093703254919741762132909640934091409230
private theorem box25292_6_gram11_checked : box25292_6_gram11.checkToFrom row25292Orientation.signs (fun _ => false) box25292_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box25292_6_gram11_run (by decide +kernel)

private def box25292_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_6_gram10_right.bind (run row25292Orientation.signs 32 0xb6a1a681b671b176b195a195b6946194b674b5427621b490a98098405230b497976452938073a081974187219640324021404276a1856074748360823271826187217621214092305230851042765041762154902180509380738543876182615341549061949640607470436082826176216194b0935093549193409140))).map Grid.toRows)
private def box25292_6_gram12_run0 : Option (Grid 12) := box25292_6_gram12_run0Rows.map Grid.ofRows
private theorem box25292_6_gram12_run0_eq : (box25292_6_gram10_right.bind (run row25292Orientation.signs 32 0xb6a1a681b671b176b195a195b6946194b674b5427621b490a98098405230b497976452938073a081974187219640324021404276a1856074748360823271826187217621214092305230851042765041762154902180509380738543876182615341549061949640607470436082826176216194b0935093549193409140)) = box25292_6_gram12_run0 := by decide +kernel

private def box25292_6_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_6_gram12_run0.bind (run row25292Orientation.signs 31 0xb6a1a681b671b176b195a195b6946194b674b5427621b490a98098405230b497976452938073a081974187219640324021404276a1856074748360823271))).map Grid.toRows)
private def box25292_6_gram12_run32 : Option (Grid 12) := box25292_6_gram12_run32Rows.map Grid.ofRows
private theorem box25292_6_gram12_run32_eq : (box25292_6_gram12_run0.bind (run row25292Orientation.signs 31 0xb6a1a681b671b176b195a195b6946194b674b5427621b490a98098405230b497976452938073a081974187219640324021404276a1856074748360823271)) = box25292_6_gram12_run32 := by decide +kernel

private theorem box25292_6_gram12_run : box25292_6_gram10_right.bind (run row25292Orientation.signs 63 0xb6a1a681b671b176b195a195b6946194b674b5427621b490a98098405230b497976452938073a081974187219640324021404276a1856074748360823271826187217621214092305230851042765041762154902180509380738543876182615341549061949640607470436082826176216194b0935093549193409140) = box25292_6_gram12_run32 :=
  run_from_eq row25292Orientation.signs 32 31 0xb6a1a681b671b176b195a195b6946194b674b5427621b490a98098405230b497976452938073a081974187219640324021404276a1856074748360823271826187217621214092305230851042765041762154902180509380738543876182615341549061949640607470436082826176216194b0935093549193409140 box25292_6_gram12_run0_eq (box25292_6_gram12_run32_eq)

def box25292_6_gram12 : Tree 12 := .close 63 0xb6a1a681b671b176b195a195b6946194b674b5427621b490a98098405230b497976452938073a081974187219640324021404276a1856074748360823271826187217621214092305230851042765041762154902180509380738543876182615341549061949640607470436082826176216194b0935093549193409140
private theorem box25292_6_gram12_checked : box25292_6_gram12.checkToFrom row25292Orientation.signs (fun _ => false) box25292_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box25292_6_gram12_run (by decide +kernel)

def box25292_6_gram10 : Tree 12 := .split 23 0x7483608287616194964060747483876182617621619496402130607432717621b19021307043b0723271b2743240 0 9 (-36067557273436) box25292_6_gram11 box25292_6_gram12
private theorem box25292_6_gram10_checked : box25292_6_gram10.checkToFrom row25292Orientation.signs (fun _ => false) box25292_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box25292_6_gram10_run box25292_6_gram10_left_eq box25292_6_gram10_right_eq box25292_6_gram11_checked box25292_6_gram12_checked

private def box25292_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_6_gram9_right.bind (run row25292Orientation.signs 2 0x82408420))).map Grid.toRows)
private def box25292_6_gram13_run0 : Option (Grid 12) := box25292_6_gram13_run0Rows.map Grid.ofRows
private theorem box25292_6_gram13_run0_eq : (box25292_6_gram9_right.bind (run row25292Orientation.signs 2 0x82408420)) = box25292_6_gram13_run0 := by decide +kernel

private theorem box25292_6_gram13_run : box25292_6_gram9_right.bind (run row25292Orientation.signs 2 0x82408420) = box25292_6_gram13_run0 :=
  box25292_6_gram13_run0_eq

def box25292_6_gram13 : Tree 12 := .close 2 0x82408420
private theorem box25292_6_gram13_checked : box25292_6_gram13.checkToFrom row25292Orientation.signs (fun _ => false) box25292_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box25292_6_gram13_run (by decide +kernel)

def box25292_6_gram9 : Tree 12 := .split 4 0x4280521050939140 2 4 (-92986111461204) box25292_6_gram10 box25292_6_gram13
private theorem box25292_6_gram9_checked : box25292_6_gram9.checkToFrom row25292Orientation.signs (fun _ => false) box25292_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box25292_6_gram9_run box25292_6_gram9_left_eq box25292_6_gram9_right_eq box25292_6_gram10_checked box25292_6_gram13_checked

private def box25292_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_6_gram8_right.bind (run row25292Orientation.signs 32 0x807287a1a781a740a7b9a195a951a451a490a980a195a081a980a195a081a980a18585a1a081a18585a18510a1858543a051504185105493509354919741984093409140))).map Grid.toRows)
private def box25292_6_gram14_run0 : Option (Grid 12) := box25292_6_gram14_run0Rows.map Grid.ofRows
private theorem box25292_6_gram14_run0_eq : (box25292_6_gram8_right.bind (run row25292Orientation.signs 32 0x807287a1a781a740a7b9a195a951a451a490a980a195a081a980a195a081a980a18585a1a081a18585a18510a1858543a051504185105493509354919741984093409140)) = box25292_6_gram14_run0 := by decide +kernel

private def box25292_6_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_6_gram14_run0.bind (run row25292Orientation.signs 2 0x807287a1))).map Grid.toRows)
private def box25292_6_gram14_run32 : Option (Grid 12) := box25292_6_gram14_run32Rows.map Grid.ofRows
private theorem box25292_6_gram14_run32_eq : (box25292_6_gram14_run0.bind (run row25292Orientation.signs 2 0x807287a1)) = box25292_6_gram14_run32 := by decide +kernel

private theorem box25292_6_gram14_run : box25292_6_gram8_right.bind (run row25292Orientation.signs 34 0x807287a1a781a740a7b9a195a951a451a490a980a195a081a980a195a081a980a18585a1a081a18585a18510a1858543a051504185105493509354919741984093409140) = box25292_6_gram14_run32 :=
  run_from_eq row25292Orientation.signs 32 2 0x807287a1a781a740a7b9a195a951a451a490a980a195a081a980a195a081a980a18585a1a081a18585a18510a1858543a051504185105493509354919741984093409140 box25292_6_gram14_run0_eq (box25292_6_gram14_run32_eq)

def box25292_6_gram14 : Tree 12 := .close 34 0x807287a1a781a740a7b9a195a951a451a490a980a195a081a980a195a081a980a18585a1a081a18585a18510a1858543a051504185105493509354919741984093409140
private theorem box25292_6_gram14_checked : box25292_6_gram14.checkToFrom row25292Orientation.signs (fun _ => false) box25292_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box25292_6_gram14_run (by decide +kernel)

def box25292_6_gram8 : Tree 12 := .split 8 0x92809281826190419180984021303210 0 9 (-14890199434851) box25292_6_gram9 box25292_6_gram14
private theorem box25292_6_gram8_checked : box25292_6_gram8.checkToFrom row25292Orientation.signs (fun _ => false) box25292_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box25292_6_gram8_run box25292_6_gram8_left_eq box25292_6_gram8_right_eq box25292_6_gram9_checked box25292_6_gram14_checked

def box25292_6_gram0 : Tree 12 := .split 14 0x50813271924021303210428074838073985390438271327187612160 0 9 (-57244915112020) box25292_6_gram1 box25292_6_gram8
private theorem box25292_6_gram0_checked : box25292_6_gram0.checkToFrom row25292Orientation.signs (fun _ => false) box25292_6_start = true :=
  Tree.checkToFrom_split_eq box25292_6_gram0_run box25292_6_gram0_left_eq box25292_6_gram0_right_eq box25292_6_gram1_checked box25292_6_gram8_checked

def box25292_6 : CoherenceTree 12 := .box box25292_6_gram0

theorem box25292_6_checked : box25292_6.withAngles row25292Pattern row25292Orientation.signs row25292Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row25292Pattern) (s := row25292Orientation.signs) (cuts := row25292Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box25292_6_gram0)
    box25292_6_start_eq box25292_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
