module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9611Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9611Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9611 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9611_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9611Pattern row9611Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box9611_9_start : Option (Grid 12) := box9611_9_startRows.map Grid.ofRows
private theorem box9611_9_start_eq : (some (angleStart row9611Pattern row9611Cuts (208590549928640, 208959985835573))) = box9611_9_start := by decide +kernel

private def box9611_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_9_start.bind (run row9611Orientation.signs 4 0x326096b872634361))).map Grid.toRows)
private def box9611_9_gram0_run0 : Option (Grid 12) := box9611_9_gram0_run0Rows.map Grid.ofRows
private theorem box9611_9_gram0_run0_eq : (box9611_9_start.bind (run row9611Orientation.signs 4 0x326096b872634361)) = box9611_9_gram0_run0 := by decide +kernel

private theorem box9611_9_gram0_run : box9611_9_start.bind (run row9611Orientation.signs 4 0x326096b872634361) = box9611_9_gram0_run0 :=
  box9611_9_gram0_run0_eq

private def box9611_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_9_gram0_run0 0 0 1 9 (120321873988820) false).map Grid.toRows)
private def box9611_9_gram0_left : Option (Grid 12) := box9611_9_gram0_leftRows.map Grid.ofRows
private theorem box9611_9_gram0_left_eq : splitChild? row9611Orientation.signs box9611_9_gram0_run0 0 0 1 9 (120321873988820) false = box9611_9_gram0_left := by decide +kernel

private def box9611_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_9_gram0_run0 0 0 1 9 (120321873988820) true).map Grid.toRows)
private def box9611_9_gram0_right : Option (Grid 12) := box9611_9_gram0_rightRows.map Grid.ofRows
private theorem box9611_9_gram0_right_eq : splitChild? row9611Orientation.signs box9611_9_gram0_run0 0 0 1 9 (120321873988820) true = box9611_9_gram0_right := by decide +kernel

private def box9611_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_9_gram0_left.bind (run row9611Orientation.signs 7 0x8143431040314310403143104031))).map Grid.toRows)
private def box9611_9_gram1_run0 : Option (Grid 12) := box9611_9_gram1_run0Rows.map Grid.ofRows
private theorem box9611_9_gram1_run0_eq : (box9611_9_gram0_left.bind (run row9611Orientation.signs 7 0x8143431040314310403143104031)) = box9611_9_gram1_run0 := by decide +kernel

private theorem box9611_9_gram1_run : box9611_9_gram0_left.bind (run row9611Orientation.signs 7 0x8143431040314310403143104031) = box9611_9_gram1_run0 :=
  box9611_9_gram1_run0_eq

private def box9611_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_9_gram1_run0 0 0 1 8 (153406658552491) false).map Grid.toRows)
private def box9611_9_gram1_left : Option (Grid 12) := box9611_9_gram1_leftRows.map Grid.ofRows
private theorem box9611_9_gram1_left_eq : splitChild? row9611Orientation.signs box9611_9_gram1_run0 0 0 1 8 (153406658552491) false = box9611_9_gram1_left := by decide +kernel

private def box9611_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_9_gram1_run0 0 0 1 8 (153406658552491) true).map Grid.toRows)
private def box9611_9_gram1_right : Option (Grid 12) := box9611_9_gram1_rightRows.map Grid.ofRows
private theorem box9611_9_gram1_right_eq : splitChild? row9611Orientation.signs box9611_9_gram1_run0 0 0 1 8 (153406658552491) true = box9611_9_gram1_right := by decide +kernel

private def box9611_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_9_gram1_left.bind (run row9611Orientation.signs 8 0x43104086608460328041403132404381))).map Grid.toRows)
private def box9611_9_gram2_run0 : Option (Grid 12) := box9611_9_gram2_run0Rows.map Grid.ofRows
private theorem box9611_9_gram2_run0_eq : (box9611_9_gram1_left.bind (run row9611Orientation.signs 8 0x43104086608460328041403132404381)) = box9611_9_gram2_run0 := by decide +kernel

private theorem box9611_9_gram2_run : box9611_9_gram1_left.bind (run row9611Orientation.signs 8 0x43104086608460328041403132404381) = box9611_9_gram2_run0 :=
  box9611_9_gram2_run0_eq

def box9611_9_gram2 : Tree 12 := .close 8 0x43104086608460328041403132404381
private theorem box9611_9_gram2_checked : box9611_9_gram2.checkToFrom row9611Orientation.signs (fun _ => false) box9611_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box9611_9_gram2_run (by decide +kernel)

private def box9611_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_9_gram1_right.bind (run row9611Orientation.signs 2 0x43616184))).map Grid.toRows)
private def box9611_9_gram3_run0 : Option (Grid 12) := box9611_9_gram3_run0Rows.map Grid.ofRows
private theorem box9611_9_gram3_run0_eq : (box9611_9_gram1_right.bind (run row9611Orientation.signs 2 0x43616184)) = box9611_9_gram3_run0 := by decide +kernel

private theorem box9611_9_gram3_run : box9611_9_gram1_right.bind (run row9611Orientation.signs 2 0x43616184) = box9611_9_gram3_run0 :=
  box9611_9_gram3_run0_eq

private def box9611_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_9_gram3_run0 0 0 1 9 (76002818065444) false).map Grid.toRows)
private def box9611_9_gram3_left : Option (Grid 12) := box9611_9_gram3_leftRows.map Grid.ofRows
private theorem box9611_9_gram3_left_eq : splitChild? row9611Orientation.signs box9611_9_gram3_run0 0 0 1 9 (76002818065444) false = box9611_9_gram3_left := by decide +kernel

private def box9611_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_9_gram3_run0 0 0 1 9 (76002818065444) true).map Grid.toRows)
private def box9611_9_gram3_right : Option (Grid 12) := box9611_9_gram3_rightRows.map Grid.ofRows
private theorem box9611_9_gram3_right_eq : splitChild? row9611Orientation.signs box9611_9_gram3_run0 0 0 1 9 (76002818065444) true = box9611_9_gram3_right := by decide +kernel

private def box9611_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_9_gram3_left.bind (run row9611Orientation.signs 7 0x2130324043109041403143104031))).map Grid.toRows)
private def box9611_9_gram4_run0 : Option (Grid 12) := box9611_9_gram4_run0Rows.map Grid.ofRows
private theorem box9611_9_gram4_run0_eq : (box9611_9_gram3_left.bind (run row9611Orientation.signs 7 0x2130324043109041403143104031)) = box9611_9_gram4_run0 := by decide +kernel

private theorem box9611_9_gram4_run : box9611_9_gram3_left.bind (run row9611Orientation.signs 7 0x2130324043109041403143104031) = box9611_9_gram4_run0 :=
  box9611_9_gram4_run0_eq

private def box9611_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_9_gram4_run0 0 0 1 8 (181183322194032) false).map Grid.toRows)
private def box9611_9_gram4_left : Option (Grid 12) := box9611_9_gram4_leftRows.map Grid.ofRows
private theorem box9611_9_gram4_left_eq : splitChild? row9611Orientation.signs box9611_9_gram4_run0 0 0 1 8 (181183322194032) false = box9611_9_gram4_left := by decide +kernel

private def box9611_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_9_gram4_run0 0 0 1 8 (181183322194032) true).map Grid.toRows)
private def box9611_9_gram4_right : Option (Grid 12) := box9611_9_gram4_rightRows.map Grid.ofRows
private theorem box9611_9_gram4_right_eq : splitChild? row9611Orientation.signs box9611_9_gram4_run0 0 0 1 8 (181183322194032) true = box9611_9_gram4_right := by decide +kernel

private def box9611_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_9_gram4_left.bind (run row9611Orientation.signs 31 0x42104086806421636032809132616031403163219180213063204310321090b8b09890b698642163b0626032436196416031403132406184438190818031))).map Grid.toRows)
private def box9611_9_gram5_run0 : Option (Grid 12) := box9611_9_gram5_run0Rows.map Grid.ofRows
private theorem box9611_9_gram5_run0_eq : (box9611_9_gram4_left.bind (run row9611Orientation.signs 31 0x42104086806421636032809132616031403163219180213063204310321090b8b09890b698642163b0626032436196416031403132406184438190818031)) = box9611_9_gram5_run0 := by decide +kernel

private theorem box9611_9_gram5_run : box9611_9_gram4_left.bind (run row9611Orientation.signs 31 0x42104086806421636032809132616031403163219180213063204310321090b8b09890b698642163b0626032436196416031403132406184438190818031) = box9611_9_gram5_run0 :=
  box9611_9_gram5_run0_eq

def box9611_9_gram5 : Tree 12 := .close 31 0x42104086806421636032809132616031403163219180213063204310321090b8b09890b698642163b0626032436196416031403132406184438190818031
private theorem box9611_9_gram5_checked : box9611_9_gram5.checkToFrom row9611Orientation.signs (fun _ => false) box9611_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box9611_9_gram5_run (by decide +kernel)

private def box9611_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_9_gram4_right.bind (run row9611Orientation.signs 31 0x72312130321092b62163b26192413210216321303210216332102163213032102163321021632130324040314361b061964176316031b198b18661844381))).map Grid.toRows)
private def box9611_9_gram6_run0 : Option (Grid 12) := box9611_9_gram6_run0Rows.map Grid.ofRows
private theorem box9611_9_gram6_run0_eq : (box9611_9_gram4_right.bind (run row9611Orientation.signs 31 0x72312130321092b62163b26192413210216321303210216332102163213032102163321021632130324040314361b061964176316031b198b18661844381)) = box9611_9_gram6_run0 := by decide +kernel

private theorem box9611_9_gram6_run : box9611_9_gram4_right.bind (run row9611Orientation.signs 31 0x72312130321092b62163b26192413210216321303210216332102163213032102163321021632130324040314361b061964176316031b198b18661844381) = box9611_9_gram6_run0 :=
  box9611_9_gram6_run0_eq

private def box9611_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_9_gram6_run0 0 0 1 9 (53843290103756) false).map Grid.toRows)
private def box9611_9_gram6_left : Option (Grid 12) := box9611_9_gram6_leftRows.map Grid.ofRows
private theorem box9611_9_gram6_left_eq : splitChild? row9611Orientation.signs box9611_9_gram6_run0 0 0 1 9 (53843290103756) false = box9611_9_gram6_left := by decide +kernel

private def box9611_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_9_gram6_run0 0 0 1 9 (53843290103756) true).map Grid.toRows)
private def box9611_9_gram6_right : Option (Grid 12) := box9611_9_gram6_rightRows.map Grid.ofRows
private theorem box9611_9_gram6_right_eq : splitChild? row9611Orientation.signs box9611_9_gram6_run0 0 0 1 9 (53843290103756) true = box9611_9_gram6_right := by decide +kernel

private def box9611_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_9_gram6_left.bind (run row9611Orientation.signs 20 0x93b797b6b3767691931076b9b371976176b990b8b198b09890b69864976196419041972121303210))).map Grid.toRows)
private def box9611_9_gram7_run0 : Option (Grid 12) := box9611_9_gram7_run0Rows.map Grid.ofRows
private theorem box9611_9_gram7_run0_eq : (box9611_9_gram6_left.bind (run row9611Orientation.signs 20 0x93b797b6b3767691931076b9b371976176b990b8b198b09890b69864976196419041972121303210)) = box9611_9_gram7_run0 := by decide +kernel

private theorem box9611_9_gram7_run : box9611_9_gram6_left.bind (run row9611Orientation.signs 20 0x93b797b6b3767691931076b9b371976176b990b8b198b09890b69864976196419041972121303210) = box9611_9_gram7_run0 :=
  box9611_9_gram7_run0_eq

def box9611_9_gram7 : Tree 12 := .close 20 0x93b797b6b3767691931076b9b371976176b990b8b198b09890b69864976196419041972121303210
private theorem box9611_9_gram7_checked : box9611_9_gram7.checkToFrom row9611Orientation.signs (fun _ => false) box9611_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box9611_9_gram7_run (by decide +kernel)

private def box9611_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_9_gram6_right.bind (run row9611Orientation.signs 3 0x879198649641))).map Grid.toRows)
private def box9611_9_gram8_run0 : Option (Grid 12) := box9611_9_gram8_run0Rows.map Grid.ofRows
private theorem box9611_9_gram8_run0_eq : (box9611_9_gram6_right.bind (run row9611Orientation.signs 3 0x879198649641)) = box9611_9_gram8_run0 := by decide +kernel

private theorem box9611_9_gram8_run : box9611_9_gram6_right.bind (run row9611Orientation.signs 3 0x879198649641) = box9611_9_gram8_run0 :=
  box9611_9_gram8_run0_eq

private def box9611_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_9_gram8_run0 0 0 1 8 (195071654014802) false).map Grid.toRows)
private def box9611_9_gram8_left : Option (Grid 12) := box9611_9_gram8_leftRows.map Grid.ofRows
private theorem box9611_9_gram8_left_eq : splitChild? row9611Orientation.signs box9611_9_gram8_run0 0 0 1 8 (195071654014802) false = box9611_9_gram8_left := by decide +kernel

private def box9611_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_9_gram8_run0 0 0 1 8 (195071654014802) true).map Grid.toRows)
private def box9611_9_gram8_right : Option (Grid 12) := box9611_9_gram8_rightRows.map Grid.ofRows
private theorem box9611_9_gram8_right_eq : splitChild? row9611Orientation.signs box9611_9_gram8_run0 0 0 1 8 (195071654014802) true = box9611_9_gram8_right := by decide +kernel

private def box9611_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_9_gram8_left.bind (run row9611Orientation.signs 13 0x2061603121303210216360323261632121303210618421636381))).map Grid.toRows)
private def box9611_9_gram9_run0 : Option (Grid 12) := box9611_9_gram9_run0Rows.map Grid.ofRows
private theorem box9611_9_gram9_run0_eq : (box9611_9_gram8_left.bind (run row9611Orientation.signs 13 0x2061603121303210216360323261632121303210618421636381)) = box9611_9_gram9_run0 := by decide +kernel

private theorem box9611_9_gram9_run : box9611_9_gram8_left.bind (run row9611Orientation.signs 13 0x2061603121303210216360323261632121303210618421636381) = box9611_9_gram9_run0 :=
  box9611_9_gram9_run0_eq

def box9611_9_gram9 : Tree 12 := .close 13 0x2061603121303210216360323261632121303210618421636381
private theorem box9611_9_gram9_checked : box9611_9_gram9.checkToFrom row9611Orientation.signs (fun _ => false) box9611_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box9611_9_gram9_run (by decide +kernel)

private def box9611_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_9_gram8_right.bind (run row9611Orientation.signs 16 0x619797b676919671976176b97183879197618761964161847183879176818761))).map Grid.toRows)
private def box9611_9_gram10_run0 : Option (Grid 12) := box9611_9_gram10_run0Rows.map Grid.ofRows
private theorem box9611_9_gram10_run0_eq : (box9611_9_gram8_right.bind (run row9611Orientation.signs 16 0x619797b676919671976176b97183879197618761964161847183879176818761)) = box9611_9_gram10_run0 := by decide +kernel

private theorem box9611_9_gram10_run : box9611_9_gram8_right.bind (run row9611Orientation.signs 16 0x619797b676919671976176b97183879197618761964161847183879176818761) = box9611_9_gram10_run0 :=
  box9611_9_gram10_run0_eq

def box9611_9_gram10 : Tree 12 := .close 16 0x619797b676919671976176b97183879197618761964161847183879176818761
private theorem box9611_9_gram10_checked : box9611_9_gram10.checkToFrom row9611Orientation.signs (fun _ => false) box9611_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box9611_9_gram10_run (by decide +kernel)

def box9611_9_gram8 : Tree 12 := .split 3 0x879198649641 1 8 (195071654014802) box9611_9_gram9 box9611_9_gram10
private theorem box9611_9_gram8_checked : box9611_9_gram8.checkToFrom row9611Orientation.signs (fun _ => false) box9611_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box9611_9_gram8_run box9611_9_gram8_left_eq box9611_9_gram8_right_eq box9611_9_gram9_checked box9611_9_gram10_checked

def box9611_9_gram6 : Tree 12 := .split 31 0x72312130321092b62163b26192413210216321303210216332102163213032102163321021632130324040314361b061964176316031b198b18661844381 1 9 (53843290103756) box9611_9_gram7 box9611_9_gram8
private theorem box9611_9_gram6_checked : box9611_9_gram6.checkToFrom row9611Orientation.signs (fun _ => false) box9611_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box9611_9_gram6_run box9611_9_gram6_left_eq box9611_9_gram6_right_eq box9611_9_gram7_checked box9611_9_gram8_checked

def box9611_9_gram4 : Tree 12 := .split 7 0x2130324043109041403143104031 1 8 (181183322194032) box9611_9_gram5 box9611_9_gram6
private theorem box9611_9_gram4_checked : box9611_9_gram4.checkToFrom row9611Orientation.signs (fun _ => false) box9611_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box9611_9_gram4_run box9611_9_gram4_left_eq box9611_9_gram4_right_eq box9611_9_gram5_checked box9611_9_gram6_checked

private def box9611_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_9_gram3_right.bind (run row9611Orientation.signs 6 0x21304031324043104031b194))).map Grid.toRows)
private def box9611_9_gram11_run0 : Option (Grid 12) := box9611_9_gram11_run0Rows.map Grid.ofRows
private theorem box9611_9_gram11_run0_eq : (box9611_9_gram3_right.bind (run row9611Orientation.signs 6 0x21304031324043104031b194)) = box9611_9_gram11_run0 := by decide +kernel

private theorem box9611_9_gram11_run : box9611_9_gram3_right.bind (run row9611Orientation.signs 6 0x21304031324043104031b194) = box9611_9_gram11_run0 :=
  box9611_9_gram11_run0_eq

private def box9611_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_9_gram11_run0 0 0 1 8 (181183322194032) false).map Grid.toRows)
private def box9611_9_gram11_left : Option (Grid 12) := box9611_9_gram11_leftRows.map Grid.ofRows
private theorem box9611_9_gram11_left_eq : splitChild? row9611Orientation.signs box9611_9_gram11_run0 0 0 1 8 (181183322194032) false = box9611_9_gram11_left := by decide +kernel

private def box9611_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_9_gram11_run0 0 0 1 8 (181183322194032) true).map Grid.toRows)
private def box9611_9_gram11_right : Option (Grid 12) := box9611_9_gram11_rightRows.map Grid.ofRows
private theorem box9611_9_gram11_right_eq : splitChild? row9611Orientation.signs box9611_9_gram11_run0 0 0 1 8 (181183322194032) true = box9611_9_gram11_right := by decide +kernel

private def box9611_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_9_gram11_left.bind (run row9611Orientation.signs 14 0x63106132603232616031632121306320321021636031324061844381))).map Grid.toRows)
private def box9611_9_gram12_run0 : Option (Grid 12) := box9611_9_gram12_run0Rows.map Grid.ofRows
private theorem box9611_9_gram12_run0_eq : (box9611_9_gram11_left.bind (run row9611Orientation.signs 14 0x63106132603232616031632121306320321021636031324061844381)) = box9611_9_gram12_run0 := by decide +kernel

private theorem box9611_9_gram12_run : box9611_9_gram11_left.bind (run row9611Orientation.signs 14 0x63106132603232616031632121306320321021636031324061844381) = box9611_9_gram12_run0 :=
  box9611_9_gram12_run0_eq

def box9611_9_gram12 : Tree 12 := .close 14 0x63106132603232616031632121306320321021636031324061844381
private theorem box9611_9_gram12_checked : box9611_9_gram12.checkToFrom row9611Orientation.signs (fun _ => false) box9611_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box9611_9_gram12_run (by decide +kernel)

private def box9611_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_9_gram11_right.bind (run row9611Orientation.signs 6 0x324040314361763161844381))).map Grid.toRows)
private def box9611_9_gram13_run0 : Option (Grid 12) := box9611_9_gram13_run0Rows.map Grid.ofRows
private theorem box9611_9_gram13_run0_eq : (box9611_9_gram11_right.bind (run row9611Orientation.signs 6 0x324040314361763161844381)) = box9611_9_gram13_run0 := by decide +kernel

private theorem box9611_9_gram13_run : box9611_9_gram11_right.bind (run row9611Orientation.signs 6 0x324040314361763161844381) = box9611_9_gram13_run0 :=
  box9611_9_gram13_run0_eq

private def box9611_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_9_gram13_run0 0 0 1 9 (98162346027132) false).map Grid.toRows)
private def box9611_9_gram13_left : Option (Grid 12) := box9611_9_gram13_leftRows.map Grid.ofRows
private theorem box9611_9_gram13_left_eq : splitChild? row9611Orientation.signs box9611_9_gram13_run0 0 0 1 9 (98162346027132) false = box9611_9_gram13_left := by decide +kernel

private def box9611_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_9_gram13_run0 0 0 1 9 (98162346027132) true).map Grid.toRows)
private def box9611_9_gram13_right : Option (Grid 12) := box9611_9_gram13_rightRows.map Grid.ofRows
private theorem box9611_9_gram13_right_eq : splitChild? row9611Orientation.signs box9611_9_gram13_run0 0 0 1 9 (98162346027132) true = box9611_9_gram13_right := by decide +kernel

private def box9611_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_9_gram13_left.bind (run row9611Orientation.signs 18 0x213032102163321021632130321021632130321021632130321087b92163976196412130))).map Grid.toRows)
private def box9611_9_gram14_run0 : Option (Grid 12) := box9611_9_gram14_run0Rows.map Grid.ofRows
private theorem box9611_9_gram14_run0_eq : (box9611_9_gram13_left.bind (run row9611Orientation.signs 18 0x213032102163321021632130321021632130321021632130321087b92163976196412130)) = box9611_9_gram14_run0 := by decide +kernel

private theorem box9611_9_gram14_run : box9611_9_gram13_left.bind (run row9611Orientation.signs 18 0x213032102163321021632130321021632130321021632130321087b92163976196412130) = box9611_9_gram14_run0 :=
  box9611_9_gram14_run0_eq

private def box9611_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_9_gram14_run0 0 0 1 8 (195071654014802) false).map Grid.toRows)
private def box9611_9_gram14_left : Option (Grid 12) := box9611_9_gram14_leftRows.map Grid.ofRows
private theorem box9611_9_gram14_left_eq : splitChild? row9611Orientation.signs box9611_9_gram14_run0 0 0 1 8 (195071654014802) false = box9611_9_gram14_left := by decide +kernel

private def box9611_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_9_gram14_run0 0 0 1 8 (195071654014802) true).map Grid.toRows)
private def box9611_9_gram14_right : Option (Grid 12) := box9611_9_gram14_rightRows.map Grid.ofRows
private theorem box9611_9_gram14_right_eq : splitChild? row9611Orientation.signs box9611_9_gram14_run0 0 0 1 8 (195071654014802) true = box9611_9_gram14_right := by decide +kernel

private def box9611_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_9_gram14_left.bind (run row9611Orientation.signs 15 0x206160312130321021636032326163212130321061842163638121303210))).map Grid.toRows)
private def box9611_9_gram15_run0 : Option (Grid 12) := box9611_9_gram15_run0Rows.map Grid.ofRows
private theorem box9611_9_gram15_run0_eq : (box9611_9_gram14_left.bind (run row9611Orientation.signs 15 0x206160312130321021636032326163212130321061842163638121303210)) = box9611_9_gram15_run0 := by decide +kernel

private theorem box9611_9_gram15_run : box9611_9_gram14_left.bind (run row9611Orientation.signs 15 0x206160312130321021636032326163212130321061842163638121303210) = box9611_9_gram15_run0 :=
  box9611_9_gram15_run0_eq

def box9611_9_gram15 : Tree 12 := .close 15 0x206160312130321021636032326163212130321061842163638121303210
private theorem box9611_9_gram15_checked : box9611_9_gram15.checkToFrom row9611Orientation.signs (fun _ => false) box9611_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box9611_9_gram15_run (by decide +kernel)

private def box9611_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_9_gram14_right.bind (run row9611Orientation.signs 15 0x7691967176b9718387919761876198647183768187619641618487919841))).map Grid.toRows)
private def box9611_9_gram16_run0 : Option (Grid 12) := box9611_9_gram16_run0Rows.map Grid.ofRows
private theorem box9611_9_gram16_run0_eq : (box9611_9_gram14_right.bind (run row9611Orientation.signs 15 0x7691967176b9718387919761876198647183768187619641618487919841)) = box9611_9_gram16_run0 := by decide +kernel

private theorem box9611_9_gram16_run : box9611_9_gram14_right.bind (run row9611Orientation.signs 15 0x7691967176b9718387919761876198647183768187619641618487919841) = box9611_9_gram16_run0 :=
  box9611_9_gram16_run0_eq

def box9611_9_gram16 : Tree 12 := .close 15 0x7691967176b9718387919761876198647183768187619641618487919841
private theorem box9611_9_gram16_checked : box9611_9_gram16.checkToFrom row9611Orientation.signs (fun _ => false) box9611_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box9611_9_gram16_run (by decide +kernel)

def box9611_9_gram14 : Tree 12 := .split 18 0x213032102163321021632130321021632130321021632130321087b92163976196412130 1 8 (195071654014802) box9611_9_gram15 box9611_9_gram16
private theorem box9611_9_gram14_checked : box9611_9_gram14.checkToFrom row9611Orientation.signs (fun _ => false) box9611_9_gram13_left = true :=
  Tree.checkToFrom_split_eq box9611_9_gram14_run box9611_9_gram14_left_eq box9611_9_gram14_right_eq box9611_9_gram15_checked box9611_9_gram16_checked

private def box9611_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_9_gram13_right.bind (run row9611Orientation.signs 32 0x21632130321021632130321021632130321021632130321021632130321021632130321021632130321021632130321021633210216321303210216321303210216390412130))).map Grid.toRows)
private def box9611_9_gram17_run0 : Option (Grid 12) := box9611_9_gram17_run0Rows.map Grid.ofRows
private theorem box9611_9_gram17_run0_eq : (box9611_9_gram13_right.bind (run row9611Orientation.signs 32 0x21632130321021632130321021632130321021632130321021632130321021632130321021632130321021632130321021633210216321303210216321303210216390412130)) = box9611_9_gram17_run0 := by decide +kernel

private def box9611_9_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_9_gram17_run0.bind (run row9611Orientation.signs 3 0x216321303210))).map Grid.toRows)
private def box9611_9_gram17_run32 : Option (Grid 12) := box9611_9_gram17_run32Rows.map Grid.ofRows
private theorem box9611_9_gram17_run32_eq : (box9611_9_gram17_run0.bind (run row9611Orientation.signs 3 0x216321303210)) = box9611_9_gram17_run32 := by decide +kernel

private theorem box9611_9_gram17_run : box9611_9_gram13_right.bind (run row9611Orientation.signs 35 0x21632130321021632130321021632130321021632130321021632130321021632130321021632130321021632130321021633210216321303210216321303210216390412130) = box9611_9_gram17_run32 :=
  run_from_eq row9611Orientation.signs 32 3 0x21632130321021632130321021632130321021632130321021632130321021632130321021632130321021632130321021633210216321303210216321303210216390412130 box9611_9_gram17_run0_eq (box9611_9_gram17_run32_eq)

private def box9611_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_9_gram17_run32 0 0 1 8 (195071654014802) false).map Grid.toRows)
private def box9611_9_gram17_left : Option (Grid 12) := box9611_9_gram17_leftRows.map Grid.ofRows
private theorem box9611_9_gram17_left_eq : splitChild? row9611Orientation.signs box9611_9_gram17_run32 0 0 1 8 (195071654014802) false = box9611_9_gram17_left := by decide +kernel

private def box9611_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_9_gram17_run32 0 0 1 8 (195071654014802) true).map Grid.toRows)
private def box9611_9_gram17_right : Option (Grid 12) := box9611_9_gram17_rightRows.map Grid.ofRows
private theorem box9611_9_gram17_right_eq : splitChild? row9611Orientation.signs box9611_9_gram17_run32 0 0 1 8 (195071654014802) true = box9611_9_gram17_right := by decide +kernel

private def box9611_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_9_gram17_left.bind (run row9611Orientation.signs 11 0x20616031213032102163603232616321213032106184))).map Grid.toRows)
private def box9611_9_gram18_run0 : Option (Grid 12) := box9611_9_gram18_run0Rows.map Grid.ofRows
private theorem box9611_9_gram18_run0_eq : (box9611_9_gram17_left.bind (run row9611Orientation.signs 11 0x20616031213032102163603232616321213032106184)) = box9611_9_gram18_run0 := by decide +kernel

private theorem box9611_9_gram18_run : box9611_9_gram17_left.bind (run row9611Orientation.signs 11 0x20616031213032102163603232616321213032106184) = box9611_9_gram18_run0 :=
  box9611_9_gram18_run0_eq

def box9611_9_gram18 : Tree 12 := .close 11 0x20616031213032102163603232616321213032106184
private theorem box9611_9_gram18_checked : box9611_9_gram18.checkToFrom row9611Orientation.signs (fun _ => false) box9611_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box9611_9_gram18_run (by decide +kernel)

private def box9611_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_9_gram17_right.bind (run row9611Orientation.signs 32 0x40977096907697a57693709396439043603297617461936176419631903160316321954075402130321075a993b795a7b37675837183708321635342504274619361632195402130321087b974b975a9b39893b7b376b3644263216350627432976193616031403163219580658095402130321074b9b49672632163504276b16381976187614361964193416031403121303210b198638461842163438190819841803121303210))).map Grid.toRows)
private def box9611_9_gram19_run0 : Option (Grid 12) := box9611_9_gram19_run0Rows.map Grid.ofRows
private theorem box9611_9_gram19_run0_eq : (box9611_9_gram17_right.bind (run row9611Orientation.signs 32 0x40977096907697a57693709396439043603297617461936176419631903160316321954075402130321075a993b795a7b37675837183708321635342504274619361632195402130321087b974b975a9b39893b7b376b3644263216350627432976193616031403163219580658095402130321074b9b49672632163504276b16381976187614361964193416031403121303210b198638461842163438190819841803121303210)) = box9611_9_gram19_run0 := by decide +kernel

private def box9611_9_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_9_gram19_run0.bind (run row9611Orientation.signs 32 0x40977096907697a57693709396439043603297617461936176419631903160316321954075402130321075a993b795a7b37675837183708321635342504274619361632195402130321087b974b975a9b39893b7b376b36442632163506274329761936160314031))).map Grid.toRows)
private def box9611_9_gram19_run32 : Option (Grid 12) := box9611_9_gram19_run32Rows.map Grid.ofRows
private theorem box9611_9_gram19_run32_eq : (box9611_9_gram19_run0.bind (run row9611Orientation.signs 32 0x40977096907697a57693709396439043603297617461936176419631903160316321954075402130321075a993b795a7b37675837183708321635342504274619361632195402130321087b974b975a9b39893b7b376b36442632163506274329761936160314031)) = box9611_9_gram19_run32 := by decide +kernel

private def box9611_9_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_9_gram19_run32.bind (run row9611Orientation.signs 20 0x40977096907697a57693709396439043603297617461936176419631903160316321954075402130))).map Grid.toRows)
private def box9611_9_gram19_run64 : Option (Grid 12) := box9611_9_gram19_run64Rows.map Grid.ofRows
private theorem box9611_9_gram19_run64_eq : (box9611_9_gram19_run32.bind (run row9611Orientation.signs 20 0x40977096907697a57693709396439043603297617461936176419631903160316321954075402130)) = box9611_9_gram19_run64 := by decide +kernel

private theorem box9611_9_gram19_run : box9611_9_gram17_right.bind (run row9611Orientation.signs 84 0x40977096907697a57693709396439043603297617461936176419631903160316321954075402130321075a993b795a7b37675837183708321635342504274619361632195402130321087b974b975a9b39893b7b376b3644263216350627432976193616031403163219580658095402130321074b9b49672632163504276b16381976187614361964193416031403121303210b198638461842163438190819841803121303210) = box9611_9_gram19_run64 :=
  run_from_eq row9611Orientation.signs 32 52 0x40977096907697a57693709396439043603297617461936176419631903160316321954075402130321075a993b795a7b37675837183708321635342504274619361632195402130321087b974b975a9b39893b7b376b3644263216350627432976193616031403163219580658095402130321074b9b49672632163504276b16381976187614361964193416031403121303210b198638461842163438190819841803121303210 box9611_9_gram19_run0_eq (run_from_eq row9611Orientation.signs 32 20 0x40977096907697a57693709396439043603297617461936176419631903160316321954075402130321075a993b795a7b37675837183708321635342504274619361632195402130321087b974b975a9b39893b7b376b36442632163506274329761936160314031 box9611_9_gram19_run32_eq (box9611_9_gram19_run64_eq))

def box9611_9_gram19 : Tree 12 := .close 84 0x40977096907697a57693709396439043603297617461936176419631903160316321954075402130321075a993b795a7b37675837183708321635342504274619361632195402130321087b974b975a9b39893b7b376b3644263216350627432976193616031403163219580658095402130321074b9b49672632163504276b16381976187614361964193416031403121303210b198638461842163438190819841803121303210
private theorem box9611_9_gram19_checked : box9611_9_gram19.checkToFrom row9611Orientation.signs (fun _ => false) box9611_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box9611_9_gram19_run (by decide +kernel)

def box9611_9_gram17 : Tree 12 := .split 35 0x21632130321021632130321021632130321021632130321021632130321021632130321021632130321021632130321021633210216321303210216321303210216390412130 1 8 (195071654014802) box9611_9_gram18 box9611_9_gram19
private theorem box9611_9_gram17_checked : box9611_9_gram17.checkToFrom row9611Orientation.signs (fun _ => false) box9611_9_gram13_right = true :=
  Tree.checkToFrom_split_eq box9611_9_gram17_run box9611_9_gram17_left_eq box9611_9_gram17_right_eq box9611_9_gram18_checked box9611_9_gram19_checked

def box9611_9_gram13 : Tree 12 := .split 6 0x324040314361763161844381 1 9 (98162346027132) box9611_9_gram14 box9611_9_gram17
private theorem box9611_9_gram13_checked : box9611_9_gram13.checkToFrom row9611Orientation.signs (fun _ => false) box9611_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box9611_9_gram13_run box9611_9_gram13_left_eq box9611_9_gram13_right_eq box9611_9_gram14_checked box9611_9_gram17_checked

def box9611_9_gram11 : Tree 12 := .split 6 0x21304031324043104031b194 1 8 (181183322194032) box9611_9_gram12 box9611_9_gram13
private theorem box9611_9_gram11_checked : box9611_9_gram11.checkToFrom row9611Orientation.signs (fun _ => false) box9611_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box9611_9_gram11_run box9611_9_gram11_left_eq box9611_9_gram11_right_eq box9611_9_gram12_checked box9611_9_gram13_checked

def box9611_9_gram3 : Tree 12 := .split 2 0x43616184 1 9 (76002818065444) box9611_9_gram4 box9611_9_gram11
private theorem box9611_9_gram3_checked : box9611_9_gram3.checkToFrom row9611Orientation.signs (fun _ => false) box9611_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box9611_9_gram3_run box9611_9_gram3_left_eq box9611_9_gram3_right_eq box9611_9_gram4_checked box9611_9_gram11_checked

def box9611_9_gram1 : Tree 12 := .split 7 0x8143431040314310403143104031 1 8 (153406658552491) box9611_9_gram2 box9611_9_gram3
private theorem box9611_9_gram1_checked : box9611_9_gram1.checkToFrom row9611Orientation.signs (fun _ => false) box9611_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box9611_9_gram1_run box9611_9_gram1_left_eq box9611_9_gram1_right_eq box9611_9_gram2_checked box9611_9_gram3_checked

private def box9611_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_9_gram0_right.bind (run row9611Orientation.signs 7 0x8143431040314310403143104031))).map Grid.toRows)
private def box9611_9_gram20_run0 : Option (Grid 12) := box9611_9_gram20_run0Rows.map Grid.ofRows
private theorem box9611_9_gram20_run0_eq : (box9611_9_gram0_right.bind (run row9611Orientation.signs 7 0x8143431040314310403143104031)) = box9611_9_gram20_run0 := by decide +kernel

private theorem box9611_9_gram20_run : box9611_9_gram0_right.bind (run row9611Orientation.signs 7 0x8143431040314310403143104031) = box9611_9_gram20_run0 :=
  box9611_9_gram20_run0_eq

private def box9611_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_9_gram20_run0 0 0 1 8 (153406658552491) false).map Grid.toRows)
private def box9611_9_gram20_left : Option (Grid 12) := box9611_9_gram20_leftRows.map Grid.ofRows
private theorem box9611_9_gram20_left_eq : splitChild? row9611Orientation.signs box9611_9_gram20_run0 0 0 1 8 (153406658552491) false = box9611_9_gram20_left := by decide +kernel

private def box9611_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_9_gram20_run0 0 0 1 8 (153406658552491) true).map Grid.toRows)
private def box9611_9_gram20_right : Option (Grid 12) := box9611_9_gram20_rightRows.map Grid.ofRows
private theorem box9611_9_gram20_right_eq : splitChild? row9611Orientation.signs box9611_9_gram20_run0 0 0 1 8 (153406658552491) true = box9611_9_gram20_right := by decide +kernel

private def box9611_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_9_gram20_left.bind (run row9611Orientation.signs 8 0x43104086608460328041403132404381))).map Grid.toRows)
private def box9611_9_gram21_run0 : Option (Grid 12) := box9611_9_gram21_run0Rows.map Grid.ofRows
private theorem box9611_9_gram21_run0_eq : (box9611_9_gram20_left.bind (run row9611Orientation.signs 8 0x43104086608460328041403132404381)) = box9611_9_gram21_run0 := by decide +kernel

private theorem box9611_9_gram21_run : box9611_9_gram20_left.bind (run row9611Orientation.signs 8 0x43104086608460328041403132404381) = box9611_9_gram21_run0 :=
  box9611_9_gram21_run0_eq

def box9611_9_gram21 : Tree 12 := .close 8 0x43104086608460328041403132404381
private theorem box9611_9_gram21_checked : box9611_9_gram21.checkToFrom row9611Orientation.signs (fun _ => false) box9611_9_gram20_left = true :=
  Tree.checkToFrom_close_eq box9611_9_gram21_run (by decide +kernel)

private def box9611_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_9_gram20_right.bind (run row9611Orientation.signs 2 0x43616184))).map Grid.toRows)
private def box9611_9_gram22_run0 : Option (Grid 12) := box9611_9_gram22_run0Rows.map Grid.ofRows
private theorem box9611_9_gram22_run0_eq : (box9611_9_gram20_right.bind (run row9611Orientation.signs 2 0x43616184)) = box9611_9_gram22_run0 := by decide +kernel

private theorem box9611_9_gram22_run : box9611_9_gram20_right.bind (run row9611Orientation.signs 2 0x43616184) = box9611_9_gram22_run0 :=
  box9611_9_gram22_run0_eq

private def box9611_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_9_gram22_run0 0 0 1 9 (164640929912196) false).map Grid.toRows)
private def box9611_9_gram22_left : Option (Grid 12) := box9611_9_gram22_leftRows.map Grid.ofRows
private theorem box9611_9_gram22_left_eq : splitChild? row9611Orientation.signs box9611_9_gram22_run0 0 0 1 9 (164640929912196) false = box9611_9_gram22_left := by decide +kernel

private def box9611_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_9_gram22_run0 0 0 1 9 (164640929912196) true).map Grid.toRows)
private def box9611_9_gram22_right : Option (Grid 12) := box9611_9_gram22_rightRows.map Grid.ofRows
private theorem box9611_9_gram22_right_eq : splitChild? row9611Orientation.signs box9611_9_gram22_run0 0 0 1 9 (164640929912196) true = box9611_9_gram22_right := by decide +kernel

private def box9611_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_9_gram22_left.bind (run row9611Orientation.signs 5 0x21304031324043104031))).map Grid.toRows)
private def box9611_9_gram23_run0 : Option (Grid 12) := box9611_9_gram23_run0Rows.map Grid.ofRows
private theorem box9611_9_gram23_run0_eq : (box9611_9_gram22_left.bind (run row9611Orientation.signs 5 0x21304031324043104031)) = box9611_9_gram23_run0 := by decide +kernel

private theorem box9611_9_gram23_run : box9611_9_gram22_left.bind (run row9611Orientation.signs 5 0x21304031324043104031) = box9611_9_gram23_run0 :=
  box9611_9_gram23_run0_eq

private def box9611_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_9_gram23_run0 0 0 1 8 (181183322194032) false).map Grid.toRows)
private def box9611_9_gram23_left : Option (Grid 12) := box9611_9_gram23_leftRows.map Grid.ofRows
private theorem box9611_9_gram23_left_eq : splitChild? row9611Orientation.signs box9611_9_gram23_run0 0 0 1 8 (181183322194032) false = box9611_9_gram23_left := by decide +kernel

private def box9611_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_9_gram23_run0 0 0 1 8 (181183322194032) true).map Grid.toRows)
private def box9611_9_gram23_right : Option (Grid 12) := box9611_9_gram23_rightRows.map Grid.ofRows
private theorem box9611_9_gram23_right_eq : splitChild? row9611Orientation.signs box9611_9_gram23_run0 0 0 1 8 (181183322194032) true = box9611_9_gram23_right := by decide +kernel

private def box9611_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_9_gram23_left.bind (run row9611Orientation.signs 14 0x63106132603232616031632121306320321021636031324061844381))).map Grid.toRows)
private def box9611_9_gram24_run0 : Option (Grid 12) := box9611_9_gram24_run0Rows.map Grid.ofRows
private theorem box9611_9_gram24_run0_eq : (box9611_9_gram23_left.bind (run row9611Orientation.signs 14 0x63106132603232616031632121306320321021636031324061844381)) = box9611_9_gram24_run0 := by decide +kernel

private theorem box9611_9_gram24_run : box9611_9_gram23_left.bind (run row9611Orientation.signs 14 0x63106132603232616031632121306320321021636031324061844381) = box9611_9_gram24_run0 :=
  box9611_9_gram24_run0_eq

def box9611_9_gram24 : Tree 12 := .close 14 0x63106132603232616031632121306320321021636031324061844381
private theorem box9611_9_gram24_checked : box9611_9_gram24.checkToFrom row9611Orientation.signs (fun _ => false) box9611_9_gram23_left = true :=
  Tree.checkToFrom_close_eq box9611_9_gram24_run (by decide +kernel)

private def box9611_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_9_gram23_right.bind (run row9611Orientation.signs 17 0x21632130321021633210216321303210216332402130504243614031324061844381))).map Grid.toRows)
private def box9611_9_gram25_run0 : Option (Grid 12) := box9611_9_gram25_run0Rows.map Grid.ofRows
private theorem box9611_9_gram25_run0_eq : (box9611_9_gram23_right.bind (run row9611Orientation.signs 17 0x21632130321021633210216321303210216332402130504243614031324061844381)) = box9611_9_gram25_run0 := by decide +kernel

private theorem box9611_9_gram25_run : box9611_9_gram23_right.bind (run row9611Orientation.signs 17 0x21632130321021633210216321303210216332402130504243614031324061844381) = box9611_9_gram25_run0 :=
  box9611_9_gram25_run0_eq

private def box9611_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_9_gram25_run0 0 0 1 9 (142481401950508) false).map Grid.toRows)
private def box9611_9_gram25_left : Option (Grid 12) := box9611_9_gram25_leftRows.map Grid.ofRows
private theorem box9611_9_gram25_left_eq : splitChild? row9611Orientation.signs box9611_9_gram25_run0 0 0 1 9 (142481401950508) false = box9611_9_gram25_left := by decide +kernel

private def box9611_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_9_gram25_run0 0 0 1 9 (142481401950508) true).map Grid.toRows)
private def box9611_9_gram25_right : Option (Grid 12) := box9611_9_gram25_rightRows.map Grid.ofRows
private theorem box9611_9_gram25_right_eq : splitChild? row9611Orientation.signs box9611_9_gram25_run0 0 0 1 9 (142481401950508) true = box9611_9_gram25_right := by decide +kernel

private def box9611_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_9_gram25_left.bind (run row9611Orientation.signs 32 0x216321303210216321303210216321303210216321303210216321303210216321303210216321303210216321303210216321303210216321303210b194216321303210b49621639641904121303210))).map Grid.toRows)
private def box9611_9_gram26_run0 : Option (Grid 12) := box9611_9_gram26_run0Rows.map Grid.ofRows
private theorem box9611_9_gram26_run0_eq : (box9611_9_gram25_left.bind (run row9611Orientation.signs 32 0x216321303210216321303210216321303210216321303210216321303210216321303210216321303210216321303210216321303210216321303210b194216321303210b49621639641904121303210)) = box9611_9_gram26_run0 := by decide +kernel

private def box9611_9_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_9_gram26_run0.bind (run row9611Orientation.signs 8 0x21632130321021632130321021632130))).map Grid.toRows)
private def box9611_9_gram26_run32 : Option (Grid 12) := box9611_9_gram26_run32Rows.map Grid.ofRows
private theorem box9611_9_gram26_run32_eq : (box9611_9_gram26_run0.bind (run row9611Orientation.signs 8 0x21632130321021632130321021632130)) = box9611_9_gram26_run32 := by decide +kernel

private theorem box9611_9_gram26_run : box9611_9_gram25_left.bind (run row9611Orientation.signs 40 0x216321303210216321303210216321303210216321303210216321303210216321303210216321303210216321303210216321303210216321303210b194216321303210b49621639641904121303210) = box9611_9_gram26_run32 :=
  run_from_eq row9611Orientation.signs 32 8 0x216321303210216321303210216321303210216321303210216321303210216321303210216321303210216321303210216321303210216321303210b194216321303210b49621639641904121303210 box9611_9_gram26_run0_eq (box9611_9_gram26_run32_eq)

private def box9611_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_9_gram26_run32 0 0 1 8 (195071654014802) false).map Grid.toRows)
private def box9611_9_gram26_left : Option (Grid 12) := box9611_9_gram26_leftRows.map Grid.ofRows
private theorem box9611_9_gram26_left_eq : splitChild? row9611Orientation.signs box9611_9_gram26_run32 0 0 1 8 (195071654014802) false = box9611_9_gram26_left := by decide +kernel

private def box9611_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_9_gram26_run32 0 0 1 8 (195071654014802) true).map Grid.toRows)
private def box9611_9_gram26_right : Option (Grid 12) := box9611_9_gram26_rightRows.map Grid.ofRows
private theorem box9611_9_gram26_right_eq : splitChild? row9611Orientation.signs box9611_9_gram26_run32 0 0 1 8 (195071654014802) true = box9611_9_gram26_right := by decide +kernel

private def box9611_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_9_gram26_left.bind (run row9611Orientation.signs 9 0x206160312130321021636032326163216184))).map Grid.toRows)
private def box9611_9_gram27_run0 : Option (Grid 12) := box9611_9_gram27_run0Rows.map Grid.ofRows
private theorem box9611_9_gram27_run0_eq : (box9611_9_gram26_left.bind (run row9611Orientation.signs 9 0x206160312130321021636032326163216184)) = box9611_9_gram27_run0 := by decide +kernel

private theorem box9611_9_gram27_run : box9611_9_gram26_left.bind (run row9611Orientation.signs 9 0x206160312130321021636032326163216184) = box9611_9_gram27_run0 :=
  box9611_9_gram27_run0_eq

def box9611_9_gram27 : Tree 12 := .close 9 0x206160312130321021636032326163216184
private theorem box9611_9_gram27_checked : box9611_9_gram27.checkToFrom row9611Orientation.signs (fun _ => false) box9611_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box9611_9_gram27_run (by decide +kernel)

private def box9611_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_9_gram26_right.bind (run row9611Orientation.signs 32 0x754074b975a995a797a5758370835342504297619540321087b975a942632163506276b197616031403163216580954021303210b19660842163504276b16381876143619641763140312130321096b8b19861842163438190819841803121303210))).map Grid.toRows)
private def box9611_9_gram28_run0 : Option (Grid 12) := box9611_9_gram28_run0Rows.map Grid.ofRows
private theorem box9611_9_gram28_run0_eq : (box9611_9_gram26_right.bind (run row9611Orientation.signs 32 0x754074b975a995a797a5758370835342504297619540321087b975a942632163506276b197616031403163216580954021303210b19660842163504276b16381876143619641763140312130321096b8b19861842163438190819841803121303210)) = box9611_9_gram28_run0 := by decide +kernel

private def box9611_9_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_9_gram28_run0.bind (run row9611Orientation.signs 17 0x754074b975a995a797a5758370835342504297619540321087b975a9426321635062))).map Grid.toRows)
private def box9611_9_gram28_run32 : Option (Grid 12) := box9611_9_gram28_run32Rows.map Grid.ofRows
private theorem box9611_9_gram28_run32_eq : (box9611_9_gram28_run0.bind (run row9611Orientation.signs 17 0x754074b975a995a797a5758370835342504297619540321087b975a9426321635062)) = box9611_9_gram28_run32 := by decide +kernel

private theorem box9611_9_gram28_run : box9611_9_gram26_right.bind (run row9611Orientation.signs 49 0x754074b975a995a797a5758370835342504297619540321087b975a942632163506276b197616031403163216580954021303210b19660842163504276b16381876143619641763140312130321096b8b19861842163438190819841803121303210) = box9611_9_gram28_run32 :=
  run_from_eq row9611Orientation.signs 32 17 0x754074b975a995a797a5758370835342504297619540321087b975a942632163506276b197616031403163216580954021303210b19660842163504276b16381876143619641763140312130321096b8b19861842163438190819841803121303210 box9611_9_gram28_run0_eq (box9611_9_gram28_run32_eq)

def box9611_9_gram28 : Tree 12 := .close 49 0x754074b975a995a797a5758370835342504297619540321087b975a942632163506276b197616031403163216580954021303210b19660842163504276b16381876143619641763140312130321096b8b19861842163438190819841803121303210
private theorem box9611_9_gram28_checked : box9611_9_gram28.checkToFrom row9611Orientation.signs (fun _ => false) box9611_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box9611_9_gram28_run (by decide +kernel)

def box9611_9_gram26 : Tree 12 := .split 40 0x216321303210216321303210216321303210216321303210216321303210216321303210216321303210216321303210216321303210216321303210b194216321303210b49621639641904121303210 1 8 (195071654014802) box9611_9_gram27 box9611_9_gram28
private theorem box9611_9_gram26_checked : box9611_9_gram26.checkToFrom row9611Orientation.signs (fun _ => false) box9611_9_gram25_left = true :=
  Tree.checkToFrom_split_eq box9611_9_gram26_run box9611_9_gram26_left_eq box9611_9_gram26_right_eq box9611_9_gram27_checked box9611_9_gram28_checked

private def box9611_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_9_gram25_right.bind (run row9611Orientation.signs 32 0x21632130321021632130321021632130321021632130321021632130321021632130321021632130321021632130321021632130321021633210216321303210a1942163904121303210))).map Grid.toRows)
private def box9611_9_gram29_run0 : Option (Grid 12) := box9611_9_gram29_run0Rows.map Grid.ofRows
private theorem box9611_9_gram29_run0_eq : (box9611_9_gram25_right.bind (run row9611Orientation.signs 32 0x21632130321021632130321021632130321021632130321021632130321021632130321021632130321021632130321021632130321021633210216321303210a1942163904121303210)) = box9611_9_gram29_run0 := by decide +kernel

private def box9611_9_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_9_gram29_run0.bind (run row9611Orientation.signs 5 0x21632130321021632130))).map Grid.toRows)
private def box9611_9_gram29_run32 : Option (Grid 12) := box9611_9_gram29_run32Rows.map Grid.ofRows
private theorem box9611_9_gram29_run32_eq : (box9611_9_gram29_run0.bind (run row9611Orientation.signs 5 0x21632130321021632130)) = box9611_9_gram29_run32 := by decide +kernel

private theorem box9611_9_gram29_run : box9611_9_gram25_right.bind (run row9611Orientation.signs 37 0x21632130321021632130321021632130321021632130321021632130321021632130321021632130321021632130321021632130321021633210216321303210a1942163904121303210) = box9611_9_gram29_run32 :=
  run_from_eq row9611Orientation.signs 32 5 0x21632130321021632130321021632130321021632130321021632130321021632130321021632130321021632130321021632130321021633210216321303210a1942163904121303210 box9611_9_gram29_run0_eq (box9611_9_gram29_run32_eq)

private def box9611_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_9_gram29_run32 0 0 1 8 (195071654014802) false).map Grid.toRows)
private def box9611_9_gram29_left : Option (Grid 12) := box9611_9_gram29_leftRows.map Grid.ofRows
private theorem box9611_9_gram29_left_eq : splitChild? row9611Orientation.signs box9611_9_gram29_run32 0 0 1 8 (195071654014802) false = box9611_9_gram29_left := by decide +kernel

private def box9611_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_9_gram29_run32 0 0 1 8 (195071654014802) true).map Grid.toRows)
private def box9611_9_gram29_right : Option (Grid 12) := box9611_9_gram29_rightRows.map Grid.ofRows
private theorem box9611_9_gram29_right_eq : splitChild? row9611Orientation.signs box9611_9_gram29_run32 0 0 1 8 (195071654014802) true = box9611_9_gram29_right := by decide +kernel

private def box9611_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_9_gram29_left.bind (run row9611Orientation.signs 9 0x206160312130321021636032326163216184))).map Grid.toRows)
private def box9611_9_gram30_run0 : Option (Grid 12) := box9611_9_gram30_run0Rows.map Grid.ofRows
private theorem box9611_9_gram30_run0_eq : (box9611_9_gram29_left.bind (run row9611Orientation.signs 9 0x206160312130321021636032326163216184)) = box9611_9_gram30_run0 := by decide +kernel

private theorem box9611_9_gram30_run : box9611_9_gram29_left.bind (run row9611Orientation.signs 9 0x206160312130321021636032326163216184) = box9611_9_gram30_run0 :=
  box9611_9_gram30_run0_eq

def box9611_9_gram30 : Tree 12 := .close 9 0x206160312130321021636032326163216184
private theorem box9611_9_gram30_checked : box9611_9_gram30.checkToFrom row9611Orientation.signs (fun _ => false) box9611_9_gram29_left = true :=
  Tree.checkToFrom_close_eq box9611_9_gram30_run (by decide +kernel)

private def box9611_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_9_gram29_right.bind (run row9611Orientation.signs 32 0x754074b975a995a797a5708370635062754276b165819761726172519541603163212130321087b974b975a951a996b851b8b8969864b164726342637163216376b19761b56140316321658095402130321051a996b8b896b496b1966084908321635042603276b163819361436196417631403195402130321096b8b598b198b1866384618451842163438190819841803121303210))).map Grid.toRows)
private def box9611_9_gram31_run0 : Option (Grid 12) := box9611_9_gram31_run0Rows.map Grid.ofRows
private theorem box9611_9_gram31_run0_eq : (box9611_9_gram29_right.bind (run row9611Orientation.signs 32 0x754074b975a995a797a5708370635062754276b165819761726172519541603163212130321087b974b975a951a996b851b8b8969864b164726342637163216376b19761b56140316321658095402130321051a996b8b896b496b1966084908321635042603276b163819361436196417631403195402130321096b8b598b198b1866384618451842163438190819841803121303210)) = box9611_9_gram31_run0 := by decide +kernel

private def box9611_9_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_9_gram31_run0.bind (run row9611Orientation.signs 32 0x754074b975a995a797a5708370635062754276b165819761726172519541603163212130321087b974b975a951a996b851b8b8969864b164726342637163216376b19761b56140316321658095402130321051a996b8))).map Grid.toRows)
private def box9611_9_gram31_run32 : Option (Grid 12) := box9611_9_gram31_run32Rows.map Grid.ofRows
private theorem box9611_9_gram31_run32_eq : (box9611_9_gram31_run0.bind (run row9611Orientation.signs 32 0x754074b975a995a797a5708370635062754276b165819761726172519541603163212130321087b974b975a951a996b851b8b8969864b164726342637163216376b19761b56140316321658095402130321051a996b8)) = box9611_9_gram31_run32 := by decide +kernel

private def box9611_9_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_9_gram31_run32.bind (run row9611Orientation.signs 11 0x754074b975a995a797a5708370635062754276b16581))).map Grid.toRows)
private def box9611_9_gram31_run64 : Option (Grid 12) := box9611_9_gram31_run64Rows.map Grid.ofRows
private theorem box9611_9_gram31_run64_eq : (box9611_9_gram31_run32.bind (run row9611Orientation.signs 11 0x754074b975a995a797a5708370635062754276b16581)) = box9611_9_gram31_run64 := by decide +kernel

private theorem box9611_9_gram31_run : box9611_9_gram29_right.bind (run row9611Orientation.signs 75 0x754074b975a995a797a5708370635062754276b165819761726172519541603163212130321087b974b975a951a996b851b8b8969864b164726342637163216376b19761b56140316321658095402130321051a996b8b896b496b1966084908321635042603276b163819361436196417631403195402130321096b8b598b198b1866384618451842163438190819841803121303210) = box9611_9_gram31_run64 :=
  run_from_eq row9611Orientation.signs 32 43 0x754074b975a995a797a5708370635062754276b165819761726172519541603163212130321087b974b975a951a996b851b8b8969864b164726342637163216376b19761b56140316321658095402130321051a996b8b896b496b1966084908321635042603276b163819361436196417631403195402130321096b8b598b198b1866384618451842163438190819841803121303210 box9611_9_gram31_run0_eq (run_from_eq row9611Orientation.signs 32 11 0x754074b975a995a797a5708370635062754276b165819761726172519541603163212130321087b974b975a951a996b851b8b8969864b164726342637163216376b19761b56140316321658095402130321051a996b8 box9611_9_gram31_run32_eq (box9611_9_gram31_run64_eq))

def box9611_9_gram31 : Tree 12 := .close 75 0x754074b975a995a797a5708370635062754276b165819761726172519541603163212130321087b974b975a951a996b851b8b8969864b164726342637163216376b19761b56140316321658095402130321051a996b8b896b496b1966084908321635042603276b163819361436196417631403195402130321096b8b598b198b1866384618451842163438190819841803121303210
private theorem box9611_9_gram31_checked : box9611_9_gram31.checkToFrom row9611Orientation.signs (fun _ => false) box9611_9_gram29_right = true :=
  Tree.checkToFrom_close_eq box9611_9_gram31_run (by decide +kernel)

def box9611_9_gram29 : Tree 12 := .split 37 0x21632130321021632130321021632130321021632130321021632130321021632130321021632130321021632130321021632130321021633210216321303210a1942163904121303210 1 8 (195071654014802) box9611_9_gram30 box9611_9_gram31
private theorem box9611_9_gram29_checked : box9611_9_gram29.checkToFrom row9611Orientation.signs (fun _ => false) box9611_9_gram25_right = true :=
  Tree.checkToFrom_split_eq box9611_9_gram29_run box9611_9_gram29_left_eq box9611_9_gram29_right_eq box9611_9_gram30_checked box9611_9_gram31_checked

def box9611_9_gram25 : Tree 12 := .split 17 0x21632130321021633210216321303210216332402130504243614031324061844381 1 9 (142481401950508) box9611_9_gram26 box9611_9_gram29
private theorem box9611_9_gram25_checked : box9611_9_gram25.checkToFrom row9611Orientation.signs (fun _ => false) box9611_9_gram23_right = true :=
  Tree.checkToFrom_split_eq box9611_9_gram25_run box9611_9_gram25_left_eq box9611_9_gram25_right_eq box9611_9_gram26_checked box9611_9_gram29_checked

def box9611_9_gram23 : Tree 12 := .split 5 0x21304031324043104031 1 8 (181183322194032) box9611_9_gram24 box9611_9_gram25
private theorem box9611_9_gram23_checked : box9611_9_gram23.checkToFrom row9611Orientation.signs (fun _ => false) box9611_9_gram22_left = true :=
  Tree.checkToFrom_split_eq box9611_9_gram23_run box9611_9_gram23_left_eq box9611_9_gram23_right_eq box9611_9_gram24_checked box9611_9_gram25_checked

private def box9611_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_9_gram22_right.bind (run row9611Orientation.signs 6 0x213093414031324043104031))).map Grid.toRows)
private def box9611_9_gram32_run0 : Option (Grid 12) := box9611_9_gram32_run0Rows.map Grid.ofRows
private theorem box9611_9_gram32_run0_eq : (box9611_9_gram22_right.bind (run row9611Orientation.signs 6 0x213093414031324043104031)) = box9611_9_gram32_run0 := by decide +kernel

private theorem box9611_9_gram32_run : box9611_9_gram22_right.bind (run row9611Orientation.signs 6 0x213093414031324043104031) = box9611_9_gram32_run0 :=
  box9611_9_gram32_run0_eq

private def box9611_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_9_gram32_run0 0 0 1 8 (181183322194032) false).map Grid.toRows)
private def box9611_9_gram32_left : Option (Grid 12) := box9611_9_gram32_leftRows.map Grid.ofRows
private theorem box9611_9_gram32_left_eq : splitChild? row9611Orientation.signs box9611_9_gram32_run0 0 0 1 8 (181183322194032) false = box9611_9_gram32_left := by decide +kernel

private def box9611_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_9_gram32_run0 0 0 1 8 (181183322194032) true).map Grid.toRows)
private def box9611_9_gram32_right : Option (Grid 12) := box9611_9_gram32_rightRows.map Grid.ofRows
private theorem box9611_9_gram32_right_eq : splitChild? row9611Orientation.signs box9611_9_gram32_run0 0 0 1 8 (181183322194032) true = box9611_9_gram32_right := by decide +kernel

private def box9611_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_9_gram32_left.bind (run row9611Orientation.signs 14 0x63106132603232616031632121306320321021636031324061844381))).map Grid.toRows)
private def box9611_9_gram33_run0 : Option (Grid 12) := box9611_9_gram33_run0Rows.map Grid.ofRows
private theorem box9611_9_gram33_run0_eq : (box9611_9_gram32_left.bind (run row9611Orientation.signs 14 0x63106132603232616031632121306320321021636031324061844381)) = box9611_9_gram33_run0 := by decide +kernel

private theorem box9611_9_gram33_run : box9611_9_gram32_left.bind (run row9611Orientation.signs 14 0x63106132603232616031632121306320321021636031324061844381) = box9611_9_gram33_run0 :=
  box9611_9_gram33_run0_eq

def box9611_9_gram33 : Tree 12 := .close 14 0x63106132603232616031632121306320321021636031324061844381
private theorem box9611_9_gram33_checked : box9611_9_gram33.checkToFrom row9611Orientation.signs (fun _ => false) box9611_9_gram32_left = true :=
  Tree.checkToFrom_close_eq box9611_9_gram33_run (by decide +kernel)

private def box9611_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_9_gram32_right.bind (run row9611Orientation.signs 6 0x324061845184936496814381))).map Grid.toRows)
private def box9611_9_gram34_run0 : Option (Grid 12) := box9611_9_gram34_run0Rows.map Grid.ofRows
private theorem box9611_9_gram34_run0_eq : (box9611_9_gram32_right.bind (run row9611Orientation.signs 6 0x324061845184936496814381)) = box9611_9_gram34_run0 := by decide +kernel

private theorem box9611_9_gram34_run : box9611_9_gram32_right.bind (run row9611Orientation.signs 6 0x324061845184936496814381) = box9611_9_gram34_run0 :=
  box9611_9_gram34_run0_eq

private def box9611_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_9_gram34_run0 0 0 1 9 (186800457873884) false).map Grid.toRows)
private def box9611_9_gram34_left : Option (Grid 12) := box9611_9_gram34_leftRows.map Grid.ofRows
private theorem box9611_9_gram34_left_eq : splitChild? row9611Orientation.signs box9611_9_gram34_run0 0 0 1 9 (186800457873884) false = box9611_9_gram34_left := by decide +kernel

private def box9611_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_9_gram34_run0 0 0 1 9 (186800457873884) true).map Grid.toRows)
private def box9611_9_gram34_right : Option (Grid 12) := box9611_9_gram34_rightRows.map Grid.ofRows
private theorem box9611_9_gram34_right_eq : splitChild? row9611Orientation.signs box9611_9_gram34_run0 0 0 1 9 (186800457873884) true = box9611_9_gram34_right := by decide +kernel

private def box9611_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_9_gram34_left.bind (run row9611Orientation.signs 32 0x21632130321021632130321021632130321021632130321021632130321021632130321021632130321021632130321051942163213032102163321093612130321021632130))).map Grid.toRows)
private def box9611_9_gram35_run0 : Option (Grid 12) := box9611_9_gram35_run0Rows.map Grid.ofRows
private theorem box9611_9_gram35_run0_eq : (box9611_9_gram34_left.bind (run row9611Orientation.signs 32 0x21632130321021632130321021632130321021632130321021632130321021632130321021632130321021632130321051942163213032102163321093612130321021632130)) = box9611_9_gram35_run0 := by decide +kernel

private def box9611_9_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_9_gram35_run0.bind (run row9611Orientation.signs 3 0x216321303210))).map Grid.toRows)
private def box9611_9_gram35_run32 : Option (Grid 12) := box9611_9_gram35_run32Rows.map Grid.ofRows
private theorem box9611_9_gram35_run32_eq : (box9611_9_gram35_run0.bind (run row9611Orientation.signs 3 0x216321303210)) = box9611_9_gram35_run32 := by decide +kernel

private theorem box9611_9_gram35_run : box9611_9_gram34_left.bind (run row9611Orientation.signs 35 0x21632130321021632130321021632130321021632130321021632130321021632130321021632130321021632130321051942163213032102163321093612130321021632130) = box9611_9_gram35_run32 :=
  run_from_eq row9611Orientation.signs 32 3 0x21632130321021632130321021632130321021632130321021632130321021632130321021632130321021632130321051942163213032102163321093612130321021632130 box9611_9_gram35_run0_eq (box9611_9_gram35_run32_eq)

private def box9611_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_9_gram35_run32 0 0 1 8 (195071654014802) false).map Grid.toRows)
private def box9611_9_gram35_left : Option (Grid 12) := box9611_9_gram35_leftRows.map Grid.ofRows
private theorem box9611_9_gram35_left_eq : splitChild? row9611Orientation.signs box9611_9_gram35_run32 0 0 1 8 (195071654014802) false = box9611_9_gram35_left := by decide +kernel

private def box9611_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_9_gram35_run32 0 0 1 8 (195071654014802) true).map Grid.toRows)
private def box9611_9_gram35_right : Option (Grid 12) := box9611_9_gram35_rightRows.map Grid.ofRows
private theorem box9611_9_gram35_right_eq : splitChild? row9611Orientation.signs box9611_9_gram35_run32 0 0 1 8 (195071654014802) true = box9611_9_gram35_right := by decide +kernel

private def box9611_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_9_gram35_left.bind (run row9611Orientation.signs 15 0x206160312130321021636032326163212130321061842163638121303210))).map Grid.toRows)
private def box9611_9_gram36_run0 : Option (Grid 12) := box9611_9_gram36_run0Rows.map Grid.ofRows
private theorem box9611_9_gram36_run0_eq : (box9611_9_gram35_left.bind (run row9611Orientation.signs 15 0x206160312130321021636032326163212130321061842163638121303210)) = box9611_9_gram36_run0 := by decide +kernel

private theorem box9611_9_gram36_run : box9611_9_gram35_left.bind (run row9611Orientation.signs 15 0x206160312130321021636032326163212130321061842163638121303210) = box9611_9_gram36_run0 :=
  box9611_9_gram36_run0_eq

def box9611_9_gram36 : Tree 12 := .close 15 0x206160312130321021636032326163212130321061842163638121303210
private theorem box9611_9_gram36_checked : box9611_9_gram36.checkToFrom row9611Orientation.signs (fun _ => false) box9611_9_gram35_left = true :=
  Tree.checkToFrom_close_eq box9611_9_gram36_run (by decide +kernel)

private def box9611_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_9_gram35_right.bind (run row9611Orientation.signs 18 0x51a951b891b6b896b1969586a1949864b16496b19641b496b18661849643968165814381))).map Grid.toRows)
private def box9611_9_gram37_run0 : Option (Grid 12) := box9611_9_gram37_run0Rows.map Grid.ofRows
private theorem box9611_9_gram37_run0_eq : (box9611_9_gram35_right.bind (run row9611Orientation.signs 18 0x51a951b891b6b896b1969586a1949864b16496b19641b496b18661849643968165814381)) = box9611_9_gram37_run0 := by decide +kernel

private theorem box9611_9_gram37_run : box9611_9_gram35_right.bind (run row9611Orientation.signs 18 0x51a951b891b6b896b1969586a1949864b16496b19641b496b18661849643968165814381) = box9611_9_gram37_run0 :=
  box9611_9_gram37_run0_eq

def box9611_9_gram37 : Tree 12 := .close 18 0x51a951b891b6b896b1969586a1949864b16496b19641b496b18661849643968165814381
private theorem box9611_9_gram37_checked : box9611_9_gram37.checkToFrom row9611Orientation.signs (fun _ => false) box9611_9_gram35_right = true :=
  Tree.checkToFrom_close_eq box9611_9_gram37_run (by decide +kernel)

def box9611_9_gram35 : Tree 12 := .split 35 0x21632130321021632130321021632130321021632130321021632130321021632130321021632130321021632130321051942163213032102163321093612130321021632130 1 8 (195071654014802) box9611_9_gram36 box9611_9_gram37
private theorem box9611_9_gram35_checked : box9611_9_gram35.checkToFrom row9611Orientation.signs (fun _ => false) box9611_9_gram34_left = true :=
  Tree.checkToFrom_split_eq box9611_9_gram35_run box9611_9_gram35_left_eq box9611_9_gram35_right_eq box9611_9_gram36_checked box9611_9_gram37_checked

private def box9611_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_9_gram34_right.bind (run row9611Orientation.signs 9 0x916496b898b6b89696419164964396819361))).map Grid.toRows)
private def box9611_9_gram38_run0 : Option (Grid 12) := box9611_9_gram38_run0Rows.map Grid.ofRows
private theorem box9611_9_gram38_run0_eq : (box9611_9_gram34_right.bind (run row9611Orientation.signs 9 0x916496b898b6b89696419164964396819361)) = box9611_9_gram38_run0 := by decide +kernel

private theorem box9611_9_gram38_run : box9611_9_gram34_right.bind (run row9611Orientation.signs 9 0x916496b898b6b89696419164964396819361) = box9611_9_gram38_run0 :=
  box9611_9_gram38_run0_eq

def box9611_9_gram38 : Tree 12 := .close 9 0x916496b898b6b89696419164964396819361
private theorem box9611_9_gram38_checked : box9611_9_gram38.checkToFrom row9611Orientation.signs (fun _ => false) box9611_9_gram34_right = true :=
  Tree.checkToFrom_close_eq box9611_9_gram38_run (by decide +kernel)

def box9611_9_gram34 : Tree 12 := .split 6 0x324061845184936496814381 1 9 (186800457873884) box9611_9_gram35 box9611_9_gram38
private theorem box9611_9_gram34_checked : box9611_9_gram34.checkToFrom row9611Orientation.signs (fun _ => false) box9611_9_gram32_right = true :=
  Tree.checkToFrom_split_eq box9611_9_gram34_run box9611_9_gram34_left_eq box9611_9_gram34_right_eq box9611_9_gram35_checked box9611_9_gram38_checked

def box9611_9_gram32 : Tree 12 := .split 6 0x213093414031324043104031 1 8 (181183322194032) box9611_9_gram33 box9611_9_gram34
private theorem box9611_9_gram32_checked : box9611_9_gram32.checkToFrom row9611Orientation.signs (fun _ => false) box9611_9_gram22_right = true :=
  Tree.checkToFrom_split_eq box9611_9_gram32_run box9611_9_gram32_left_eq box9611_9_gram32_right_eq box9611_9_gram33_checked box9611_9_gram34_checked

def box9611_9_gram22 : Tree 12 := .split 2 0x43616184 1 9 (164640929912196) box9611_9_gram23 box9611_9_gram32
private theorem box9611_9_gram22_checked : box9611_9_gram22.checkToFrom row9611Orientation.signs (fun _ => false) box9611_9_gram20_right = true :=
  Tree.checkToFrom_split_eq box9611_9_gram22_run box9611_9_gram22_left_eq box9611_9_gram22_right_eq box9611_9_gram23_checked box9611_9_gram32_checked

def box9611_9_gram20 : Tree 12 := .split 7 0x8143431040314310403143104031 1 8 (153406658552491) box9611_9_gram21 box9611_9_gram22
private theorem box9611_9_gram20_checked : box9611_9_gram20.checkToFrom row9611Orientation.signs (fun _ => false) box9611_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box9611_9_gram20_run box9611_9_gram20_left_eq box9611_9_gram20_right_eq box9611_9_gram21_checked box9611_9_gram22_checked

def box9611_9_gram0 : Tree 12 := .split 4 0x326096b872634361 1 9 (120321873988820) box9611_9_gram1 box9611_9_gram20
private theorem box9611_9_gram0_checked : box9611_9_gram0.checkToFrom row9611Orientation.signs (fun _ => false) box9611_9_start = true :=
  Tree.checkToFrom_split_eq box9611_9_gram0_run box9611_9_gram0_left_eq box9611_9_gram0_right_eq box9611_9_gram1_checked box9611_9_gram20_checked

def box9611_9 : CoherenceTree 12 := .box box9611_9_gram0

theorem box9611_9_checked : box9611_9.withAngles row9611Pattern row9611Orientation.signs row9611Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9611Pattern) (s := row9611Orientation.signs) (cuts := row9611Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box9611_9_gram0)
    box9611_9_start_eq box9611_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
