module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19916Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19916Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19916 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19916_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19916Pattern row19916Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box19916_0_start : Option (Grid 12) := box19916_0_startRows.map Grid.ofRows
private theorem box19916_0_start_eq : (some (angleStart row19916Pattern row19916Cuts (203787883138514, 204157319045446))) = box19916_0_start := by decide +kernel

private def box19916_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_0_start.bind (run row19916Orientation.signs 21 0x2130321021532130321021532130321021532130321021536152653221303210215321303210b1752153))).map Grid.toRows)
private def box19916_0_gram0_run0 : Option (Grid 12) := box19916_0_gram0_run0Rows.map Grid.ofRows
private theorem box19916_0_gram0_run0_eq : (box19916_0_start.bind (run row19916Orientation.signs 21 0x2130321021532130321021532130321021532130321021536152653221303210215321303210b1752153)) = box19916_0_gram0_run0 := by decide +kernel

private theorem box19916_0_gram0_run : box19916_0_start.bind (run row19916Orientation.signs 21 0x2130321021532130321021532130321021532130321021536152653221303210215321303210b1752153) = box19916_0_gram0_run0 :=
  box19916_0_gram0_run0_eq

private def box19916_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_0_gram0_run0 0 0 1 9 (116472824542898) false).map Grid.toRows)
private def box19916_0_gram0_left : Option (Grid 12) := box19916_0_gram0_leftRows.map Grid.ofRows
private theorem box19916_0_gram0_left_eq : splitChild? row19916Orientation.signs box19916_0_gram0_run0 0 0 1 9 (116472824542898) false = box19916_0_gram0_left := by decide +kernel

private def box19916_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_0_gram0_run0 0 0 1 9 (116472824542898) true).map Grid.toRows)
private def box19916_0_gram0_right : Option (Grid 12) := box19916_0_gram0_rightRows.map Grid.ofRows
private theorem box19916_0_gram0_right_eq : splitChild? row19916Orientation.signs box19916_0_gram0_run0 0 0 1 9 (116472824542898) true = box19916_0_gram0_right := by decide +kernel

private def box19916_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_0_gram0_left.bind (run row19916Orientation.signs 4 0xb1929132b2919321))).map Grid.toRows)
private def box19916_0_gram1_run0 : Option (Grid 12) := box19916_0_gram1_run0Rows.map Grid.ofRows
private theorem box19916_0_gram1_run0_eq : (box19916_0_gram0_left.bind (run row19916Orientation.signs 4 0xb1929132b2919321)) = box19916_0_gram1_run0 := by decide +kernel

private theorem box19916_0_gram1_run : box19916_0_gram0_left.bind (run row19916Orientation.signs 4 0xb1929132b2919321) = box19916_0_gram1_run0 :=
  box19916_0_gram1_run0_eq

def box19916_0_gram1 : Tree 12 := .close 4 0xb1929132b2919321
private theorem box19916_0_gram1_checked : box19916_0_gram1.checkToFrom row19916Orientation.signs (fun _ => false) box19916_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box19916_0_gram1_run (by decide +kernel)

private def box19916_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_0_gram0_right.bind (run row19916Orientation.signs 15 0x816365326132502121303210215321303210215321303210215321303210))).map Grid.toRows)
private def box19916_0_gram2_run0 : Option (Grid 12) := box19916_0_gram2_run0Rows.map Grid.ofRows
private theorem box19916_0_gram2_run0_eq : (box19916_0_gram0_right.bind (run row19916Orientation.signs 15 0x816365326132502121303210215321303210215321303210215321303210)) = box19916_0_gram2_run0 := by decide +kernel

private theorem box19916_0_gram2_run : box19916_0_gram0_right.bind (run row19916Orientation.signs 15 0x816365326132502121303210215321303210215321303210215321303210) = box19916_0_gram2_run0 :=
  box19916_0_gram2_run0_eq

private def box19916_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_0_gram2_run0 0 0 1 8 (127127830561431) false).map Grid.toRows)
private def box19916_0_gram2_left : Option (Grid 12) := box19916_0_gram2_leftRows.map Grid.ofRows
private theorem box19916_0_gram2_left_eq : splitChild? row19916Orientation.signs box19916_0_gram2_run0 0 0 1 8 (127127830561431) false = box19916_0_gram2_left := by decide +kernel

private def box19916_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_0_gram2_run0 0 0 1 8 (127127830561431) true).map Grid.toRows)
private def box19916_0_gram2_right : Option (Grid 12) := box19916_0_gram2_rightRows.map Grid.ofRows
private theorem box19916_0_gram2_right_eq : splitChild? row19916Orientation.signs box19916_0_gram2_run0 0 0 1 8 (127127830561431) true = box19916_0_gram2_right := by decide +kernel

private def box19916_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_0_gram2_left.bind (run row19916Orientation.signs 16 0x6021216021303210619881969186816321636132603221303210216360316198))).map Grid.toRows)
private def box19916_0_gram3_run0 : Option (Grid 12) := box19916_0_gram3_run0Rows.map Grid.ofRows
private theorem box19916_0_gram3_run0_eq : (box19916_0_gram2_left.bind (run row19916Orientation.signs 16 0x6021216021303210619881969186816321636132603221303210216360316198)) = box19916_0_gram3_run0 := by decide +kernel

private theorem box19916_0_gram3_run : box19916_0_gram2_left.bind (run row19916Orientation.signs 16 0x6021216021303210619881969186816321636132603221303210216360316198) = box19916_0_gram3_run0 :=
  box19916_0_gram3_run0_eq

def box19916_0_gram3 : Tree 12 := .close 16 0x6021216021303210619881969186816321636132603221303210216360316198
private theorem box19916_0_gram3_checked : box19916_0_gram3.checkToFrom row19916Orientation.signs (fun _ => false) box19916_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box19916_0_gram3_run (by decide +kernel)

private def box19916_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_0_gram2_right.bind (run row19916Orientation.signs 3 0x938595868531))).map Grid.toRows)
private def box19916_0_gram4_run0 : Option (Grid 12) := box19916_0_gram4_run0Rows.map Grid.ofRows
private theorem box19916_0_gram4_run0_eq : (box19916_0_gram2_right.bind (run row19916Orientation.signs 3 0x938595868531)) = box19916_0_gram4_run0 := by decide +kernel

private theorem box19916_0_gram4_run : box19916_0_gram2_right.bind (run row19916Orientation.signs 3 0x938595868531) = box19916_0_gram4_run0 :=
  box19916_0_gram4_run0_eq

private def box19916_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_0_gram4_run0 0 0 1 9 (160315071794172) false).map Grid.toRows)
private def box19916_0_gram4_left : Option (Grid 12) := box19916_0_gram4_leftRows.map Grid.ofRows
private theorem box19916_0_gram4_left_eq : splitChild? row19916Orientation.signs box19916_0_gram4_run0 0 0 1 9 (160315071794172) false = box19916_0_gram4_left := by decide +kernel

private def box19916_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_0_gram4_run0 0 0 1 9 (160315071794172) true).map Grid.toRows)
private def box19916_0_gram4_right : Option (Grid 12) := box19916_0_gram4_rightRows.map Grid.ofRows
private theorem box19916_0_gram4_right_eq : splitChild? row19916Orientation.signs box19916_0_gram4_run0 0 0 1 9 (160315071794172) true = box19916_0_gram4_right := by decide +kernel

private def box19916_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_0_gram4_left.bind (run row19916Orientation.signs 13 0x9186619591658165619464539532653261324391329193819541))).map Grid.toRows)
private def box19916_0_gram5_run0 : Option (Grid 12) := box19916_0_gram5_run0Rows.map Grid.ofRows
private theorem box19916_0_gram5_run0_eq : (box19916_0_gram4_left.bind (run row19916Orientation.signs 13 0x9186619591658165619464539532653261324391329193819541)) = box19916_0_gram5_run0 := by decide +kernel

private theorem box19916_0_gram5_run : box19916_0_gram4_left.bind (run row19916Orientation.signs 13 0x9186619591658165619464539532653261324391329193819541) = box19916_0_gram5_run0 :=
  box19916_0_gram5_run0_eq

def box19916_0_gram5 : Tree 12 := .close 13 0x9186619591658165619464539532653261324391329193819541
private theorem box19916_0_gram5_checked : box19916_0_gram5.checkToFrom row19916Orientation.signs (fun _ => false) box19916_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box19916_0_gram5_run (by decide +kernel)

private def box19916_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_0_gram4_right.bind (run row19916Orientation.signs 14 0x93212150918350929352905295419031546364534391905193419031))).map Grid.toRows)
private def box19916_0_gram6_run0 : Option (Grid 12) := box19916_0_gram6_run0Rows.map Grid.ofRows
private theorem box19916_0_gram6_run0_eq : (box19916_0_gram4_right.bind (run row19916Orientation.signs 14 0x93212150918350929352905295419031546364534391905193419031)) = box19916_0_gram6_run0 := by decide +kernel

private theorem box19916_0_gram6_run : box19916_0_gram4_right.bind (run row19916Orientation.signs 14 0x93212150918350929352905295419031546364534391905193419031) = box19916_0_gram6_run0 :=
  box19916_0_gram6_run0_eq

def box19916_0_gram6 : Tree 12 := .close 14 0x93212150918350929352905295419031546364534391905193419031
private theorem box19916_0_gram6_checked : box19916_0_gram6.checkToFrom row19916Orientation.signs (fun _ => false) box19916_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box19916_0_gram6_run (by decide +kernel)

def box19916_0_gram4 : Tree 12 := .split 3 0x938595868531 1 9 (160315071794172) box19916_0_gram5 box19916_0_gram6
private theorem box19916_0_gram4_checked : box19916_0_gram4.checkToFrom row19916Orientation.signs (fun _ => false) box19916_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box19916_0_gram4_run box19916_0_gram4_left_eq box19916_0_gram4_right_eq box19916_0_gram5_checked box19916_0_gram6_checked

def box19916_0_gram2 : Tree 12 := .split 15 0x816365326132502121303210215321303210215321303210215321303210 1 8 (127127830561431) box19916_0_gram3 box19916_0_gram4
private theorem box19916_0_gram2_checked : box19916_0_gram2.checkToFrom row19916Orientation.signs (fun _ => false) box19916_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box19916_0_gram2_run box19916_0_gram2_left_eq box19916_0_gram2_right_eq box19916_0_gram3_checked box19916_0_gram4_checked

def box19916_0_gram0 : Tree 12 := .split 21 0x2130321021532130321021532130321021532130321021536152653221303210215321303210b1752153 1 9 (116472824542898) box19916_0_gram1 box19916_0_gram2
private theorem box19916_0_gram0_checked : box19916_0_gram0.checkToFrom row19916Orientation.signs (fun _ => false) box19916_0_start = true :=
  Tree.checkToFrom_split_eq box19916_0_gram0_run box19916_0_gram0_left_eq box19916_0_gram0_right_eq box19916_0_gram1_checked box19916_0_gram2_checked

def box19916_0 : CoherenceTree 12 := .box box19916_0_gram0

theorem box19916_0_checked : box19916_0.withAngles row19916Pattern row19916Orientation.signs row19916Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19916Pattern) (s := row19916Orientation.signs) (cuts := row19916Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box19916_0_gram0)
    box19916_0_start_eq box19916_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
