module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30376Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30376Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30376 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30376_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30376Pattern row30376Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box30376_6_start : Option (Grid 12) := box30376_6_startRows.map Grid.ofRows
private theorem box30376_6_start_eq : (some (angleStart row30376Pattern row30376Cuts (206743370393976, 207112806300908))) = box30376_6_start := by decide +kernel

private def box30376_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_6_start.bind (run row30376Orientation.signs 12 0xa27660826387728632868063706363a872a8b497a0836082))).map Grid.toRows)
private def box30376_6_gram0_run0 : Option (Grid 12) := box30376_6_gram0_run0Rows.map Grid.ofRows
private theorem box30376_6_gram0_run0_eq : (box30376_6_start.bind (run row30376Orientation.signs 12 0xa27660826387728632868063706363a872a8b497a0836082)) = box30376_6_gram0_run0 := by decide +kernel

private theorem box30376_6_gram0_run : box30376_6_start.bind (run row30376Orientation.signs 12 0xa27660826387728632868063706363a872a8b497a0836082) = box30376_6_gram0_run0 :=
  box30376_6_gram0_run0_eq

private def box30376_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_6_gram0_run0 0 0 5 6 (89400894630496) false).map Grid.toRows)
private def box30376_6_gram0_left : Option (Grid 12) := box30376_6_gram0_leftRows.map Grid.ofRows
private theorem box30376_6_gram0_left_eq : splitChild? row30376Orientation.signs box30376_6_gram0_run0 0 0 5 6 (89400894630496) false = box30376_6_gram0_left := by decide +kernel

private def box30376_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_6_gram0_run0 0 0 5 6 (89400894630496) true).map Grid.toRows)
private def box30376_6_gram0_right : Option (Grid 12) := box30376_6_gram0_rightRows.map Grid.ofRows
private theorem box30376_6_gram0_right_eq : splitChild? row30376Orientation.signs box30376_6_gram0_run0 0 0 5 6 (89400894630496) true = box30376_6_gram0_right := by decide +kernel

private def box30376_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_6_gram0_left.bind (run row30376Orientation.signs 1 0x5386))).map Grid.toRows)
private def box30376_6_gram1_run0 : Option (Grid 12) := box30376_6_gram1_run0Rows.map Grid.ofRows
private theorem box30376_6_gram1_run0_eq : (box30376_6_gram0_left.bind (run row30376Orientation.signs 1 0x5386)) = box30376_6_gram1_run0 := by decide +kernel

private theorem box30376_6_gram1_run : box30376_6_gram0_left.bind (run row30376Orientation.signs 1 0x5386) = box30376_6_gram1_run0 :=
  box30376_6_gram1_run0_eq

private def box30376_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_6_gram1_run0 0 0 5 6 (55815964514294) false).map Grid.toRows)
private def box30376_6_gram1_left : Option (Grid 12) := box30376_6_gram1_leftRows.map Grid.ofRows
private theorem box30376_6_gram1_left_eq : splitChild? row30376Orientation.signs box30376_6_gram1_run0 0 0 5 6 (55815964514294) false = box30376_6_gram1_left := by decide +kernel

private def box30376_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_6_gram1_run0 0 0 5 6 (55815964514294) true).map Grid.toRows)
private def box30376_6_gram1_right : Option (Grid 12) := box30376_6_gram1_rightRows.map Grid.ofRows
private theorem box30376_6_gram1_right_eq : splitChild? row30376Orientation.signs box30376_6_gram1_run0 0 0 5 6 (55815964514294) true = box30376_6_gram1_right := by decide +kernel

private def box30376_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_6_gram1_left.bind (run row30376Orientation.signs 1 0xb652))).map Grid.toRows)
private def box30376_6_gram2_run0 : Option (Grid 12) := box30376_6_gram2_run0Rows.map Grid.ofRows
private theorem box30376_6_gram2_run0_eq : (box30376_6_gram1_left.bind (run row30376Orientation.signs 1 0xb652)) = box30376_6_gram2_run0 := by decide +kernel

private theorem box30376_6_gram2_run : box30376_6_gram1_left.bind (run row30376Orientation.signs 1 0xb652) = box30376_6_gram2_run0 :=
  box30376_6_gram2_run0_eq

def box30376_6_gram2 : Tree 12 := .close 1 0xb652
private theorem box30376_6_gram2_checked : box30376_6_gram2.checkToFrom row30376Orientation.signs (fun _ => false) box30376_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box30376_6_gram2_run (by decide +kernel)

private def box30376_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_6_gram1_right.bind (run row30376Orientation.signs 25 0xb0a4b0524051504140ba54b7b4975073a063ba5397536082b362b05275a850a895b7a586758653863286b2658265a5635062))).map Grid.toRows)
private def box30376_6_gram3_run0 : Option (Grid 12) := box30376_6_gram3_run0Rows.map Grid.ofRows
private theorem box30376_6_gram3_run0_eq : (box30376_6_gram1_right.bind (run row30376Orientation.signs 25 0xb0a4b0524051504140ba54b7b4975073a063ba5397536082b362b05275a850a895b7a586758653863286b2658265a5635062)) = box30376_6_gram3_run0 := by decide +kernel

private theorem box30376_6_gram3_run : box30376_6_gram1_right.bind (run row30376Orientation.signs 25 0xb0a4b0524051504140ba54b7b4975073a063ba5397536082b362b05275a850a895b7a586758653863286b2658265a5635062) = box30376_6_gram3_run0 :=
  box30376_6_gram3_run0_eq

def box30376_6_gram3 : Tree 12 := .close 25 0xb0a4b0524051504140ba54b7b4975073a063ba5397536082b362b05275a850a895b7a586758653863286b2658265a5635062
private theorem box30376_6_gram3_checked : box30376_6_gram3.checkToFrom row30376Orientation.signs (fun _ => false) box30376_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box30376_6_gram3_run (by decide +kernel)

def box30376_6_gram1 : Tree 12 := .split 1 0x5386 5 6 (55815964514294) box30376_6_gram2 box30376_6_gram3
private theorem box30376_6_gram1_checked : box30376_6_gram1.checkToFrom row30376Orientation.signs (fun _ => false) box30376_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box30376_6_gram1_run box30376_6_gram1_left_eq box30376_6_gram1_right_eq box30376_6_gram2_checked box30376_6_gram3_checked

private def box30376_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_6_gram0_right.bind (run row30376Orientation.signs 5 0x65835362215065835062))).map Grid.toRows)
private def box30376_6_gram4_run0 : Option (Grid 12) := box30376_6_gram4_run0Rows.map Grid.ofRows
private theorem box30376_6_gram4_run0_eq : (box30376_6_gram0_right.bind (run row30376Orientation.signs 5 0x65835362215065835062)) = box30376_6_gram4_run0 := by decide +kernel

private theorem box30376_6_gram4_run : box30376_6_gram0_right.bind (run row30376Orientation.signs 5 0x65835362215065835062) = box30376_6_gram4_run0 :=
  box30376_6_gram4_run0_eq

private def box30376_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_6_gram4_run0 0 0 5 6 (119927951596812) false).map Grid.toRows)
private def box30376_6_gram4_left : Option (Grid 12) := box30376_6_gram4_leftRows.map Grid.ofRows
private theorem box30376_6_gram4_left_eq : splitChild? row30376Orientation.signs box30376_6_gram4_run0 0 0 5 6 (119927951596812) false = box30376_6_gram4_left := by decide +kernel

private def box30376_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_6_gram4_run0 0 0 5 6 (119927951596812) true).map Grid.toRows)
private def box30376_6_gram4_right : Option (Grid 12) := box30376_6_gram4_rightRows.map Grid.ofRows
private theorem box30376_6_gram4_right_eq : splitChild? row30376Orientation.signs box30376_6_gram4_run0 0 0 5 6 (119927951596812) true = box30376_6_gram4_right := by decide +kernel

private def box30376_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_6_gram4_left.bind (run row30376Orientation.signs 32 0x316464a343a261526432425143b954a343a2b471547142512150712043b971b942b7316591a450735062a152b47154712150712071b9549791a470a3a063a95360825062a152215095b7b37571655073806360825062a12075a8a586a27670a3a563a063806361536082b362615242a7538672863286b2658265))).map Grid.toRows)
private def box30376_6_gram5_run0 : Option (Grid 12) := box30376_6_gram5_run0Rows.map Grid.ofRows
private theorem box30376_6_gram5_run0_eq : (box30376_6_gram4_left.bind (run row30376Orientation.signs 32 0x316464a343a261526432425143b954a343a2b471547142512150712043b971b942b7316591a450735062a152b47154712150712071b9549791a470a3a063a95360825062a152215095b7b37571655073806360825062a12075a8a586a27670a3a563a063806361536082b362615242a7538672863286b2658265)) = box30376_6_gram5_run0 := by decide +kernel

private def box30376_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_6_gram5_run0.bind (run row30376Orientation.signs 29 0x316464a343a261526432425143b954a343a2b471547142512150712043b971b942b7316591a450735062a152b47154712150712071b9549791a4))).map Grid.toRows)
private def box30376_6_gram5_run32 : Option (Grid 12) := box30376_6_gram5_run32Rows.map Grid.ofRows
private theorem box30376_6_gram5_run32_eq : (box30376_6_gram5_run0.bind (run row30376Orientation.signs 29 0x316464a343a261526432425143b954a343a2b471547142512150712043b971b942b7316591a450735062a152b47154712150712071b9549791a4)) = box30376_6_gram5_run32 := by decide +kernel

private theorem box30376_6_gram5_run : box30376_6_gram4_left.bind (run row30376Orientation.signs 61 0x316464a343a261526432425143b954a343a2b471547142512150712043b971b942b7316591a450735062a152b47154712150712071b9549791a470a3a063a95360825062a152215095b7b37571655073806360825062a12075a8a586a27670a3a563a063806361536082b362615242a7538672863286b2658265) = box30376_6_gram5_run32 :=
  run_from_eq row30376Orientation.signs 32 29 0x316464a343a261526432425143b954a343a2b471547142512150712043b971b942b7316591a450735062a152b47154712150712071b9549791a470a3a063a95360825062a152215095b7b37571655073806360825062a12075a8a586a27670a3a563a063806361536082b362615242a7538672863286b2658265 box30376_6_gram5_run0_eq (box30376_6_gram5_run32_eq)

def box30376_6_gram5 : Tree 12 := .close 61 0x316464a343a261526432425143b954a343a2b471547142512150712043b971b942b7316591a450735062a152b47154712150712071b9549791a470a3a063a95360825062a152215095b7b37571655073806360825062a12075a8a586a27670a3a563a063806361536082b362615242a7538672863286b2658265
private theorem box30376_6_gram5_checked : box30376_6_gram5.checkToFrom row30376Orientation.signs (fun _ => false) box30376_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box30376_6_gram5_run (by decide +kernel)

private def box30376_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_6_gram4_right.bind (run row30376Orientation.signs 27 0x319696b591a4a194957475836583a163a953615361525471536195b791b7a58653863185816571656583716361532153756253626152))).map Grid.toRows)
private def box30376_6_gram6_run0 : Option (Grid 12) := box30376_6_gram6_run0Rows.map Grid.ofRows
private theorem box30376_6_gram6_run0_eq : (box30376_6_gram4_right.bind (run row30376Orientation.signs 27 0x319696b591a4a194957475836583a163a953615361525471536195b791b7a58653863185816571656583716361532153756253626152)) = box30376_6_gram6_run0 := by decide +kernel

private theorem box30376_6_gram6_run : box30376_6_gram4_right.bind (run row30376Orientation.signs 27 0x319696b591a4a194957475836583a163a953615361525471536195b791b7a58653863185816571656583716361532153756253626152) = box30376_6_gram6_run0 :=
  box30376_6_gram6_run0_eq

def box30376_6_gram6 : Tree 12 := .close 27 0x319696b591a4a194957475836583a163a953615361525471536195b791b7a58653863185816571656583716361532153756253626152
private theorem box30376_6_gram6_checked : box30376_6_gram6.checkToFrom row30376Orientation.signs (fun _ => false) box30376_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box30376_6_gram6_run (by decide +kernel)

def box30376_6_gram4 : Tree 12 := .split 5 0x65835362215065835062 5 6 (119927951596812) box30376_6_gram5 box30376_6_gram6
private theorem box30376_6_gram4_checked : box30376_6_gram4.checkToFrom row30376Orientation.signs (fun _ => false) box30376_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box30376_6_gram4_run box30376_6_gram4_left_eq box30376_6_gram4_right_eq box30376_6_gram5_checked box30376_6_gram6_checked

def box30376_6_gram0 : Tree 12 := .split 12 0xa27660826387728632868063706363a872a8b497a0836082 5 6 (89400894630496) box30376_6_gram1 box30376_6_gram4
private theorem box30376_6_gram0_checked : box30376_6_gram0.checkToFrom row30376Orientation.signs (fun _ => false) box30376_6_start = true :=
  Tree.checkToFrom_split_eq box30376_6_gram0_run box30376_6_gram0_left_eq box30376_6_gram0_right_eq box30376_6_gram1_checked box30376_6_gram4_checked

def box30376_6 : CoherenceTree 12 := .box box30376_6_gram0

theorem box30376_6_checked : box30376_6.withAngles row30376Pattern row30376Orientation.signs row30376Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30376Pattern) (s := row30376Orientation.signs) (cuts := row30376Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box30376_6_gram0)
    box30376_6_start_eq box30376_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
