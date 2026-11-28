module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30376Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30376Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30376 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30376_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30376Pattern row30376Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box30376_3_start : Option (Grid 12) := box30376_3_startRows.map Grid.ofRows
private theorem box30376_3_start_eq : (some (angleStart row30376Pattern row30376Cuts (205635062673177, 206004498580110))) = box30376_3_start := by decide +kernel

private def box30376_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_3_start.bind (run row30376Orientation.signs 19 0x8063608280636082806360823286a27680637063608263877286806363a872a895b7a0836082))).map Grid.toRows)
private def box30376_3_gram0_run0 : Option (Grid 12) := box30376_3_gram0_run0Rows.map Grid.ofRows
private theorem box30376_3_gram0_run0_eq : (box30376_3_start.bind (run row30376Orientation.signs 19 0x8063608280636082806360823286a27680637063608263877286806363a872a895b7a0836082)) = box30376_3_gram0_run0 := by decide +kernel

private theorem box30376_3_gram0_run : box30376_3_start.bind (run row30376Orientation.signs 19 0x8063608280636082806360823286a27680637063608263877286806363a872a895b7a0836082) = box30376_3_gram0_run0 :=
  box30376_3_gram0_run0_eq

private def box30376_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_3_gram0_run0 0 0 5 6 (87591988843094) false).map Grid.toRows)
private def box30376_3_gram0_left : Option (Grid 12) := box30376_3_gram0_leftRows.map Grid.ofRows
private theorem box30376_3_gram0_left_eq : splitChild? row30376Orientation.signs box30376_3_gram0_run0 0 0 5 6 (87591988843094) false = box30376_3_gram0_left := by decide +kernel

private def box30376_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_3_gram0_run0 0 0 5 6 (87591988843094) true).map Grid.toRows)
private def box30376_3_gram0_right : Option (Grid 12) := box30376_3_gram0_rightRows.map Grid.ofRows
private theorem box30376_3_gram0_right_eq : splitChild? row30376Orientation.signs box30376_3_gram0_run0 0 0 5 6 (87591988843094) true = box30376_3_gram0_right := by decide +kernel

private def box30376_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_3_gram0_left.bind (run row30376Orientation.signs 32 0xb04140bab497a0b4b0a4a063ba5397536082b0524051504140ba95b754b7b497b3755073ba539753b0a2b362b062ba5275a8a5865386b26570a3a563a063806360825362))).map Grid.toRows)
private def box30376_3_gram1_run0 : Option (Grid 12) := box30376_3_gram1_run0Rows.map Grid.ofRows
private theorem box30376_3_gram1_run0_eq : (box30376_3_gram0_left.bind (run row30376Orientation.signs 32 0xb04140bab497a0b4b0a4a063ba5397536082b0524051504140ba95b754b7b497b3755073ba539753b0a2b362b062ba5275a8a5865386b26570a3a563a063806360825362)) = box30376_3_gram1_run0 := by decide +kernel

private def box30376_3_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_3_gram1_run0.bind (run row30376Orientation.signs 2 0xb04140ba))).map Grid.toRows)
private def box30376_3_gram1_run32 : Option (Grid 12) := box30376_3_gram1_run32Rows.map Grid.ofRows
private theorem box30376_3_gram1_run32_eq : (box30376_3_gram1_run0.bind (run row30376Orientation.signs 2 0xb04140ba)) = box30376_3_gram1_run32 := by decide +kernel

private theorem box30376_3_gram1_run : box30376_3_gram0_left.bind (run row30376Orientation.signs 34 0xb04140bab497a0b4b0a4a063ba5397536082b0524051504140ba95b754b7b497b3755073ba539753b0a2b362b062ba5275a8a5865386b26570a3a563a063806360825362) = box30376_3_gram1_run32 :=
  run_from_eq row30376Orientation.signs 32 2 0xb04140bab497a0b4b0a4a063ba5397536082b0524051504140ba95b754b7b497b3755073ba539753b0a2b362b062ba5275a8a5865386b26570a3a563a063806360825362 box30376_3_gram1_run0_eq (box30376_3_gram1_run32_eq)

def box30376_3_gram1 : Tree 12 := .close 34 0xb04140bab497a0b4b0a4a063ba5397536082b0524051504140ba95b754b7b497b3755073ba539753b0a2b362b062ba5275a8a5865386b26570a3a563a063806360825362
private theorem box30376_3_gram1_checked : box30376_3_gram1.checkToFrom row30376Orientation.signs (fun _ => false) box30376_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box30376_3_gram1_run (by decide +kernel)

private def box30376_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_3_gram0_right.bind (run row30376Orientation.signs 5 0xa12021506583a0635062))).map Grid.toRows)
private def box30376_3_gram2_run0 : Option (Grid 12) := box30376_3_gram2_run0Rows.map Grid.ofRows
private theorem box30376_3_gram2_run0_eq : (box30376_3_gram0_right.bind (run row30376Orientation.signs 5 0xa12021506583a0635062)) = box30376_3_gram2_run0 := by decide +kernel

private theorem box30376_3_gram2_run : box30376_3_gram0_right.bind (run row30376Orientation.signs 5 0xa12021506583a0635062) = box30376_3_gram2_run0 :=
  box30376_3_gram2_run0_eq

private def box30376_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_3_gram2_run0 0 0 5 6 (119867207082067) false).map Grid.toRows)
private def box30376_3_gram2_left : Option (Grid 12) := box30376_3_gram2_leftRows.map Grid.ofRows
private theorem box30376_3_gram2_left_eq : splitChild? row30376Orientation.signs box30376_3_gram2_run0 0 0 5 6 (119867207082067) false = box30376_3_gram2_left := by decide +kernel

private def box30376_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_3_gram2_run0 0 0 5 6 (119867207082067) true).map Grid.toRows)
private def box30376_3_gram2_right : Option (Grid 12) := box30376_3_gram2_rightRows.map Grid.ofRows
private theorem box30376_3_gram2_right_eq : splitChild? row30376Orientation.signs box30376_3_gram2_run0 0 0 5 6 (119867207082067) true = box30376_3_gram2_right := by decide +kernel

private def box30376_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_3_gram2_left.bind (run row30376Orientation.signs 32 0x754171b071b95497b07591a450a49574b174a063a9536082b05254714051a12040ba71b975a895b7b4975497ba86a58691a470a35073a5637163a06380637063a953975361536082b862b0622150712095b7a586758653865086b2658265))).map Grid.toRows)
private def box30376_3_gram3_run0 : Option (Grid 12) := box30376_3_gram3_run0Rows.map Grid.ofRows
private theorem box30376_3_gram3_run0_eq : (box30376_3_gram2_left.bind (run row30376Orientation.signs 32 0x754171b071b95497b07591a450a49574b174a063a9536082b05254714051a12040ba71b975a895b7b4975497ba86a58691a470a35073a5637163a06380637063a953975361536082b862b0622150712095b7a586758653865086b2658265)) = box30376_3_gram3_run0 := by decide +kernel

private def box30376_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_3_gram3_run0.bind (run row30376Orientation.signs 15 0x754171b071b95497b07591a450a49574b174a063a9536082b05254714051))).map Grid.toRows)
private def box30376_3_gram3_run32 : Option (Grid 12) := box30376_3_gram3_run32Rows.map Grid.ofRows
private theorem box30376_3_gram3_run32_eq : (box30376_3_gram3_run0.bind (run row30376Orientation.signs 15 0x754171b071b95497b07591a450a49574b174a063a9536082b05254714051)) = box30376_3_gram3_run32 := by decide +kernel

private theorem box30376_3_gram3_run : box30376_3_gram2_left.bind (run row30376Orientation.signs 47 0x754171b071b95497b07591a450a49574b174a063a9536082b05254714051a12040ba71b975a895b7b4975497ba86a58691a470a35073a5637163a06380637063a953975361536082b862b0622150712095b7a586758653865086b2658265) = box30376_3_gram3_run32 :=
  run_from_eq row30376Orientation.signs 32 15 0x754171b071b95497b07591a450a49574b174a063a9536082b05254714051a12040ba71b975a895b7b4975497ba86a58691a470a35073a5637163a06380637063a953975361536082b862b0622150712095b7a586758653865086b2658265 box30376_3_gram3_run0_eq (box30376_3_gram3_run32_eq)

def box30376_3_gram3 : Tree 12 := .close 47 0x754171b071b95497b07591a450a49574b174a063a9536082b05254714051a12040ba71b975a895b7b4975497ba86a58691a470a35073a5637163a06380637063a953975361536082b862b0622150712095b7a586758653865086b2658265
private theorem box30376_3_gram3_checked : box30376_3_gram3.checkToFrom row30376Orientation.signs (fun _ => false) box30376_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box30376_3_gram3_run (by decide +kernel)

private def box30376_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_3_gram2_right.bind (run row30376Orientation.signs 22 0x31b991b77165316591a4b362a1526152a932923092b7a586538692b5b2656583908371639853615321535362))).map Grid.toRows)
private def box30376_3_gram4_run0 : Option (Grid 12) := box30376_3_gram4_run0Rows.map Grid.ofRows
private theorem box30376_3_gram4_run0_eq : (box30376_3_gram2_right.bind (run row30376Orientation.signs 22 0x31b991b77165316591a4b362a1526152a932923092b7a586538692b5b2656583908371639853615321535362)) = box30376_3_gram4_run0 := by decide +kernel

private theorem box30376_3_gram4_run : box30376_3_gram2_right.bind (run row30376Orientation.signs 22 0x31b991b77165316591a4b362a1526152a932923092b7a586538692b5b2656583908371639853615321535362) = box30376_3_gram4_run0 :=
  box30376_3_gram4_run0_eq

def box30376_3_gram4 : Tree 12 := .close 22 0x31b991b77165316591a4b362a1526152a932923092b7a586538692b5b2656583908371639853615321535362
private theorem box30376_3_gram4_checked : box30376_3_gram4.checkToFrom row30376Orientation.signs (fun _ => false) box30376_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box30376_3_gram4_run (by decide +kernel)

def box30376_3_gram2 : Tree 12 := .split 5 0xa12021506583a0635062 5 6 (119867207082067) box30376_3_gram3 box30376_3_gram4
private theorem box30376_3_gram2_checked : box30376_3_gram2.checkToFrom row30376Orientation.signs (fun _ => false) box30376_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box30376_3_gram2_run box30376_3_gram2_left_eq box30376_3_gram2_right_eq box30376_3_gram3_checked box30376_3_gram4_checked

def box30376_3_gram0 : Tree 12 := .split 19 0x8063608280636082806360823286a27680637063608263877286806363a872a895b7a0836082 5 6 (87591988843094) box30376_3_gram1 box30376_3_gram2
private theorem box30376_3_gram0_checked : box30376_3_gram0.checkToFrom row30376Orientation.signs (fun _ => false) box30376_3_start = true :=
  Tree.checkToFrom_split_eq box30376_3_gram0_run box30376_3_gram0_left_eq box30376_3_gram0_right_eq box30376_3_gram1_checked box30376_3_gram2_checked

def box30376_3 : CoherenceTree 12 := .box box30376_3_gram0

theorem box30376_3_checked : box30376_3.withAngles row30376Pattern row30376Orientation.signs row30376Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30376Pattern) (s := row30376Orientation.signs) (cuts := row30376Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box30376_3_gram0)
    box30376_3_start_eq box30376_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
