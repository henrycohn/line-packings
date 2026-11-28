module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30376Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30376Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30376 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30376_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30376Pattern row30376Cuts (203787883138514, 204526754952379)))).map Grid.toRows)
private def box30376_0_start : Option (Grid 12) := box30376_0_startRows.map Grid.ofRows
private theorem box30376_0_start_eq : (some (angleStart row30376Pattern row30376Cuts (203787883138514, 204526754952379))) = box30376_0_start := by decide +kernel

private def box30376_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_0_start.bind (run row30376Orientation.signs 14 0x638772863286a276806363a872a895b754b7b497a2867286a0836082))).map Grid.toRows)
private def box30376_0_gram0_run0 : Option (Grid 12) := box30376_0_gram0_run0Rows.map Grid.ofRows
private theorem box30376_0_gram0_run0_eq : (box30376_0_start.bind (run row30376Orientation.signs 14 0x638772863286a276806363a872a895b754b7b497a2867286a0836082)) = box30376_0_gram0_run0 := by decide +kernel

private theorem box30376_0_gram0_run : box30376_0_start.bind (run row30376Orientation.signs 14 0x638772863286a276806363a872a895b754b7b497a2867286a0836082) = box30376_0_gram0_run0 :=
  box30376_0_gram0_run0_eq

private def box30376_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_0_gram0_run0 0 0 5 6 (88386659306978) false).map Grid.toRows)
private def box30376_0_gram0_left : Option (Grid 12) := box30376_0_gram0_leftRows.map Grid.ofRows
private theorem box30376_0_gram0_left_eq : splitChild? row30376Orientation.signs box30376_0_gram0_run0 0 0 5 6 (88386659306978) false = box30376_0_gram0_left := by decide +kernel

private def box30376_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_0_gram0_run0 0 0 5 6 (88386659306978) true).map Grid.toRows)
private def box30376_0_gram0_right : Option (Grid 12) := box30376_0_gram0_rightRows.map Grid.ofRows
private theorem box30376_0_gram0_right_eq : splitChild? row30376Orientation.signs box30376_0_gram0_run0 0 0 5 6 (88386659306978) true = box30376_0_gram0_right := by decide +kernel

private def box30376_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_0_gram0_left.bind (run row30376Orientation.signs 10 0xb07470a3a0636082b05240515086b26580636082))).map Grid.toRows)
private def box30376_0_gram1_run0 : Option (Grid 12) := box30376_0_gram1_run0Rows.map Grid.ofRows
private theorem box30376_0_gram1_run0_eq : (box30376_0_gram0_left.bind (run row30376Orientation.signs 10 0xb07470a3a0636082b05240515086b26580636082)) = box30376_0_gram1_run0 := by decide +kernel

private theorem box30376_0_gram1_run : box30376_0_gram0_left.bind (run row30376Orientation.signs 10 0xb07470a3a0636082b05240515086b26580636082) = box30376_0_gram1_run0 :=
  box30376_0_gram1_run0_eq

def box30376_0_gram1 : Tree 12 := .close 10 0xb07470a3a0636082b05240515086b26580636082
private theorem box30376_0_gram1_checked : box30376_0_gram1.checkToFrom row30376Orientation.signs (fun _ => false) box30376_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box30376_0_gram1_run (by decide +kernel)

private def box30376_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_0_gram0_right.bind (run row30376Orientation.signs 22 0x6583a0636082536271203120806321536082538670a36583a063806360825362806360826583806360825362))).map Grid.toRows)
private def box30376_0_gram2_run0 : Option (Grid 12) := box30376_0_gram2_run0Rows.map Grid.ofRows
private theorem box30376_0_gram2_run0_eq : (box30376_0_gram0_right.bind (run row30376Orientation.signs 22 0x6583a0636082536271203120806321536082538670a36583a063806360825362806360826583806360825362)) = box30376_0_gram2_run0 := by decide +kernel

private theorem box30376_0_gram2_run : box30376_0_gram0_right.bind (run row30376Orientation.signs 22 0x6583a0636082536271203120806321536082538670a36583a063806360825362806360826583806360825362) = box30376_0_gram2_run0 :=
  box30376_0_gram2_run0_eq

private def box30376_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_0_gram2_run0 0 0 5 6 (124421910813931) false).map Grid.toRows)
private def box30376_0_gram2_left : Option (Grid 12) := box30376_0_gram2_leftRows.map Grid.ofRows
private theorem box30376_0_gram2_left_eq : splitChild? row30376Orientation.signs box30376_0_gram2_run0 0 0 5 6 (124421910813931) false = box30376_0_gram2_left := by decide +kernel

private def box30376_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_0_gram2_run0 0 0 5 6 (124421910813931) true).map Grid.toRows)
private def box30376_0_gram2_right : Option (Grid 12) := box30376_0_gram2_rightRows.map Grid.ofRows
private theorem box30376_0_gram2_right_eq : splitChild? row30376Orientation.signs box30376_0_gram2_run0 0 0 5 6 (124421910813931) true = box30376_0_gram2_right := by decide +kernel

private def box30376_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_0_gram2_left.bind (run row30376Orientation.signs 27 0x50a440515041541040ba5497ba86a586b09390835073a563a063506398536082b862b362b062405195b754b7758653865086b2658265))).map Grid.toRows)
private def box30376_0_gram3_run0 : Option (Grid 12) := box30376_0_gram3_run0Rows.map Grid.ofRows
private theorem box30376_0_gram3_run0_eq : (box30376_0_gram2_left.bind (run row30376Orientation.signs 27 0x50a440515041541040ba5497ba86a586b09390835073a563a063506398536082b862b362b062405195b754b7758653865086b2658265)) = box30376_0_gram3_run0 := by decide +kernel

private theorem box30376_0_gram3_run : box30376_0_gram2_left.bind (run row30376Orientation.signs 27 0x50a440515041541040ba5497ba86a586b09390835073a563a063506398536082b862b362b062405195b754b7758653865086b2658265) = box30376_0_gram3_run0 :=
  box30376_0_gram3_run0_eq

def box30376_0_gram3 : Tree 12 := .close 27 0x50a440515041541040ba5497ba86a586b09390835073a563a063506398536082b862b362b062405195b754b7758653865086b2658265
private theorem box30376_0_gram3_checked : box30376_0_gram3.checkToFrom row30376Orientation.signs (fun _ => false) box30376_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box30376_0_gram3_run (by decide +kernel)

private def box30376_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_0_gram2_right.bind (run row30376Orientation.signs 26 0x71a57195716591a4a19465835362a1526152a5412150a12095b754b791b7a5865386a9756583a563716361532153756253625062))).map Grid.toRows)
private def box30376_0_gram4_run0 : Option (Grid 12) := box30376_0_gram4_run0Rows.map Grid.ofRows
private theorem box30376_0_gram4_run0_eq : (box30376_0_gram2_right.bind (run row30376Orientation.signs 26 0x71a57195716591a4a19465835362a1526152a5412150a12095b754b791b7a5865386a9756583a563716361532153756253625062)) = box30376_0_gram4_run0 := by decide +kernel

private theorem box30376_0_gram4_run : box30376_0_gram2_right.bind (run row30376Orientation.signs 26 0x71a57195716591a4a19465835362a1526152a5412150a12095b754b791b7a5865386a9756583a563716361532153756253625062) = box30376_0_gram4_run0 :=
  box30376_0_gram4_run0_eq

def box30376_0_gram4 : Tree 12 := .close 26 0x71a57195716591a4a19465835362a1526152a5412150a12095b754b791b7a5865386a9756583a563716361532153756253625062
private theorem box30376_0_gram4_checked : box30376_0_gram4.checkToFrom row30376Orientation.signs (fun _ => false) box30376_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box30376_0_gram4_run (by decide +kernel)

def box30376_0_gram2 : Tree 12 := .split 22 0x6583a0636082536271203120806321536082538670a36583a063806360825362806360826583806360825362 5 6 (124421910813931) box30376_0_gram3 box30376_0_gram4
private theorem box30376_0_gram2_checked : box30376_0_gram2.checkToFrom row30376Orientation.signs (fun _ => false) box30376_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box30376_0_gram2_run box30376_0_gram2_left_eq box30376_0_gram2_right_eq box30376_0_gram3_checked box30376_0_gram4_checked

def box30376_0_gram0 : Tree 12 := .split 14 0x638772863286a276806363a872a895b754b7b497a2867286a0836082 5 6 (88386659306978) box30376_0_gram1 box30376_0_gram2
private theorem box30376_0_gram0_checked : box30376_0_gram0.checkToFrom row30376Orientation.signs (fun _ => false) box30376_0_start = true :=
  Tree.checkToFrom_split_eq box30376_0_gram0_run box30376_0_gram0_left_eq box30376_0_gram0_right_eq box30376_0_gram1_checked box30376_0_gram2_checked

def box30376_0 : CoherenceTree 12 := .box box30376_0_gram0

theorem box30376_0_checked : box30376_0.withAngles row30376Pattern row30376Orientation.signs row30376Cuts
    (fun _ _ => false) (203787883138514, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30376Pattern) (s := row30376Orientation.signs) (cuts := row30376Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204526754952379)) (t := box30376_0_gram0)
    box30376_0_start_eq box30376_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
