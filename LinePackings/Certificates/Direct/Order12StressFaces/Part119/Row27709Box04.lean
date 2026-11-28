module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27709Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27709Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27709 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27709_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27709Pattern row27709Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box27709_4_start : Option (Grid 12) := box27709_4_startRows.map Grid.ofRows
private theorem box27709_4_start_eq : (some (angleStart row27709Pattern row27709Cuts (206743370393976, 207112806300908))) = box27709_4_start := by decide +kernel

private def box27709_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_4_start.bind (run row27709Orientation.signs 12 0x3210b1a521303210a1b5b1a52130321032a6a1b598532130))).map Grid.toRows)
private def box27709_4_gram0_run0 : Option (Grid 12) := box27709_4_gram0_run0Rows.map Grid.ofRows
private theorem box27709_4_gram0_run0_eq : (box27709_4_start.bind (run row27709Orientation.signs 12 0x3210b1a521303210a1b5b1a52130321032a6a1b598532130)) = box27709_4_gram0_run0 := by decide +kernel

private theorem box27709_4_gram0_run : box27709_4_start.bind (run row27709Orientation.signs 12 0x3210b1a521303210a1b5b1a52130321032a6a1b598532130) = box27709_4_gram0_run0 :=
  box27709_4_gram0_run0_eq

private def box27709_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_4_gram0_run0 0 0 1 9 (135774790133414) false).map Grid.toRows)
private def box27709_4_gram0_left : Option (Grid 12) := box27709_4_gram0_leftRows.map Grid.ofRows
private theorem box27709_4_gram0_left_eq : splitChild? row27709Orientation.signs box27709_4_gram0_run0 0 0 1 9 (135774790133414) false = box27709_4_gram0_left := by decide +kernel

private def box27709_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_4_gram0_run0 0 0 1 9 (135774790133414) true).map Grid.toRows)
private def box27709_4_gram0_right : Option (Grid 12) := box27709_4_gram0_rightRows.map Grid.ofRows
private theorem box27709_4_gram0_right_eq : splitChild? row27709Orientation.signs box27709_4_gram0_run0 0 0 1 9 (135774790133414) true = box27709_4_gram0_right := by decide +kernel

private def box27709_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_4_gram0_left.bind (run row27709Orientation.signs 2 0x91858193))).map Grid.toRows)
private def box27709_4_gram1_run0 : Option (Grid 12) := box27709_4_gram1_run0Rows.map Grid.ofRows
private theorem box27709_4_gram1_run0_eq : (box27709_4_gram0_left.bind (run row27709Orientation.signs 2 0x91858193)) = box27709_4_gram1_run0 := by decide +kernel

private theorem box27709_4_gram1_run : box27709_4_gram0_left.bind (run row27709Orientation.signs 2 0x91858193) = box27709_4_gram1_run0 :=
  box27709_4_gram1_run0_eq

private def box27709_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_4_gram1_run0 0 0 1 11 (87516924180236) false).map Grid.toRows)
private def box27709_4_gram1_left : Option (Grid 12) := box27709_4_gram1_leftRows.map Grid.ofRows
private theorem box27709_4_gram1_left_eq : splitChild? row27709Orientation.signs box27709_4_gram1_run0 0 0 1 11 (87516924180236) false = box27709_4_gram1_left := by decide +kernel

private def box27709_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_4_gram1_run0 0 0 1 11 (87516924180236) true).map Grid.toRows)
private def box27709_4_gram1_right : Option (Grid 12) := box27709_4_gram1_rightRows.map Grid.ofRows
private theorem box27709_4_gram1_right_eq : splitChild? row27709Orientation.signs box27709_4_gram1_run0 0 0 1 11 (87516924180236) true = box27709_4_gram1_right := by decide +kernel

private def box27709_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_4_gram1_left.bind (run row27709Orientation.signs 29 0x92b6b296b2a1219092b6b296b2a1219092b6b2a1219092b6b296b2a1219092b6b296b2a1219092b6b2a1219092b6b29692b6b29692b6b2a1a1b5))).map Grid.toRows)
private def box27709_4_gram2_run0 : Option (Grid 12) := box27709_4_gram2_run0Rows.map Grid.ofRows
private theorem box27709_4_gram2_run0_eq : (box27709_4_gram1_left.bind (run row27709Orientation.signs 29 0x92b6b296b2a1219092b6b296b2a1219092b6b2a1219092b6b296b2a1219092b6b296b2a1219092b6b2a1219092b6b29692b6b29692b6b2a1a1b5)) = box27709_4_gram2_run0 := by decide +kernel

private theorem box27709_4_gram2_run : box27709_4_gram1_left.bind (run row27709Orientation.signs 29 0x92b6b296b2a1219092b6b296b2a1219092b6b2a1219092b6b296b2a1219092b6b296b2a1219092b6b2a1219092b6b29692b6b29692b6b2a1a1b5) = box27709_4_gram2_run0 :=
  box27709_4_gram2_run0_eq

private def box27709_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_4_gram2_run0 0 0 1 9 (101215225059878) false).map Grid.toRows)
private def box27709_4_gram2_left : Option (Grid 12) := box27709_4_gram2_leftRows.map Grid.ofRows
private theorem box27709_4_gram2_left_eq : splitChild? row27709Orientation.signs box27709_4_gram2_run0 0 0 1 9 (101215225059878) false = box27709_4_gram2_left := by decide +kernel

private def box27709_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_4_gram2_run0 0 0 1 9 (101215225059878) true).map Grid.toRows)
private def box27709_4_gram2_right : Option (Grid 12) := box27709_4_gram2_rightRows.map Grid.ofRows
private theorem box27709_4_gram2_right_eq : splitChild? row27709Orientation.signs box27709_4_gram2_run0 0 0 1 9 (101215225059878) true = box27709_4_gram2_right := by decide +kernel

private def box27709_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_4_gram2_left.bind (run row27709Orientation.signs 2 0x98519831))).map Grid.toRows)
private def box27709_4_gram3_run0 : Option (Grid 12) := box27709_4_gram3_run0Rows.map Grid.ofRows
private theorem box27709_4_gram3_run0_eq : (box27709_4_gram2_left.bind (run row27709Orientation.signs 2 0x98519831)) = box27709_4_gram3_run0 := by decide +kernel

private theorem box27709_4_gram3_run : box27709_4_gram2_left.bind (run row27709Orientation.signs 2 0x98519831) = box27709_4_gram3_run0 :=
  box27709_4_gram3_run0_eq

def box27709_4_gram3 : Tree 12 := .close 2 0x98519831
private theorem box27709_4_gram3_checked : box27709_4_gram3.checkToFrom row27709Orientation.signs (fun _ => false) box27709_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box27709_4_gram3_run (by decide +kernel)

private def box27709_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_4_gram2_right.bind (run row27709Orientation.signs 20 0x623121306120321021a66194609461a2329164314031219092b6619461a26192b2a1439190312190))).map Grid.toRows)
private def box27709_4_gram4_run0 : Option (Grid 12) := box27709_4_gram4_run0Rows.map Grid.ofRows
private theorem box27709_4_gram4_run0_eq : (box27709_4_gram2_right.bind (run row27709Orientation.signs 20 0x623121306120321021a66194609461a2329164314031219092b6619461a26192b2a1439190312190)) = box27709_4_gram4_run0 := by decide +kernel

private theorem box27709_4_gram4_run : box27709_4_gram2_right.bind (run row27709Orientation.signs 20 0x623121306120321021a66194609461a2329164314031219092b6619461a26192b2a1439190312190) = box27709_4_gram4_run0 :=
  box27709_4_gram4_run0_eq

def box27709_4_gram4 : Tree 12 := .close 20 0x623121306120321021a66194609461a2329164314031219092b6619461a26192b2a1439190312190
private theorem box27709_4_gram4_checked : box27709_4_gram4.checkToFrom row27709Orientation.signs (fun _ => false) box27709_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box27709_4_gram4_run (by decide +kernel)

def box27709_4_gram2 : Tree 12 := .split 29 0x92b6b296b2a1219092b6b296b2a1219092b6b2a1219092b6b296b2a1219092b6b296b2a1219092b6b2a1219092b6b29692b6b29692b6b2a1a1b5 1 9 (101215225059878) box27709_4_gram3 box27709_4_gram4
private theorem box27709_4_gram2_checked : box27709_4_gram2.checkToFrom row27709Orientation.signs (fun _ => false) box27709_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box27709_4_gram2_run box27709_4_gram2_left_eq box27709_4_gram2_right_eq box27709_4_gram3_checked box27709_4_gram4_checked

private def box27709_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_4_gram1_right.bind (run row27709Orientation.signs 7 0xb84181bab1a8a1b5b184b851b841))).map Grid.toRows)
private def box27709_4_gram5_run0 : Option (Grid 12) := box27709_4_gram5_run0Rows.map Grid.ofRows
private theorem box27709_4_gram5_run0_eq : (box27709_4_gram1_right.bind (run row27709Orientation.signs 7 0xb84181bab1a8a1b5b184b851b841)) = box27709_4_gram5_run0 := by decide +kernel

private theorem box27709_4_gram5_run : box27709_4_gram1_right.bind (run row27709Orientation.signs 7 0xb84181bab1a8a1b5b184b851b841) = box27709_4_gram5_run0 :=
  box27709_4_gram5_run0_eq

def box27709_4_gram5 : Tree 12 := .close 7 0xb84181bab1a8a1b5b184b851b841
private theorem box27709_4_gram5_checked : box27709_4_gram5.checkToFrom row27709Orientation.signs (fun _ => false) box27709_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box27709_4_gram5_run (by decide +kernel)

def box27709_4_gram1 : Tree 12 := .split 2 0x91858193 1 11 (87516924180236) box27709_4_gram2 box27709_4_gram5
private theorem box27709_4_gram1_checked : box27709_4_gram1.checkToFrom row27709Orientation.signs (fun _ => false) box27709_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27709_4_gram1_run box27709_4_gram1_left_eq box27709_4_gram1_right_eq box27709_4_gram2_checked box27709_4_gram5_checked

private def box27709_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_4_gram0_right.bind (run row27709Orientation.signs 2 0xb1946193))).map Grid.toRows)
private def box27709_4_gram6_run0 : Option (Grid 12) := box27709_4_gram6_run0Rows.map Grid.ofRows
private theorem box27709_4_gram6_run0_eq : (box27709_4_gram0_right.bind (run row27709Orientation.signs 2 0xb1946193)) = box27709_4_gram6_run0 := by decide +kernel

private theorem box27709_4_gram6_run : box27709_4_gram0_right.bind (run row27709Orientation.signs 2 0xb1946193) = box27709_4_gram6_run0 :=
  box27709_4_gram6_run0_eq

private def box27709_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_4_gram6_run0 0 0 1 11 (65579959878458) false).map Grid.toRows)
private def box27709_4_gram6_left : Option (Grid 12) := box27709_4_gram6_leftRows.map Grid.ofRows
private theorem box27709_4_gram6_left_eq : splitChild? row27709Orientation.signs box27709_4_gram6_run0 0 0 1 11 (65579959878458) false = box27709_4_gram6_left := by decide +kernel

private def box27709_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_4_gram6_run0 0 0 1 11 (65579959878458) true).map Grid.toRows)
private def box27709_4_gram6_right : Option (Grid 12) := box27709_4_gram6_rightRows.map Grid.ofRows
private theorem box27709_4_gram6_right_eq : splitChild? row27709Orientation.signs box27709_4_gram6_run0 0 0 1 11 (65579959878458) true = box27709_4_gram6_right := by decide +kernel

private def box27709_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_4_gram6_left.bind (run row27709Orientation.signs 9 0x92b6b29692b6b29692b6b296b2a192b6a1b5))).map Grid.toRows)
private def box27709_4_gram7_run0 : Option (Grid 12) := box27709_4_gram7_run0Rows.map Grid.ofRows
private theorem box27709_4_gram7_run0_eq : (box27709_4_gram6_left.bind (run row27709Orientation.signs 9 0x92b6b29692b6b29692b6b296b2a192b6a1b5)) = box27709_4_gram7_run0 := by decide +kernel

private theorem box27709_4_gram7_run : box27709_4_gram6_left.bind (run row27709Orientation.signs 9 0x92b6b29692b6b29692b6b296b2a192b6a1b5) = box27709_4_gram7_run0 :=
  box27709_4_gram7_run0_eq

private def box27709_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_4_gram7_run0 0 0 1 9 (171443798217161) false).map Grid.toRows)
private def box27709_4_gram7_left : Option (Grid 12) := box27709_4_gram7_leftRows.map Grid.ofRows
private theorem box27709_4_gram7_left_eq : splitChild? row27709Orientation.signs box27709_4_gram7_run0 0 0 1 9 (171443798217161) false = box27709_4_gram7_left := by decide +kernel

private def box27709_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_4_gram7_run0 0 0 1 9 (171443798217161) true).map Grid.toRows)
private def box27709_4_gram7_right : Option (Grid 12) := box27709_4_gram7_rightRows.map Grid.ofRows
private theorem box27709_4_gram7_right_eq : splitChild? row27709Orientation.signs box27709_4_gram7_run0 0 0 1 9 (171443798217161) true = box27709_4_gram7_right := by decide +kernel

private def box27709_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_4_gram7_left.bind (run row27709Orientation.signs 16 0x92313210219332912130321092b6b296b2a13291219092b6b296b2a190312190))).map Grid.toRows)
private def box27709_4_gram8_run0 : Option (Grid 12) := box27709_4_gram8_run0Rows.map Grid.ofRows
private theorem box27709_4_gram8_run0_eq : (box27709_4_gram7_left.bind (run row27709Orientation.signs 16 0x92313210219332912130321092b6b296b2a13291219092b6b296b2a190312190)) = box27709_4_gram8_run0 := by decide +kernel

private theorem box27709_4_gram8_run : box27709_4_gram7_left.bind (run row27709Orientation.signs 16 0x92313210219332912130321092b6b296b2a13291219092b6b296b2a190312190) = box27709_4_gram8_run0 :=
  box27709_4_gram8_run0_eq

def box27709_4_gram8 : Tree 12 := .close 16 0x92313210219332912130321092b6b296b2a13291219092b6b296b2a190312190
private theorem box27709_4_gram8_checked : box27709_4_gram8.checkToFrom row27709Orientation.signs (fun _ => false) box27709_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box27709_4_gram8_run (by decide +kernel)

private def box27709_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_4_gram7_right.bind (run row27709Orientation.signs 14 0x321021bab296a1b53295b19592539531529053105210509195319031))).map Grid.toRows)
private def box27709_4_gram9_run0 : Option (Grid 12) := box27709_4_gram9_run0Rows.map Grid.ofRows
private theorem box27709_4_gram9_run0_eq : (box27709_4_gram7_right.bind (run row27709Orientation.signs 14 0x321021bab296a1b53295b19592539531529053105210509195319031)) = box27709_4_gram9_run0 := by decide +kernel

private theorem box27709_4_gram9_run : box27709_4_gram7_right.bind (run row27709Orientation.signs 14 0x321021bab296a1b53295b19592539531529053105210509195319031) = box27709_4_gram9_run0 :=
  box27709_4_gram9_run0_eq

def box27709_4_gram9 : Tree 12 := .close 14 0x321021bab296a1b53295b19592539531529053105210509195319031
private theorem box27709_4_gram9_checked : box27709_4_gram9.checkToFrom row27709Orientation.signs (fun _ => false) box27709_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box27709_4_gram9_run (by decide +kernel)

def box27709_4_gram7 : Tree 12 := .split 9 0x92b6b29692b6b29692b6b296b2a192b6a1b5 1 9 (171443798217161) box27709_4_gram8 box27709_4_gram9
private theorem box27709_4_gram7_checked : box27709_4_gram7.checkToFrom row27709Orientation.signs (fun _ => false) box27709_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box27709_4_gram7_run box27709_4_gram7_left_eq box27709_4_gram7_right_eq box27709_4_gram8_checked box27709_4_gram9_checked

private def box27709_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_4_gram6_right.bind (run row27709Orientation.signs 14 0xb962b2a1a281a271827192312130321091ba71a892b621a6a1b561b5))).map Grid.toRows)
private def box27709_4_gram10_run0 : Option (Grid 12) := box27709_4_gram10_run0Rows.map Grid.ofRows
private theorem box27709_4_gram10_run0_eq : (box27709_4_gram6_right.bind (run row27709Orientation.signs 14 0xb962b2a1a281a271827192312130321091ba71a892b621a6a1b561b5)) = box27709_4_gram10_run0 := by decide +kernel

private theorem box27709_4_gram10_run : box27709_4_gram6_right.bind (run row27709Orientation.signs 14 0xb962b2a1a281a271827192312130321091ba71a892b621a6a1b561b5) = box27709_4_gram10_run0 :=
  box27709_4_gram10_run0_eq

def box27709_4_gram10 : Tree 12 := .close 14 0xb962b2a1a281a271827192312130321091ba71a892b621a6a1b561b5
private theorem box27709_4_gram10_checked : box27709_4_gram10.checkToFrom row27709Orientation.signs (fun _ => false) box27709_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box27709_4_gram10_run (by decide +kernel)

def box27709_4_gram6 : Tree 12 := .split 2 0xb1946193 1 11 (65579959878458) box27709_4_gram7 box27709_4_gram10
private theorem box27709_4_gram6_checked : box27709_4_gram6.checkToFrom row27709Orientation.signs (fun _ => false) box27709_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27709_4_gram6_run box27709_4_gram6_left_eq box27709_4_gram6_right_eq box27709_4_gram7_checked box27709_4_gram10_checked

def box27709_4_gram0 : Tree 12 := .split 12 0x3210b1a521303210a1b5b1a52130321032a6a1b598532130 1 9 (135774790133414) box27709_4_gram1 box27709_4_gram6
private theorem box27709_4_gram0_checked : box27709_4_gram0.checkToFrom row27709Orientation.signs (fun _ => false) box27709_4_start = true :=
  Tree.checkToFrom_split_eq box27709_4_gram0_run box27709_4_gram0_left_eq box27709_4_gram0_right_eq box27709_4_gram1_checked box27709_4_gram6_checked

def box27709_4 : CoherenceTree 12 := .box box27709_4_gram0

theorem box27709_4_checked : box27709_4.withAngles row27709Pattern row27709Orientation.signs row27709Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27709Pattern) (s := row27709Orientation.signs) (cuts := row27709Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27709_4_gram0)
    box27709_4_start_eq box27709_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
