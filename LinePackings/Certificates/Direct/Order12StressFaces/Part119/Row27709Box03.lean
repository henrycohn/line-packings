module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27709Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27709Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27709 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27709_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27709Pattern row27709Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box27709_3_start : Option (Grid 12) := box27709_3_startRows.map Grid.ofRows
private theorem box27709_3_start_eq : (some (angleStart row27709Pattern row27709Cuts (206373934487043, 206743370393976))) = box27709_3_start := by decide +kernel

private def box27709_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_3_start.bind (run row27709Orientation.signs 13 0xb296b1a5213032102130321092b6b296213092b632a6a1b59853))).map Grid.toRows)
private def box27709_3_gram0_run0 : Option (Grid 12) := box27709_3_gram0_run0Rows.map Grid.ofRows
private theorem box27709_3_gram0_run0_eq : (box27709_3_start.bind (run row27709Orientation.signs 13 0xb296b1a5213032102130321092b6b296213092b632a6a1b59853)) = box27709_3_gram0_run0 := by decide +kernel

private theorem box27709_3_gram0_run : box27709_3_start.bind (run row27709Orientation.signs 13 0xb296b1a5213032102130321092b6b296213092b632a6a1b59853) = box27709_3_gram0_run0 :=
  box27709_3_gram0_run0_eq

private def box27709_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_3_gram0_run0 0 0 1 9 (137545286621665) false).map Grid.toRows)
private def box27709_3_gram0_left : Option (Grid 12) := box27709_3_gram0_leftRows.map Grid.ofRows
private theorem box27709_3_gram0_left_eq : splitChild? row27709Orientation.signs box27709_3_gram0_run0 0 0 1 9 (137545286621665) false = box27709_3_gram0_left := by decide +kernel

private def box27709_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_3_gram0_run0 0 0 1 9 (137545286621665) true).map Grid.toRows)
private def box27709_3_gram0_right : Option (Grid 12) := box27709_3_gram0_rightRows.map Grid.ofRows
private theorem box27709_3_gram0_right_eq : splitChild? row27709Orientation.signs box27709_3_gram0_run0 0 0 1 9 (137545286621665) true = box27709_3_gram0_right := by decide +kernel

private def box27709_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_3_gram0_left.bind (run row27709Orientation.signs 2 0x91858193))).map Grid.toRows)
private def box27709_3_gram1_run0 : Option (Grid 12) := box27709_3_gram1_run0Rows.map Grid.ofRows
private theorem box27709_3_gram1_run0_eq : (box27709_3_gram0_left.bind (run row27709Orientation.signs 2 0x91858193)) = box27709_3_gram1_run0 := by decide +kernel

private theorem box27709_3_gram1_run : box27709_3_gram0_left.bind (run row27709Orientation.signs 2 0x91858193) = box27709_3_gram1_run0 :=
  box27709_3_gram1_run0_eq

private def box27709_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_3_gram1_run0 0 0 1 11 (86702369710022) false).map Grid.toRows)
private def box27709_3_gram1_left : Option (Grid 12) := box27709_3_gram1_leftRows.map Grid.ofRows
private theorem box27709_3_gram1_left_eq : splitChild? row27709Orientation.signs box27709_3_gram1_run0 0 0 1 11 (86702369710022) false = box27709_3_gram1_left := by decide +kernel

private def box27709_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_3_gram1_run0 0 0 1 11 (86702369710022) true).map Grid.toRows)
private def box27709_3_gram1_right : Option (Grid 12) := box27709_3_gram1_rightRows.map Grid.ofRows
private theorem box27709_3_gram1_right_eq : splitChild? row27709Orientation.signs box27709_3_gram1_run0 0 0 1 11 (86702369710022) true = box27709_3_gram1_right := by decide +kernel

private def box27709_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_3_gram1_left.bind (run row27709Orientation.signs 32 0xa1b5b1a5b192a162b2a1b2612130321092b632a6b296a386a1b5b1a56194a162b2a18691a3618621219092b6b29691856194a1b28672b2a16431982186b992b6b2966194a1b261a276926192219092b6b2969185a1b2b2a143919821219092b6b2969185b2a182919821219092b6b296829192b6b2a1a1b5))).map Grid.toRows)
private def box27709_3_gram2_run0 : Option (Grid 12) := box27709_3_gram2_run0Rows.map Grid.ofRows
private theorem box27709_3_gram2_run0_eq : (box27709_3_gram1_left.bind (run row27709Orientation.signs 32 0xa1b5b1a5b192a162b2a1b2612130321092b632a6b296a386a1b5b1a56194a162b2a18691a3618621219092b6b29691856194a1b28672b2a16431982186b992b6b2966194a1b261a276926192219092b6b2969185a1b2b2a143919821219092b6b2969185b2a182919821219092b6b296829192b6b2a1a1b5)) = box27709_3_gram2_run0 := by decide +kernel

private def box27709_3_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_3_gram2_run0.bind (run row27709Orientation.signs 28 0xa1b5b1a5b192a162b2a1b2612130321092b632a6b296a386a1b5b1a56194a162b2a18691a3618621219092b6b29691856194a1b28672b2a1))).map Grid.toRows)
private def box27709_3_gram2_run32 : Option (Grid 12) := box27709_3_gram2_run32Rows.map Grid.ofRows
private theorem box27709_3_gram2_run32_eq : (box27709_3_gram2_run0.bind (run row27709Orientation.signs 28 0xa1b5b1a5b192a162b2a1b2612130321092b632a6b296a386a1b5b1a56194a162b2a18691a3618621219092b6b29691856194a1b28672b2a1)) = box27709_3_gram2_run32 := by decide +kernel

private theorem box27709_3_gram2_run : box27709_3_gram1_left.bind (run row27709Orientation.signs 60 0xa1b5b1a5b192a162b2a1b2612130321092b632a6b296a386a1b5b1a56194a162b2a18691a3618621219092b6b29691856194a1b28672b2a16431982186b992b6b2966194a1b261a276926192219092b6b2969185a1b2b2a143919821219092b6b2969185b2a182919821219092b6b296829192b6b2a1a1b5) = box27709_3_gram2_run32 :=
  run_from_eq row27709Orientation.signs 32 28 0xa1b5b1a5b192a162b2a1b2612130321092b632a6b296a386a1b5b1a56194a162b2a18691a3618621219092b6b29691856194a1b28672b2a16431982186b992b6b2966194a1b261a276926192219092b6b2969185a1b2b2a143919821219092b6b2969185b2a182919821219092b6b296829192b6b2a1a1b5 box27709_3_gram2_run0_eq (box27709_3_gram2_run32_eq)

def box27709_3_gram2 : Tree 12 := .close 60 0xa1b5b1a5b192a162b2a1b2612130321092b632a6b296a386a1b5b1a56194a162b2a18691a3618621219092b6b29691856194a1b28672b2a16431982186b992b6b2966194a1b261a276926192219092b6b2969185a1b2b2a143919821219092b6b2969185b2a182919821219092b6b296829192b6b2a1a1b5
private theorem box27709_3_gram2_checked : box27709_3_gram2.checkToFrom row27709Orientation.signs (fun _ => false) box27709_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box27709_3_gram2_run (by decide +kernel)

private def box27709_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_3_gram1_right.bind (run row27709Orientation.signs 8 0xb851b84181bab1a8a1b5b184b851b841))).map Grid.toRows)
private def box27709_3_gram3_run0 : Option (Grid 12) := box27709_3_gram3_run0Rows.map Grid.ofRows
private theorem box27709_3_gram3_run0_eq : (box27709_3_gram1_right.bind (run row27709Orientation.signs 8 0xb851b84181bab1a8a1b5b184b851b841)) = box27709_3_gram3_run0 := by decide +kernel

private theorem box27709_3_gram3_run : box27709_3_gram1_right.bind (run row27709Orientation.signs 8 0xb851b84181bab1a8a1b5b184b851b841) = box27709_3_gram3_run0 :=
  box27709_3_gram3_run0_eq

def box27709_3_gram3 : Tree 12 := .close 8 0xb851b84181bab1a8a1b5b184b851b841
private theorem box27709_3_gram3_checked : box27709_3_gram3.checkToFrom row27709Orientation.signs (fun _ => false) box27709_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box27709_3_gram3_run (by decide +kernel)

def box27709_3_gram1 : Tree 12 := .split 2 0x91858193 1 11 (86702369710022) box27709_3_gram2 box27709_3_gram3
private theorem box27709_3_gram1_checked : box27709_3_gram1.checkToFrom row27709Orientation.signs (fun _ => false) box27709_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27709_3_gram1_run box27709_3_gram1_left_eq box27709_3_gram1_right_eq box27709_3_gram2_checked box27709_3_gram3_checked

private def box27709_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_3_gram0_right.bind (run row27709Orientation.signs 6 0xb29692b6b2a1a1b5b1946193))).map Grid.toRows)
private def box27709_3_gram4_run0 : Option (Grid 12) := box27709_3_gram4_run0Rows.map Grid.ofRows
private theorem box27709_3_gram4_run0_eq : (box27709_3_gram0_right.bind (run row27709Orientation.signs 6 0xb29692b6b2a1a1b5b1946193)) = box27709_3_gram4_run0 := by decide +kernel

private theorem box27709_3_gram4_run : box27709_3_gram0_right.bind (run row27709Orientation.signs 6 0xb29692b6b2a1a1b5b1946193) = box27709_3_gram4_run0 :=
  box27709_3_gram4_run0_eq

private def box27709_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_3_gram4_run0 0 0 1 11 (63888519217985) false).map Grid.toRows)
private def box27709_3_gram4_left : Option (Grid 12) := box27709_3_gram4_leftRows.map Grid.ofRows
private theorem box27709_3_gram4_left_eq : splitChild? row27709Orientation.signs box27709_3_gram4_run0 0 0 1 11 (63888519217985) false = box27709_3_gram4_left := by decide +kernel

private def box27709_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_3_gram4_run0 0 0 1 11 (63888519217985) true).map Grid.toRows)
private def box27709_3_gram4_right : Option (Grid 12) := box27709_3_gram4_rightRows.map Grid.ofRows
private theorem box27709_3_gram4_right_eq : splitChild? row27709Orientation.signs box27709_3_gram4_run0 0 0 1 11 (63888519217985) true = box27709_3_gram4_right := by decide +kernel

private def box27709_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_3_gram4_left.bind (run row27709Orientation.signs 31 0x319291322130321092b6b2963295b2a152312130329552a9a9b2a97252b192b6b296b2a12130321092b6b296a1b292b6b29692b6b296b2a192b6a1b5b2a1))).map Grid.toRows)
private def box27709_3_gram5_run0 : Option (Grid 12) := box27709_3_gram5_run0Rows.map Grid.ofRows
private theorem box27709_3_gram5_run0_eq : (box27709_3_gram4_left.bind (run row27709Orientation.signs 31 0x319291322130321092b6b2963295b2a152312130329552a9a9b2a97252b192b6b296b2a12130321092b6b296a1b292b6b29692b6b296b2a192b6a1b5b2a1)) = box27709_3_gram5_run0 := by decide +kernel

private theorem box27709_3_gram5_run : box27709_3_gram4_left.bind (run row27709Orientation.signs 31 0x319291322130321092b6b2963295b2a152312130329552a9a9b2a97252b192b6b296b2a12130321092b6b296a1b292b6b29692b6b296b2a192b6a1b5b2a1) = box27709_3_gram5_run0 :=
  box27709_3_gram5_run0_eq

def box27709_3_gram5 : Tree 12 := .close 31 0x319291322130321092b6b2963295b2a152312130329552a9a9b2a97252b192b6b296b2a12130321092b6b296a1b292b6b29692b6b296b2a192b6a1b5b2a1
private theorem box27709_3_gram5_checked : box27709_3_gram5.checkToFrom row27709Orientation.signs (fun _ => false) box27709_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box27709_3_gram5_run (by decide +kernel)

private def box27709_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_3_gram4_right.bind (run row27709Orientation.signs 10 0x913292312130321091ba92b621a6a1b561b5b2a1))).map Grid.toRows)
private def box27709_3_gram6_run0 : Option (Grid 12) := box27709_3_gram6_run0Rows.map Grid.ofRows
private theorem box27709_3_gram6_run0_eq : (box27709_3_gram4_right.bind (run row27709Orientation.signs 10 0x913292312130321091ba92b621a6a1b561b5b2a1)) = box27709_3_gram6_run0 := by decide +kernel

private theorem box27709_3_gram6_run : box27709_3_gram4_right.bind (run row27709Orientation.signs 10 0x913292312130321091ba92b621a6a1b561b5b2a1) = box27709_3_gram6_run0 :=
  box27709_3_gram6_run0_eq

def box27709_3_gram6 : Tree 12 := .close 10 0x913292312130321091ba92b621a6a1b561b5b2a1
private theorem box27709_3_gram6_checked : box27709_3_gram6.checkToFrom row27709Orientation.signs (fun _ => false) box27709_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box27709_3_gram6_run (by decide +kernel)

def box27709_3_gram4 : Tree 12 := .split 6 0xb29692b6b2a1a1b5b1946193 1 11 (63888519217985) box27709_3_gram5 box27709_3_gram6
private theorem box27709_3_gram4_checked : box27709_3_gram4.checkToFrom row27709Orientation.signs (fun _ => false) box27709_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27709_3_gram4_run box27709_3_gram4_left_eq box27709_3_gram4_right_eq box27709_3_gram5_checked box27709_3_gram6_checked

def box27709_3_gram0 : Tree 12 := .split 13 0xb296b1a5213032102130321092b6b296213092b632a6a1b59853 1 9 (137545286621665) box27709_3_gram1 box27709_3_gram4
private theorem box27709_3_gram0_checked : box27709_3_gram0.checkToFrom row27709Orientation.signs (fun _ => false) box27709_3_start = true :=
  Tree.checkToFrom_split_eq box27709_3_gram0_run box27709_3_gram0_left_eq box27709_3_gram0_right_eq box27709_3_gram1_checked box27709_3_gram4_checked

def box27709_3 : CoherenceTree 12 := .box box27709_3_gram0

theorem box27709_3_checked : box27709_3.withAngles row27709Pattern row27709Orientation.signs row27709Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27709Pattern) (s := row27709Orientation.signs) (cuts := row27709Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27709_3_gram0)
    box27709_3_start_eq box27709_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
