module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23711Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23711Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23711 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23711_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23711Pattern row23711Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box23711_4_start : Option (Grid 12) := box23711_4_startRows.map Grid.ofRows
private theorem box23711_4_start_eq : (some (angleStart row23711Pattern row23711Cuts (205635062673177, 206004498580110))) = box23711_4_start := by decide +kernel

private def box23711_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_4_start.bind (run row23711Orientation.signs 22 0x4051432150212130324042537032405143215021213032404253324084314321213032107385214021303210))).map Grid.toRows)
private def box23711_4_gram0_run0 : Option (Grid 12) := box23711_4_gram0_run0Rows.map Grid.ofRows
private theorem box23711_4_gram0_run0_eq : (box23711_4_start.bind (run row23711Orientation.signs 22 0x4051432150212130324042537032405143215021213032404253324084314321213032107385214021303210)) = box23711_4_gram0_run0 := by decide +kernel

private theorem box23711_4_gram0_run : box23711_4_start.bind (run row23711Orientation.signs 22 0x4051432150212130324042537032405143215021213032404253324084314321213032107385214021303210) = box23711_4_gram0_run0 :=
  box23711_4_gram0_run0_eq

private def box23711_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_4_gram0_run0 0 0 0 7 (157797791102295) false).map Grid.toRows)
private def box23711_4_gram0_left : Option (Grid 12) := box23711_4_gram0_leftRows.map Grid.ofRows
private theorem box23711_4_gram0_left_eq : splitChild? row23711Orientation.signs box23711_4_gram0_run0 0 0 0 7 (157797791102295) false = box23711_4_gram0_left := by decide +kernel

private def box23711_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_4_gram0_run0 0 0 0 7 (157797791102295) true).map Grid.toRows)
private def box23711_4_gram0_right : Option (Grid 12) := box23711_4_gram0_rightRows.map Grid.ofRows
private theorem box23711_4_gram0_right_eq : splitChild? row23711Orientation.signs box23711_4_gram0_run0 0 0 0 7 (157797791102295) true = box23711_4_gram0_right := by decide +kernel

private def box23711_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_4_gram0_left.bind (run row23711Orientation.signs 3 0x75a474307320))).map Grid.toRows)
private def box23711_4_gram1_run0 : Option (Grid 12) := box23711_4_gram1_run0Rows.map Grid.ofRows
private theorem box23711_4_gram1_run0_eq : (box23711_4_gram0_left.bind (run row23711Orientation.signs 3 0x75a474307320)) = box23711_4_gram1_run0 := by decide +kernel

private theorem box23711_4_gram1_run : box23711_4_gram0_left.bind (run row23711Orientation.signs 3 0x75a474307320) = box23711_4_gram1_run0 :=
  box23711_4_gram1_run0_eq

def box23711_4_gram1 : Tree 12 := .close 3 0x75a474307320
private theorem box23711_4_gram1_checked : box23711_4_gram1.checkToFrom row23711Orientation.signs (fun _ => false) box23711_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box23711_4_gram1_run (by decide +kernel)

private def box23711_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_4_gram0_right.bind (run row23711Orientation.signs 9 0xa154a574a3962140632075a4324074204253))).map Grid.toRows)
private def box23711_4_gram2_run0 : Option (Grid 12) := box23711_4_gram2_run0Rows.map Grid.ofRows
private theorem box23711_4_gram2_run0_eq : (box23711_4_gram0_right.bind (run row23711Orientation.signs 9 0xa154a574a3962140632075a4324074204253)) = box23711_4_gram2_run0 := by decide +kernel

private theorem box23711_4_gram2_run : box23711_4_gram0_right.bind (run row23711Orientation.signs 9 0xa154a574a3962140632075a4324074204253) = box23711_4_gram2_run0 :=
  box23711_4_gram2_run0_eq

private def box23711_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_4_gram2_run0 0 0 1 2 (76087536622087) false).map Grid.toRows)
private def box23711_4_gram2_left : Option (Grid 12) := box23711_4_gram2_leftRows.map Grid.ofRows
private theorem box23711_4_gram2_left_eq : splitChild? row23711Orientation.signs box23711_4_gram2_run0 0 0 1 2 (76087536622087) false = box23711_4_gram2_left := by decide +kernel

private def box23711_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_4_gram2_run0 0 0 1 2 (76087536622087) true).map Grid.toRows)
private def box23711_4_gram2_right : Option (Grid 12) := box23711_4_gram2_rightRows.map Grid.ofRows
private theorem box23711_4_gram2_right_eq : splitChild? row23711Orientation.signs box23711_4_gram2_run0 0 0 1 2 (76087536622087) true = box23711_4_gram2_right := by decide +kernel

private def box23711_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_4_gram2_left.bind (run row23711Orientation.signs 26 0x71a5a17575a4a154a543a143a3727352a341532143213240214074207120a15442532153a543a24371524051a341532143215021))).map Grid.toRows)
private def box23711_4_gram3_run0 : Option (Grid 12) := box23711_4_gram3_run0Rows.map Grid.ofRows
private theorem box23711_4_gram3_run0_eq : (box23711_4_gram2_left.bind (run row23711Orientation.signs 26 0x71a5a17575a4a154a543a143a3727352a341532143213240214074207120a15442532153a543a24371524051a341532143215021)) = box23711_4_gram3_run0 := by decide +kernel

private theorem box23711_4_gram3_run : box23711_4_gram2_left.bind (run row23711Orientation.signs 26 0x71a5a17575a4a154a543a143a3727352a341532143213240214074207120a15442532153a543a24371524051a341532143215021) = box23711_4_gram3_run0 :=
  box23711_4_gram3_run0_eq

def box23711_4_gram3 : Tree 12 := .close 26 0x71a5a17575a4a154a543a143a3727352a341532143213240214074207120a15442532153a543a24371524051a341532143215021
private theorem box23711_4_gram3_checked : box23711_4_gram3.checkToFrom row23711Orientation.signs (fun _ => false) box23711_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box23711_4_gram3_run (by decide +kernel)

private def box23711_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_4_gram2_right.bind (run row23711Orientation.signs 19 0xa574a2438532a39674a5b2834253b3217321432121306320324071204051a341432150212130))).map Grid.toRows)
private def box23711_4_gram4_run0 : Option (Grid 12) := box23711_4_gram4_run0Rows.map Grid.ofRows
private theorem box23711_4_gram4_run0_eq : (box23711_4_gram2_right.bind (run row23711Orientation.signs 19 0xa574a2438532a39674a5b2834253b3217321432121306320324071204051a341432150212130)) = box23711_4_gram4_run0 := by decide +kernel

private theorem box23711_4_gram4_run : box23711_4_gram2_right.bind (run row23711Orientation.signs 19 0xa574a2438532a39674a5b2834253b3217321432121306320324071204051a341432150212130) = box23711_4_gram4_run0 :=
  box23711_4_gram4_run0_eq

private def box23711_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_4_gram4_run0 0 0 0 7 (181901144841202) false).map Grid.toRows)
private def box23711_4_gram4_left : Option (Grid 12) := box23711_4_gram4_leftRows.map Grid.ofRows
private theorem box23711_4_gram4_left_eq : splitChild? row23711Orientation.signs box23711_4_gram4_run0 0 0 0 7 (181901144841202) false = box23711_4_gram4_left := by decide +kernel

private def box23711_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_4_gram4_run0 0 0 0 7 (181901144841202) true).map Grid.toRows)
private def box23711_4_gram4_right : Option (Grid 12) := box23711_4_gram4_rightRows.map Grid.ofRows
private theorem box23711_4_gram4_right_eq : splitChild? row23711Orientation.signs box23711_4_gram4_run0 0 0 0 7 (181901144841202) true = box23711_4_gram4_right := by decide +kernel

private def box23711_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_4_gram4_left.bind (run row23711Orientation.signs 17 0xa752a571a271a231a1b7ba75a37575a4ba54a154a543a372b781b421732174207120))).map Grid.toRows)
private def box23711_4_gram5_run0 : Option (Grid 12) := box23711_4_gram5_run0Rows.map Grid.ofRows
private theorem box23711_4_gram5_run0_eq : (box23711_4_gram4_left.bind (run row23711Orientation.signs 17 0xa752a571a271a231a1b7ba75a37575a4ba54a154a543a372b781b421732174207120)) = box23711_4_gram5_run0 := by decide +kernel

private theorem box23711_4_gram5_run : box23711_4_gram4_left.bind (run row23711Orientation.signs 17 0xa752a571a271a231a1b7ba75a37575a4ba54a154a543a372b781b421732174207120) = box23711_4_gram5_run0 :=
  box23711_4_gram5_run0_eq

def box23711_4_gram5 : Tree 12 := .close 17 0xa752a571a271a231a1b7ba75a37575a4ba54a154a543a372b781b421732174207120
private theorem box23711_4_gram5_checked : box23711_4_gram5.checkToFrom row23711Orientation.signs (fun _ => false) box23711_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box23711_4_gram5_run (by decide +kernel)

private def box23711_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_4_gram4_right.bind (run row23711Orientation.signs 19 0xa751a54171a5a175a154a543a372a241a18775a4a874a854a154843274328271742073207120))).map Grid.toRows)
private def box23711_4_gram6_run0 : Option (Grid 12) := box23711_4_gram6_run0Rows.map Grid.ofRows
private theorem box23711_4_gram6_run0_eq : (box23711_4_gram4_right.bind (run row23711Orientation.signs 19 0xa751a54171a5a175a154a543a372a241a18775a4a874a854a154843274328271742073207120)) = box23711_4_gram6_run0 := by decide +kernel

private theorem box23711_4_gram6_run : box23711_4_gram4_right.bind (run row23711Orientation.signs 19 0xa751a54171a5a175a154a543a372a241a18775a4a874a854a154843274328271742073207120) = box23711_4_gram6_run0 :=
  box23711_4_gram6_run0_eq

def box23711_4_gram6 : Tree 12 := .close 19 0xa751a54171a5a175a154a543a372a241a18775a4a874a854a154843274328271742073207120
private theorem box23711_4_gram6_checked : box23711_4_gram6.checkToFrom row23711Orientation.signs (fun _ => false) box23711_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box23711_4_gram6_run (by decide +kernel)

def box23711_4_gram4 : Tree 12 := .split 19 0xa574a2438532a39674a5b2834253b3217321432121306320324071204051a341432150212130 0 7 (181901144841202) box23711_4_gram5 box23711_4_gram6
private theorem box23711_4_gram4_checked : box23711_4_gram4.checkToFrom row23711Orientation.signs (fun _ => false) box23711_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box23711_4_gram4_run box23711_4_gram4_left_eq box23711_4_gram4_right_eq box23711_4_gram5_checked box23711_4_gram6_checked

def box23711_4_gram2 : Tree 12 := .split 9 0xa154a574a3962140632075a4324074204253 1 2 (76087536622087) box23711_4_gram3 box23711_4_gram4
private theorem box23711_4_gram2_checked : box23711_4_gram2.checkToFrom row23711Orientation.signs (fun _ => false) box23711_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box23711_4_gram2_run box23711_4_gram2_left_eq box23711_4_gram2_right_eq box23711_4_gram3_checked box23711_4_gram4_checked

def box23711_4_gram0 : Tree 12 := .split 22 0x4051432150212130324042537032405143215021213032404253324084314321213032107385214021303210 0 7 (157797791102295) box23711_4_gram1 box23711_4_gram2
private theorem box23711_4_gram0_checked : box23711_4_gram0.checkToFrom row23711Orientation.signs (fun _ => false) box23711_4_start = true :=
  Tree.checkToFrom_split_eq box23711_4_gram0_run box23711_4_gram0_left_eq box23711_4_gram0_right_eq box23711_4_gram1_checked box23711_4_gram2_checked

def box23711_4 : CoherenceTree 12 := .box box23711_4_gram0

theorem box23711_4_checked : box23711_4.withAngles row23711Pattern row23711Orientation.signs row23711Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23711Pattern) (s := row23711Orientation.signs) (cuts := row23711Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box23711_4_gram0)
    box23711_4_start_eq box23711_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
