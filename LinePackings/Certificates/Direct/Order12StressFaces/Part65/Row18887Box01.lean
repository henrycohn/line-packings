module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18887Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18887Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18887 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18887_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18887Pattern row18887Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box18887_1_start : Option (Grid 12) := box18887_1_startRows.map Grid.ofRows
private theorem box18887_1_start_eq : (some (angleStart row18887Pattern row18887Cuts (204157319045446, 204526754952379))) = box18887_1_start := by decide +kernel

private def box18887_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_1_start.bind (run row18887Orientation.signs 16 0xa28582538230321021532130321021532130321021303210b583b08321533210))).map Grid.toRows)
private def box18887_1_gram0_run0 : Option (Grid 12) := box18887_1_gram0_run0Rows.map Grid.ofRows
private theorem box18887_1_gram0_run0_eq : (box18887_1_start.bind (run row18887Orientation.signs 16 0xa28582538230321021532130321021532130321021303210b583b08321533210)) = box18887_1_gram0_run0 := by decide +kernel

private theorem box18887_1_gram0_run : box18887_1_start.bind (run row18887Orientation.signs 16 0xa28582538230321021532130321021532130321021303210b583b08321533210) = box18887_1_gram0_run0 :=
  box18887_1_gram0_run0_eq

private def box18887_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_1_gram0_run0 0 0 3 10 (-129526373919122) false).map Grid.toRows)
private def box18887_1_gram0_left : Option (Grid 12) := box18887_1_gram0_leftRows.map Grid.ofRows
private theorem box18887_1_gram0_left_eq : splitChild? row18887Orientation.signs box18887_1_gram0_run0 0 0 3 10 (-129526373919122) false = box18887_1_gram0_left := by decide +kernel

private def box18887_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_1_gram0_run0 0 0 3 10 (-129526373919122) true).map Grid.toRows)
private def box18887_1_gram0_right : Option (Grid 12) := box18887_1_gram0_rightRows.map Grid.ofRows
private theorem box18887_1_gram0_right_eq : splitChild? row18887Orientation.signs box18887_1_gram0_run0 0 0 3 10 (-129526373919122) true = box18887_1_gram0_right := by decide +kernel

private def box18887_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_1_gram0_left.bind (run row18887Orientation.signs 18 0x6120a085825360525021213032102153213032102153548021303210a173215350212130))).map Grid.toRows)
private def box18887_1_gram1_run0 : Option (Grid 12) := box18887_1_gram1_run0Rows.map Grid.ofRows
private theorem box18887_1_gram1_run0_eq : (box18887_1_gram0_left.bind (run row18887Orientation.signs 18 0x6120a085825360525021213032102153213032102153548021303210a173215350212130)) = box18887_1_gram1_run0 := by decide +kernel

private theorem box18887_1_gram1_run : box18887_1_gram0_left.bind (run row18887Orientation.signs 18 0x6120a085825360525021213032102153213032102153548021303210a173215350212130) = box18887_1_gram1_run0 :=
  box18887_1_gram1_run0_eq

private def box18887_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_1_gram1_run0 0 0 1 10 (67605343272054) false).map Grid.toRows)
private def box18887_1_gram1_left : Option (Grid 12) := box18887_1_gram1_leftRows.map Grid.ofRows
private theorem box18887_1_gram1_left_eq : splitChild? row18887Orientation.signs box18887_1_gram1_run0 0 0 1 10 (67605343272054) false = box18887_1_gram1_left := by decide +kernel

private def box18887_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_1_gram1_run0 0 0 1 10 (67605343272054) true).map Grid.toRows)
private def box18887_1_gram1_right : Option (Grid 12) := box18887_1_gram1_rightRows.map Grid.ofRows
private theorem box18887_1_gram1_right_eq : splitChild? row18887Orientation.signs box18887_1_gram1_run0 0 0 1 10 (67605343272054) true = box18887_1_gram1_right := by decide +kernel

private def box18887_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_1_gram1_left.bind (run row18887Orientation.signs 3 0x75a154a163a1))).map Grid.toRows)
private def box18887_1_gram2_run0 : Option (Grid 12) := box18887_1_gram2_run0Rows.map Grid.ofRows
private theorem box18887_1_gram2_run0_eq : (box18887_1_gram1_left.bind (run row18887Orientation.signs 3 0x75a154a163a1)) = box18887_1_gram2_run0 := by decide +kernel

private theorem box18887_1_gram2_run : box18887_1_gram1_left.bind (run row18887Orientation.signs 3 0x75a154a163a1) = box18887_1_gram2_run0 :=
  box18887_1_gram2_run0_eq

private def box18887_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_1_gram2_run0 0 0 3 10 (-167026564435751) false).map Grid.toRows)
private def box18887_1_gram2_left : Option (Grid 12) := box18887_1_gram2_leftRows.map Grid.ofRows
private theorem box18887_1_gram2_left_eq : splitChild? row18887Orientation.signs box18887_1_gram2_run0 0 0 3 10 (-167026564435751) false = box18887_1_gram2_left := by decide +kernel

private def box18887_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_1_gram2_run0 0 0 3 10 (-167026564435751) true).map Grid.toRows)
private def box18887_1_gram2_right : Option (Grid 12) := box18887_1_gram2_rightRows.map Grid.ofRows
private theorem box18887_1_gram2_right_eq : splitChild? row18887Orientation.signs box18887_1_gram2_run0 0 0 3 10 (-167026564435751) true = box18887_1_gram2_right := by decide +kernel

private def box18887_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_1_gram2_left.bind (run row18887Orientation.signs 24 0x80a6a086807660a4a06486a364838763706386526352605264b863a8658782a664a5867575a487a3b493548343a1a031))).map Grid.toRows)
private def box18887_1_gram3_run0 : Option (Grid 12) := box18887_1_gram3_run0Rows.map Grid.ofRows
private theorem box18887_1_gram3_run0_eq : (box18887_1_gram2_left.bind (run row18887Orientation.signs 24 0x80a6a086807660a4a06486a364838763706386526352605264b863a8658782a664a5867575a487a3b493548343a1a031)) = box18887_1_gram3_run0 := by decide +kernel

private theorem box18887_1_gram3_run : box18887_1_gram2_left.bind (run row18887Orientation.signs 24 0x80a6a086807660a4a06486a364838763706386526352605264b863a8658782a664a5867575a487a3b493548343a1a031) = box18887_1_gram3_run0 :=
  box18887_1_gram3_run0_eq

def box18887_1_gram3 : Tree 12 := .close 24 0x80a6a086807660a4a06486a364838763706386526352605264b863a8658782a664a5867575a487a3b493548343a1a031
private theorem box18887_1_gram3_checked : box18887_1_gram3.checkToFrom row18887Orientation.signs (fun _ => false) box18887_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box18887_1_gram3_run (by decide +kernel)

private def box18887_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_1_gram2_right.bind (run row18887Orientation.signs 7 0x63a88673635263a86587867587a3))).map Grid.toRows)
private def box18887_1_gram4_run0 : Option (Grid 12) := box18887_1_gram4_run0Rows.map Grid.ofRows
private theorem box18887_1_gram4_run0_eq : (box18887_1_gram2_right.bind (run row18887Orientation.signs 7 0x63a88673635263a86587867587a3)) = box18887_1_gram4_run0 := by decide +kernel

private theorem box18887_1_gram4_run : box18887_1_gram2_right.bind (run row18887Orientation.signs 7 0x63a88673635263a86587867587a3) = box18887_1_gram4_run0 :=
  box18887_1_gram4_run0_eq

def box18887_1_gram4 : Tree 12 := .close 7 0x63a88673635263a86587867587a3
private theorem box18887_1_gram4_checked : box18887_1_gram4.checkToFrom row18887Orientation.signs (fun _ => false) box18887_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box18887_1_gram4_run (by decide +kernel)

def box18887_1_gram2 : Tree 12 := .split 3 0x75a154a163a1 3 10 (-167026564435751) box18887_1_gram3 box18887_1_gram4
private theorem box18887_1_gram2_checked : box18887_1_gram2.checkToFrom row18887Orientation.signs (fun _ => false) box18887_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box18887_1_gram2_run box18887_1_gram2_left_eq box18887_1_gram2_right_eq box18887_1_gram3_checked box18887_1_gram4_checked

private def box18887_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_1_gram1_right.bind (run row18887Orientation.signs 5 0xa154548354a143a1a451))).map Grid.toRows)
private def box18887_1_gram5_run0 : Option (Grid 12) := box18887_1_gram5_run0Rows.map Grid.ofRows
private theorem box18887_1_gram5_run0_eq : (box18887_1_gram1_right.bind (run row18887Orientation.signs 5 0xa154548354a143a1a451)) = box18887_1_gram5_run0 := by decide +kernel

private theorem box18887_1_gram5_run : box18887_1_gram1_right.bind (run row18887Orientation.signs 5 0xa154548354a143a1a451) = box18887_1_gram5_run0 :=
  box18887_1_gram5_run0_eq

def box18887_1_gram5 : Tree 12 := .close 5 0xa154548354a143a1a451
private theorem box18887_1_gram5_checked : box18887_1_gram5.checkToFrom row18887Orientation.signs (fun _ => false) box18887_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box18887_1_gram5_run (by decide +kernel)

def box18887_1_gram1 : Tree 12 := .split 18 0x6120a085825360525021213032102153213032102153548021303210a173215350212130 1 10 (67605343272054) box18887_1_gram2 box18887_1_gram5
private theorem box18887_1_gram1_checked : box18887_1_gram1.checkToFrom row18887Orientation.signs (fun _ => false) box18887_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box18887_1_gram1_run box18887_1_gram1_left_eq box18887_1_gram1_right_eq box18887_1_gram2_checked box18887_1_gram5_checked

private def box18887_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_1_gram0_right.bind (run row18887Orientation.signs 20 0x82b6b2a686a5a265ba83b2538253b562653263b0321063a886b7b2a687a3ba732153a35260525021))).map Grid.toRows)
private def box18887_1_gram6_run0 : Option (Grid 12) := box18887_1_gram6_run0Rows.map Grid.ofRows
private theorem box18887_1_gram6_run0_eq : (box18887_1_gram0_right.bind (run row18887Orientation.signs 20 0x82b6b2a686a5a265ba83b2538253b562653263b0321063a886b7b2a687a3ba732153a35260525021)) = box18887_1_gram6_run0 := by decide +kernel

private theorem box18887_1_gram6_run : box18887_1_gram0_right.bind (run row18887Orientation.signs 20 0x82b6b2a686a5a265ba83b2538253b562653263b0321063a886b7b2a687a3ba732153a35260525021) = box18887_1_gram6_run0 :=
  box18887_1_gram6_run0_eq

def box18887_1_gram6 : Tree 12 := .close 20 0x82b6b2a686a5a265ba83b2538253b562653263b0321063a886b7b2a687a3ba732153a35260525021
private theorem box18887_1_gram6_checked : box18887_1_gram6.checkToFrom row18887Orientation.signs (fun _ => false) box18887_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box18887_1_gram6_run (by decide +kernel)

def box18887_1_gram0 : Tree 12 := .split 16 0xa28582538230321021532130321021532130321021303210b583b08321533210 3 10 (-129526373919122) box18887_1_gram1 box18887_1_gram6
private theorem box18887_1_gram0_checked : box18887_1_gram0.checkToFrom row18887Orientation.signs (fun _ => false) box18887_1_start = true :=
  Tree.checkToFrom_split_eq box18887_1_gram0_run box18887_1_gram0_left_eq box18887_1_gram0_right_eq box18887_1_gram1_checked box18887_1_gram6_checked

def box18887_1 : CoherenceTree 12 := .box box18887_1_gram0

theorem box18887_1_checked : box18887_1.withAngles row18887Pattern row18887Orientation.signs row18887Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18887Pattern) (s := row18887Orientation.signs) (cuts := row18887Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box18887_1_gram0)
    box18887_1_start_eq box18887_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
