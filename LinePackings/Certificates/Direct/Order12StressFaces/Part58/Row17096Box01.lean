module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17096Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17096Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17096 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17096_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17096Pattern row17096Cuts (204526754952379, 205265626766245)))).map Grid.toRows)
private def box17096_1_start : Option (Grid 12) := box17096_1_startRows.map Grid.ofRows
private theorem box17096_1_start_eq : (some (angleStart row17096Pattern row17096Cuts (204526754952379, 205265626766245))) = box17096_1_start := by decide +kernel

private def box17096_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_1_start.bind (run row17096Orientation.signs 10 0xb19391633280613063b951a8a2878795927598b3))).map Grid.toRows)
private def box17096_1_gram0_run0 : Option (Grid 12) := box17096_1_gram0_run0Rows.map Grid.ofRows
private theorem box17096_1_gram0_run0_eq : (box17096_1_start.bind (run row17096Orientation.signs 10 0xb19391633280613063b951a8a2878795927598b3)) = box17096_1_gram0_run0 := by decide +kernel

private theorem box17096_1_gram0_run : box17096_1_start.bind (run row17096Orientation.signs 10 0xb19391633280613063b951a8a2878795927598b3) = box17096_1_gram0_run0 :=
  box17096_1_gram0_run0_eq

private def box17096_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_1_gram0_run0 0 0 2 9 (-124936360520233) false).map Grid.toRows)
private def box17096_1_gram0_left : Option (Grid 12) := box17096_1_gram0_leftRows.map Grid.ofRows
private theorem box17096_1_gram0_left_eq : splitChild? row17096Orientation.signs box17096_1_gram0_run0 0 0 2 9 (-124936360520233) false = box17096_1_gram0_left := by decide +kernel

private def box17096_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_1_gram0_run0 0 0 2 9 (-124936360520233) true).map Grid.toRows)
private def box17096_1_gram0_right : Option (Grid 12) := box17096_1_gram0_rightRows.map Grid.ofRows
private theorem box17096_1_gram0_right_eq : splitChild? row17096Orientation.signs box17096_1_gram0_run0 0 0 2 9 (-124936360520233) true = box17096_1_gram0_right := by decide +kernel

private def box17096_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_1_gram0_left.bind (run row17096Orientation.signs 7 0xa28787a232b9a287b29687959832))).map Grid.toRows)
private def box17096_1_gram1_run0 : Option (Grid 12) := box17096_1_gram1_run0Rows.map Grid.ofRows
private theorem box17096_1_gram1_run0_eq : (box17096_1_gram0_left.bind (run row17096Orientation.signs 7 0xa28787a232b9a287b29687959832)) = box17096_1_gram1_run0 := by decide +kernel

private theorem box17096_1_gram1_run : box17096_1_gram0_left.bind (run row17096Orientation.signs 7 0xa28787a232b9a287b29687959832) = box17096_1_gram1_run0 :=
  box17096_1_gram1_run0_eq

private def box17096_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_1_gram1_run0 0 0 2 3 (64088396054998) false).map Grid.toRows)
private def box17096_1_gram1_left : Option (Grid 12) := box17096_1_gram1_leftRows.map Grid.ofRows
private theorem box17096_1_gram1_left_eq : splitChild? row17096Orientation.signs box17096_1_gram1_run0 0 0 2 3 (64088396054998) false = box17096_1_gram1_left := by decide +kernel

private def box17096_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_1_gram1_run0 0 0 2 3 (64088396054998) true).map Grid.toRows)
private def box17096_1_gram1_right : Option (Grid 12) := box17096_1_gram1_rightRows.map Grid.ofRows
private theorem box17096_1_gram1_right_eq : splitChild? row17096Orientation.signs box17096_1_gram1_run0 0 0 2 3 (64088396054998) true = box17096_1_gram1_right := by decide +kernel

private def box17096_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_1_gram1_left.bind (run row17096Orientation.signs 17 0xa65365a253a2a382a67265425342a28154a782a7a3b674a6a276a672a642a2812130))).map Grid.toRows)
private def box17096_1_gram2_run0 : Option (Grid 12) := box17096_1_gram2_run0Rows.map Grid.ofRows
private theorem box17096_1_gram2_run0_eq : (box17096_1_gram1_left.bind (run row17096Orientation.signs 17 0xa65365a253a2a382a67265425342a28154a782a7a3b674a6a276a672a642a2812130)) = box17096_1_gram2_run0 := by decide +kernel

private theorem box17096_1_gram2_run : box17096_1_gram1_left.bind (run row17096Orientation.signs 17 0xa65365a253a2a382a67265425342a28154a782a7a3b674a6a276a672a642a2812130) = box17096_1_gram2_run0 :=
  box17096_1_gram2_run0_eq

def box17096_1_gram2 : Tree 12 := .close 17 0xa65365a253a2a382a67265425342a28154a782a7a3b674a6a276a672a642a2812130
private theorem box17096_1_gram2_checked : box17096_1_gram2.checkToFrom row17096Orientation.signs (fun _ => false) box17096_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box17096_1_gram2_run (by decide +kernel)

private def box17096_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_1_gram1_right.bind (run row17096Orientation.signs 4 0xa672a642a2812130))).map Grid.toRows)
private def box17096_1_gram3_run0 : Option (Grid 12) := box17096_1_gram3_run0Rows.map Grid.ofRows
private theorem box17096_1_gram3_run0_eq : (box17096_1_gram1_right.bind (run row17096Orientation.signs 4 0xa672a642a2812130)) = box17096_1_gram3_run0 := by decide +kernel

private theorem box17096_1_gram3_run : box17096_1_gram1_right.bind (run row17096Orientation.signs 4 0xa672a642a2812130) = box17096_1_gram3_run0 :=
  box17096_1_gram3_run0_eq

def box17096_1_gram3 : Tree 12 := .close 4 0xa672a642a2812130
private theorem box17096_1_gram3_checked : box17096_1_gram3.checkToFrom row17096Orientation.signs (fun _ => false) box17096_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box17096_1_gram3_run (by decide +kernel)

def box17096_1_gram1 : Tree 12 := .split 7 0xa28787a232b9a287b29687959832 2 3 (64088396054998) box17096_1_gram2 box17096_1_gram3
private theorem box17096_1_gram1_checked : box17096_1_gram1.checkToFrom row17096Orientation.signs (fun _ => false) box17096_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box17096_1_gram1_run box17096_1_gram1_left_eq box17096_1_gram1_right_eq box17096_1_gram2_checked box17096_1_gram3_checked

private def box17096_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_1_gram0_right.bind (run row17096Orientation.signs 1 0x6592))).map Grid.toRows)
private def box17096_1_gram4_run0 : Option (Grid 12) := box17096_1_gram4_run0Rows.map Grid.ofRows
private theorem box17096_1_gram4_run0_eq : (box17096_1_gram0_right.bind (run row17096Orientation.signs 1 0x6592)) = box17096_1_gram4_run0 := by decide +kernel

private theorem box17096_1_gram4_run : box17096_1_gram0_right.bind (run row17096Orientation.signs 1 0x6592) = box17096_1_gram4_run0 :=
  box17096_1_gram4_run0_eq

private def box17096_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_1_gram4_run0 0 0 2 3 (78658281308236) false).map Grid.toRows)
private def box17096_1_gram4_left : Option (Grid 12) := box17096_1_gram4_leftRows.map Grid.ofRows
private theorem box17096_1_gram4_left_eq : splitChild? row17096Orientation.signs box17096_1_gram4_run0 0 0 2 3 (78658281308236) false = box17096_1_gram4_left := by decide +kernel

private def box17096_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_1_gram4_run0 0 0 2 3 (78658281308236) true).map Grid.toRows)
private def box17096_1_gram4_right : Option (Grid 12) := box17096_1_gram4_rightRows.map Grid.ofRows
private theorem box17096_1_gram4_right_eq : splitChild? row17096Orientation.signs box17096_1_gram4_run0 0 0 2 3 (78658281308236) true = box17096_1_gram4_right := by decide +kernel

private def box17096_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_1_gram4_left.bind (run row17096Orientation.signs 17 0xa175716551b465a47164749275629452654254a774a6a672a276a672a642a2812130))).map Grid.toRows)
private def box17096_1_gram5_run0 : Option (Grid 12) := box17096_1_gram5_run0Rows.map Grid.ofRows
private theorem box17096_1_gram5_run0_eq : (box17096_1_gram4_left.bind (run row17096Orientation.signs 17 0xa175716551b465a47164749275629452654254a774a6a672a276a672a642a2812130)) = box17096_1_gram5_run0 := by decide +kernel

private theorem box17096_1_gram5_run : box17096_1_gram4_left.bind (run row17096Orientation.signs 17 0xa175716551b465a47164749275629452654254a774a6a672a276a672a642a2812130) = box17096_1_gram5_run0 :=
  box17096_1_gram5_run0_eq

def box17096_1_gram5 : Tree 12 := .close 17 0xa175716551b465a47164749275629452654254a774a6a672a276a672a642a2812130
private theorem box17096_1_gram5_checked : box17096_1_gram5.checkToFrom row17096Orientation.signs (fun _ => false) box17096_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box17096_1_gram5_run (by decide +kernel)

private def box17096_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_1_gram4_right.bind (run row17096Orientation.signs 4 0xa264a672a2812130))).map Grid.toRows)
private def box17096_1_gram6_run0 : Option (Grid 12) := box17096_1_gram6_run0Rows.map Grid.ofRows
private theorem box17096_1_gram6_run0_eq : (box17096_1_gram4_right.bind (run row17096Orientation.signs 4 0xa264a672a2812130)) = box17096_1_gram6_run0 := by decide +kernel

private theorem box17096_1_gram6_run : box17096_1_gram4_right.bind (run row17096Orientation.signs 4 0xa264a672a2812130) = box17096_1_gram6_run0 :=
  box17096_1_gram6_run0_eq

def box17096_1_gram6 : Tree 12 := .close 4 0xa264a672a2812130
private theorem box17096_1_gram6_checked : box17096_1_gram6.checkToFrom row17096Orientation.signs (fun _ => false) box17096_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box17096_1_gram6_run (by decide +kernel)

def box17096_1_gram4 : Tree 12 := .split 1 0x6592 2 3 (78658281308236) box17096_1_gram5 box17096_1_gram6
private theorem box17096_1_gram4_checked : box17096_1_gram4.checkToFrom row17096Orientation.signs (fun _ => false) box17096_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box17096_1_gram4_run box17096_1_gram4_left_eq box17096_1_gram4_right_eq box17096_1_gram5_checked box17096_1_gram6_checked

def box17096_1_gram0 : Tree 12 := .split 10 0xb19391633280613063b951a8a2878795927598b3 2 9 (-124936360520233) box17096_1_gram1 box17096_1_gram4
private theorem box17096_1_gram0_checked : box17096_1_gram0.checkToFrom row17096Orientation.signs (fun _ => false) box17096_1_start = true :=
  Tree.checkToFrom_split_eq box17096_1_gram0_run box17096_1_gram0_left_eq box17096_1_gram0_right_eq box17096_1_gram1_checked box17096_1_gram4_checked

def box17096_1 : CoherenceTree 12 := .box box17096_1_gram0

theorem box17096_1_checked : box17096_1.withAngles row17096Pattern row17096Orientation.signs row17096Cuts
    (fun _ _ => false) (204526754952379, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17096Pattern) (s := row17096Orientation.signs) (cuts := row17096Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 205265626766245)) (t := box17096_1_gram0)
    box17096_1_start_eq box17096_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
