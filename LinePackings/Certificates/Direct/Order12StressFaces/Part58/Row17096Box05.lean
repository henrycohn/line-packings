module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17096Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17096Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17096 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17096_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17096Pattern row17096Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box17096_5_start : Option (Grid 12) := box17096_5_startRows.map Grid.ofRows
private theorem box17096_5_start_eq : (some (angleStart row17096Pattern row17096Cuts (206373934487043, 206743370393976))) = box17096_5_start := by decide +kernel

private def box17096_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_5_start.bind (run row17096Orientation.signs 11 0x43b6b19391637382613063b953b951a8659792755142))).map Grid.toRows)
private def box17096_5_gram0_run0 : Option (Grid 12) := box17096_5_gram0_run0Rows.map Grid.ofRows
private theorem box17096_5_gram0_run0_eq : (box17096_5_start.bind (run row17096Orientation.signs 11 0x43b6b19391637382613063b953b951a8659792755142)) = box17096_5_gram0_run0 := by decide +kernel

private theorem box17096_5_gram0_run : box17096_5_start.bind (run row17096Orientation.signs 11 0x43b6b19391637382613063b953b951a8659792755142) = box17096_5_gram0_run0 :=
  box17096_5_gram0_run0_eq

private def box17096_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_5_gram0_run0 0 0 2 9 (-128729686645062) false).map Grid.toRows)
private def box17096_5_gram0_left : Option (Grid 12) := box17096_5_gram0_leftRows.map Grid.ofRows
private theorem box17096_5_gram0_left_eq : splitChild? row17096Orientation.signs box17096_5_gram0_run0 0 0 2 9 (-128729686645062) false = box17096_5_gram0_left := by decide +kernel

private def box17096_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_5_gram0_run0 0 0 2 9 (-128729686645062) true).map Grid.toRows)
private def box17096_5_gram0_right : Option (Grid 12) := box17096_5_gram0_rightRows.map Grid.ofRows
private theorem box17096_5_gram0_right_eq : splitChild? row17096Orientation.signs box17096_5_gram0_run0 0 0 2 9 (-128729686645062) true = box17096_5_gram0_right := by decide +kernel

private def box17096_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_5_gram0_left.bind (run row17096Orientation.signs 5 0xa67232b9a28787959832))).map Grid.toRows)
private def box17096_5_gram1_run0 : Option (Grid 12) := box17096_5_gram1_run0Rows.map Grid.ofRows
private theorem box17096_5_gram1_run0_eq : (box17096_5_gram0_left.bind (run row17096Orientation.signs 5 0xa67232b9a28787959832)) = box17096_5_gram1_run0 := by decide +kernel

private theorem box17096_5_gram1_run : box17096_5_gram0_left.bind (run row17096Orientation.signs 5 0xa67232b9a28787959832) = box17096_5_gram1_run0 :=
  box17096_5_gram1_run0_eq

private def box17096_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_5_gram1_run0 0 0 2 3 (62787386704119) false).map Grid.toRows)
private def box17096_5_gram1_left : Option (Grid 12) := box17096_5_gram1_leftRows.map Grid.ofRows
private theorem box17096_5_gram1_left_eq : splitChild? row17096Orientation.signs box17096_5_gram1_run0 0 0 2 3 (62787386704119) false = box17096_5_gram1_left := by decide +kernel

private def box17096_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_5_gram1_run0 0 0 2 3 (62787386704119) true).map Grid.toRows)
private def box17096_5_gram1_right : Option (Grid 12) := box17096_5_gram1_rightRows.map Grid.ofRows
private theorem box17096_5_gram1_right_eq : splitChild? row17096Orientation.signs box17096_5_gram1_run0 0 0 2 3 (62787386704119) true = box17096_5_gram1_right := by decide +kernel

private def box17096_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_5_gram1_left.bind (run row17096Orientation.signs 22 0x6295926565a465a254a2a672a276a6b3ba63a382a672a276a672a37265a7a276a672a276a67171a571327362))).map Grid.toRows)
private def box17096_5_gram2_run0 : Option (Grid 12) := box17096_5_gram2_run0Rows.map Grid.ofRows
private theorem box17096_5_gram2_run0_eq : (box17096_5_gram1_left.bind (run row17096Orientation.signs 22 0x6295926565a465a254a2a672a276a6b3ba63a382a672a276a672a37265a7a276a672a276a67171a571327362)) = box17096_5_gram2_run0 := by decide +kernel

private theorem box17096_5_gram2_run : box17096_5_gram1_left.bind (run row17096Orientation.signs 22 0x6295926565a465a254a2a672a276a6b3ba63a382a672a276a672a37265a7a276a672a276a67171a571327362) = box17096_5_gram2_run0 :=
  box17096_5_gram2_run0_eq

def box17096_5_gram2 : Tree 12 := .close 22 0x6295926565a465a254a2a672a276a6b3ba63a382a672a276a672a37265a7a276a672a276a67171a571327362
private theorem box17096_5_gram2_checked : box17096_5_gram2.checkToFrom row17096Orientation.signs (fun _ => false) box17096_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box17096_5_gram2_run (by decide +kernel)

private def box17096_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_5_gram1_right.bind (run row17096Orientation.signs 12 0xa295a964a26494b3a983a672a642a2819231a32143212130))).map Grid.toRows)
private def box17096_5_gram3_run0 : Option (Grid 12) := box17096_5_gram3_run0Rows.map Grid.ofRows
private theorem box17096_5_gram3_run0_eq : (box17096_5_gram1_right.bind (run row17096Orientation.signs 12 0xa295a964a26494b3a983a672a642a2819231a32143212130)) = box17096_5_gram3_run0 := by decide +kernel

private theorem box17096_5_gram3_run : box17096_5_gram1_right.bind (run row17096Orientation.signs 12 0xa295a964a26494b3a983a672a642a2819231a32143212130) = box17096_5_gram3_run0 :=
  box17096_5_gram3_run0_eq

def box17096_5_gram3 : Tree 12 := .close 12 0xa295a964a26494b3a983a672a642a2819231a32143212130
private theorem box17096_5_gram3_checked : box17096_5_gram3.checkToFrom row17096Orientation.signs (fun _ => false) box17096_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box17096_5_gram3_run (by decide +kernel)

def box17096_5_gram1 : Tree 12 := .split 5 0xa67232b9a28787959832 2 3 (62787386704119) box17096_5_gram2 box17096_5_gram3
private theorem box17096_5_gram1_checked : box17096_5_gram1.checkToFrom row17096Orientation.signs (fun _ => false) box17096_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box17096_5_gram1_run box17096_5_gram1_left_eq box17096_5_gram1_right_eq box17096_5_gram2_checked box17096_5_gram3_checked

private def box17096_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_5_gram0_right.bind (run row17096Orientation.signs 8 0x3280a287879598b2b296b29594528042))).map Grid.toRows)
private def box17096_5_gram4_run0 : Option (Grid 12) := box17096_5_gram4_run0Rows.map Grid.ofRows
private theorem box17096_5_gram4_run0_eq : (box17096_5_gram0_right.bind (run row17096Orientation.signs 8 0x3280a287879598b2b296b29594528042)) = box17096_5_gram4_run0 := by decide +kernel

private theorem box17096_5_gram4_run : box17096_5_gram0_right.bind (run row17096Orientation.signs 8 0x3280a287879598b2b296b29594528042) = box17096_5_gram4_run0 :=
  box17096_5_gram4_run0_eq

private def box17096_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_5_gram4_run0 0 0 2 3 (80984176142491) false).map Grid.toRows)
private def box17096_5_gram4_left : Option (Grid 12) := box17096_5_gram4_leftRows.map Grid.ofRows
private theorem box17096_5_gram4_left_eq : splitChild? row17096Orientation.signs box17096_5_gram4_run0 0 0 2 3 (80984176142491) false = box17096_5_gram4_left := by decide +kernel

private def box17096_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_5_gram4_run0 0 0 2 3 (80984176142491) true).map Grid.toRows)
private def box17096_5_gram4_right : Option (Grid 12) := box17096_5_gram4_rightRows.map Grid.ofRows
private theorem box17096_5_gram4_right_eq : splitChild? row17096Orientation.signs box17096_5_gram4_run0 0 0 2 3 (80984176142491) true = box17096_5_gram4_right := by decide +kernel

private theorem box17096_5_gram5_run : box17096_5_gram4_left.bind (run row17096Orientation.signs 0 0x0) = box17096_5_gram4_left :=
  run_from_zero row17096Orientation.signs 0 box17096_5_gram4_left

private def box17096_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_5_gram4_left 0 0 2 9 (-89722844770605) false).map Grid.toRows)
private def box17096_5_gram5_left : Option (Grid 12) := box17096_5_gram5_leftRows.map Grid.ofRows
private theorem box17096_5_gram5_left_eq : splitChild? row17096Orientation.signs box17096_5_gram4_left 0 0 2 9 (-89722844770605) false = box17096_5_gram5_left := by decide +kernel

private def box17096_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_5_gram4_left 0 0 2 9 (-89722844770605) true).map Grid.toRows)
private def box17096_5_gram5_right : Option (Grid 12) := box17096_5_gram5_rightRows.map Grid.ofRows
private theorem box17096_5_gram5_right_eq : splitChild? row17096Orientation.signs box17096_5_gram4_left 0 0 2 9 (-89722844770605) true = box17096_5_gram5_right := by decide +kernel

private def box17096_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_5_gram5_left.bind (run row17096Orientation.signs 24 0x71a5716551b475a465a4716454637492a672756294526542534254a7a287879587a27562a28787956592749297629832))).map Grid.toRows)
private def box17096_5_gram6_run0 : Option (Grid 12) := box17096_5_gram6_run0Rows.map Grid.ofRows
private theorem box17096_5_gram6_run0_eq : (box17096_5_gram5_left.bind (run row17096Orientation.signs 24 0x71a5716551b475a465a4716454637492a672756294526542534254a7a287879587a27562a28787956592749297629832)) = box17096_5_gram6_run0 := by decide +kernel

private theorem box17096_5_gram6_run : box17096_5_gram5_left.bind (run row17096Orientation.signs 24 0x71a5716551b475a465a4716454637492a672756294526542534254a7a287879587a27562a28787956592749297629832) = box17096_5_gram6_run0 :=
  box17096_5_gram6_run0_eq

def box17096_5_gram6 : Tree 12 := .close 24 0x71a5716551b475a465a4716454637492a672756294526542534254a7a287879587a27562a28787956592749297629832
private theorem box17096_5_gram6_checked : box17096_5_gram6.checkToFrom row17096Orientation.signs (fun _ => false) box17096_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box17096_5_gram6_run (by decide +kernel)

private def box17096_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_5_gram5_right.bind (run row17096Orientation.signs 5 0x74a575a4749254929462))).map Grid.toRows)
private def box17096_5_gram7_run0 : Option (Grid 12) := box17096_5_gram7_run0Rows.map Grid.ofRows
private theorem box17096_5_gram7_run0_eq : (box17096_5_gram5_right.bind (run row17096Orientation.signs 5 0x74a575a4749254929462)) = box17096_5_gram7_run0 := by decide +kernel

private theorem box17096_5_gram7_run : box17096_5_gram5_right.bind (run row17096Orientation.signs 5 0x74a575a4749254929462) = box17096_5_gram7_run0 :=
  box17096_5_gram7_run0_eq

def box17096_5_gram7 : Tree 12 := .close 5 0x74a575a4749254929462
private theorem box17096_5_gram7_checked : box17096_5_gram7.checkToFrom row17096Orientation.signs (fun _ => false) box17096_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box17096_5_gram7_run (by decide +kernel)

def box17096_5_gram5 : Tree 12 := .split 0 0x0 2 9 (-89722844770605) box17096_5_gram6 box17096_5_gram7
private theorem box17096_5_gram5_checked : box17096_5_gram5.checkToFrom row17096Orientation.signs (fun _ => false) box17096_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box17096_5_gram5_run box17096_5_gram5_left_eq box17096_5_gram5_right_eq box17096_5_gram6_checked box17096_5_gram7_checked

private def box17096_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_5_gram4_right.bind (run row17096Orientation.signs 9 0xb28582a4a264b263a672a281842182302130))).map Grid.toRows)
private def box17096_5_gram8_run0 : Option (Grid 12) := box17096_5_gram8_run0Rows.map Grid.ofRows
private theorem box17096_5_gram8_run0_eq : (box17096_5_gram4_right.bind (run row17096Orientation.signs 9 0xb28582a4a264b263a672a281842182302130)) = box17096_5_gram8_run0 := by decide +kernel

private theorem box17096_5_gram8_run : box17096_5_gram4_right.bind (run row17096Orientation.signs 9 0xb28582a4a264b263a672a281842182302130) = box17096_5_gram8_run0 :=
  box17096_5_gram8_run0_eq

def box17096_5_gram8 : Tree 12 := .close 9 0xb28582a4a264b263a672a281842182302130
private theorem box17096_5_gram8_checked : box17096_5_gram8.checkToFrom row17096Orientation.signs (fun _ => false) box17096_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box17096_5_gram8_run (by decide +kernel)

def box17096_5_gram4 : Tree 12 := .split 8 0x3280a287879598b2b296b29594528042 2 3 (80984176142491) box17096_5_gram5 box17096_5_gram8
private theorem box17096_5_gram4_checked : box17096_5_gram4.checkToFrom row17096Orientation.signs (fun _ => false) box17096_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box17096_5_gram4_run box17096_5_gram4_left_eq box17096_5_gram4_right_eq box17096_5_gram5_checked box17096_5_gram8_checked

def box17096_5_gram0 : Tree 12 := .split 11 0x43b6b19391637382613063b953b951a8659792755142 2 9 (-128729686645062) box17096_5_gram1 box17096_5_gram4
private theorem box17096_5_gram0_checked : box17096_5_gram0.checkToFrom row17096Orientation.signs (fun _ => false) box17096_5_start = true :=
  Tree.checkToFrom_split_eq box17096_5_gram0_run box17096_5_gram0_left_eq box17096_5_gram0_right_eq box17096_5_gram1_checked box17096_5_gram4_checked

def box17096_5 : CoherenceTree 12 := .box box17096_5_gram0

theorem box17096_5_checked : box17096_5.withAngles row17096Pattern row17096Orientation.signs row17096Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17096Pattern) (s := row17096Orientation.signs) (cuts := row17096Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box17096_5_gram0)
    box17096_5_start_eq box17096_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
