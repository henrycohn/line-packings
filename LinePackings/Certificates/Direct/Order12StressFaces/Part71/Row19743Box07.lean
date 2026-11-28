module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19743Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19743Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19743 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19743_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19743Pattern row19743Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box19743_7_start : Option (Grid 12) := box19743_7_startRows.map Grid.ofRows
private theorem box19743_7_start_eq : (some (angleStart row19743Pattern row19743Cuts (206373934487043, 206743370393976))) = box19743_7_start := by decide +kernel

private def box19743_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_7_start.bind (run row19743Orientation.signs 29 0x6152543121303210b498b49321539843439864a5b384984365a270515021213032104398a265b4932153984365a2213032104398918421539843))).map Grid.toRows)
private def box19743_7_gram0_run0 : Option (Grid 12) := box19743_7_gram0_run0Rows.map Grid.ofRows
private theorem box19743_7_gram0_run0_eq : (box19743_7_start.bind (run row19743Orientation.signs 29 0x6152543121303210b498b49321539843439864a5b384984365a270515021213032104398a265b4932153984365a2213032104398918421539843)) = box19743_7_gram0_run0 := by decide +kernel

private theorem box19743_7_gram0_run : box19743_7_start.bind (run row19743Orientation.signs 29 0x6152543121303210b498b49321539843439864a5b384984365a270515021213032104398a265b4932153984365a2213032104398918421539843) = box19743_7_gram0_run0 :=
  box19743_7_gram0_run0_eq

private def box19743_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_7_gram0_run0 0 0 1 10 (113188284582429) false).map Grid.toRows)
private def box19743_7_gram0_left : Option (Grid 12) := box19743_7_gram0_leftRows.map Grid.ofRows
private theorem box19743_7_gram0_left_eq : splitChild? row19743Orientation.signs box19743_7_gram0_run0 0 0 1 10 (113188284582429) false = box19743_7_gram0_left := by decide +kernel

private def box19743_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_7_gram0_run0 0 0 1 10 (113188284582429) true).map Grid.toRows)
private def box19743_7_gram0_right : Option (Grid 12) := box19743_7_gram0_rightRows.map Grid.ofRows
private theorem box19743_7_gram0_right_eq : splitChild? row19743Orientation.signs box19743_7_gram0_run0 0 0 1 10 (113188284582429) true = box19743_7_gram0_right := by decide +kernel

private def box19743_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_7_gram0_left.bind (run row19743Orientation.signs 19 0x6320612060526032502121303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box19743_7_gram1_run0 : Option (Grid 12) := box19743_7_gram1_run0Rows.map Grid.ofRows
private theorem box19743_7_gram1_run0_eq : (box19743_7_gram0_left.bind (run row19743Orientation.signs 19 0x6320612060526032502121303210215321303210215321303210215321303210215321303210)) = box19743_7_gram1_run0 := by decide +kernel

private theorem box19743_7_gram1_run : box19743_7_gram0_left.bind (run row19743Orientation.signs 19 0x6320612060526032502121303210215321303210215321303210215321303210215321303210) = box19743_7_gram1_run0 :=
  box19743_7_gram1_run0_eq

private def box19743_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_7_gram1_run0 0 0 3 10 (-120087773884223) false).map Grid.toRows)
private def box19743_7_gram1_left : Option (Grid 12) := box19743_7_gram1_leftRows.map Grid.ofRows
private theorem box19743_7_gram1_left_eq : splitChild? row19743Orientation.signs box19743_7_gram1_run0 0 0 3 10 (-120087773884223) false = box19743_7_gram1_left := by decide +kernel

private def box19743_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_7_gram1_run0 0 0 3 10 (-120087773884223) true).map Grid.toRows)
private def box19743_7_gram1_right : Option (Grid 12) := box19743_7_gram1_rightRows.map Grid.ofRows
private theorem box19743_7_gram1_right_eq : splitChild? row19743Orientation.signs box19743_7_gram1_run0 0 0 3 10 (-120087773884223) true = box19743_7_gram1_right := by decide +kernel

private def box19743_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_7_gram1_left.bind (run row19743Orientation.signs 2 0x95a4a943))).map Grid.toRows)
private def box19743_7_gram2_run0 : Option (Grid 12) := box19743_7_gram2_run0Rows.map Grid.ofRows
private theorem box19743_7_gram2_run0_eq : (box19743_7_gram1_left.bind (run row19743Orientation.signs 2 0x95a4a943)) = box19743_7_gram2_run0 := by decide +kernel

private theorem box19743_7_gram2_run : box19743_7_gram1_left.bind (run row19743Orientation.signs 2 0x95a4a943) = box19743_7_gram2_run0 :=
  box19743_7_gram2_run0_eq

private def box19743_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_7_gram2_run0 0 0 1 10 (67167443027604) false).map Grid.toRows)
private def box19743_7_gram2_left : Option (Grid 12) := box19743_7_gram2_leftRows.map Grid.ofRows
private theorem box19743_7_gram2_left_eq : splitChild? row19743Orientation.signs box19743_7_gram2_run0 0 0 1 10 (67167443027604) false = box19743_7_gram2_left := by decide +kernel

private def box19743_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_7_gram2_run0 0 0 1 10 (67167443027604) true).map Grid.toRows)
private def box19743_7_gram2_right : Option (Grid 12) := box19743_7_gram2_rightRows.map Grid.ofRows
private theorem box19743_7_gram2_right_eq : splitChild? row19743Orientation.signs box19743_7_gram2_run0 0 0 1 10 (67167443027604) true = box19743_7_gram2_right := by decide +kernel

private def box19743_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_7_gram2_left.bind (run row19743Orientation.signs 13 0xa652a25121303210659721a595a4a1549653954365a254a1a251))).map Grid.toRows)
private def box19743_7_gram3_run0 : Option (Grid 12) := box19743_7_gram3_run0Rows.map Grid.ofRows
private theorem box19743_7_gram3_run0_eq : (box19743_7_gram2_left.bind (run row19743Orientation.signs 13 0xa652a25121303210659721a595a4a1549653954365a254a1a251)) = box19743_7_gram3_run0 := by decide +kernel

private theorem box19743_7_gram3_run : box19743_7_gram2_left.bind (run row19743Orientation.signs 13 0xa652a25121303210659721a595a4a1549653954365a254a1a251) = box19743_7_gram3_run0 :=
  box19743_7_gram3_run0_eq

def box19743_7_gram3 : Tree 12 := .close 13 0xa652a25121303210659721a595a4a1549653954365a254a1a251
private theorem box19743_7_gram3_checked : box19743_7_gram3.checkToFrom row19743Orientation.signs (fun _ => false) box19743_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box19743_7_gram3_run (by decide +kernel)

private def box19743_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_7_gram2_right.bind (run row19743Orientation.signs 14 0x957191848193864064b99184819396a193a761a791a454a1a371a051))).map Grid.toRows)
private def box19743_7_gram4_run0 : Option (Grid 12) := box19743_7_gram4_run0Rows.map Grid.ofRows
private theorem box19743_7_gram4_run0_eq : (box19743_7_gram2_right.bind (run row19743Orientation.signs 14 0x957191848193864064b99184819396a193a761a791a454a1a371a051)) = box19743_7_gram4_run0 := by decide +kernel

private theorem box19743_7_gram4_run : box19743_7_gram2_right.bind (run row19743Orientation.signs 14 0x957191848193864064b99184819396a193a761a791a454a1a371a051) = box19743_7_gram4_run0 :=
  box19743_7_gram4_run0_eq

private def box19743_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_7_gram4_run0 0 0 3 10 (-155872694841894) false).map Grid.toRows)
private def box19743_7_gram4_left : Option (Grid 12) := box19743_7_gram4_leftRows.map Grid.ofRows
private theorem box19743_7_gram4_left_eq : splitChild? row19743Orientation.signs box19743_7_gram4_run0 0 0 3 10 (-155872694841894) false = box19743_7_gram4_left := by decide +kernel

private def box19743_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_7_gram4_run0 0 0 3 10 (-155872694841894) true).map Grid.toRows)
private def box19743_7_gram4_right : Option (Grid 12) := box19743_7_gram4_rightRows.map Grid.ofRows
private theorem box19743_7_gram4_right_eq : splitChild? row19743Orientation.signs box19743_7_gram4_run0 0 0 3 10 (-155872694841894) true = box19743_7_gram4_right := by decide +kernel

private def box19743_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_7_gram4_left.bind (run row19743Orientation.signs 1 0xa031))).map Grid.toRows)
private def box19743_7_gram5_run0 : Option (Grid 12) := box19743_7_gram5_run0Rows.map Grid.ofRows
private theorem box19743_7_gram5_run0_eq : (box19743_7_gram4_left.bind (run row19743Orientation.signs 1 0xa031)) = box19743_7_gram5_run0 := by decide +kernel

private theorem box19743_7_gram5_run : box19743_7_gram4_left.bind (run row19743Orientation.signs 1 0xa031) = box19743_7_gram5_run0 :=
  box19743_7_gram5_run0_eq

def box19743_7_gram5 : Tree 12 := .close 1 0xa031
private theorem box19743_7_gram5_checked : box19743_7_gram5.checkToFrom row19743Orientation.signs (fun _ => false) box19743_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box19743_7_gram5_run (by decide +kernel)

private def box19743_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_7_gram4_right.bind (run row19743Orientation.signs 21 0x5062502121303210659795a460a4a98396536453215353626532a961612063a893a763a795a460a4a073))).map Grid.toRows)
private def box19743_7_gram6_run0 : Option (Grid 12) := box19743_7_gram6_run0Rows.map Grid.ofRows
private theorem box19743_7_gram6_run0_eq : (box19743_7_gram4_right.bind (run row19743Orientation.signs 21 0x5062502121303210659795a460a4a98396536453215353626532a961612063a893a763a795a460a4a073)) = box19743_7_gram6_run0 := by decide +kernel

private theorem box19743_7_gram6_run : box19743_7_gram4_right.bind (run row19743Orientation.signs 21 0x5062502121303210659795a460a4a98396536453215353626532a961612063a893a763a795a460a4a073) = box19743_7_gram6_run0 :=
  box19743_7_gram6_run0_eq

def box19743_7_gram6 : Tree 12 := .close 21 0x5062502121303210659795a460a4a98396536453215353626532a961612063a893a763a795a460a4a073
private theorem box19743_7_gram6_checked : box19743_7_gram6.checkToFrom row19743Orientation.signs (fun _ => false) box19743_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box19743_7_gram6_run (by decide +kernel)

def box19743_7_gram4 : Tree 12 := .split 14 0x957191848193864064b99184819396a193a761a791a454a1a371a051 3 10 (-155872694841894) box19743_7_gram5 box19743_7_gram6
private theorem box19743_7_gram4_checked : box19743_7_gram4.checkToFrom row19743Orientation.signs (fun _ => false) box19743_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box19743_7_gram4_run box19743_7_gram4_left_eq box19743_7_gram4_right_eq box19743_7_gram5_checked box19743_7_gram6_checked

def box19743_7_gram2 : Tree 12 := .split 2 0x95a4a943 1 10 (67167443027604) box19743_7_gram3 box19743_7_gram4
private theorem box19743_7_gram2_checked : box19743_7_gram2.checkToFrom row19743Orientation.signs (fun _ => false) box19743_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box19743_7_gram2_run box19743_7_gram2_left_eq box19743_7_gram2_right_eq box19743_7_gram3_checked box19743_7_gram4_checked

private def box19743_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_7_gram1_right.bind (run row19743Orientation.signs 13 0x32a6a3866375a253536265326340643064b963a863a7968787a3))).map Grid.toRows)
private def box19743_7_gram7_run0 : Option (Grid 12) := box19743_7_gram7_run0Rows.map Grid.ofRows
private theorem box19743_7_gram7_run0_eq : (box19743_7_gram1_right.bind (run row19743Orientation.signs 13 0x32a6a3866375a253536265326340643064b963a863a7968787a3)) = box19743_7_gram7_run0 := by decide +kernel

private theorem box19743_7_gram7_run : box19743_7_gram1_right.bind (run row19743Orientation.signs 13 0x32a6a3866375a253536265326340643064b963a863a7968787a3) = box19743_7_gram7_run0 :=
  box19743_7_gram7_run0_eq

def box19743_7_gram7 : Tree 12 := .close 13 0x32a6a3866375a253536265326340643064b963a863a7968787a3
private theorem box19743_7_gram7_checked : box19743_7_gram7.checkToFrom row19743Orientation.signs (fun _ => false) box19743_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box19743_7_gram7_run (by decide +kernel)

def box19743_7_gram1 : Tree 12 := .split 19 0x6320612060526032502121303210215321303210215321303210215321303210215321303210 3 10 (-120087773884223) box19743_7_gram2 box19743_7_gram7
private theorem box19743_7_gram1_checked : box19743_7_gram1.checkToFrom row19743Orientation.signs (fun _ => false) box19743_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box19743_7_gram1_run box19743_7_gram1_left_eq box19743_7_gram1_right_eq box19743_7_gram2_checked box19743_7_gram7_checked

private def box19743_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_7_gram0_right.bind (run row19743Orientation.signs 12 0x6541653164b963a761a76197968791a4a19487a1a971a351))).map Grid.toRows)
private def box19743_7_gram8_run0 : Option (Grid 12) := box19743_7_gram8_run0Rows.map Grid.ofRows
private theorem box19743_7_gram8_run0_eq : (box19743_7_gram0_right.bind (run row19743Orientation.signs 12 0x6541653164b963a761a76197968791a4a19487a1a971a351)) = box19743_7_gram8_run0 := by decide +kernel

private theorem box19743_7_gram8_run : box19743_7_gram0_right.bind (run row19743Orientation.signs 12 0x6541653164b963a761a76197968791a4a19487a1a971a351) = box19743_7_gram8_run0 :=
  box19743_7_gram8_run0_eq

def box19743_7_gram8 : Tree 12 := .close 12 0x6541653164b963a761a76197968791a4a19487a1a971a351
private theorem box19743_7_gram8_checked : box19743_7_gram8.checkToFrom row19743Orientation.signs (fun _ => false) box19743_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box19743_7_gram8_run (by decide +kernel)

def box19743_7_gram0 : Tree 12 := .split 29 0x6152543121303210b498b49321539843439864a5b384984365a270515021213032104398a265b4932153984365a2213032104398918421539843 1 10 (113188284582429) box19743_7_gram1 box19743_7_gram8
private theorem box19743_7_gram0_checked : box19743_7_gram0.checkToFrom row19743Orientation.signs (fun _ => false) box19743_7_start = true :=
  Tree.checkToFrom_split_eq box19743_7_gram0_run box19743_7_gram0_left_eq box19743_7_gram0_right_eq box19743_7_gram1_checked box19743_7_gram8_checked

def box19743_7 : CoherenceTree 12 := .box box19743_7_gram0

theorem box19743_7_checked : box19743_7.withAngles row19743Pattern row19743Orientation.signs row19743Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19743Pattern) (s := row19743Orientation.signs) (cuts := row19743Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box19743_7_gram0)
    box19743_7_start_eq box19743_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
