module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27645Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27645Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27645 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27645_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27645Pattern row27645Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box27645_5_start : Option (Grid 12) := box27645_5_startRows.map Grid.ofRows
private theorem box27645_5_start_eq : (some (angleStart row27645Pattern row27645Cuts (208221114021707, 208590549928640))) = box27645_5_start := by decide +kernel

private def box27645_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_5_start.bind (run row27645Orientation.signs 1 0x2160))).map Grid.toRows)
private def box27645_5_gram0_run0 : Option (Grid 12) := box27645_5_gram0_run0Rows.map Grid.ofRows
private theorem box27645_5_gram0_run0_eq : (box27645_5_start.bind (run row27645Orientation.signs 1 0x2160)) = box27645_5_gram0_run0 := by decide +kernel

private theorem box27645_5_gram0_run : box27645_5_start.bind (run row27645Orientation.signs 1 0x2160) = box27645_5_gram0_run0 :=
  box27645_5_gram0_run0_eq

private def box27645_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27645Orientation.signs box27645_5_gram0_run0 0 0 3 4 (131919912123289) false).map Grid.toRows)
private def box27645_5_gram0_left : Option (Grid 12) := box27645_5_gram0_leftRows.map Grid.ofRows
private theorem box27645_5_gram0_left_eq : splitChild? row27645Orientation.signs box27645_5_gram0_run0 0 0 3 4 (131919912123289) false = box27645_5_gram0_left := by decide +kernel

private def box27645_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27645Orientation.signs box27645_5_gram0_run0 0 0 3 4 (131919912123289) true).map Grid.toRows)
private def box27645_5_gram0_right : Option (Grid 12) := box27645_5_gram0_rightRows.map Grid.ofRows
private theorem box27645_5_gram0_right_eq : splitChild? row27645Orientation.signs box27645_5_gram0_run0 0 0 3 4 (131919912123289) true = box27645_5_gram0_right := by decide +kernel

private def box27645_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_5_gram0_left.bind (run row27645Orientation.signs 9 0x218082303210804343612180823032108043))).map Grid.toRows)
private def box27645_5_gram1_run0 : Option (Grid 12) := box27645_5_gram1_run0Rows.map Grid.ofRows
private theorem box27645_5_gram1_run0_eq : (box27645_5_gram0_left.bind (run row27645Orientation.signs 9 0x218082303210804343612180823032108043)) = box27645_5_gram1_run0 := by decide +kernel

private theorem box27645_5_gram1_run : box27645_5_gram0_left.bind (run row27645Orientation.signs 9 0x218082303210804343612180823032108043) = box27645_5_gram1_run0 :=
  box27645_5_gram1_run0_eq

private def box27645_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27645Orientation.signs box27645_5_gram1_run0 0 0 3 4 (94794886386385) false).map Grid.toRows)
private def box27645_5_gram1_left : Option (Grid 12) := box27645_5_gram1_leftRows.map Grid.ofRows
private theorem box27645_5_gram1_left_eq : splitChild? row27645Orientation.signs box27645_5_gram1_run0 0 0 3 4 (94794886386385) false = box27645_5_gram1_left := by decide +kernel

private def box27645_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27645Orientation.signs box27645_5_gram1_run0 0 0 3 4 (94794886386385) true).map Grid.toRows)
private def box27645_5_gram1_right : Option (Grid 12) := box27645_5_gram1_rightRows.map Grid.ofRows
private theorem box27645_5_gram1_right_eq : splitChild? row27645Orientation.signs box27645_5_gram1_run0 0 0 3 4 (94794886386385) true = box27645_5_gram1_right := by decide +kernel

private def box27645_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_5_gram1_left.bind (run row27645Orientation.signs 3 0x843181208043))).map Grid.toRows)
private def box27645_5_gram2_run0 : Option (Grid 12) := box27645_5_gram2_run0Rows.map Grid.ofRows
private theorem box27645_5_gram2_run0_eq : (box27645_5_gram1_left.bind (run row27645Orientation.signs 3 0x843181208043)) = box27645_5_gram2_run0 := by decide +kernel

private theorem box27645_5_gram2_run : box27645_5_gram1_left.bind (run row27645Orientation.signs 3 0x843181208043) = box27645_5_gram2_run0 :=
  box27645_5_gram2_run0_eq

def box27645_5_gram2 : Tree 12 := .close 3 0x843181208043
private theorem box27645_5_gram2_checked : box27645_5_gram2.checkToFrom row27645Orientation.signs (fun _ => false) box27645_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box27645_5_gram2_run (by decide +kernel)

private def box27645_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_5_gram1_right.bind (run row27645Orientation.signs 26 0x60323261602121306120321032616031213061203210326160312180823061203210639460948193914380434031218082303210))).map Grid.toRows)
private def box27645_5_gram3_run0 : Option (Grid 12) := box27645_5_gram3_run0Rows.map Grid.ofRows
private theorem box27645_5_gram3_run0_eq : (box27645_5_gram1_right.bind (run row27645Orientation.signs 26 0x60323261602121306120321032616031213061203210326160312180823061203210639460948193914380434031218082303210)) = box27645_5_gram3_run0 := by decide +kernel

private theorem box27645_5_gram3_run : box27645_5_gram1_right.bind (run row27645Orientation.signs 26 0x60323261602121306120321032616031213061203210326160312180823061203210639460948193914380434031218082303210) = box27645_5_gram3_run0 :=
  box27645_5_gram3_run0_eq

def box27645_5_gram3 : Tree 12 := .close 26 0x60323261602121306120321032616031213061203210326160312180823061203210639460948193914380434031218082303210
private theorem box27645_5_gram3_checked : box27645_5_gram3.checkToFrom row27645Orientation.signs (fun _ => false) box27645_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box27645_5_gram3_run (by decide +kernel)

def box27645_5_gram1 : Tree 12 := .split 9 0x218082303210804343612180823032108043 3 4 (94794886386385) box27645_5_gram2 box27645_5_gram3
private theorem box27645_5_gram1_checked : box27645_5_gram1.checkToFrom row27645Orientation.signs (fun _ => false) box27645_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27645_5_gram1_run box27645_5_gram1_left_eq box27645_5_gram1_right_eq box27645_5_gram2_checked box27645_5_gram3_checked

private theorem box27645_5_gram4_run : box27645_5_gram0_right.bind (run row27645Orientation.signs 0 0x0) = box27645_5_gram0_right :=
  run_from_zero row27645Orientation.signs 0 box27645_5_gram0_right

private def box27645_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27645Orientation.signs box27645_5_gram0_right 0 0 3 4 (170255231025964) false).map Grid.toRows)
private def box27645_5_gram4_left : Option (Grid 12) := box27645_5_gram4_leftRows.map Grid.ofRows
private theorem box27645_5_gram4_left_eq : splitChild? row27645Orientation.signs box27645_5_gram0_right 0 0 3 4 (170255231025964) false = box27645_5_gram4_left := by decide +kernel

private def box27645_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27645Orientation.signs box27645_5_gram0_right 0 0 3 4 (170255231025964) true).map Grid.toRows)
private def box27645_5_gram4_right : Option (Grid 12) := box27645_5_gram4_rightRows.map Grid.ofRows
private theorem box27645_5_gram4_right_eq : splitChild? row27645Orientation.signs box27645_5_gram0_right 0 0 3 4 (170255231025964) true = box27645_5_gram4_right := by decide +kernel

private def box27645_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_5_gram4_left.bind (run row27645Orientation.signs 20 0x20636032632160212130321032612130321032612130321032612190216061206394609491434031))).map Grid.toRows)
private def box27645_5_gram5_run0 : Option (Grid 12) := box27645_5_gram5_run0Rows.map Grid.ofRows
private theorem box27645_5_gram5_run0_eq : (box27645_5_gram4_left.bind (run row27645Orientation.signs 20 0x20636032632160212130321032612130321032612130321032612190216061206394609491434031)) = box27645_5_gram5_run0 := by decide +kernel

private theorem box27645_5_gram5_run : box27645_5_gram4_left.bind (run row27645Orientation.signs 20 0x20636032632160212130321032612130321032612130321032612190216061206394609491434031) = box27645_5_gram5_run0 :=
  box27645_5_gram5_run0_eq

def box27645_5_gram5 : Tree 12 := .close 20 0x20636032632160212130321032612130321032612130321032612190216061206394609491434031
private theorem box27645_5_gram5_checked : box27645_5_gram5.checkToFrom row27645Orientation.signs (fun _ => false) box27645_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box27645_5_gram5_run (by decide +kernel)

private def box27645_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_5_gram4_right.bind (run row27645Orientation.signs 32 0xb38686b38693632121303210b3986398b986618486b38693816332612130321063988496618486b3869381633261213032106398618486b3816332612190b398b9869186618486938163869186b463949184849386439143))).map Grid.toRows)
private def box27645_5_gram6_run0 : Option (Grid 12) := box27645_5_gram6_run0Rows.map Grid.ofRows
private theorem box27645_5_gram6_run0_eq : (box27645_5_gram4_right.bind (run row27645Orientation.signs 32 0xb38686b38693632121303210b3986398b986618486b38693816332612130321063988496618486b3869381633261213032106398618486b3816332612190b398b9869186618486938163869186b463949184849386439143)) = box27645_5_gram6_run0 := by decide +kernel

private def box27645_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_5_gram6_run0.bind (run row27645Orientation.signs 12 0xb38686b38693632121303210b3986398b986618486b38693))).map Grid.toRows)
private def box27645_5_gram6_run32 : Option (Grid 12) := box27645_5_gram6_run32Rows.map Grid.ofRows
private theorem box27645_5_gram6_run32_eq : (box27645_5_gram6_run0.bind (run row27645Orientation.signs 12 0xb38686b38693632121303210b3986398b986618486b38693)) = box27645_5_gram6_run32 := by decide +kernel

private theorem box27645_5_gram6_run : box27645_5_gram4_right.bind (run row27645Orientation.signs 44 0xb38686b38693632121303210b3986398b986618486b38693816332612130321063988496618486b3869381633261213032106398618486b3816332612190b398b9869186618486938163869186b463949184849386439143) = box27645_5_gram6_run32 :=
  run_from_eq row27645Orientation.signs 32 12 0xb38686b38693632121303210b3986398b986618486b38693816332612130321063988496618486b3869381633261213032106398618486b3816332612190b398b9869186618486938163869186b463949184849386439143 box27645_5_gram6_run0_eq (box27645_5_gram6_run32_eq)

def box27645_5_gram6 : Tree 12 := .close 44 0xb38686b38693632121303210b3986398b986618486b38693816332612130321063988496618486b3869381633261213032106398618486b3816332612190b398b9869186618486938163869186b463949184849386439143
private theorem box27645_5_gram6_checked : box27645_5_gram6.checkToFrom row27645Orientation.signs (fun _ => false) box27645_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box27645_5_gram6_run (by decide +kernel)

def box27645_5_gram4 : Tree 12 := .split 0 0x0 3 4 (170255231025964) box27645_5_gram5 box27645_5_gram6
private theorem box27645_5_gram4_checked : box27645_5_gram4.checkToFrom row27645Orientation.signs (fun _ => false) box27645_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27645_5_gram4_run box27645_5_gram4_left_eq box27645_5_gram4_right_eq box27645_5_gram5_checked box27645_5_gram6_checked

def box27645_5_gram0 : Tree 12 := .split 1 0x2160 3 4 (131919912123289) box27645_5_gram1 box27645_5_gram4
private theorem box27645_5_gram0_checked : box27645_5_gram0.checkToFrom row27645Orientation.signs (fun _ => false) box27645_5_start = true :=
  Tree.checkToFrom_split_eq box27645_5_gram0_run box27645_5_gram0_left_eq box27645_5_gram0_right_eq box27645_5_gram1_checked box27645_5_gram4_checked

def box27645_5 : CoherenceTree 12 := .box box27645_5_gram0

theorem box27645_5_checked : box27645_5.withAngles row27645Pattern row27645Orientation.signs row27645Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27645Pattern) (s := row27645Orientation.signs) (cuts := row27645Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27645_5_gram0)
    box27645_5_start_eq box27645_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
