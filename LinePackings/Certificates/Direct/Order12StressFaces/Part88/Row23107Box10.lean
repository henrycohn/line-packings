module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23107Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23107Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23107 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23107_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23107Pattern row23107Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box23107_10_start : Option (Grid 12) := box23107_10_startRows.map Grid.ofRows
private theorem box23107_10_start_eq : (some (angleStart row23107Pattern row23107Cuts (207482242207841, 207851678114774))) = box23107_10_start := by decide +kernel

private theorem box23107_10_gram0_run : box23107_10_start.bind (run row23107Orientation.signs 0 0x0) = box23107_10_start :=
  run_from_zero row23107Orientation.signs 0 box23107_10_start

private def box23107_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_10_start 0 0 0 7 (139075546499276) false).map Grid.toRows)
private def box23107_10_gram0_left : Option (Grid 12) := box23107_10_gram0_leftRows.map Grid.ofRows
private theorem box23107_10_gram0_left_eq : splitChild? row23107Orientation.signs box23107_10_start 0 0 0 7 (139075546499276) false = box23107_10_gram0_left := by decide +kernel

private def box23107_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_10_start 0 0 0 7 (139075546499276) true).map Grid.toRows)
private def box23107_10_gram0_right : Option (Grid 12) := box23107_10_gram0_rightRows.map Grid.ofRows
private theorem box23107_10_gram0_right_eq : splitChild? row23107Orientation.signs box23107_10_start 0 0 0 7 (139075546499276) true = box23107_10_gram0_right := by decide +kernel

private def box23107_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_10_gram0_left.bind (run row23107Orientation.signs 16 0x7185857171858571718585717130703250217320321021303210213032102160))).map Grid.toRows)
private def box23107_10_gram1_run0 : Option (Grid 12) := box23107_10_gram1_run0Rows.map Grid.ofRows
private theorem box23107_10_gram1_run0_eq : (box23107_10_gram0_left.bind (run row23107Orientation.signs 16 0x7185857171858571718585717130703250217320321021303210213032102160)) = box23107_10_gram1_run0 := by decide +kernel

private theorem box23107_10_gram1_run : box23107_10_gram0_left.bind (run row23107Orientation.signs 16 0x7185857171858571718585717130703250217320321021303210213032102160) = box23107_10_gram1_run0 :=
  box23107_10_gram1_run0_eq

private def box23107_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_10_gram1_run0 0 0 0 7 (104687613792448) false).map Grid.toRows)
private def box23107_10_gram1_left : Option (Grid 12) := box23107_10_gram1_leftRows.map Grid.ofRows
private theorem box23107_10_gram1_left_eq : splitChild? row23107Orientation.signs box23107_10_gram1_run0 0 0 0 7 (104687613792448) false = box23107_10_gram1_left := by decide +kernel

private def box23107_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_10_gram1_run0 0 0 0 7 (104687613792448) true).map Grid.toRows)
private def box23107_10_gram1_right : Option (Grid 12) := box23107_10_gram1_rightRows.map Grid.ofRows
private theorem box23107_10_gram1_right_eq : splitChild? row23107Orientation.signs box23107_10_gram1_run0 0 0 0 7 (104687613792448) true = box23107_10_gram1_right := by decide +kernel

private def box23107_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_10_gram1_left.bind (run row23107Orientation.signs 5 0x75315370713073207310))).map Grid.toRows)
private def box23107_10_gram2_run0 : Option (Grid 12) := box23107_10_gram2_run0Rows.map Grid.ofRows
private theorem box23107_10_gram2_run0_eq : (box23107_10_gram1_left.bind (run row23107Orientation.signs 5 0x75315370713073207310)) = box23107_10_gram2_run0 := by decide +kernel

private theorem box23107_10_gram2_run : box23107_10_gram1_left.bind (run row23107Orientation.signs 5 0x75315370713073207310) = box23107_10_gram2_run0 :=
  box23107_10_gram2_run0_eq

def box23107_10_gram2 : Tree 12 := .close 5 0x75315370713073207310
private theorem box23107_10_gram2_checked : box23107_10_gram2.checkToFrom row23107Orientation.signs (fun _ => false) box23107_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box23107_10_gram2_run (by decide +kernel)

private def box23107_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_10_gram1_right.bind (run row23107Orientation.signs 32 0x7385537171302130321073857185857153717351216071302130321073857185605285715371735121607130213032107385507360527532537173517130213073857185507385715371735171307385718573517130857173517130))).map Grid.toRows)
private def box23107_10_gram3_run0 : Option (Grid 12) := box23107_10_gram3_run0Rows.map Grid.ofRows
private theorem box23107_10_gram3_run0_eq : (box23107_10_gram1_right.bind (run row23107Orientation.signs 32 0x7385537171302130321073857185857153717351216071302130321073857185605285715371735121607130213032107385507360527532537173517130213073857185507385715371735171307385718573517130857173517130)) = box23107_10_gram3_run0 := by decide +kernel

private def box23107_10_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_10_gram3_run0.bind (run row23107Orientation.signs 14 0x73855371713021303210738571858571537173512160713021303210))).map Grid.toRows)
private def box23107_10_gram3_run32 : Option (Grid 12) := box23107_10_gram3_run32Rows.map Grid.ofRows
private theorem box23107_10_gram3_run32_eq : (box23107_10_gram3_run0.bind (run row23107Orientation.signs 14 0x73855371713021303210738571858571537173512160713021303210)) = box23107_10_gram3_run32 := by decide +kernel

private theorem box23107_10_gram3_run : box23107_10_gram1_right.bind (run row23107Orientation.signs 46 0x7385537171302130321073857185857153717351216071302130321073857185605285715371735121607130213032107385507360527532537173517130213073857185507385715371735171307385718573517130857173517130) = box23107_10_gram3_run32 :=
  run_from_eq row23107Orientation.signs 32 14 0x7385537171302130321073857185857153717351216071302130321073857185605285715371735121607130213032107385507360527532537173517130213073857185507385715371735171307385718573517130857173517130 box23107_10_gram3_run0_eq (box23107_10_gram3_run32_eq)

private def box23107_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_10_gram3_run32 0 0 1 2 (85913186079061) false).map Grid.toRows)
private def box23107_10_gram3_left : Option (Grid 12) := box23107_10_gram3_leftRows.map Grid.ofRows
private theorem box23107_10_gram3_left_eq : splitChild? row23107Orientation.signs box23107_10_gram3_run32 0 0 1 2 (85913186079061) false = box23107_10_gram3_left := by decide +kernel

private def box23107_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_10_gram3_run32 0 0 1 2 (85913186079061) true).map Grid.toRows)
private def box23107_10_gram3_right : Option (Grid 12) := box23107_10_gram3_rightRows.map Grid.ofRows
private theorem box23107_10_gram3_right_eq : splitChild? row23107Orientation.signs box23107_10_gram3_run32 0 0 1 2 (85913186079061) true = box23107_10_gram3_right := by decide +kernel

private def box23107_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_10_gram3_left.bind (run row23107Orientation.signs 17 0x52969263925395626352325192315321539692659153956263529231916061203210))).map Grid.toRows)
private def box23107_10_gram4_run0 : Option (Grid 12) := box23107_10_gram4_run0Rows.map Grid.ofRows
private theorem box23107_10_gram4_run0_eq : (box23107_10_gram3_left.bind (run row23107Orientation.signs 17 0x52969263925395626352325192315321539692659153956263529231916061203210)) = box23107_10_gram4_run0 := by decide +kernel

private theorem box23107_10_gram4_run : box23107_10_gram3_left.bind (run row23107Orientation.signs 17 0x52969263925395626352325192315321539692659153956263529231916061203210) = box23107_10_gram4_run0 :=
  box23107_10_gram4_run0_eq

def box23107_10_gram4 : Tree 12 := .close 17 0x52969263925395626352325192315321539692659153956263529231916061203210
private theorem box23107_10_gram4_checked : box23107_10_gram4.checkToFrom row23107Orientation.signs (fun _ => false) box23107_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box23107_10_gram4_run (by decide +kernel)

private def box23107_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_10_gram3_right.bind (run row23107Orientation.signs 8 0x73107132703273217130213073203210))).map Grid.toRows)
private def box23107_10_gram5_run0 : Option (Grid 12) := box23107_10_gram5_run0Rows.map Grid.ofRows
private theorem box23107_10_gram5_run0_eq : (box23107_10_gram3_right.bind (run row23107Orientation.signs 8 0x73107132703273217130213073203210)) = box23107_10_gram5_run0 := by decide +kernel

private theorem box23107_10_gram5_run : box23107_10_gram3_right.bind (run row23107Orientation.signs 8 0x73107132703273217130213073203210) = box23107_10_gram5_run0 :=
  box23107_10_gram5_run0_eq

def box23107_10_gram5 : Tree 12 := .close 8 0x73107132703273217130213073203210
private theorem box23107_10_gram5_checked : box23107_10_gram5.checkToFrom row23107Orientation.signs (fun _ => false) box23107_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box23107_10_gram5_run (by decide +kernel)

def box23107_10_gram3 : Tree 12 := .split 46 0x7385537171302130321073857185857153717351216071302130321073857185605285715371735121607130213032107385507360527532537173517130213073857185507385715371735171307385718573517130857173517130 1 2 (85913186079061) box23107_10_gram4 box23107_10_gram5
private theorem box23107_10_gram3_checked : box23107_10_gram3.checkToFrom row23107Orientation.signs (fun _ => false) box23107_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box23107_10_gram3_run box23107_10_gram3_left_eq box23107_10_gram3_right_eq box23107_10_gram4_checked box23107_10_gram5_checked

def box23107_10_gram1 : Tree 12 := .split 16 0x7185857171858571718585717130703250217320321021303210213032102160 0 7 (104687613792448) box23107_10_gram2 box23107_10_gram3
private theorem box23107_10_gram1_checked : box23107_10_gram1.checkToFrom row23107Orientation.signs (fun _ => false) box23107_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box23107_10_gram1_run box23107_10_gram1_left_eq box23107_10_gram1_right_eq box23107_10_gram2_checked box23107_10_gram3_checked

private def box23107_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_10_gram0_right.bind (run row23107Orientation.signs 3 0x213032102160))).map Grid.toRows)
private def box23107_10_gram6_run0 : Option (Grid 12) := box23107_10_gram6_run0Rows.map Grid.ofRows
private theorem box23107_10_gram6_run0_eq : (box23107_10_gram0_right.bind (run row23107Orientation.signs 3 0x213032102160)) = box23107_10_gram6_run0 := by decide +kernel

private theorem box23107_10_gram6_run : box23107_10_gram0_right.bind (run row23107Orientation.signs 3 0x213032102160) = box23107_10_gram6_run0 :=
  box23107_10_gram6_run0_eq

private def box23107_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_10_gram6_run0 0 0 0 7 (173463612307025) false).map Grid.toRows)
private def box23107_10_gram6_left : Option (Grid 12) := box23107_10_gram6_leftRows.map Grid.ofRows
private theorem box23107_10_gram6_left_eq : splitChild? row23107Orientation.signs box23107_10_gram6_run0 0 0 0 7 (173463612307025) false = box23107_10_gram6_left := by decide +kernel

private def box23107_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_10_gram6_run0 0 0 0 7 (173463612307025) true).map Grid.toRows)
private def box23107_10_gram6_right : Option (Grid 12) := box23107_10_gram6_rightRows.map Grid.ofRows
private theorem box23107_10_gram6_right_eq : splitChild? row23107Orientation.signs box23107_10_gram6_run0 0 0 0 7 (173463612307025) true = box23107_10_gram6_right := by decide +kernel

private theorem box23107_10_gram7_run : box23107_10_gram6_left.bind (run row23107Orientation.signs 0 0x0) = box23107_10_gram6_left :=
  run_from_zero row23107Orientation.signs 0 box23107_10_gram6_left

private def box23107_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_10_gram6_left 0 0 1 2 (85376182066784) false).map Grid.toRows)
private def box23107_10_gram7_left : Option (Grid 12) := box23107_10_gram7_leftRows.map Grid.ofRows
private theorem box23107_10_gram7_left_eq : splitChild? row23107Orientation.signs box23107_10_gram6_left 0 0 1 2 (85376182066784) false = box23107_10_gram7_left := by decide +kernel

private def box23107_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_10_gram6_left 0 0 1 2 (85376182066784) true).map Grid.toRows)
private def box23107_10_gram7_right : Option (Grid 12) := box23107_10_gram7_rightRows.map Grid.ofRows
private theorem box23107_10_gram7_right_eq : splitChild? row23107Orientation.signs box23107_10_gram6_left 0 0 1 2 (85376182066784) true = box23107_10_gram7_right := by decide +kernel

private def box23107_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_10_gram7_left.bind (run row23107Orientation.signs 16 0x5296926392539562635232519231916053969265956363525321602161203210))).map Grid.toRows)
private def box23107_10_gram8_run0 : Option (Grid 12) := box23107_10_gram8_run0Rows.map Grid.ofRows
private theorem box23107_10_gram8_run0_eq : (box23107_10_gram7_left.bind (run row23107Orientation.signs 16 0x5296926392539562635232519231916053969265956363525321602161203210)) = box23107_10_gram8_run0 := by decide +kernel

private theorem box23107_10_gram8_run : box23107_10_gram7_left.bind (run row23107Orientation.signs 16 0x5296926392539562635232519231916053969265956363525321602161203210) = box23107_10_gram8_run0 :=
  box23107_10_gram8_run0_eq

def box23107_10_gram8 : Tree 12 := .close 16 0x5296926392539562635232519231916053969265956363525321602161203210
private theorem box23107_10_gram8_checked : box23107_10_gram8.checkToFrom row23107Orientation.signs (fun _ => false) box23107_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box23107_10_gram8_run (by decide +kernel)

private def box23107_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_10_gram7_right.bind (run row23107Orientation.signs 9 0x539663525321213032105396635221303210))).map Grid.toRows)
private def box23107_10_gram9_run0 : Option (Grid 12) := box23107_10_gram9_run0Rows.map Grid.ofRows
private theorem box23107_10_gram9_run0_eq : (box23107_10_gram7_right.bind (run row23107Orientation.signs 9 0x539663525321213032105396635221303210)) = box23107_10_gram9_run0 := by decide +kernel

private theorem box23107_10_gram9_run : box23107_10_gram7_right.bind (run row23107Orientation.signs 9 0x539663525321213032105396635221303210) = box23107_10_gram9_run0 :=
  box23107_10_gram9_run0_eq

def box23107_10_gram9 : Tree 12 := .close 9 0x539663525321213032105396635221303210
private theorem box23107_10_gram9_checked : box23107_10_gram9.checkToFrom row23107Orientation.signs (fun _ => false) box23107_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box23107_10_gram9_run (by decide +kernel)

def box23107_10_gram7 : Tree 12 := .split 0 0x0 1 2 (85376182066784) box23107_10_gram8 box23107_10_gram9
private theorem box23107_10_gram7_checked : box23107_10_gram7.checkToFrom row23107Orientation.signs (fun _ => false) box23107_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box23107_10_gram7_run box23107_10_gram7_left_eq box23107_10_gram7_right_eq box23107_10_gram8_checked box23107_10_gram9_checked

private theorem box23107_10_gram10_run : box23107_10_gram6_right.bind (run row23107Orientation.signs 0 0x0) = box23107_10_gram6_right :=
  run_from_zero row23107Orientation.signs 0 box23107_10_gram6_right

private def box23107_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_10_gram6_right 0 0 1 2 (85376182066784) false).map Grid.toRows)
private def box23107_10_gram10_left : Option (Grid 12) := box23107_10_gram10_leftRows.map Grid.ofRows
private theorem box23107_10_gram10_left_eq : splitChild? row23107Orientation.signs box23107_10_gram6_right 0 0 1 2 (85376182066784) false = box23107_10_gram10_left := by decide +kernel

private def box23107_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_10_gram6_right 0 0 1 2 (85376182066784) true).map Grid.toRows)
private def box23107_10_gram10_right : Option (Grid 12) := box23107_10_gram10_rightRows.map Grid.ofRows
private theorem box23107_10_gram10_right_eq : splitChild? row23107Orientation.signs box23107_10_gram6_right 0 0 1 2 (85376182066784) true = box23107_10_gram10_right := by decide +kernel

private def box23107_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_10_gram10_left.bind (run row23107Orientation.signs 16 0x5296926392539562635232519231916053969265956363525321602161203210))).map Grid.toRows)
private def box23107_10_gram11_run0 : Option (Grid 12) := box23107_10_gram11_run0Rows.map Grid.ofRows
private theorem box23107_10_gram11_run0_eq : (box23107_10_gram10_left.bind (run row23107Orientation.signs 16 0x5296926392539562635232519231916053969265956363525321602161203210)) = box23107_10_gram11_run0 := by decide +kernel

private theorem box23107_10_gram11_run : box23107_10_gram10_left.bind (run row23107Orientation.signs 16 0x5296926392539562635232519231916053969265956363525321602161203210) = box23107_10_gram11_run0 :=
  box23107_10_gram11_run0_eq

def box23107_10_gram11 : Tree 12 := .close 16 0x5296926392539562635232519231916053969265956363525321602161203210
private theorem box23107_10_gram11_checked : box23107_10_gram11.checkToFrom row23107Orientation.signs (fun _ => false) box23107_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box23107_10_gram11_run (by decide +kernel)

private def box23107_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_10_gram10_right.bind (run row23107Orientation.signs 9 0x539663525321213032105396635221303210))).map Grid.toRows)
private def box23107_10_gram12_run0 : Option (Grid 12) := box23107_10_gram12_run0Rows.map Grid.ofRows
private theorem box23107_10_gram12_run0_eq : (box23107_10_gram10_right.bind (run row23107Orientation.signs 9 0x539663525321213032105396635221303210)) = box23107_10_gram12_run0 := by decide +kernel

private theorem box23107_10_gram12_run : box23107_10_gram10_right.bind (run row23107Orientation.signs 9 0x539663525321213032105396635221303210) = box23107_10_gram12_run0 :=
  box23107_10_gram12_run0_eq

def box23107_10_gram12 : Tree 12 := .close 9 0x539663525321213032105396635221303210
private theorem box23107_10_gram12_checked : box23107_10_gram12.checkToFrom row23107Orientation.signs (fun _ => false) box23107_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box23107_10_gram12_run (by decide +kernel)

def box23107_10_gram10 : Tree 12 := .split 0 0x0 1 2 (85376182066784) box23107_10_gram11 box23107_10_gram12
private theorem box23107_10_gram10_checked : box23107_10_gram10.checkToFrom row23107Orientation.signs (fun _ => false) box23107_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box23107_10_gram10_run box23107_10_gram10_left_eq box23107_10_gram10_right_eq box23107_10_gram11_checked box23107_10_gram12_checked

def box23107_10_gram6 : Tree 12 := .split 3 0x213032102160 0 7 (173463612307025) box23107_10_gram7 box23107_10_gram10
private theorem box23107_10_gram6_checked : box23107_10_gram6.checkToFrom row23107Orientation.signs (fun _ => false) box23107_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box23107_10_gram6_run box23107_10_gram6_left_eq box23107_10_gram6_right_eq box23107_10_gram7_checked box23107_10_gram10_checked

def box23107_10_gram0 : Tree 12 := .split 0 0x0 0 7 (139075546499276) box23107_10_gram1 box23107_10_gram6
private theorem box23107_10_gram0_checked : box23107_10_gram0.checkToFrom row23107Orientation.signs (fun _ => false) box23107_10_start = true :=
  Tree.checkToFrom_split_eq box23107_10_gram0_run box23107_10_gram0_left_eq box23107_10_gram0_right_eq box23107_10_gram1_checked box23107_10_gram6_checked

def box23107_10 : CoherenceTree 12 := .box box23107_10_gram0

theorem box23107_10_checked : box23107_10.withAngles row23107Pattern row23107Orientation.signs row23107Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23107Pattern) (s := row23107Orientation.signs) (cuts := row23107Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box23107_10_gram0)
    box23107_10_start_eq box23107_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
