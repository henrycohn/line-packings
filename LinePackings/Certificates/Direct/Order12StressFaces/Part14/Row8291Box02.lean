module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8291 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8291_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8291Pattern row8291Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box8291_2_start : Option (Grid 12) := box8291_2_startRows.map Grid.ofRows
private theorem box8291_2_start_eq : (some (angleStart row8291Pattern row8291Cuts (204526754952379, 204896190859312))) = box8291_2_start := by decide +kernel

private def box8291_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_2_start.bind (run row8291Orientation.signs 13 0x4021214071434371402187a9b4a854a892a6b374a8648341a041))).map Grid.toRows)
private def box8291_2_gram0_run0 : Option (Grid 12) := box8291_2_gram0_run0Rows.map Grid.ofRows
private theorem box8291_2_gram0_run0_eq : (box8291_2_start.bind (run row8291Orientation.signs 13 0x4021214071434371402187a9b4a854a892a6b374a8648341a041)) = box8291_2_gram0_run0 := by decide +kernel

private theorem box8291_2_gram0_run : box8291_2_start.bind (run row8291Orientation.signs 13 0x4021214071434371402187a9b4a854a892a6b374a8648341a041) = box8291_2_gram0_run0 :=
  box8291_2_gram0_run0_eq

private def box8291_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_2_gram0_run0 0 0 0 6 (110324860391599) false).map Grid.toRows)
private def box8291_2_gram0_left : Option (Grid 12) := box8291_2_gram0_leftRows.map Grid.ofRows
private theorem box8291_2_gram0_left_eq : splitChild? row8291Orientation.signs box8291_2_gram0_run0 0 0 0 6 (110324860391599) false = box8291_2_gram0_left := by decide +kernel

private def box8291_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_2_gram0_run0 0 0 0 6 (110324860391599) true).map Grid.toRows)
private def box8291_2_gram0_right : Option (Grid 12) := box8291_2_gram0_rightRows.map Grid.ofRows
private theorem box8291_2_gram0_right_eq : splitChild? row8291Orientation.signs box8291_2_gram0_run0 0 0 0 6 (110324860391599) true = box8291_2_gram0_right := by decide +kernel

private theorem box8291_2_gram1_run : box8291_2_gram0_left.bind (run row8291Orientation.signs 0 0x0) = box8291_2_gram0_left :=
  run_from_zero row8291Orientation.signs 0 box8291_2_gram0_left

private def box8291_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_2_gram0_left 0 0 0 4 (77448641356741) false).map Grid.toRows)
private def box8291_2_gram1_left : Option (Grid 12) := box8291_2_gram1_leftRows.map Grid.ofRows
private theorem box8291_2_gram1_left_eq : splitChild? row8291Orientation.signs box8291_2_gram0_left 0 0 0 4 (77448641356741) false = box8291_2_gram1_left := by decide +kernel

private def box8291_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_2_gram0_left 0 0 0 4 (77448641356741) true).map Grid.toRows)
private def box8291_2_gram1_right : Option (Grid 12) := box8291_2_gram1_rightRows.map Grid.ofRows
private theorem box8291_2_gram1_right_eq : splitChild? row8291Orientation.signs box8291_2_gram0_left 0 0 0 4 (77448641356741) true = box8291_2_gram1_right := by decide +kernel

private def box8291_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_2_gram1_left.bind (run row8291Orientation.signs 3 0x703190418041))).map Grid.toRows)
private def box8291_2_gram2_run0 : Option (Grid 12) := box8291_2_gram2_run0Rows.map Grid.ofRows
private theorem box8291_2_gram2_run0_eq : (box8291_2_gram1_left.bind (run row8291Orientation.signs 3 0x703190418041)) = box8291_2_gram2_run0 := by decide +kernel

private theorem box8291_2_gram2_run : box8291_2_gram1_left.bind (run row8291Orientation.signs 3 0x703190418041) = box8291_2_gram2_run0 :=
  box8291_2_gram2_run0_eq

private def box8291_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_2_gram2_run0 0 0 0 6 (63039195157742) false).map Grid.toRows)
private def box8291_2_gram2_left : Option (Grid 12) := box8291_2_gram2_leftRows.map Grid.ofRows
private theorem box8291_2_gram2_left_eq : splitChild? row8291Orientation.signs box8291_2_gram2_run0 0 0 0 6 (63039195157742) false = box8291_2_gram2_left := by decide +kernel

private def box8291_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_2_gram2_run0 0 0 0 6 (63039195157742) true).map Grid.toRows)
private def box8291_2_gram2_right : Option (Grid 12) := box8291_2_gram2_rightRows.map Grid.ofRows
private theorem box8291_2_gram2_right_eq : splitChild? row8291Orientation.signs box8291_2_gram2_run0 0 0 0 6 (63039195157742) true = box8291_2_gram2_right := by decide +kernel

private def box8291_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_2_gram2_left.bind (run row8291Orientation.signs 4 0x40a6a096a0869064))).map Grid.toRows)
private def box8291_2_gram3_run0 : Option (Grid 12) := box8291_2_gram3_run0Rows.map Grid.ofRows
private theorem box8291_2_gram3_run0_eq : (box8291_2_gram2_left.bind (run row8291Orientation.signs 4 0x40a6a096a0869064)) = box8291_2_gram3_run0 := by decide +kernel

private theorem box8291_2_gram3_run : box8291_2_gram2_left.bind (run row8291Orientation.signs 4 0x40a6a096a0869064) = box8291_2_gram3_run0 :=
  box8291_2_gram3_run0_eq

def box8291_2_gram3 : Tree 12 := .close 4 0x40a6a096a0869064
private theorem box8291_2_gram3_checked : box8291_2_gram3.checkToFrom row8291Orientation.signs (fun _ => false) box8291_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box8291_2_gram3_run (by decide +kernel)

private def box8291_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_2_gram2_right.bind (run row8291Orientation.signs 13 0x80a6a09880a6a09880a6a09880a6a09890619084806480a68062))).map Grid.toRows)
private def box8291_2_gram4_run0 : Option (Grid 12) := box8291_2_gram4_run0Rows.map Grid.ofRows
private theorem box8291_2_gram4_run0_eq : (box8291_2_gram2_right.bind (run row8291Orientation.signs 13 0x80a6a09880a6a09880a6a09880a6a09890619084806480a68062)) = box8291_2_gram4_run0 := by decide +kernel

private theorem box8291_2_gram4_run : box8291_2_gram2_right.bind (run row8291Orientation.signs 13 0x80a6a09880a6a09880a6a09880a6a09890619084806480a68062) = box8291_2_gram4_run0 :=
  box8291_2_gram4_run0_eq

private def box8291_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_2_gram4_run0 0 0 0 4 (46601085640313) false).map Grid.toRows)
private def box8291_2_gram4_left : Option (Grid 12) := box8291_2_gram4_leftRows.map Grid.ofRows
private theorem box8291_2_gram4_left_eq : splitChild? row8291Orientation.signs box8291_2_gram4_run0 0 0 0 4 (46601085640313) false = box8291_2_gram4_left := by decide +kernel

private def box8291_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_2_gram4_run0 0 0 0 4 (46601085640313) true).map Grid.toRows)
private def box8291_2_gram4_right : Option (Grid 12) := box8291_2_gram4_rightRows.map Grid.ofRows
private theorem box8291_2_gram4_right_eq : splitChild? row8291Orientation.signs box8291_2_gram4_run0 0 0 0 4 (46601085640313) true = box8291_2_gram4_right := by decide +kernel

private def box8291_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_2_gram4_left.bind (run row8291Orientation.signs 10 0x87608740764070a880a66084a064704380414310))).map Grid.toRows)
private def box8291_2_gram5_run0 : Option (Grid 12) := box8291_2_gram5_run0Rows.map Grid.ofRows
private theorem box8291_2_gram5_run0_eq : (box8291_2_gram4_left.bind (run row8291Orientation.signs 10 0x87608740764070a880a66084a064704380414310)) = box8291_2_gram5_run0 := by decide +kernel

private theorem box8291_2_gram5_run : box8291_2_gram4_left.bind (run row8291Orientation.signs 10 0x87608740764070a880a66084a064704380414310) = box8291_2_gram5_run0 :=
  box8291_2_gram5_run0_eq

def box8291_2_gram5 : Tree 12 := .close 10 0x87608740764070a880a66084a064704380414310
private theorem box8291_2_gram5_checked : box8291_2_gram5.checkToFrom row8291Orientation.signs (fun _ => false) box8291_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box8291_2_gram5_run (by decide +kernel)

private def box8291_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_2_gram4_right.bind (run row8291Orientation.signs 1 0x8041))).map Grid.toRows)
private def box8291_2_gram6_run0 : Option (Grid 12) := box8291_2_gram6_run0Rows.map Grid.ofRows
private theorem box8291_2_gram6_run0_eq : (box8291_2_gram4_right.bind (run row8291Orientation.signs 1 0x8041)) = box8291_2_gram6_run0 := by decide +kernel

private theorem box8291_2_gram6_run : box8291_2_gram4_right.bind (run row8291Orientation.signs 1 0x8041) = box8291_2_gram6_run0 :=
  box8291_2_gram6_run0_eq

def box8291_2_gram6 : Tree 12 := .close 1 0x8041
private theorem box8291_2_gram6_checked : box8291_2_gram6.checkToFrom row8291Orientation.signs (fun _ => false) box8291_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box8291_2_gram6_run (by decide +kernel)

def box8291_2_gram4 : Tree 12 := .split 13 0x80a6a09880a6a09880a6a09880a6a09890619084806480a68062 0 4 (46601085640313) box8291_2_gram5 box8291_2_gram6
private theorem box8291_2_gram4_checked : box8291_2_gram4.checkToFrom row8291Orientation.signs (fun _ => false) box8291_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box8291_2_gram4_run box8291_2_gram4_left_eq box8291_2_gram4_right_eq box8291_2_gram5_checked box8291_2_gram6_checked

def box8291_2_gram2 : Tree 12 := .split 3 0x703190418041 0 6 (63039195157742) box8291_2_gram3 box8291_2_gram4
private theorem box8291_2_gram2_checked : box8291_2_gram2.checkToFrom row8291Orientation.signs (fun _ => false) box8291_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box8291_2_gram2_run box8291_2_gram2_left_eq box8291_2_gram2_right_eq box8291_2_gram3_checked box8291_2_gram4_checked

private def box8291_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_2_gram1_right.bind (run row8291Orientation.signs 32 0xa286a2b5b2a5ba83b2438290a34083403240a3104310a098b487b38783a6a286904292619061824180414031879083402140a3106310431090a860a880a6a086908660a4908470436341a0418041704140314310))).map Grid.toRows)
private def box8291_2_gram7_run0 : Option (Grid 12) := box8291_2_gram7_run0Rows.map Grid.ofRows
private theorem box8291_2_gram7_run0_eq : (box8291_2_gram1_right.bind (run row8291Orientation.signs 32 0xa286a2b5b2a5ba83b2438290a34083403240a3104310a098b487b38783a6a286904292619061824180414031879083402140a3106310431090a860a880a6a086908660a4908470436341a0418041704140314310)) = box8291_2_gram7_run0 := by decide +kernel

private def box8291_2_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_2_gram7_run0.bind (run row8291Orientation.signs 10 0xa286a2b5b2a5ba83b2438290a34083403240a310))).map Grid.toRows)
private def box8291_2_gram7_run32 : Option (Grid 12) := box8291_2_gram7_run32Rows.map Grid.ofRows
private theorem box8291_2_gram7_run32_eq : (box8291_2_gram7_run0.bind (run row8291Orientation.signs 10 0xa286a2b5b2a5ba83b2438290a34083403240a310)) = box8291_2_gram7_run32 := by decide +kernel

private theorem box8291_2_gram7_run : box8291_2_gram1_right.bind (run row8291Orientation.signs 42 0xa286a2b5b2a5ba83b2438290a34083403240a3104310a098b487b38783a6a286904292619061824180414031879083402140a3106310431090a860a880a6a086908660a4908470436341a0418041704140314310) = box8291_2_gram7_run32 :=
  run_from_eq row8291Orientation.signs 32 10 0xa286a2b5b2a5ba83b2438290a34083403240a3104310a098b487b38783a6a286904292619061824180414031879083402140a3106310431090a860a880a6a086908660a4908470436341a0418041704140314310 box8291_2_gram7_run0_eq (box8291_2_gram7_run32_eq)

def box8291_2_gram7 : Tree 12 := .close 42 0xa286a2b5b2a5ba83b2438290a34083403240a3104310a098b487b38783a6a286904292619061824180414031879083402140a3106310431090a860a880a6a086908660a4908470436341a0418041704140314310
private theorem box8291_2_gram7_checked : box8291_2_gram7.checkToFrom row8291Orientation.signs (fun _ => false) box8291_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box8291_2_gram7_run (by decide +kernel)

def box8291_2_gram1 : Tree 12 := .split 0 0x0 0 4 (77448641356741) box8291_2_gram2 box8291_2_gram7
private theorem box8291_2_gram1_checked : box8291_2_gram1.checkToFrom row8291Orientation.signs (fun _ => false) box8291_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box8291_2_gram1_run box8291_2_gram1_left_eq box8291_2_gram1_right_eq box8291_2_gram2_checked box8291_2_gram7_checked

private def box8291_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_2_gram0_right.bind (run row8291Orientation.signs 2 0x50624061))).map Grid.toRows)
private def box8291_2_gram8_run0 : Option (Grid 12) := box8291_2_gram8_run0Rows.map Grid.ofRows
private theorem box8291_2_gram8_run0_eq : (box8291_2_gram0_right.bind (run row8291Orientation.signs 2 0x50624061)) = box8291_2_gram8_run0 := by decide +kernel

private theorem box8291_2_gram8_run : box8291_2_gram0_right.bind (run row8291Orientation.signs 2 0x50624061) = box8291_2_gram8_run0 :=
  box8291_2_gram8_run0_eq

private def box8291_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_2_gram8_run0 0 0 0 4 (76049272060934) false).map Grid.toRows)
private def box8291_2_gram8_left : Option (Grid 12) := box8291_2_gram8_leftRows.map Grid.ofRows
private theorem box8291_2_gram8_left_eq : splitChild? row8291Orientation.signs box8291_2_gram8_run0 0 0 0 4 (76049272060934) false = box8291_2_gram8_left := by decide +kernel

private def box8291_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_2_gram8_run0 0 0 0 4 (76049272060934) true).map Grid.toRows)
private def box8291_2_gram8_right : Option (Grid 12) := box8291_2_gram8_rightRows.map Grid.ofRows
private theorem box8291_2_gram8_right_eq : splitChild? row8291Orientation.signs box8291_2_gram8_run0 0 0 0 4 (76049272060934) true = box8291_2_gram8_right := by decide +kernel

private def box8291_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_2_gram8_left.bind (run row8291Orientation.signs 1 0x7031))).map Grid.toRows)
private def box8291_2_gram9_run0 : Option (Grid 12) := box8291_2_gram9_run0Rows.map Grid.ofRows
private theorem box8291_2_gram9_run0_eq : (box8291_2_gram8_left.bind (run row8291Orientation.signs 1 0x7031)) = box8291_2_gram9_run0 := by decide +kernel

private theorem box8291_2_gram9_run : box8291_2_gram8_left.bind (run row8291Orientation.signs 1 0x7031) = box8291_2_gram9_run0 :=
  box8291_2_gram9_run0_eq

private def box8291_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_2_gram9_run0 0 0 0 6 (157610525625455) false).map Grid.toRows)
private def box8291_2_gram9_left : Option (Grid 12) := box8291_2_gram9_leftRows.map Grid.ofRows
private theorem box8291_2_gram9_left_eq : splitChild? row8291Orientation.signs box8291_2_gram9_run0 0 0 0 6 (157610525625455) false = box8291_2_gram9_left := by decide +kernel

private def box8291_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_2_gram9_run0 0 0 0 6 (157610525625455) true).map Grid.toRows)
private def box8291_2_gram9_right : Option (Grid 12) := box8291_2_gram9_rightRows.map Grid.ofRows
private theorem box8291_2_gram9_right_eq : splitChild? row8291Orientation.signs box8291_2_gram9_run0 0 0 0 6 (157610525625455) true = box8291_2_gram9_right := by decide +kernel

private theorem box8291_2_gram10_run : box8291_2_gram9_left.bind (run row8291Orientation.signs 0 0x0) = box8291_2_gram9_left :=
  run_from_zero row8291Orientation.signs 0 box8291_2_gram9_left

private def box8291_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_2_gram9_left 0 0 0 4 (45901400992410) false).map Grid.toRows)
private def box8291_2_gram10_left : Option (Grid 12) := box8291_2_gram10_leftRows.map Grid.ofRows
private theorem box8291_2_gram10_left_eq : splitChild? row8291Orientation.signs box8291_2_gram9_left 0 0 0 4 (45901400992410) false = box8291_2_gram10_left := by decide +kernel

private def box8291_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_2_gram9_left 0 0 0 4 (45901400992410) true).map Grid.toRows)
private def box8291_2_gram10_right : Option (Grid 12) := box8291_2_gram10_rightRows.map Grid.ofRows
private theorem box8291_2_gram10_right_eq : splitChild? row8291Orientation.signs box8291_2_gram9_left 0 0 0 4 (45901400992410) true = box8291_2_gram10_right := by decide +kernel

private def box8291_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_2_gram10_left.bind (run row8291Orientation.signs 14 0xb2a554a2a28682969261927676427240723021307043904132404310))).map Grid.toRows)
private def box8291_2_gram11_run0 : Option (Grid 12) := box8291_2_gram11_run0Rows.map Grid.ofRows
private theorem box8291_2_gram11_run0_eq : (box8291_2_gram10_left.bind (run row8291Orientation.signs 14 0xb2a554a2a28682969261927676427240723021307043904132404310)) = box8291_2_gram11_run0 := by decide +kernel

private theorem box8291_2_gram11_run : box8291_2_gram10_left.bind (run row8291Orientation.signs 14 0xb2a554a2a28682969261927676427240723021307043904132404310) = box8291_2_gram11_run0 :=
  box8291_2_gram11_run0_eq

private def box8291_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_2_gram11_run0 0 0 0 6 (133967693008527) false).map Grid.toRows)
private def box8291_2_gram11_left : Option (Grid 12) := box8291_2_gram11_leftRows.map Grid.ofRows
private theorem box8291_2_gram11_left_eq : splitChild? row8291Orientation.signs box8291_2_gram11_run0 0 0 0 6 (133967693008527) false = box8291_2_gram11_left := by decide +kernel

private def box8291_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_2_gram11_run0 0 0 0 6 (133967693008527) true).map Grid.toRows)
private def box8291_2_gram11_right : Option (Grid 12) := box8291_2_gram11_rightRows.map Grid.ofRows
private theorem box8291_2_gram11_right_eq : splitChild? row8291Orientation.signs box8291_2_gram11_run0 0 0 0 6 (133967693008527) true = box8291_2_gram11_right := by decide +kernel

private def box8291_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_2_gram11_left.bind (run row8291Orientation.signs 26 0x50a885b7a076807350a2754254a0a7407640723087a9a076a064706450a283927691a7407130a09880a67096a084906480648062))).map Grid.toRows)
private def box8291_2_gram12_run0 : Option (Grid 12) := box8291_2_gram12_run0Rows.map Grid.ofRows
private theorem box8291_2_gram12_run0_eq : (box8291_2_gram11_left.bind (run row8291Orientation.signs 26 0x50a885b7a076807350a2754254a0a7407640723087a9a076a064706450a283927691a7407130a09880a67096a084906480648062)) = box8291_2_gram12_run0 := by decide +kernel

private theorem box8291_2_gram12_run : box8291_2_gram11_left.bind (run row8291Orientation.signs 26 0x50a885b7a076807350a2754254a0a7407640723087a9a076a064706450a283927691a7407130a09880a67096a084906480648062) = box8291_2_gram12_run0 :=
  box8291_2_gram12_run0_eq

def box8291_2_gram12 : Tree 12 := .close 26 0x50a885b7a076807350a2754254a0a7407640723087a9a076a064706450a283927691a7407130a09880a67096a084906480648062
private theorem box8291_2_gram12_checked : box8291_2_gram12.checkToFrom row8291Orientation.signs (fun _ => false) box8291_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box8291_2_gram12_run (by decide +kernel)

private def box8291_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_2_gram11_right.bind (run row8291Orientation.signs 6 0x50a2a09880a69084a0648062))).map Grid.toRows)
private def box8291_2_gram13_run0 : Option (Grid 12) := box8291_2_gram13_run0Rows.map Grid.ofRows
private theorem box8291_2_gram13_run0_eq : (box8291_2_gram11_right.bind (run row8291Orientation.signs 6 0x50a2a09880a69084a0648062)) = box8291_2_gram13_run0 := by decide +kernel

private theorem box8291_2_gram13_run : box8291_2_gram11_right.bind (run row8291Orientation.signs 6 0x50a2a09880a69084a0648062) = box8291_2_gram13_run0 :=
  box8291_2_gram13_run0_eq

private def box8291_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_2_gram13_run0 0 0 0 4 (30827465458148) false).map Grid.toRows)
private def box8291_2_gram13_left : Option (Grid 12) := box8291_2_gram13_leftRows.map Grid.ofRows
private theorem box8291_2_gram13_left_eq : splitChild? row8291Orientation.signs box8291_2_gram13_run0 0 0 0 4 (30827465458148) false = box8291_2_gram13_left := by decide +kernel

private def box8291_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_2_gram13_run0 0 0 0 4 (30827465458148) true).map Grid.toRows)
private def box8291_2_gram13_right : Option (Grid 12) := box8291_2_gram13_rightRows.map Grid.ofRows
private theorem box8291_2_gram13_right_eq : splitChild? row8291Orientation.signs box8291_2_gram13_run0 0 0 0 4 (30827465458148) true = box8291_2_gram13_right := by decide +kernel

private def box8291_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_2_gram13_left.bind (run row8291Orientation.signs 14 0x605265a850a885b7a06487407540a0988064704350a29042a0414310))).map Grid.toRows)
private def box8291_2_gram14_run0 : Option (Grid 12) := box8291_2_gram14_run0Rows.map Grid.ofRows
private theorem box8291_2_gram14_run0_eq : (box8291_2_gram13_left.bind (run row8291Orientation.signs 14 0x605265a850a885b7a06487407540a0988064704350a29042a0414310)) = box8291_2_gram14_run0 := by decide +kernel

private theorem box8291_2_gram14_run : box8291_2_gram13_left.bind (run row8291Orientation.signs 14 0x605265a850a885b7a06487407540a0988064704350a29042a0414310) = box8291_2_gram14_run0 :=
  box8291_2_gram14_run0_eq

def box8291_2_gram14 : Tree 12 := .close 14 0x605265a850a885b7a06487407540a0988064704350a29042a0414310
private theorem box8291_2_gram14_checked : box8291_2_gram14.checkToFrom row8291Orientation.signs (fun _ => false) box8291_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box8291_2_gram14_run (by decide +kernel)

private def box8291_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_2_gram13_right.bind (run row8291Orientation.signs 21 0xa27575a2a752a780754072405420a28672b582945074b243704350a2b3429261a0417540324021404310))).map Grid.toRows)
private def box8291_2_gram15_run0 : Option (Grid 12) := box8291_2_gram15_run0Rows.map Grid.ofRows
private theorem box8291_2_gram15_run0_eq : (box8291_2_gram13_right.bind (run row8291Orientation.signs 21 0xa27575a2a752a780754072405420a28672b582945074b243704350a2b3429261a0417540324021404310)) = box8291_2_gram15_run0 := by decide +kernel

private theorem box8291_2_gram15_run : box8291_2_gram13_right.bind (run row8291Orientation.signs 21 0xa27575a2a752a780754072405420a28672b582945074b243704350a2b3429261a0417540324021404310) = box8291_2_gram15_run0 :=
  box8291_2_gram15_run0_eq

def box8291_2_gram15 : Tree 12 := .close 21 0xa27575a2a752a780754072405420a28672b582945074b243704350a2b3429261a0417540324021404310
private theorem box8291_2_gram15_checked : box8291_2_gram15.checkToFrom row8291Orientation.signs (fun _ => false) box8291_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box8291_2_gram15_run (by decide +kernel)

def box8291_2_gram13 : Tree 12 := .split 6 0x50a2a09880a69084a0648062 0 4 (30827465458148) box8291_2_gram14 box8291_2_gram15
private theorem box8291_2_gram13_checked : box8291_2_gram13.checkToFrom row8291Orientation.signs (fun _ => false) box8291_2_gram11_right = true :=
  Tree.checkToFrom_split_eq box8291_2_gram13_run box8291_2_gram13_left_eq box8291_2_gram13_right_eq box8291_2_gram14_checked box8291_2_gram15_checked

def box8291_2_gram11 : Tree 12 := .split 14 0xb2a554a2a28682969261927676427240723021307043904132404310 0 6 (133967693008527) box8291_2_gram12 box8291_2_gram13
private theorem box8291_2_gram11_checked : box8291_2_gram11.checkToFrom row8291Orientation.signs (fun _ => false) box8291_2_gram10_left = true :=
  Tree.checkToFrom_split_eq box8291_2_gram11_run box8291_2_gram11_left_eq box8291_2_gram11_right_eq box8291_2_gram12_checked box8291_2_gram13_checked

private def box8291_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_2_gram10_right.bind (run row8291Orientation.signs 28 0x7254724354a23240752074205420a28672b5b2a542a55074b24354a2754072407230b3978296a28682945074704393429261324021404310))).map Grid.toRows)
private def box8291_2_gram16_run0 : Option (Grid 12) := box8291_2_gram16_run0Rows.map Grid.ofRows
private theorem box8291_2_gram16_run0_eq : (box8291_2_gram10_right.bind (run row8291Orientation.signs 28 0x7254724354a23240752074205420a28672b5b2a542a55074b24354a2754072407230b3978296a28682945074704393429261324021404310)) = box8291_2_gram16_run0 := by decide +kernel

private theorem box8291_2_gram16_run : box8291_2_gram10_right.bind (run row8291Orientation.signs 28 0x7254724354a23240752074205420a28672b5b2a542a55074b24354a2754072407230b3978296a28682945074704393429261324021404310) = box8291_2_gram16_run0 :=
  box8291_2_gram16_run0_eq

def box8291_2_gram16 : Tree 12 := .close 28 0x7254724354a23240752074205420a28672b5b2a542a55074b24354a2754072407230b3978296a28682945074704393429261324021404310
private theorem box8291_2_gram16_checked : box8291_2_gram16.checkToFrom row8291Orientation.signs (fun _ => false) box8291_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box8291_2_gram16_run (by decide +kernel)

def box8291_2_gram10 : Tree 12 := .split 0 0x0 0 4 (45901400992410) box8291_2_gram11 box8291_2_gram16
private theorem box8291_2_gram10_checked : box8291_2_gram10.checkToFrom row8291Orientation.signs (fun _ => false) box8291_2_gram9_left = true :=
  Tree.checkToFrom_split_eq box8291_2_gram10_run box8291_2_gram10_left_eq box8291_2_gram10_right_eq box8291_2_gram11_checked box8291_2_gram16_checked

private def box8291_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_2_gram9_right.bind (run row8291Orientation.signs 5 0x92609084906280a6a064))).map Grid.toRows)
private def box8291_2_gram17_run0 : Option (Grid 12) := box8291_2_gram17_run0Rows.map Grid.ofRows
private theorem box8291_2_gram17_run0_eq : (box8291_2_gram9_right.bind (run row8291Orientation.signs 5 0x92609084906280a6a064)) = box8291_2_gram17_run0 := by decide +kernel

private theorem box8291_2_gram17_run : box8291_2_gram9_right.bind (run row8291Orientation.signs 5 0x92609084906280a6a064) = box8291_2_gram17_run0 :=
  box8291_2_gram17_run0_eq

private def box8291_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_2_gram17_run0 0 0 0 4 (45240001417846) false).map Grid.toRows)
private def box8291_2_gram17_left : Option (Grid 12) := box8291_2_gram17_leftRows.map Grid.ofRows
private theorem box8291_2_gram17_left_eq : splitChild? row8291Orientation.signs box8291_2_gram17_run0 0 0 0 4 (45240001417846) false = box8291_2_gram17_left := by decide +kernel

private def box8291_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_2_gram17_run0 0 0 0 4 (45240001417846) true).map Grid.toRows)
private def box8291_2_gram17_right : Option (Grid 12) := box8291_2_gram17_rightRows.map Grid.ofRows
private theorem box8291_2_gram17_right_eq : splitChild? row8291Orientation.signs box8291_2_gram17_run0 0 0 0 4 (45240001417846) true = box8291_2_gram17_right := by decide +kernel

private def box8291_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_2_gram17_left.bind (run row8291Orientation.signs 32 0x80a5a095809590855074704354a2506295a865a885b742a595a454a26042432185a0754087a9a28642a5704365a254a250a2a79250424321824072402130a098a286829480947043904243218240324042a5809490422130a286928682403240214042a5a28682408094906282919261723021307043324021404310))).map Grid.toRows)
private def box8291_2_gram18_run0 : Option (Grid 12) := box8291_2_gram18_run0Rows.map Grid.ofRows
private theorem box8291_2_gram18_run0_eq : (box8291_2_gram17_left.bind (run row8291Orientation.signs 32 0x80a5a095809590855074704354a2506295a865a885b742a595a454a26042432185a0754087a9a28642a5704365a254a250a2a79250424321824072402130a098a286829480947043904243218240324042a5809490422130a286928682403240214042a5a28682408094906282919261723021307043324021404310)) = box8291_2_gram18_run0 := by decide +kernel

private def box8291_2_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_2_gram18_run0.bind (run row8291Orientation.signs 30 0x80a5a095809590855074704354a2506295a865a885b742a595a454a26042432185a0754087a9a28642a5704365a254a250a2a7925042432182407240))).map Grid.toRows)
private def box8291_2_gram18_run32 : Option (Grid 12) := box8291_2_gram18_run32Rows.map Grid.ofRows
private theorem box8291_2_gram18_run32_eq : (box8291_2_gram18_run0.bind (run row8291Orientation.signs 30 0x80a5a095809590855074704354a2506295a865a885b742a595a454a26042432185a0754087a9a28642a5704365a254a250a2a7925042432182407240)) = box8291_2_gram18_run32 := by decide +kernel

private theorem box8291_2_gram18_run : box8291_2_gram17_left.bind (run row8291Orientation.signs 62 0x80a5a095809590855074704354a2506295a865a885b742a595a454a26042432185a0754087a9a28642a5704365a254a250a2a79250424321824072402130a098a286829480947043904243218240324042a5809490422130a286928682403240214042a5a28682408094906282919261723021307043324021404310) = box8291_2_gram18_run32 :=
  run_from_eq row8291Orientation.signs 32 30 0x80a5a095809590855074704354a2506295a865a885b742a595a454a26042432185a0754087a9a28642a5704365a254a250a2a79250424321824072402130a098a286829480947043904243218240324042a5809490422130a286928682403240214042a5a28682408094906282919261723021307043324021404310 box8291_2_gram18_run0_eq (box8291_2_gram18_run32_eq)

def box8291_2_gram18 : Tree 12 := .close 62 0x80a5a095809590855074704354a2506295a865a885b742a595a454a26042432185a0754087a9a28642a5704365a254a250a2a79250424321824072402130a098a286829480947043904243218240324042a5809490422130a286928682403240214042a5a28682408094906282919261723021307043324021404310
private theorem box8291_2_gram18_checked : box8291_2_gram18.checkToFrom row8291Orientation.signs (fun _ => false) box8291_2_gram17_left = true :=
  Tree.checkToFrom_close_eq box8291_2_gram18_run (by decide +kernel)

private def box8291_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_2_gram17_right.bind (run row8291Orientation.signs 28 0x745275427561652154a051a076907490729071902190928080a640a6a08651a490a450a48094a06470439062506260429261654021404310))).map Grid.toRows)
private def box8291_2_gram19_run0 : Option (Grid 12) := box8291_2_gram19_run0Rows.map Grid.ofRows
private theorem box8291_2_gram19_run0_eq : (box8291_2_gram17_right.bind (run row8291Orientation.signs 28 0x745275427561652154a051a076907490729071902190928080a640a6a08651a490a450a48094a06470439062506260429261654021404310)) = box8291_2_gram19_run0 := by decide +kernel

private theorem box8291_2_gram19_run : box8291_2_gram17_right.bind (run row8291Orientation.signs 28 0x745275427561652154a051a076907490729071902190928080a640a6a08651a490a450a48094a06470439062506260429261654021404310) = box8291_2_gram19_run0 :=
  box8291_2_gram19_run0_eq

def box8291_2_gram19 : Tree 12 := .close 28 0x745275427561652154a051a076907490729071902190928080a640a6a08651a490a450a48094a06470439062506260429261654021404310
private theorem box8291_2_gram19_checked : box8291_2_gram19.checkToFrom row8291Orientation.signs (fun _ => false) box8291_2_gram17_right = true :=
  Tree.checkToFrom_close_eq box8291_2_gram19_run (by decide +kernel)

def box8291_2_gram17 : Tree 12 := .split 5 0x92609084906280a6a064 0 4 (45240001417846) box8291_2_gram18 box8291_2_gram19
private theorem box8291_2_gram17_checked : box8291_2_gram17.checkToFrom row8291Orientation.signs (fun _ => false) box8291_2_gram9_right = true :=
  Tree.checkToFrom_split_eq box8291_2_gram17_run box8291_2_gram17_left_eq box8291_2_gram17_right_eq box8291_2_gram18_checked box8291_2_gram19_checked

def box8291_2_gram9 : Tree 12 := .split 1 0x7031 0 6 (157610525625455) box8291_2_gram10 box8291_2_gram17
private theorem box8291_2_gram9_checked : box8291_2_gram9.checkToFrom row8291Orientation.signs (fun _ => false) box8291_2_gram8_left = true :=
  Tree.checkToFrom_split_eq box8291_2_gram9_run box8291_2_gram9_left_eq box8291_2_gram9_right_eq box8291_2_gram10_checked box8291_2_gram17_checked

private def box8291_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_2_gram8_right.bind (run row8291Orientation.signs 32 0xa25454a254727542724074b8a28672b5b2a542a5b24370434031879082907290754032404310b487b387a28642a5829490845074704354a280929261804140318790834021404310a286829480949084704390629261804170416041403121404310))).map Grid.toRows)
private def box8291_2_gram20_run0 : Option (Grid 12) := box8291_2_gram20_run0Rows.map Grid.ofRows
private theorem box8291_2_gram20_run0_eq : (box8291_2_gram8_right.bind (run row8291Orientation.signs 32 0xa25454a254727542724074b8a28672b5b2a542a5b24370434031879082907290754032404310b487b387a28642a5829490845074704354a280929261804140318790834021404310a286829480949084704390629261804170416041403121404310)) = box8291_2_gram20_run0 := by decide +kernel

private def box8291_2_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_2_gram20_run0.bind (run row8291Orientation.signs 17 0xa25454a254727542724074b8a28672b5b2a542a5b243704340318790829072907540))).map Grid.toRows)
private def box8291_2_gram20_run32 : Option (Grid 12) := box8291_2_gram20_run32Rows.map Grid.ofRows
private theorem box8291_2_gram20_run32_eq : (box8291_2_gram20_run0.bind (run row8291Orientation.signs 17 0xa25454a254727542724074b8a28672b5b2a542a5b243704340318790829072907540)) = box8291_2_gram20_run32 := by decide +kernel

private theorem box8291_2_gram20_run : box8291_2_gram8_right.bind (run row8291Orientation.signs 49 0xa25454a254727542724074b8a28672b5b2a542a5b24370434031879082907290754032404310b487b387a28642a5829490845074704354a280929261804140318790834021404310a286829480949084704390629261804170416041403121404310) = box8291_2_gram20_run32 :=
  run_from_eq row8291Orientation.signs 32 17 0xa25454a254727542724074b8a28672b5b2a542a5b24370434031879082907290754032404310b487b387a28642a5829490845074704354a280929261804140318790834021404310a286829480949084704390629261804170416041403121404310 box8291_2_gram20_run0_eq (box8291_2_gram20_run32_eq)

def box8291_2_gram20 : Tree 12 := .close 49 0xa25454a254727542724074b8a28672b5b2a542a5b24370434031879082907290754032404310b487b387a28642a5829490845074704354a280929261804140318790834021404310a286829480949084704390629261804170416041403121404310
private theorem box8291_2_gram20_checked : box8291_2_gram20.checkToFrom row8291Orientation.signs (fun _ => false) box8291_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box8291_2_gram20_run (by decide +kernel)

def box8291_2_gram8 : Tree 12 := .split 2 0x50624061 0 4 (76049272060934) box8291_2_gram9 box8291_2_gram20
private theorem box8291_2_gram8_checked : box8291_2_gram8.checkToFrom row8291Orientation.signs (fun _ => false) box8291_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box8291_2_gram8_run box8291_2_gram8_left_eq box8291_2_gram8_right_eq box8291_2_gram9_checked box8291_2_gram20_checked

def box8291_2_gram0 : Tree 12 := .split 13 0x4021214071434371402187a9b4a854a892a6b374a8648341a041 0 6 (110324860391599) box8291_2_gram1 box8291_2_gram8
private theorem box8291_2_gram0_checked : box8291_2_gram0.checkToFrom row8291Orientation.signs (fun _ => false) box8291_2_start = true :=
  Tree.checkToFrom_split_eq box8291_2_gram0_run box8291_2_gram0_left_eq box8291_2_gram0_right_eq box8291_2_gram1_checked box8291_2_gram8_checked

def box8291_2 : CoherenceTree 12 := .box box8291_2_gram0

theorem box8291_2_checked : box8291_2.withAngles row8291Pattern row8291Orientation.signs row8291Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8291Pattern) (s := row8291Orientation.signs) (cuts := row8291Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box8291_2_gram0)
    box8291_2_start_eq box8291_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
