module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box13.Bounds

/-! # Gram checks for row 30327 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30327_13_gram17_run : box30327_13_gram16_left.bind (run row30327Orientation.signs 0 0x0) = box30327_13_gram16_left :=
  run_from_zero row30327Orientation.signs 0 box30327_13_gram16_left

private def box30327_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram16_left 0 0 0 5 (163640562402261) false).map Grid.toRows)
private def box30327_13_gram17_left : Option (Grid 12) := box30327_13_gram17_leftRows.map Grid.ofRows
private theorem box30327_13_gram17_left_eq : splitChild? row30327Orientation.signs box30327_13_gram16_left 0 0 0 5 (163640562402261) false = box30327_13_gram17_left := by decide +kernel

private def box30327_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram16_left 0 0 0 5 (163640562402261) true).map Grid.toRows)
private def box30327_13_gram17_right : Option (Grid 12) := box30327_13_gram17_rightRows.map Grid.ofRows
private theorem box30327_13_gram17_right_eq : splitChild? row30327Orientation.signs box30327_13_gram16_left 0 0 0 5 (163640562402261) true = box30327_13_gram17_right := by decide +kernel

private def box30327_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram17_left.bind (run row30327Orientation.signs 4 0x2085508282102150))).map Grid.toRows)
private def box30327_13_gram18_run0 : Option (Grid 12) := box30327_13_gram18_run0Rows.map Grid.ofRows
private theorem box30327_13_gram18_run0_eq : (box30327_13_gram17_left.bind (run row30327Orientation.signs 4 0x2085508282102150)) = box30327_13_gram18_run0 := by decide +kernel

private theorem box30327_13_gram18_run : box30327_13_gram17_left.bind (run row30327Orientation.signs 4 0x2085508282102150) = box30327_13_gram18_run0 :=
  box30327_13_gram18_run0_eq

def box30327_13_gram18 : Tree 12 := .close 4 0x2085508282102150
private theorem box30327_13_gram18_checked : box30327_13_gram18.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram17_left = true :=
  Tree.checkToFrom_close_eq box30327_13_gram18_run (by decide +kernel)

private def box30327_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram17_right.bind (run row30327Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30327_13_gram19_run0 : Option (Grid 12) := box30327_13_gram19_run0Rows.map Grid.ofRows
private theorem box30327_13_gram19_run0_eq : (box30327_13_gram17_right.bind (run row30327Orientation.signs 1 0x2150)) = box30327_13_gram19_run0 := by decide +kernel

private theorem box30327_13_gram19_run : box30327_13_gram17_right.bind (run row30327Orientation.signs 1 0x2150) = box30327_13_gram19_run0 :=
  box30327_13_gram19_run0_eq

private def box30327_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram19_run0 0 0 0 8 (73001715535639) false).map Grid.toRows)
private def box30327_13_gram19_left : Option (Grid 12) := box30327_13_gram19_leftRows.map Grid.ofRows
private theorem box30327_13_gram19_left_eq : splitChild? row30327Orientation.signs box30327_13_gram19_run0 0 0 0 8 (73001715535639) false = box30327_13_gram19_left := by decide +kernel

private def box30327_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram19_run0 0 0 0 8 (73001715535639) true).map Grid.toRows)
private def box30327_13_gram19_right : Option (Grid 12) := box30327_13_gram19_rightRows.map Grid.ofRows
private theorem box30327_13_gram19_right_eq : splitChild? row30327Orientation.signs box30327_13_gram19_run0 0 0 0 8 (73001715535639) true = box30327_13_gram19_right := by decide +kernel

private def box30327_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram19_left.bind (run row30327Orientation.signs 2 0x85208210))).map Grid.toRows)
private def box30327_13_gram20_run0 : Option (Grid 12) := box30327_13_gram20_run0Rows.map Grid.ofRows
private theorem box30327_13_gram20_run0_eq : (box30327_13_gram19_left.bind (run row30327Orientation.signs 2 0x85208210)) = box30327_13_gram20_run0 := by decide +kernel

private theorem box30327_13_gram20_run : box30327_13_gram19_left.bind (run row30327Orientation.signs 2 0x85208210) = box30327_13_gram20_run0 :=
  box30327_13_gram20_run0_eq

def box30327_13_gram20 : Tree 12 := .close 2 0x85208210
private theorem box30327_13_gram20_checked : box30327_13_gram20.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram19_left = true :=
  Tree.checkToFrom_close_eq box30327_13_gram20_run (by decide +kernel)

private theorem box30327_13_gram21_run : box30327_13_gram19_right.bind (run row30327Orientation.signs 0 0x0) = box30327_13_gram19_right :=
  run_from_zero row30327Orientation.signs 0 box30327_13_gram19_right

private def box30327_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram19_right 0 0 0 5 (186300274118917) false).map Grid.toRows)
private def box30327_13_gram21_left : Option (Grid 12) := box30327_13_gram21_leftRows.map Grid.ofRows
private theorem box30327_13_gram21_left_eq : splitChild? row30327Orientation.signs box30327_13_gram19_right 0 0 0 5 (186300274118917) false = box30327_13_gram21_left := by decide +kernel

private def box30327_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram19_right 0 0 0 5 (186300274118917) true).map Grid.toRows)
private def box30327_13_gram21_right : Option (Grid 12) := box30327_13_gram21_rightRows.map Grid.ofRows
private theorem box30327_13_gram21_right_eq : splitChild? row30327Orientation.signs box30327_13_gram19_right 0 0 0 5 (186300274118917) true = box30327_13_gram21_right := by decide +kernel

private def box30327_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram21_left.bind (run row30327Orientation.signs 4 0x8052825082102150))).map Grid.toRows)
private def box30327_13_gram22_run0 : Option (Grid 12) := box30327_13_gram22_run0Rows.map Grid.ofRows
private theorem box30327_13_gram22_run0_eq : (box30327_13_gram21_left.bind (run row30327Orientation.signs 4 0x8052825082102150)) = box30327_13_gram22_run0 := by decide +kernel

private theorem box30327_13_gram22_run : box30327_13_gram21_left.bind (run row30327Orientation.signs 4 0x8052825082102150) = box30327_13_gram22_run0 :=
  box30327_13_gram22_run0_eq

def box30327_13_gram22 : Tree 12 := .close 4 0x8052825082102150
private theorem box30327_13_gram22_checked : box30327_13_gram22.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram21_left = true :=
  Tree.checkToFrom_close_eq box30327_13_gram22_run (by decide +kernel)

private theorem box30327_13_gram23_run : box30327_13_gram21_right.bind (run row30327Orientation.signs 0 0x0) = box30327_13_gram21_right :=
  run_from_zero row30327Orientation.signs 0 box30327_13_gram21_right

private def box30327_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram21_right 0 0 0 8 (95661427252294) false).map Grid.toRows)
private def box30327_13_gram23_left : Option (Grid 12) := box30327_13_gram23_leftRows.map Grid.ofRows
private theorem box30327_13_gram23_left_eq : splitChild? row30327Orientation.signs box30327_13_gram21_right 0 0 0 8 (95661427252294) false = box30327_13_gram23_left := by decide +kernel

private def box30327_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram21_right 0 0 0 8 (95661427252294) true).map Grid.toRows)
private def box30327_13_gram23_right : Option (Grid 12) := box30327_13_gram23_rightRows.map Grid.ofRows
private theorem box30327_13_gram23_right_eq : splitChild? row30327Orientation.signs box30327_13_gram21_right 0 0 0 8 (95661427252294) true = box30327_13_gram23_right := by decide +kernel

private def box30327_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram23_left.bind (run row30327Orientation.signs 2 0x82508210))).map Grid.toRows)
private def box30327_13_gram24_run0 : Option (Grid 12) := box30327_13_gram24_run0Rows.map Grid.ofRows
private theorem box30327_13_gram24_run0_eq : (box30327_13_gram23_left.bind (run row30327Orientation.signs 2 0x82508210)) = box30327_13_gram24_run0 := by decide +kernel

private theorem box30327_13_gram24_run : box30327_13_gram23_left.bind (run row30327Orientation.signs 2 0x82508210) = box30327_13_gram24_run0 :=
  box30327_13_gram24_run0_eq

def box30327_13_gram24 : Tree 12 := .close 2 0x82508210
private theorem box30327_13_gram24_checked : box30327_13_gram24.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram23_left = true :=
  Tree.checkToFrom_close_eq box30327_13_gram24_run (by decide +kernel)

private def box30327_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram23_right.bind (run row30327Orientation.signs 32 0x42a664a240a24051421042a664a240a2548240518210421042a664a240a2548240512180421042a664a240a254828152405121808210421042a664a240a254828152405121808210421042a664a240a254828152405121808210421040a254828152405121808210421040a2548281528210421042a640512180a08554828152218082104210))).map Grid.toRows)
private def box30327_13_gram25_run0 : Option (Grid 12) := box30327_13_gram25_run0Rows.map Grid.ofRows
private theorem box30327_13_gram25_run0_eq : (box30327_13_gram23_right.bind (run row30327Orientation.signs 32 0x42a664a240a24051421042a664a240a2548240518210421042a664a240a2548240512180421042a664a240a254828152405121808210421042a664a240a254828152405121808210421042a664a240a254828152405121808210421040a254828152405121808210421040a2548281528210421042a640512180a08554828152218082104210)) = box30327_13_gram25_run0 := by decide +kernel

private def box30327_13_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram25_run0.bind (run row30327Orientation.signs 32 0x42a664a240a24051421042a664a240a2548240518210421042a664a240a2548240512180421042a664a240a254828152405121808210421042a664a240a25482815240512180))).map Grid.toRows)
private def box30327_13_gram25_run32 : Option (Grid 12) := box30327_13_gram25_run32Rows.map Grid.ofRows
private theorem box30327_13_gram25_run32_eq : (box30327_13_gram25_run0.bind (run row30327Orientation.signs 32 0x42a664a240a24051421042a664a240a2548240518210421042a664a240a2548240512180421042a664a240a254828152405121808210421042a664a240a25482815240512180)) = box30327_13_gram25_run32 := by decide +kernel

private def box30327_13_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram25_run32.bind (run row30327Orientation.signs 3 0x42a664a240a2))).map Grid.toRows)
private def box30327_13_gram25_run64 : Option (Grid 12) := box30327_13_gram25_run64Rows.map Grid.ofRows
private theorem box30327_13_gram25_run64_eq : (box30327_13_gram25_run32.bind (run row30327Orientation.signs 3 0x42a664a240a2)) = box30327_13_gram25_run64 := by decide +kernel

private theorem box30327_13_gram25_run : box30327_13_gram23_right.bind (run row30327Orientation.signs 67 0x42a664a240a24051421042a664a240a2548240518210421042a664a240a2548240512180421042a664a240a254828152405121808210421042a664a240a254828152405121808210421042a664a240a254828152405121808210421040a254828152405121808210421040a2548281528210421042a640512180a08554828152218082104210) = box30327_13_gram25_run64 :=
  run_from_eq row30327Orientation.signs 32 35 0x42a664a240a24051421042a664a240a2548240518210421042a664a240a2548240512180421042a664a240a254828152405121808210421042a664a240a254828152405121808210421042a664a240a254828152405121808210421040a254828152405121808210421040a2548281528210421042a640512180a08554828152218082104210 box30327_13_gram25_run0_eq (run_from_eq row30327Orientation.signs 32 3 0x42a664a240a24051421042a664a240a2548240518210421042a664a240a2548240512180421042a664a240a254828152405121808210421042a664a240a25482815240512180 box30327_13_gram25_run32_eq (box30327_13_gram25_run64_eq))

private def box30327_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram25_run64 0 0 0 5 (197630129977245) false).map Grid.toRows)
private def box30327_13_gram25_left : Option (Grid 12) := box30327_13_gram25_leftRows.map Grid.ofRows
private theorem box30327_13_gram25_left_eq : splitChild? row30327Orientation.signs box30327_13_gram25_run64 0 0 0 5 (197630129977245) false = box30327_13_gram25_left := by decide +kernel

private def box30327_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram25_run64 0 0 0 5 (197630129977245) true).map Grid.toRows)
private def box30327_13_gram25_right : Option (Grid 12) := box30327_13_gram25_rightRows.map Grid.ofRows
private theorem box30327_13_gram25_right_eq : splitChild? row30327Orientation.signs box30327_13_gram25_run64 0 0 0 5 (197630129977245) true = box30327_13_gram25_right := by decide +kernel

private def box30327_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram25_left.bind (run row30327Orientation.signs 2 0x52808250))).map Grid.toRows)
private def box30327_13_gram26_run0 : Option (Grid 12) := box30327_13_gram26_run0Rows.map Grid.ofRows
private theorem box30327_13_gram26_run0_eq : (box30327_13_gram25_left.bind (run row30327Orientation.signs 2 0x52808250)) = box30327_13_gram26_run0 := by decide +kernel

private theorem box30327_13_gram26_run : box30327_13_gram25_left.bind (run row30327Orientation.signs 2 0x52808250) = box30327_13_gram26_run0 :=
  box30327_13_gram26_run0_eq

def box30327_13_gram26 : Tree 12 := .close 2 0x52808250
private theorem box30327_13_gram26_checked : box30327_13_gram26.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram25_left = true :=
  Tree.checkToFrom_close_eq box30327_13_gram26_run (by decide +kernel)

private def box30327_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram25_right.bind (run row30327Orientation.signs 25 0x50415420421042a621a5a15464a2a48254824082805240514280825054108210421042a664a240a242514051815021505410))).map Grid.toRows)
private def box30327_13_gram27_run0 : Option (Grid 12) := box30327_13_gram27_run0Rows.map Grid.ofRows
private theorem box30327_13_gram27_run0_eq : (box30327_13_gram25_right.bind (run row30327Orientation.signs 25 0x50415420421042a621a5a15464a2a48254824082805240514280825054108210421042a664a240a242514051815021505410)) = box30327_13_gram27_run0 := by decide +kernel

private theorem box30327_13_gram27_run : box30327_13_gram25_right.bind (run row30327Orientation.signs 25 0x50415420421042a621a5a15464a2a48254824082805240514280825054108210421042a664a240a242514051815021505410) = box30327_13_gram27_run0 :=
  box30327_13_gram27_run0_eq

def box30327_13_gram27 : Tree 12 := .close 25 0x50415420421042a621a5a15464a2a48254824082805240514280825054108210421042a664a240a242514051815021505410
private theorem box30327_13_gram27_checked : box30327_13_gram27.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram25_right = true :=
  Tree.checkToFrom_close_eq box30327_13_gram27_run (by decide +kernel)

def box30327_13_gram25 : Tree 12 := .split 67 0x42a664a240a24051421042a664a240a2548240518210421042a664a240a2548240512180421042a664a240a254828152405121808210421042a664a240a254828152405121808210421042a664a240a254828152405121808210421040a254828152405121808210421040a2548281528210421042a640512180a08554828152218082104210 0 5 (197630129977245) box30327_13_gram26 box30327_13_gram27
private theorem box30327_13_gram25_checked : box30327_13_gram25.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram23_right = true :=
  Tree.checkToFrom_split_eq box30327_13_gram25_run box30327_13_gram25_left_eq box30327_13_gram25_right_eq box30327_13_gram26_checked box30327_13_gram27_checked

def box30327_13_gram23 : Tree 12 := .split 0 0x0 0 8 (95661427252294) box30327_13_gram24 box30327_13_gram25
private theorem box30327_13_gram23_checked : box30327_13_gram23.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram21_right = true :=
  Tree.checkToFrom_split_eq box30327_13_gram23_run box30327_13_gram23_left_eq box30327_13_gram23_right_eq box30327_13_gram24_checked box30327_13_gram25_checked

def box30327_13_gram21 : Tree 12 := .split 0 0x0 0 5 (186300274118917) box30327_13_gram22 box30327_13_gram23
private theorem box30327_13_gram21_checked : box30327_13_gram21.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram19_right = true :=
  Tree.checkToFrom_split_eq box30327_13_gram21_run box30327_13_gram21_left_eq box30327_13_gram21_right_eq box30327_13_gram22_checked box30327_13_gram23_checked

def box30327_13_gram19 : Tree 12 := .split 1 0x2150 0 8 (73001715535639) box30327_13_gram20 box30327_13_gram21
private theorem box30327_13_gram19_checked : box30327_13_gram19.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram17_right = true :=
  Tree.checkToFrom_split_eq box30327_13_gram19_run box30327_13_gram19_left_eq box30327_13_gram19_right_eq box30327_13_gram20_checked box30327_13_gram21_checked

def box30327_13_gram17 : Tree 12 := .split 0 0x0 0 5 (163640562402261) box30327_13_gram18 box30327_13_gram19
theorem box30327_13_gram17_checked : box30327_13_gram17.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box30327_13_gram17_run box30327_13_gram17_left_eq box30327_13_gram17_right_eq box30327_13_gram18_checked box30327_13_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
