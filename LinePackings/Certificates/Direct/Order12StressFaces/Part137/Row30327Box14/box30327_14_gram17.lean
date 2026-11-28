module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box14.Bounds

/-! # Gram checks for row 30327 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30327_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram16_left.bind (run row30327Orientation.signs 1 0x8210))).map Grid.toRows)
private def box30327_14_gram17_run0 : Option (Grid 12) := box30327_14_gram17_run0Rows.map Grid.ofRows
private theorem box30327_14_gram17_run0_eq : (box30327_14_gram16_left.bind (run row30327Orientation.signs 1 0x8210)) = box30327_14_gram17_run0 := by decide +kernel

private theorem box30327_14_gram17_run : box30327_14_gram16_left.bind (run row30327Orientation.signs 1 0x8210) = box30327_14_gram17_run0 :=
  box30327_14_gram17_run0_eq

private def box30327_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram17_run0 0 0 0 5 (164191656871557) false).map Grid.toRows)
private def box30327_14_gram17_left : Option (Grid 12) := box30327_14_gram17_leftRows.map Grid.ofRows
private theorem box30327_14_gram17_left_eq : splitChild? row30327Orientation.signs box30327_14_gram17_run0 0 0 0 5 (164191656871557) false = box30327_14_gram17_left := by decide +kernel

private def box30327_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram17_run0 0 0 0 5 (164191656871557) true).map Grid.toRows)
private def box30327_14_gram17_right : Option (Grid 12) := box30327_14_gram17_rightRows.map Grid.ofRows
private theorem box30327_14_gram17_right_eq : splitChild? row30327Orientation.signs box30327_14_gram17_run0 0 0 0 5 (164191656871557) true = box30327_14_gram17_right := by decide +kernel

private def box30327_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram17_left.bind (run row30327Orientation.signs 4 0x5082821080522150))).map Grid.toRows)
private def box30327_14_gram18_run0 : Option (Grid 12) := box30327_14_gram18_run0Rows.map Grid.ofRows
private theorem box30327_14_gram18_run0_eq : (box30327_14_gram17_left.bind (run row30327Orientation.signs 4 0x5082821080522150)) = box30327_14_gram18_run0 := by decide +kernel

private theorem box30327_14_gram18_run : box30327_14_gram17_left.bind (run row30327Orientation.signs 4 0x5082821080522150) = box30327_14_gram18_run0 :=
  box30327_14_gram18_run0_eq

def box30327_14_gram18 : Tree 12 := .close 4 0x5082821080522150
private theorem box30327_14_gram18_checked : box30327_14_gram18.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram17_left = true :=
  Tree.checkToFrom_close_eq box30327_14_gram18_run (by decide +kernel)

private def box30327_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram17_right.bind (run row30327Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30327_14_gram19_run0 : Option (Grid 12) := box30327_14_gram19_run0Rows.map Grid.ofRows
private theorem box30327_14_gram19_run0_eq : (box30327_14_gram17_right.bind (run row30327Orientation.signs 1 0x2150)) = box30327_14_gram19_run0 := by decide +kernel

private theorem box30327_14_gram19_run : box30327_14_gram17_right.bind (run row30327Orientation.signs 1 0x2150) = box30327_14_gram19_run0 :=
  box30327_14_gram19_run0_eq

private def box30327_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram19_run0 0 0 0 8 (73916127129659) false).map Grid.toRows)
private def box30327_14_gram19_left : Option (Grid 12) := box30327_14_gram19_leftRows.map Grid.ofRows
private theorem box30327_14_gram19_left_eq : splitChild? row30327Orientation.signs box30327_14_gram19_run0 0 0 0 8 (73916127129659) false = box30327_14_gram19_left := by decide +kernel

private def box30327_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram19_run0 0 0 0 8 (73916127129659) true).map Grid.toRows)
private def box30327_14_gram19_right : Option (Grid 12) := box30327_14_gram19_rightRows.map Grid.ofRows
private theorem box30327_14_gram19_right_eq : splitChild? row30327Orientation.signs box30327_14_gram19_run0 0 0 0 8 (73916127129659) true = box30327_14_gram19_right := by decide +kernel

private def box30327_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram19_left.bind (run row30327Orientation.signs 2 0x85208210))).map Grid.toRows)
private def box30327_14_gram20_run0 : Option (Grid 12) := box30327_14_gram20_run0Rows.map Grid.ofRows
private theorem box30327_14_gram20_run0_eq : (box30327_14_gram19_left.bind (run row30327Orientation.signs 2 0x85208210)) = box30327_14_gram20_run0 := by decide +kernel

private theorem box30327_14_gram20_run : box30327_14_gram19_left.bind (run row30327Orientation.signs 2 0x85208210) = box30327_14_gram20_run0 :=
  box30327_14_gram20_run0_eq

def box30327_14_gram20 : Tree 12 := .close 2 0x85208210
private theorem box30327_14_gram20_checked : box30327_14_gram20.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram19_left = true :=
  Tree.checkToFrom_close_eq box30327_14_gram20_run (by decide +kernel)

private theorem box30327_14_gram21_run : box30327_14_gram19_right.bind (run row30327Orientation.signs 0 0x0) = box30327_14_gram19_right :=
  run_from_zero row30327Orientation.signs 0 box30327_14_gram19_right

private def box30327_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram19_right 0 0 0 5 (186760539307031) false).map Grid.toRows)
private def box30327_14_gram21_left : Option (Grid 12) := box30327_14_gram21_leftRows.map Grid.ofRows
private theorem box30327_14_gram21_left_eq : splitChild? row30327Orientation.signs box30327_14_gram19_right 0 0 0 5 (186760539307031) false = box30327_14_gram21_left := by decide +kernel

private def box30327_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram19_right 0 0 0 5 (186760539307031) true).map Grid.toRows)
private def box30327_14_gram21_right : Option (Grid 12) := box30327_14_gram21_rightRows.map Grid.ofRows
private theorem box30327_14_gram21_right_eq : splitChild? row30327Orientation.signs box30327_14_gram19_right 0 0 0 5 (186760539307031) true = box30327_14_gram21_right := by decide +kernel

private def box30327_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram21_left.bind (run row30327Orientation.signs 4 0x8052825082102150))).map Grid.toRows)
private def box30327_14_gram22_run0 : Option (Grid 12) := box30327_14_gram22_run0Rows.map Grid.ofRows
private theorem box30327_14_gram22_run0_eq : (box30327_14_gram21_left.bind (run row30327Orientation.signs 4 0x8052825082102150)) = box30327_14_gram22_run0 := by decide +kernel

private theorem box30327_14_gram22_run : box30327_14_gram21_left.bind (run row30327Orientation.signs 4 0x8052825082102150) = box30327_14_gram22_run0 :=
  box30327_14_gram22_run0_eq

def box30327_14_gram22 : Tree 12 := .close 4 0x8052825082102150
private theorem box30327_14_gram22_checked : box30327_14_gram22.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram21_left = true :=
  Tree.checkToFrom_close_eq box30327_14_gram22_run (by decide +kernel)

private theorem box30327_14_gram23_run : box30327_14_gram21_right.bind (run row30327Orientation.signs 0 0x0) = box30327_14_gram21_right :=
  run_from_zero row30327Orientation.signs 0 box30327_14_gram21_right

private def box30327_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram21_right 0 0 0 8 (96485009565133) false).map Grid.toRows)
private def box30327_14_gram23_left : Option (Grid 12) := box30327_14_gram23_leftRows.map Grid.ofRows
private theorem box30327_14_gram23_left_eq : splitChild? row30327Orientation.signs box30327_14_gram21_right 0 0 0 8 (96485009565133) false = box30327_14_gram23_left := by decide +kernel

private def box30327_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram21_right 0 0 0 8 (96485009565133) true).map Grid.toRows)
private def box30327_14_gram23_right : Option (Grid 12) := box30327_14_gram23_rightRows.map Grid.ofRows
private theorem box30327_14_gram23_right_eq : splitChild? row30327Orientation.signs box30327_14_gram21_right 0 0 0 8 (96485009565133) true = box30327_14_gram23_right := by decide +kernel

private def box30327_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram23_left.bind (run row30327Orientation.signs 3 0x528082508210))).map Grid.toRows)
private def box30327_14_gram24_run0 : Option (Grid 12) := box30327_14_gram24_run0Rows.map Grid.ofRows
private theorem box30327_14_gram24_run0_eq : (box30327_14_gram23_left.bind (run row30327Orientation.signs 3 0x528082508210)) = box30327_14_gram24_run0 := by decide +kernel

private theorem box30327_14_gram24_run : box30327_14_gram23_left.bind (run row30327Orientation.signs 3 0x528082508210) = box30327_14_gram24_run0 :=
  box30327_14_gram24_run0_eq

def box30327_14_gram24 : Tree 12 := .close 3 0x528082508210
private theorem box30327_14_gram24_checked : box30327_14_gram24.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram23_left = true :=
  Tree.checkToFrom_close_eq box30327_14_gram24_run (by decide +kernel)

private def box30327_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram23_right.bind (run row30327Orientation.signs 3 0x815221808210))).map Grid.toRows)
private def box30327_14_gram25_run0 : Option (Grid 12) := box30327_14_gram25_run0Rows.map Grid.ofRows
private theorem box30327_14_gram25_run0_eq : (box30327_14_gram23_right.bind (run row30327Orientation.signs 3 0x815221808210)) = box30327_14_gram25_run0 := by decide +kernel

private theorem box30327_14_gram25_run : box30327_14_gram23_right.bind (run row30327Orientation.signs 3 0x815221808210) = box30327_14_gram25_run0 :=
  box30327_14_gram25_run0_eq

private def box30327_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram25_run0 0 0 0 5 (198044980524768) false).map Grid.toRows)
private def box30327_14_gram25_left : Option (Grid 12) := box30327_14_gram25_leftRows.map Grid.ofRows
private theorem box30327_14_gram25_left_eq : splitChild? row30327Orientation.signs box30327_14_gram25_run0 0 0 0 5 (198044980524768) false = box30327_14_gram25_left := by decide +kernel

private def box30327_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram25_run0 0 0 0 5 (198044980524768) true).map Grid.toRows)
private def box30327_14_gram25_right : Option (Grid 12) := box30327_14_gram25_rightRows.map Grid.ofRows
private theorem box30327_14_gram25_right_eq : splitChild? row30327Orientation.signs box30327_14_gram25_run0 0 0 0 5 (198044980524768) true = box30327_14_gram25_right := by decide +kernel

private def box30327_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram25_left.bind (run row30327Orientation.signs 3 0x528082508210))).map Grid.toRows)
private def box30327_14_gram26_run0 : Option (Grid 12) := box30327_14_gram26_run0Rows.map Grid.ofRows
private theorem box30327_14_gram26_run0_eq : (box30327_14_gram25_left.bind (run row30327Orientation.signs 3 0x528082508210)) = box30327_14_gram26_run0 := by decide +kernel

private theorem box30327_14_gram26_run : box30327_14_gram25_left.bind (run row30327Orientation.signs 3 0x528082508210) = box30327_14_gram26_run0 :=
  box30327_14_gram26_run0_eq

def box30327_14_gram26 : Tree 12 := .close 3 0x528082508210
private theorem box30327_14_gram26_checked : box30327_14_gram26.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram25_left = true :=
  Tree.checkToFrom_close_eq box30327_14_gram26_run (by decide +kernel)

private def box30327_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram25_right.bind (run row30327Orientation.signs 32 0x5041542042a640a6a48564a260a2a052405154104210a2b5b28540a2b251a051405154108210421042a6b1a5a185a085408564a2a15281524251405181502150))).map Grid.toRows)
private def box30327_14_gram27_run0 : Option (Grid 12) := box30327_14_gram27_run0Rows.map Grid.ofRows
private theorem box30327_14_gram27_run0_eq : (box30327_14_gram25_right.bind (run row30327Orientation.signs 32 0x5041542042a640a6a48564a260a2a052405154104210a2b5b28540a2b251a051405154108210421042a6b1a5a185a085408564a2a15281524251405181502150)) = box30327_14_gram27_run0 := by decide +kernel

private theorem box30327_14_gram27_run : box30327_14_gram25_right.bind (run row30327Orientation.signs 32 0x5041542042a640a6a48564a260a2a052405154104210a2b5b28540a2b251a051405154108210421042a6b1a5a185a085408564a2a15281524251405181502150) = box30327_14_gram27_run0 :=
  box30327_14_gram27_run0_eq

def box30327_14_gram27 : Tree 12 := .close 32 0x5041542042a640a6a48564a260a2a052405154104210a2b5b28540a2b251a051405154108210421042a6b1a5a185a085408564a2a15281524251405181502150
private theorem box30327_14_gram27_checked : box30327_14_gram27.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box30327_14_gram27_run (by decide +kernel)

def box30327_14_gram25 : Tree 12 := .split 3 0x815221808210 0 5 (198044980524768) box30327_14_gram26 box30327_14_gram27
private theorem box30327_14_gram25_checked : box30327_14_gram25.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram23_right = true :=
  Tree.checkToFrom_split_eq box30327_14_gram25_run box30327_14_gram25_left_eq box30327_14_gram25_right_eq box30327_14_gram26_checked box30327_14_gram27_checked

def box30327_14_gram23 : Tree 12 := .split 0 0x0 0 8 (96485009565133) box30327_14_gram24 box30327_14_gram25
private theorem box30327_14_gram23_checked : box30327_14_gram23.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram21_right = true :=
  Tree.checkToFrom_split_eq box30327_14_gram23_run box30327_14_gram23_left_eq box30327_14_gram23_right_eq box30327_14_gram24_checked box30327_14_gram25_checked

def box30327_14_gram21 : Tree 12 := .split 0 0x0 0 5 (186760539307031) box30327_14_gram22 box30327_14_gram23
private theorem box30327_14_gram21_checked : box30327_14_gram21.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram19_right = true :=
  Tree.checkToFrom_split_eq box30327_14_gram21_run box30327_14_gram21_left_eq box30327_14_gram21_right_eq box30327_14_gram22_checked box30327_14_gram23_checked

def box30327_14_gram19 : Tree 12 := .split 1 0x2150 0 8 (73916127129659) box30327_14_gram20 box30327_14_gram21
private theorem box30327_14_gram19_checked : box30327_14_gram19.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram17_right = true :=
  Tree.checkToFrom_split_eq box30327_14_gram19_run box30327_14_gram19_left_eq box30327_14_gram19_right_eq box30327_14_gram20_checked box30327_14_gram21_checked

def box30327_14_gram17 : Tree 12 := .split 1 0x8210 0 5 (164191656871557) box30327_14_gram18 box30327_14_gram19
theorem box30327_14_gram17_checked : box30327_14_gram17.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram16_left = true :=
  Tree.checkToFrom_split_eq box30327_14_gram17_run box30327_14_gram17_left_eq box30327_14_gram17_right_eq box30327_14_gram18_checked box30327_14_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
