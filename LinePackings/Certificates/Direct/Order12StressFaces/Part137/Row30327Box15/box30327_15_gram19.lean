module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box15.Bounds

/-! # Gram checks for row 30327 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30327_15_gram19_run : box30327_15_gram18_left.bind (run row30327Orientation.signs 0 0x0) = box30327_15_gram18_left :=
  run_from_zero row30327Orientation.signs 0 box30327_15_gram18_left

private def box30327_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram18_left 0 0 0 5 (164743236225479) false).map Grid.toRows)
private def box30327_15_gram19_left : Option (Grid 12) := box30327_15_gram19_leftRows.map Grid.ofRows
private theorem box30327_15_gram19_left_eq : splitChild? row30327Orientation.signs box30327_15_gram18_left 0 0 0 5 (164743236225479) false = box30327_15_gram19_left := by decide +kernel

private def box30327_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram18_left 0 0 0 5 (164743236225479) true).map Grid.toRows)
private def box30327_15_gram19_right : Option (Grid 12) := box30327_15_gram19_rightRows.map Grid.ofRows
private theorem box30327_15_gram19_right_eq : splitChild? row30327Orientation.signs box30327_15_gram18_left 0 0 0 5 (164743236225479) true = box30327_15_gram19_right := by decide +kernel

private def box30327_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram19_left.bind (run row30327Orientation.signs 5 0x20855082805282102150))).map Grid.toRows)
private def box30327_15_gram20_run0 : Option (Grid 12) := box30327_15_gram20_run0Rows.map Grid.ofRows
private theorem box30327_15_gram20_run0_eq : (box30327_15_gram19_left.bind (run row30327Orientation.signs 5 0x20855082805282102150)) = box30327_15_gram20_run0 := by decide +kernel

private theorem box30327_15_gram20_run : box30327_15_gram19_left.bind (run row30327Orientation.signs 5 0x20855082805282102150) = box30327_15_gram20_run0 :=
  box30327_15_gram20_run0_eq

def box30327_15_gram20 : Tree 12 := .close 5 0x20855082805282102150
private theorem box30327_15_gram20_checked : box30327_15_gram20.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram19_left = true :=
  Tree.checkToFrom_close_eq box30327_15_gram20_run (by decide +kernel)

private def box30327_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram19_right.bind (run row30327Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30327_15_gram21_run0 : Option (Grid 12) := box30327_15_gram21_run0Rows.map Grid.ofRows
private theorem box30327_15_gram21_run0_eq : (box30327_15_gram19_right.bind (run row30327Orientation.signs 1 0x2150)) = box30327_15_gram21_run0 := by decide +kernel

private theorem box30327_15_gram21_run : box30327_15_gram19_right.bind (run row30327Orientation.signs 1 0x2150) = box30327_15_gram21_run0 :=
  box30327_15_gram21_run0_eq

private def box30327_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram21_run0 0 0 0 8 (74831993377561) false).map Grid.toRows)
private def box30327_15_gram21_left : Option (Grid 12) := box30327_15_gram21_leftRows.map Grid.ofRows
private theorem box30327_15_gram21_left_eq : splitChild? row30327Orientation.signs box30327_15_gram21_run0 0 0 0 8 (74831993377561) false = box30327_15_gram21_left := by decide +kernel

private def box30327_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram21_run0 0 0 0 8 (74831993377561) true).map Grid.toRows)
private def box30327_15_gram21_right : Option (Grid 12) := box30327_15_gram21_rightRows.map Grid.ofRows
private theorem box30327_15_gram21_right_eq : splitChild? row30327Orientation.signs box30327_15_gram21_run0 0 0 0 8 (74831993377561) true = box30327_15_gram21_right := by decide +kernel

private def box30327_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram21_left.bind (run row30327Orientation.signs 2 0x85208210))).map Grid.toRows)
private def box30327_15_gram22_run0 : Option (Grid 12) := box30327_15_gram22_run0Rows.map Grid.ofRows
private theorem box30327_15_gram22_run0_eq : (box30327_15_gram21_left.bind (run row30327Orientation.signs 2 0x85208210)) = box30327_15_gram22_run0 := by decide +kernel

private theorem box30327_15_gram22_run : box30327_15_gram21_left.bind (run row30327Orientation.signs 2 0x85208210) = box30327_15_gram22_run0 :=
  box30327_15_gram22_run0_eq

def box30327_15_gram22 : Tree 12 := .close 2 0x85208210
private theorem box30327_15_gram22_checked : box30327_15_gram22.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram21_left = true :=
  Tree.checkToFrom_close_eq box30327_15_gram22_run (by decide +kernel)

private theorem box30327_15_gram23_run : box30327_15_gram21_right.bind (run row30327Orientation.signs 0 0x0) = box30327_15_gram21_right :=
  run_from_zero row30327Orientation.signs 0 box30327_15_gram21_right

private def box30327_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram21_right 0 0 0 5 (187221046937459) false).map Grid.toRows)
private def box30327_15_gram23_left : Option (Grid 12) := box30327_15_gram23_leftRows.map Grid.ofRows
private theorem box30327_15_gram23_left_eq : splitChild? row30327Orientation.signs box30327_15_gram21_right 0 0 0 5 (187221046937459) false = box30327_15_gram23_left := by decide +kernel

private def box30327_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram21_right 0 0 0 5 (187221046937459) true).map Grid.toRows)
private def box30327_15_gram23_right : Option (Grid 12) := box30327_15_gram23_rightRows.map Grid.ofRows
private theorem box30327_15_gram23_right_eq : splitChild? row30327Orientation.signs box30327_15_gram21_right 0 0 0 5 (187221046937459) true = box30327_15_gram23_right := by decide +kernel

private def box30327_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram23_left.bind (run row30327Orientation.signs 4 0x8052825082102150))).map Grid.toRows)
private def box30327_15_gram24_run0 : Option (Grid 12) := box30327_15_gram24_run0Rows.map Grid.ofRows
private theorem box30327_15_gram24_run0_eq : (box30327_15_gram23_left.bind (run row30327Orientation.signs 4 0x8052825082102150)) = box30327_15_gram24_run0 := by decide +kernel

private theorem box30327_15_gram24_run : box30327_15_gram23_left.bind (run row30327Orientation.signs 4 0x8052825082102150) = box30327_15_gram24_run0 :=
  box30327_15_gram24_run0_eq

def box30327_15_gram24 : Tree 12 := .close 4 0x8052825082102150
private theorem box30327_15_gram24_checked : box30327_15_gram24.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram23_left = true :=
  Tree.checkToFrom_close_eq box30327_15_gram24_run (by decide +kernel)

private theorem box30327_15_gram25_run : box30327_15_gram23_right.bind (run row30327Orientation.signs 0 0x0) = box30327_15_gram23_right :=
  run_from_zero row30327Orientation.signs 0 box30327_15_gram23_right

private def box30327_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram23_right 0 0 0 8 (97309804089540) false).map Grid.toRows)
private def box30327_15_gram25_left : Option (Grid 12) := box30327_15_gram25_leftRows.map Grid.ofRows
private theorem box30327_15_gram25_left_eq : splitChild? row30327Orientation.signs box30327_15_gram23_right 0 0 0 8 (97309804089540) false = box30327_15_gram25_left := by decide +kernel

private def box30327_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram23_right 0 0 0 8 (97309804089540) true).map Grid.toRows)
private def box30327_15_gram25_right : Option (Grid 12) := box30327_15_gram25_rightRows.map Grid.ofRows
private theorem box30327_15_gram25_right_eq : splitChild? row30327Orientation.signs box30327_15_gram23_right 0 0 0 8 (97309804089540) true = box30327_15_gram25_right := by decide +kernel

private def box30327_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram25_left.bind (run row30327Orientation.signs 3 0x528082508210))).map Grid.toRows)
private def box30327_15_gram26_run0 : Option (Grid 12) := box30327_15_gram26_run0Rows.map Grid.ofRows
private theorem box30327_15_gram26_run0_eq : (box30327_15_gram25_left.bind (run row30327Orientation.signs 3 0x528082508210)) = box30327_15_gram26_run0 := by decide +kernel

private theorem box30327_15_gram26_run : box30327_15_gram25_left.bind (run row30327Orientation.signs 3 0x528082508210) = box30327_15_gram26_run0 :=
  box30327_15_gram26_run0_eq

def box30327_15_gram26 : Tree 12 := .close 3 0x528082508210
private theorem box30327_15_gram26_checked : box30327_15_gram26.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram25_left = true :=
  Tree.checkToFrom_close_eq box30327_15_gram26_run (by decide +kernel)

private def box30327_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram25_right.bind (run row30327Orientation.signs 24 0x42a640515482821042104051218064a25482815221808210421042a68152405121805482815242104085405121808210))).map Grid.toRows)
private def box30327_15_gram27_run0 : Option (Grid 12) := box30327_15_gram27_run0Rows.map Grid.ofRows
private theorem box30327_15_gram27_run0_eq : (box30327_15_gram25_right.bind (run row30327Orientation.signs 24 0x42a640515482821042104051218064a25482815221808210421042a68152405121805482815242104085405121808210)) = box30327_15_gram27_run0 := by decide +kernel

private theorem box30327_15_gram27_run : box30327_15_gram25_right.bind (run row30327Orientation.signs 24 0x42a640515482821042104051218064a25482815221808210421042a68152405121805482815242104085405121808210) = box30327_15_gram27_run0 :=
  box30327_15_gram27_run0_eq

private def box30327_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram27_run0 0 0 0 5 (198459952293449) false).map Grid.toRows)
private def box30327_15_gram27_left : Option (Grid 12) := box30327_15_gram27_leftRows.map Grid.ofRows
private theorem box30327_15_gram27_left_eq : splitChild? row30327Orientation.signs box30327_15_gram27_run0 0 0 0 5 (198459952293449) false = box30327_15_gram27_left := by decide +kernel

private def box30327_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram27_run0 0 0 0 5 (198459952293449) true).map Grid.toRows)
private def box30327_15_gram27_right : Option (Grid 12) := box30327_15_gram27_rightRows.map Grid.ofRows
private theorem box30327_15_gram27_right_eq : splitChild? row30327Orientation.signs box30327_15_gram27_run0 0 0 0 5 (198459952293449) true = box30327_15_gram27_right := by decide +kernel

private def box30327_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram27_left.bind (run row30327Orientation.signs 2 0x52808250))).map Grid.toRows)
private def box30327_15_gram28_run0 : Option (Grid 12) := box30327_15_gram28_run0Rows.map Grid.ofRows
private theorem box30327_15_gram28_run0_eq : (box30327_15_gram27_left.bind (run row30327Orientation.signs 2 0x52808250)) = box30327_15_gram28_run0 := by decide +kernel

private theorem box30327_15_gram28_run : box30327_15_gram27_left.bind (run row30327Orientation.signs 2 0x52808250) = box30327_15_gram28_run0 :=
  box30327_15_gram28_run0_eq

def box30327_15_gram28 : Tree 12 := .close 2 0x52808250
private theorem box30327_15_gram28_checked : box30327_15_gram28.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram27_left = true :=
  Tree.checkToFrom_close_eq box30327_15_gram28_run (by decide +kernel)

private def box30327_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram27_right.bind (run row30327Orientation.signs 32 0x5041542042a640a6a48564a260a25482a05140515410421042a6a2b582b521a5b2858254a15464a240a25482b251a051405154108210421042a6b1a5a0854085a15464a2a15281524251405154802150))).map Grid.toRows)
private def box30327_15_gram29_run0 : Option (Grid 12) := box30327_15_gram29_run0Rows.map Grid.ofRows
private theorem box30327_15_gram29_run0_eq : (box30327_15_gram27_right.bind (run row30327Orientation.signs 32 0x5041542042a640a6a48564a260a25482a05140515410421042a6a2b582b521a5b2858254a15464a240a25482b251a051405154108210421042a6b1a5a0854085a15464a2a15281524251405154802150)) = box30327_15_gram29_run0 := by decide +kernel

private def box30327_15_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram29_run0.bind (run row30327Orientation.signs 8 0x5041542042a640a6a48564a260a25482))).map Grid.toRows)
private def box30327_15_gram29_run32 : Option (Grid 12) := box30327_15_gram29_run32Rows.map Grid.ofRows
private theorem box30327_15_gram29_run32_eq : (box30327_15_gram29_run0.bind (run row30327Orientation.signs 8 0x5041542042a640a6a48564a260a25482)) = box30327_15_gram29_run32 := by decide +kernel

private theorem box30327_15_gram29_run : box30327_15_gram27_right.bind (run row30327Orientation.signs 40 0x5041542042a640a6a48564a260a25482a05140515410421042a6a2b582b521a5b2858254a15464a240a25482b251a051405154108210421042a6b1a5a0854085a15464a2a15281524251405154802150) = box30327_15_gram29_run32 :=
  run_from_eq row30327Orientation.signs 32 8 0x5041542042a640a6a48564a260a25482a05140515410421042a6a2b582b521a5b2858254a15464a240a25482b251a051405154108210421042a6b1a5a0854085a15464a2a15281524251405154802150 box30327_15_gram29_run0_eq (box30327_15_gram29_run32_eq)

def box30327_15_gram29 : Tree 12 := .close 40 0x5041542042a640a6a48564a260a25482a05140515410421042a6a2b582b521a5b2858254a15464a240a25482b251a051405154108210421042a6b1a5a0854085a15464a2a15281524251405154802150
private theorem box30327_15_gram29_checked : box30327_15_gram29.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram27_right = true :=
  Tree.checkToFrom_close_eq box30327_15_gram29_run (by decide +kernel)

def box30327_15_gram27 : Tree 12 := .split 24 0x42a640515482821042104051218064a25482815221808210421042a68152405121805482815242104085405121808210 0 5 (198459952293449) box30327_15_gram28 box30327_15_gram29
private theorem box30327_15_gram27_checked : box30327_15_gram27.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram25_right = true :=
  Tree.checkToFrom_split_eq box30327_15_gram27_run box30327_15_gram27_left_eq box30327_15_gram27_right_eq box30327_15_gram28_checked box30327_15_gram29_checked

def box30327_15_gram25 : Tree 12 := .split 0 0x0 0 8 (97309804089540) box30327_15_gram26 box30327_15_gram27
private theorem box30327_15_gram25_checked : box30327_15_gram25.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram23_right = true :=
  Tree.checkToFrom_split_eq box30327_15_gram25_run box30327_15_gram25_left_eq box30327_15_gram25_right_eq box30327_15_gram26_checked box30327_15_gram27_checked

def box30327_15_gram23 : Tree 12 := .split 0 0x0 0 5 (187221046937459) box30327_15_gram24 box30327_15_gram25
private theorem box30327_15_gram23_checked : box30327_15_gram23.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram21_right = true :=
  Tree.checkToFrom_split_eq box30327_15_gram23_run box30327_15_gram23_left_eq box30327_15_gram23_right_eq box30327_15_gram24_checked box30327_15_gram25_checked

def box30327_15_gram21 : Tree 12 := .split 1 0x2150 0 8 (74831993377561) box30327_15_gram22 box30327_15_gram23
private theorem box30327_15_gram21_checked : box30327_15_gram21.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram19_right = true :=
  Tree.checkToFrom_split_eq box30327_15_gram21_run box30327_15_gram21_left_eq box30327_15_gram21_right_eq box30327_15_gram22_checked box30327_15_gram23_checked

def box30327_15_gram19 : Tree 12 := .split 0 0x0 0 5 (164743236225479) box30327_15_gram20 box30327_15_gram21
theorem box30327_15_gram19_checked : box30327_15_gram19.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram18_left = true :=
  Tree.checkToFrom_split_eq box30327_15_gram19_run box30327_15_gram19_left_eq box30327_15_gram19_right_eq box30327_15_gram20_checked box30327_15_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
