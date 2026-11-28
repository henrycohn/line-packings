module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.Bounds

/-! # Gram checks for row 19941 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_26_gram462_run : box19941_26_gram426_right.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram426_right :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram426_right

private def box19941_26_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram426_right 0 0 3 11 (-80061055821146) false).map Grid.toRows)
private def box19941_26_gram462_left : Option (Grid 12) := box19941_26_gram462_leftRows.map Grid.ofRows
private theorem box19941_26_gram462_left_eq : splitChild? row19941Orientation.signs box19941_26_gram426_right 0 0 3 11 (-80061055821146) false = box19941_26_gram462_left := by decide +kernel

private def box19941_26_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram426_right 0 0 3 11 (-80061055821146) true).map Grid.toRows)
private def box19941_26_gram462_right : Option (Grid 12) := box19941_26_gram462_rightRows.map Grid.ofRows
private theorem box19941_26_gram462_right_eq : splitChild? row19941Orientation.signs box19941_26_gram426_right 0 0 3 11 (-80061055821146) true = box19941_26_gram462_right := by decide +kernel

private def box19941_26_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram462_left.bind (run row19941Orientation.signs 2 0x74bab731))).map Grid.toRows)
private def box19941_26_gram463_run0 : Option (Grid 12) := box19941_26_gram463_run0Rows.map Grid.ofRows
private theorem box19941_26_gram463_run0_eq : (box19941_26_gram462_left.bind (run row19941Orientation.signs 2 0x74bab731)) = box19941_26_gram463_run0 := by decide +kernel

private theorem box19941_26_gram463_run : box19941_26_gram462_left.bind (run row19941Orientation.signs 2 0x74bab731) = box19941_26_gram463_run0 :=
  box19941_26_gram463_run0_eq

private def box19941_26_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram463_run0 0 0 4 11 (163502023937161) false).map Grid.toRows)
private def box19941_26_gram463_left : Option (Grid 12) := box19941_26_gram463_leftRows.map Grid.ofRows
private theorem box19941_26_gram463_left_eq : splitChild? row19941Orientation.signs box19941_26_gram463_run0 0 0 4 11 (163502023937161) false = box19941_26_gram463_left := by decide +kernel

private def box19941_26_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram463_run0 0 0 4 11 (163502023937161) true).map Grid.toRows)
private def box19941_26_gram463_right : Option (Grid 12) := box19941_26_gram463_rightRows.map Grid.ofRows
private theorem box19941_26_gram463_right_eq : splitChild? row19941Orientation.signs box19941_26_gram463_run0 0 0 4 11 (163502023937161) true = box19941_26_gram463_right := by decide +kernel

private theorem box19941_26_gram464_run : box19941_26_gram463_left.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram463_left :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram463_left

private def box19941_26_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram463_left 0 0 1 11 (149945014157916) false).map Grid.toRows)
private def box19941_26_gram464_left : Option (Grid 12) := box19941_26_gram464_leftRows.map Grid.ofRows
private theorem box19941_26_gram464_left_eq : splitChild? row19941Orientation.signs box19941_26_gram463_left 0 0 1 11 (149945014157916) false = box19941_26_gram464_left := by decide +kernel

private def box19941_26_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram463_left 0 0 1 11 (149945014157916) true).map Grid.toRows)
private def box19941_26_gram464_right : Option (Grid 12) := box19941_26_gram464_rightRows.map Grid.ofRows
private theorem box19941_26_gram464_right_eq : splitChild? row19941Orientation.signs box19941_26_gram463_left 0 0 1 11 (149945014157916) true = box19941_26_gram464_right := by decide +kernel

private def box19941_26_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram464_left.bind (run row19941Orientation.signs 18 0x87948471874187948471874184b064a78794b974a674b03174ba81b3b351b251b051b731))).map Grid.toRows)
private def box19941_26_gram465_run0 : Option (Grid 12) := box19941_26_gram465_run0Rows.map Grid.ofRows
private theorem box19941_26_gram465_run0_eq : (box19941_26_gram464_left.bind (run row19941Orientation.signs 18 0x87948471874187948471874184b064a78794b974a674b03174ba81b3b351b251b051b731)) = box19941_26_gram465_run0 := by decide +kernel

private theorem box19941_26_gram465_run : box19941_26_gram464_left.bind (run row19941Orientation.signs 18 0x87948471874187948471874184b064a78794b974a674b03174ba81b3b351b251b051b731) = box19941_26_gram465_run0 :=
  box19941_26_gram465_run0_eq

private def box19941_26_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram465_run0 0 0 3 11 (-106217636373008) false).map Grid.toRows)
private def box19941_26_gram465_left : Option (Grid 12) := box19941_26_gram465_leftRows.map Grid.ofRows
private theorem box19941_26_gram465_left_eq : splitChild? row19941Orientation.signs box19941_26_gram465_run0 0 0 3 11 (-106217636373008) false = box19941_26_gram465_left := by decide +kernel

private def box19941_26_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram465_run0 0 0 3 11 (-106217636373008) true).map Grid.toRows)
private def box19941_26_gram465_right : Option (Grid 12) := box19941_26_gram465_rightRows.map Grid.ofRows
private theorem box19941_26_gram465_right_eq : splitChild? row19941Orientation.signs box19941_26_gram465_run0 0 0 3 11 (-106217636373008) true = box19941_26_gram465_right := by decide +kernel

private def box19941_26_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram465_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_26_gram466_run0 : Option (Grid 12) := box19941_26_gram466_run0Rows.map Grid.ofRows
private theorem box19941_26_gram466_run0_eq : (box19941_26_gram465_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_26_gram466_run0 := by decide +kernel

private theorem box19941_26_gram466_run : box19941_26_gram465_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_26_gram466_run0 :=
  box19941_26_gram466_run0_eq

def box19941_26_gram466 : Tree 12 := .close 1 0xb031
private theorem box19941_26_gram466_checked : box19941_26_gram466.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram465_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram466_run (by decide +kernel)

private def box19941_26_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram465_right.bind (run row19941Orientation.signs 32 0xa2767294a2b3b253536297617261423121303210a29621966184a67491746152653286918491639143916481973184b06184917480736152653292b1869184916391648140818741973184b086a7879461949174a8b39783807370818471874184b093b8a3b78794918481b38073b253708184718741b031))).map Grid.toRows)
private def box19941_26_gram467_run0 : Option (Grid 12) := box19941_26_gram467_run0Rows.map Grid.ofRows
private theorem box19941_26_gram467_run0_eq : (box19941_26_gram465_right.bind (run row19941Orientation.signs 32 0xa2767294a2b3b253536297617261423121303210a29621966184a67491746152653286918491639143916481973184b06184917480736152653292b1869184916391648140818741973184b086a7879461949174a8b39783807370818471874184b093b8a3b78794918481b38073b253708184718741b031)) = box19941_26_gram467_run0 := by decide +kernel

private def box19941_26_gram467_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram467_run0.bind (run row19941Orientation.signs 28 0xa2767294a2b3b253536297617261423121303210a29621966184a67491746152653286918491639143916481973184b06184917480736152))).map Grid.toRows)
private def box19941_26_gram467_run32 : Option (Grid 12) := box19941_26_gram467_run32Rows.map Grid.ofRows
private theorem box19941_26_gram467_run32_eq : (box19941_26_gram467_run0.bind (run row19941Orientation.signs 28 0xa2767294a2b3b253536297617261423121303210a29621966184a67491746152653286918491639143916481973184b06184917480736152)) = box19941_26_gram467_run32 := by decide +kernel

private theorem box19941_26_gram467_run : box19941_26_gram465_right.bind (run row19941Orientation.signs 60 0xa2767294a2b3b253536297617261423121303210a29621966184a67491746152653286918491639143916481973184b06184917480736152653292b1869184916391648140818741973184b086a7879461949174a8b39783807370818471874184b093b8a3b78794918481b38073b253708184718741b031) = box19941_26_gram467_run32 :=
  run_from_eq row19941Orientation.signs 32 28 0xa2767294a2b3b253536297617261423121303210a29621966184a67491746152653286918491639143916481973184b06184917480736152653292b1869184916391648140818741973184b086a7879461949174a8b39783807370818471874184b093b8a3b78794918481b38073b253708184718741b031 box19941_26_gram467_run0_eq (box19941_26_gram467_run32_eq)

def box19941_26_gram467 : Tree 12 := .close 60 0xa2767294a2b3b253536297617261423121303210a29621966184a67491746152653286918491639143916481973184b06184917480736152653292b1869184916391648140818741973184b086a7879461949174a8b39783807370818471874184b093b8a3b78794918481b38073b253708184718741b031
private theorem box19941_26_gram467_checked : box19941_26_gram467.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram465_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram467_run (by decide +kernel)

def box19941_26_gram465 : Tree 12 := .split 18 0x87948471874187948471874184b064a78794b974a674b03174ba81b3b351b251b051b731 3 11 (-106217636373008) box19941_26_gram466 box19941_26_gram467
private theorem box19941_26_gram465_checked : box19941_26_gram465.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram464_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram465_run box19941_26_gram465_left_eq box19941_26_gram465_right_eq box19941_26_gram466_checked box19941_26_gram467_checked

private def box19941_26_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram464_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_26_gram468_run0 : Option (Grid 12) := box19941_26_gram468_run0Rows.map Grid.ofRows
private theorem box19941_26_gram468_run0_eq : (box19941_26_gram464_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_26_gram468_run0 := by decide +kernel

private theorem box19941_26_gram468_run : box19941_26_gram464_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_26_gram468_run0 :=
  box19941_26_gram468_run0_eq

def box19941_26_gram468 : Tree 12 := .close 1 0xb031
private theorem box19941_26_gram468_checked : box19941_26_gram468.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram464_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram468_run (by decide +kernel)

def box19941_26_gram464 : Tree 12 := .split 0 0x0 1 11 (149945014157916) box19941_26_gram465 box19941_26_gram468
private theorem box19941_26_gram464_checked : box19941_26_gram464.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram463_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram464_run box19941_26_gram464_left_eq box19941_26_gram464_right_eq box19941_26_gram465_checked box19941_26_gram468_checked

private def box19941_26_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram463_right.bind (run row19941Orientation.signs 3 0x74ba74b9b794))).map Grid.toRows)
private def box19941_26_gram469_run0 : Option (Grid 12) := box19941_26_gram469_run0Rows.map Grid.ofRows
private theorem box19941_26_gram469_run0_eq : (box19941_26_gram463_right.bind (run row19941Orientation.signs 3 0x74ba74b9b794)) = box19941_26_gram469_run0 := by decide +kernel

private theorem box19941_26_gram469_run : box19941_26_gram463_right.bind (run row19941Orientation.signs 3 0x74ba74b9b794) = box19941_26_gram469_run0 :=
  box19941_26_gram469_run0_eq

def box19941_26_gram469 : Tree 12 := .close 3 0x74ba74b9b794
private theorem box19941_26_gram469_checked : box19941_26_gram469.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram463_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram469_run (by decide +kernel)

def box19941_26_gram463 : Tree 12 := .split 2 0x74bab731 4 11 (163502023937161) box19941_26_gram464 box19941_26_gram469
private theorem box19941_26_gram463_checked : box19941_26_gram463.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram462_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram463_run box19941_26_gram463_left_eq box19941_26_gram463_right_eq box19941_26_gram464_checked box19941_26_gram469_checked

private def box19941_26_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram462_right.bind (run row19941Orientation.signs 2 0xb083b253))).map Grid.toRows)
private def box19941_26_gram470_run0 : Option (Grid 12) := box19941_26_gram470_run0Rows.map Grid.ofRows
private theorem box19941_26_gram470_run0_eq : (box19941_26_gram462_right.bind (run row19941Orientation.signs 2 0xb083b253)) = box19941_26_gram470_run0 := by decide +kernel

private theorem box19941_26_gram470_run : box19941_26_gram462_right.bind (run row19941Orientation.signs 2 0xb083b253) = box19941_26_gram470_run0 :=
  box19941_26_gram470_run0_eq

private def box19941_26_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram470_run0 0 0 1 11 (163502023937161) false).map Grid.toRows)
private def box19941_26_gram470_left : Option (Grid 12) := box19941_26_gram470_leftRows.map Grid.ofRows
private theorem box19941_26_gram470_left_eq : splitChild? row19941Orientation.signs box19941_26_gram470_run0 0 0 1 11 (163502023937161) false = box19941_26_gram470_left := by decide +kernel

private def box19941_26_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram470_run0 0 0 1 11 (163502023937161) true).map Grid.toRows)
private def box19941_26_gram470_right : Option (Grid 12) := box19941_26_gram470_rightRows.map Grid.ofRows
private theorem box19941_26_gram470_right_eq : splitChild? row19941Orientation.signs box19941_26_gram470_run0 0 0 1 11 (163502023937161) true = box19941_26_gram470_right := by decide +kernel

private def box19941_26_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram470_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_26_gram471_run0 : Option (Grid 12) := box19941_26_gram471_run0Rows.map Grid.ofRows
private theorem box19941_26_gram471_run0_eq : (box19941_26_gram470_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_26_gram471_run0 := by decide +kernel

private theorem box19941_26_gram471_run : box19941_26_gram470_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_26_gram471_run0 :=
  box19941_26_gram471_run0_eq

private def box19941_26_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram471_run0 0 0 4 11 (163502023937161) false).map Grid.toRows)
private def box19941_26_gram471_left : Option (Grid 12) := box19941_26_gram471_leftRows.map Grid.ofRows
private theorem box19941_26_gram471_left_eq : splitChild? row19941Orientation.signs box19941_26_gram471_run0 0 0 4 11 (163502023937161) false = box19941_26_gram471_left := by decide +kernel

private def box19941_26_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram471_run0 0 0 4 11 (163502023937161) true).map Grid.toRows)
private def box19941_26_gram471_right : Option (Grid 12) := box19941_26_gram471_rightRows.map Grid.ofRows
private theorem box19941_26_gram471_right_eq : splitChild? row19941Orientation.signs box19941_26_gram471_run0 0 0 4 11 (163502023937161) true = box19941_26_gram471_right := by decide +kernel

private theorem box19941_26_gram472_run : box19941_26_gram471_left.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram471_left :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram471_left

private def box19941_26_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram471_left 0 0 3 11 (-53871673961737) false).map Grid.toRows)
private def box19941_26_gram472_left : Option (Grid 12) := box19941_26_gram472_leftRows.map Grid.ofRows
private theorem box19941_26_gram472_left_eq : splitChild? row19941Orientation.signs box19941_26_gram471_left 0 0 3 11 (-53871673961737) false = box19941_26_gram472_left := by decide +kernel

private def box19941_26_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram471_left 0 0 3 11 (-53871673961737) true).map Grid.toRows)
private def box19941_26_gram472_right : Option (Grid 12) := box19941_26_gram472_rightRows.map Grid.ofRows
private theorem box19941_26_gram472_right_eq : splitChild? row19941Orientation.signs box19941_26_gram471_left 0 0 3 11 (-53871673961737) true = box19941_26_gram472_right := by decide +kernel

private def box19941_26_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram472_left.bind (run row19941Orientation.signs 4 0x708187b381b3b253))).map Grid.toRows)
private def box19941_26_gram473_run0 : Option (Grid 12) := box19941_26_gram473_run0Rows.map Grid.ofRows
private theorem box19941_26_gram473_run0_eq : (box19941_26_gram472_left.bind (run row19941Orientation.signs 4 0x708187b381b3b253)) = box19941_26_gram473_run0 := by decide +kernel

private theorem box19941_26_gram473_run : box19941_26_gram472_left.bind (run row19941Orientation.signs 4 0x708187b381b3b253) = box19941_26_gram473_run0 :=
  box19941_26_gram473_run0_eq

private def box19941_26_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram473_run0 0 0 1 11 (140865401964689) false).map Grid.toRows)
private def box19941_26_gram473_left : Option (Grid 12) := box19941_26_gram473_leftRows.map Grid.ofRows
private theorem box19941_26_gram473_left_eq : splitChild? row19941Orientation.signs box19941_26_gram473_run0 0 0 1 11 (140865401964689) false = box19941_26_gram473_left := by decide +kernel

private def box19941_26_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram473_run0 0 0 1 11 (140865401964689) true).map Grid.toRows)
private def box19941_26_gram473_right : Option (Grid 12) := box19941_26_gram473_rightRows.map Grid.ofRows
private theorem box19941_26_gram473_right_eq : splitChild? row19941Orientation.signs box19941_26_gram473_run0 0 0 1 11 (140865401964689) true = box19941_26_gram473_right := by decide +kernel

private def box19941_26_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram473_left.bind (run row19941Orientation.signs 32 0xa19661b5a1b46184a9749174a6b386b36153b6326532b49184916391b981973184b0321074ba81b921b993b8b6a7a697b974a974917492b397839173615361526532b74174ba63b993b8a3b7b6a7b974a67487b3b74174bab74174bab730b051b731))).map Grid.toRows)
private def box19941_26_gram474_run0 : Option (Grid 12) := box19941_26_gram474_run0Rows.map Grid.ofRows
private theorem box19941_26_gram474_run0_eq : (box19941_26_gram473_left.bind (run row19941Orientation.signs 32 0xa19661b5a1b46184a9749174a6b386b36153b6326532b49184916391b981973184b0321074ba81b921b993b8b6a7a697b974a974917492b397839173615361526532b74174ba63b993b8a3b7b6a7b974a67487b3b74174bab74174bab730b051b731)) = box19941_26_gram474_run0 := by decide +kernel

private def box19941_26_gram474_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram474_run0.bind (run row19941Orientation.signs 17 0xa19661b5a1b46184a9749174a6b386b36153b6326532b49184916391b981973184b0))).map Grid.toRows)
private def box19941_26_gram474_run32 : Option (Grid 12) := box19941_26_gram474_run32Rows.map Grid.ofRows
private theorem box19941_26_gram474_run32_eq : (box19941_26_gram474_run0.bind (run row19941Orientation.signs 17 0xa19661b5a1b46184a9749174a6b386b36153b6326532b49184916391b981973184b0)) = box19941_26_gram474_run32 := by decide +kernel

private theorem box19941_26_gram474_run : box19941_26_gram473_left.bind (run row19941Orientation.signs 49 0xa19661b5a1b46184a9749174a6b386b36153b6326532b49184916391b981973184b0321074ba81b921b993b8b6a7a697b974a974917492b397839173615361526532b74174ba63b993b8a3b7b6a7b974a67487b3b74174bab74174bab730b051b731) = box19941_26_gram474_run32 :=
  run_from_eq row19941Orientation.signs 32 17 0xa19661b5a1b46184a9749174a6b386b36153b6326532b49184916391b981973184b0321074ba81b921b993b8b6a7a697b974a974917492b397839173615361526532b74174ba63b993b8a3b7b6a7b974a67487b3b74174bab74174bab730b051b731 box19941_26_gram474_run0_eq (box19941_26_gram474_run32_eq)

def box19941_26_gram474 : Tree 12 := .close 49 0xa19661b5a1b46184a9749174a6b386b36153b6326532b49184916391b981973184b0321074ba81b921b993b8b6a7a697b974a974917492b397839173615361526532b74174ba63b993b8a3b7b6a7b974a67487b3b74174bab74174bab730b051b731
private theorem box19941_26_gram474_checked : box19941_26_gram474.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram473_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram474_run (by decide +kernel)

private def box19941_26_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram473_right.bind (run row19941Orientation.signs 32 0x219661b521b56184917486b3b263b653653292b18491973184b064b963b8b6a764979174a6b397839173a653b6326381b67193b8b6a7b974a674a5b3618361526532a5b16381b08174baa3b7a1b487b381b3b051b731))).map Grid.toRows)
private def box19941_26_gram475_run0 : Option (Grid 12) := box19941_26_gram475_run0Rows.map Grid.ofRows
private theorem box19941_26_gram475_run0_eq : (box19941_26_gram473_right.bind (run row19941Orientation.signs 32 0x219661b521b56184917486b3b263b653653292b18491973184b064b963b8b6a764979174a6b397839173a653b6326381b67193b8b6a7b974a674a5b3618361526532a5b16381b08174baa3b7a1b487b381b3b051b731)) = box19941_26_gram475_run0 := by decide +kernel

private def box19941_26_gram475_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram475_run0.bind (run row19941Orientation.signs 11 0x219661b521b56184917486b3b263b653653292b18491))).map Grid.toRows)
private def box19941_26_gram475_run32 : Option (Grid 12) := box19941_26_gram475_run32Rows.map Grid.ofRows
private theorem box19941_26_gram475_run32_eq : (box19941_26_gram475_run0.bind (run row19941Orientation.signs 11 0x219661b521b56184917486b3b263b653653292b18491)) = box19941_26_gram475_run32 := by decide +kernel

private theorem box19941_26_gram475_run : box19941_26_gram473_right.bind (run row19941Orientation.signs 43 0x219661b521b56184917486b3b263b653653292b18491973184b064b963b8b6a764979174a6b397839173a653b6326381b67193b8b6a7b974a674a5b3618361526532a5b16381b08174baa3b7a1b487b381b3b051b731) = box19941_26_gram475_run32 :=
  run_from_eq row19941Orientation.signs 32 11 0x219661b521b56184917486b3b263b653653292b18491973184b064b963b8b6a764979174a6b397839173a653b6326381b67193b8b6a7b974a674a5b3618361526532a5b16381b08174baa3b7a1b487b381b3b051b731 box19941_26_gram475_run0_eq (box19941_26_gram475_run32_eq)

def box19941_26_gram475 : Tree 12 := .close 43 0x219661b521b56184917486b3b263b653653292b18491973184b064b963b8b6a764979174a6b397839173a653b6326381b67193b8b6a7b974a674a5b3618361526532a5b16381b08174baa3b7a1b487b381b3b051b731
private theorem box19941_26_gram475_checked : box19941_26_gram475.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram473_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram475_run (by decide +kernel)

def box19941_26_gram473 : Tree 12 := .split 4 0x708187b381b3b253 1 11 (140865401964689) box19941_26_gram474 box19941_26_gram475
private theorem box19941_26_gram473_checked : box19941_26_gram473.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram472_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram473_run box19941_26_gram473_left_eq box19941_26_gram473_right_eq box19941_26_gram474_checked box19941_26_gram475_checked

private def box19941_26_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram472_right.bind (run row19941Orientation.signs 16 0xb062b652653260326320b683b25363b2605250b1b671b72132b0b683b083b253))).map Grid.toRows)
private def box19941_26_gram476_run0 : Option (Grid 12) := box19941_26_gram476_run0Rows.map Grid.ofRows
private theorem box19941_26_gram476_run0_eq : (box19941_26_gram472_right.bind (run row19941Orientation.signs 16 0xb062b652653260326320b683b25363b2605250b1b671b72132b0b683b083b253)) = box19941_26_gram476_run0 := by decide +kernel

private theorem box19941_26_gram476_run : box19941_26_gram472_right.bind (run row19941Orientation.signs 16 0xb062b652653260326320b683b25363b2605250b1b671b72132b0b683b083b253) = box19941_26_gram476_run0 :=
  box19941_26_gram476_run0_eq

def box19941_26_gram476 : Tree 12 := .close 16 0xb062b652653260326320b683b25363b2605250b1b671b72132b0b683b083b253
private theorem box19941_26_gram476_checked : box19941_26_gram476.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram472_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram476_run (by decide +kernel)

def box19941_26_gram472 : Tree 12 := .split 0 0x0 3 11 (-53871673961737) box19941_26_gram473 box19941_26_gram476
private theorem box19941_26_gram472_checked : box19941_26_gram472.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram471_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram472_run box19941_26_gram472_left_eq box19941_26_gram472_right_eq box19941_26_gram473_checked box19941_26_gram476_checked

private def box19941_26_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram471_right.bind (run row19941Orientation.signs 7 0xb652653263b993b8b98484b0b652))).map Grid.toRows)
private def box19941_26_gram477_run0 : Option (Grid 12) := box19941_26_gram477_run0Rows.map Grid.ofRows
private theorem box19941_26_gram477_run0_eq : (box19941_26_gram471_right.bind (run row19941Orientation.signs 7 0xb652653263b993b8b98484b0b652)) = box19941_26_gram477_run0 := by decide +kernel

private theorem box19941_26_gram477_run : box19941_26_gram471_right.bind (run row19941Orientation.signs 7 0xb652653263b993b8b98484b0b652) = box19941_26_gram477_run0 :=
  box19941_26_gram477_run0_eq

private def box19941_26_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram477_run0 0 0 3 11 (-53871673961737) false).map Grid.toRows)
private def box19941_26_gram477_left : Option (Grid 12) := box19941_26_gram477_leftRows.map Grid.ofRows
private theorem box19941_26_gram477_left_eq : splitChild? row19941Orientation.signs box19941_26_gram477_run0 0 0 3 11 (-53871673961737) false = box19941_26_gram477_left := by decide +kernel

private def box19941_26_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram477_run0 0 0 3 11 (-53871673961737) true).map Grid.toRows)
private def box19941_26_gram477_right : Option (Grid 12) := box19941_26_gram477_rightRows.map Grid.ofRows
private theorem box19941_26_gram477_right_eq : splitChild? row19941Orientation.signs box19941_26_gram477_run0 0 0 3 11 (-53871673961737) true = box19941_26_gram477_right := by decide +kernel

private def box19941_26_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram477_left.bind (run row19941Orientation.signs 4 0xb4807081408181b3))).map Grid.toRows)
private def box19941_26_gram478_run0 : Option (Grid 12) := box19941_26_gram478_run0Rows.map Grid.ofRows
private theorem box19941_26_gram478_run0_eq : (box19941_26_gram477_left.bind (run row19941Orientation.signs 4 0xb4807081408181b3)) = box19941_26_gram478_run0 := by decide +kernel

private theorem box19941_26_gram478_run : box19941_26_gram477_left.bind (run row19941Orientation.signs 4 0xb4807081408181b3) = box19941_26_gram478_run0 :=
  box19941_26_gram478_run0_eq

private def box19941_26_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram478_run0 0 0 1 11 (140865401964689) false).map Grid.toRows)
private def box19941_26_gram478_left : Option (Grid 12) := box19941_26_gram478_leftRows.map Grid.ofRows
private theorem box19941_26_gram478_left_eq : splitChild? row19941Orientation.signs box19941_26_gram478_run0 0 0 1 11 (140865401964689) false = box19941_26_gram478_left := by decide +kernel

private def box19941_26_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram478_run0 0 0 1 11 (140865401964689) true).map Grid.toRows)
private def box19941_26_gram478_right : Option (Grid 12) := box19941_26_gram478_rightRows.map Grid.ofRows
private theorem box19941_26_gram478_right_eq : splitChild? row19941Orientation.signs box19941_26_gram478_run0 0 0 1 11 (140865401964689) true = box19941_26_gram478_right := by decide +kernel

private def box19941_26_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram478_left.bind (run row19941Orientation.signs 15 0x819491749783874174ba74b993b8b7a4b98484b0b480b73074bab051b731))).map Grid.toRows)
private def box19941_26_gram479_run0 : Option (Grid 12) := box19941_26_gram479_run0Rows.map Grid.ofRows
private theorem box19941_26_gram479_run0_eq : (box19941_26_gram478_left.bind (run row19941Orientation.signs 15 0x819491749783874174ba74b993b8b7a4b98484b0b480b73074bab051b731)) = box19941_26_gram479_run0 := by decide +kernel

private theorem box19941_26_gram479_run : box19941_26_gram478_left.bind (run row19941Orientation.signs 15 0x819491749783874174ba74b993b8b7a4b98484b0b480b73074bab051b731) = box19941_26_gram479_run0 :=
  box19941_26_gram479_run0_eq

def box19941_26_gram479 : Tree 12 := .close 15 0x819491749783874174ba74b993b8b7a4b98484b0b480b73074bab051b731
private theorem box19941_26_gram479_checked : box19941_26_gram479.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram478_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram479_run (by decide +kernel)

private def box19941_26_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram478_right.bind (run row19941Orientation.signs 1 0x41b8))).map Grid.toRows)
private def box19941_26_gram480_run0 : Option (Grid 12) := box19941_26_gram480_run0Rows.map Grid.ofRows
private theorem box19941_26_gram480_run0_eq : (box19941_26_gram478_right.bind (run row19941Orientation.signs 1 0x41b8)) = box19941_26_gram480_run0 := by decide +kernel

private theorem box19941_26_gram480_run : box19941_26_gram478_right.bind (run row19941Orientation.signs 1 0x41b8) = box19941_26_gram480_run0 :=
  box19941_26_gram480_run0_eq

def box19941_26_gram480 : Tree 12 := .close 1 0x41b8
private theorem box19941_26_gram480_checked : box19941_26_gram480.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram478_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram480_run (by decide +kernel)

def box19941_26_gram478 : Tree 12 := .split 4 0xb4807081408181b3 1 11 (140865401964689) box19941_26_gram479 box19941_26_gram480
private theorem box19941_26_gram478_checked : box19941_26_gram478.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram477_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram478_run box19941_26_gram478_left_eq box19941_26_gram478_right_eq box19941_26_gram479_checked box19941_26_gram480_checked

private def box19941_26_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram477_right.bind (run row19941Orientation.signs 5 0xb63263b993b8b683b253))).map Grid.toRows)
private def box19941_26_gram481_run0 : Option (Grid 12) := box19941_26_gram481_run0Rows.map Grid.ofRows
private theorem box19941_26_gram481_run0_eq : (box19941_26_gram477_right.bind (run row19941Orientation.signs 5 0xb63263b993b8b683b253)) = box19941_26_gram481_run0 := by decide +kernel

private theorem box19941_26_gram481_run : box19941_26_gram477_right.bind (run row19941Orientation.signs 5 0xb63263b993b8b683b253) = box19941_26_gram481_run0 :=
  box19941_26_gram481_run0_eq

def box19941_26_gram481 : Tree 12 := .close 5 0xb63263b993b8b683b253
private theorem box19941_26_gram481_checked : box19941_26_gram481.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram477_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram481_run (by decide +kernel)

def box19941_26_gram477 : Tree 12 := .split 7 0xb652653263b993b8b98484b0b652 3 11 (-53871673961737) box19941_26_gram478 box19941_26_gram481
private theorem box19941_26_gram477_checked : box19941_26_gram477.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram471_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram477_run box19941_26_gram477_left_eq box19941_26_gram477_right_eq box19941_26_gram478_checked box19941_26_gram481_checked

def box19941_26_gram471 : Tree 12 := .split 1 0xb051 4 11 (163502023937161) box19941_26_gram472 box19941_26_gram477
private theorem box19941_26_gram471_checked : box19941_26_gram471.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram470_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram471_run box19941_26_gram471_left_eq box19941_26_gram471_right_eq box19941_26_gram472_checked box19941_26_gram477_checked

private def box19941_26_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram470_right.bind (run row19941Orientation.signs 23 0x706363b260b2b682605282b150b1b6816381b281b081708186718731b130821081b3b25380b1b081b351b05181b0))).map Grid.toRows)
private def box19941_26_gram482_run0 : Option (Grid 12) := box19941_26_gram482_run0Rows.map Grid.ofRows
private theorem box19941_26_gram482_run0_eq : (box19941_26_gram470_right.bind (run row19941Orientation.signs 23 0x706363b260b2b682605282b150b1b6816381b281b081708186718731b130821081b3b25380b1b081b351b05181b0)) = box19941_26_gram482_run0 := by decide +kernel

private theorem box19941_26_gram482_run : box19941_26_gram470_right.bind (run row19941Orientation.signs 23 0x706363b260b2b682605282b150b1b6816381b281b081708186718731b130821081b3b25380b1b081b351b05181b0) = box19941_26_gram482_run0 :=
  box19941_26_gram482_run0_eq

def box19941_26_gram482 : Tree 12 := .close 23 0x706363b260b2b682605282b150b1b6816381b281b081708186718731b130821081b3b25380b1b081b351b05181b0
private theorem box19941_26_gram482_checked : box19941_26_gram482.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram470_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram482_run (by decide +kernel)

def box19941_26_gram470 : Tree 12 := .split 2 0xb083b253 1 11 (163502023937161) box19941_26_gram471 box19941_26_gram482
private theorem box19941_26_gram470_checked : box19941_26_gram470.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram462_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram470_run box19941_26_gram470_left_eq box19941_26_gram470_right_eq box19941_26_gram471_checked box19941_26_gram482_checked

def box19941_26_gram462 : Tree 12 := .split 0 0x0 3 11 (-80061055821146) box19941_26_gram463 box19941_26_gram470
theorem box19941_26_gram462_checked : box19941_26_gram462.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram426_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram462_run box19941_26_gram462_left_eq box19941_26_gram462_right_eq box19941_26_gram463_checked box19941_26_gram470_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
