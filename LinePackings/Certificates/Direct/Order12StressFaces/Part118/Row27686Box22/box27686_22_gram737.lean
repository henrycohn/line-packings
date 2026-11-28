module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_22_gram737_run : box27686_22_gram736_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram736_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram736_left

private def box27686_22_gram737_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram736_left 0 0 3 7 (65826233626562) false).map Grid.toRows)
private def box27686_22_gram737_left : Option (Grid 12) := box27686_22_gram737_leftRows.map Grid.ofRows
private theorem box27686_22_gram737_left_eq : splitChild? row27686Orientation.signs box27686_22_gram736_left 0 0 3 7 (65826233626562) false = box27686_22_gram737_left := by decide +kernel

private def box27686_22_gram737_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram736_left 0 0 3 7 (65826233626562) true).map Grid.toRows)
private def box27686_22_gram737_right : Option (Grid 12) := box27686_22_gram737_rightRows.map Grid.ofRows
private theorem box27686_22_gram737_right_eq : splitChild? row27686Orientation.signs box27686_22_gram736_left 0 0 3 7 (65826233626562) true = box27686_22_gram737_right := by decide +kernel

private theorem box27686_22_gram738_run : box27686_22_gram737_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram737_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram737_left

private def box27686_22_gram738_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram737_left 0 0 1 10 (71131076820883) false).map Grid.toRows)
private def box27686_22_gram738_left : Option (Grid 12) := box27686_22_gram738_leftRows.map Grid.ofRows
private theorem box27686_22_gram738_left_eq : splitChild? row27686Orientation.signs box27686_22_gram737_left 0 0 1 10 (71131076820883) false = box27686_22_gram738_left := by decide +kernel

private def box27686_22_gram738_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram737_left 0 0 1 10 (71131076820883) true).map Grid.toRows)
private def box27686_22_gram738_right : Option (Grid 12) := box27686_22_gram738_rightRows.map Grid.ofRows
private theorem box27686_22_gram738_right_eq : splitChild? row27686Orientation.signs box27686_22_gram737_left 0 0 1 10 (71131076820883) true = box27686_22_gram738_right := by decide +kernel

private theorem box27686_22_gram739_run : box27686_22_gram738_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram738_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram738_left

private def box27686_22_gram739_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram738_left 0 0 1 7 (-150586681183653) false).map Grid.toRows)
private def box27686_22_gram739_left : Option (Grid 12) := box27686_22_gram739_leftRows.map Grid.ofRows
private theorem box27686_22_gram739_left_eq : splitChild? row27686Orientation.signs box27686_22_gram738_left 0 0 1 7 (-150586681183653) false = box27686_22_gram739_left := by decide +kernel

private def box27686_22_gram739_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram738_left 0 0 1 7 (-150586681183653) true).map Grid.toRows)
private def box27686_22_gram739_right : Option (Grid 12) := box27686_22_gram739_rightRows.map Grid.ofRows
private theorem box27686_22_gram739_right_eq : splitChild? row27686Orientation.signs box27686_22_gram738_left 0 0 1 7 (-150586681183653) true = box27686_22_gram739_right := by decide +kernel

private def box27686_22_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram739_left.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_22_gram740_run0 : Option (Grid 12) := box27686_22_gram740_run0Rows.map Grid.ofRows
private theorem box27686_22_gram740_run0_eq : (box27686_22_gram739_left.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_22_gram740_run0 := by decide +kernel

private theorem box27686_22_gram740_run : box27686_22_gram739_left.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_22_gram740_run0 :=
  box27686_22_gram740_run0_eq

def box27686_22_gram740 : Tree 12 := .close 3 0x321021733271
private theorem box27686_22_gram740_checked : box27686_22_gram740.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram739_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram740_run (by decide +kernel)

private def box27686_22_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram739_right.bind (run row27686Orientation.signs 1 0x9741))).map Grid.toRows)
private def box27686_22_gram741_run0 : Option (Grid 12) := box27686_22_gram741_run0Rows.map Grid.ofRows
private theorem box27686_22_gram741_run0_eq : (box27686_22_gram739_right.bind (run row27686Orientation.signs 1 0x9741)) = box27686_22_gram741_run0 := by decide +kernel

private theorem box27686_22_gram741_run : box27686_22_gram739_right.bind (run row27686Orientation.signs 1 0x9741) = box27686_22_gram741_run0 :=
  box27686_22_gram741_run0_eq

private def box27686_22_gram741_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram741_run0 0 0 3 7 (42124539886282) false).map Grid.toRows)
private def box27686_22_gram741_left : Option (Grid 12) := box27686_22_gram741_leftRows.map Grid.ofRows
private theorem box27686_22_gram741_left_eq : splitChild? row27686Orientation.signs box27686_22_gram741_run0 0 0 3 7 (42124539886282) false = box27686_22_gram741_left := by decide +kernel

private def box27686_22_gram741_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram741_run0 0 0 3 7 (42124539886282) true).map Grid.toRows)
private def box27686_22_gram741_right : Option (Grid 12) := box27686_22_gram741_rightRows.map Grid.ofRows
private theorem box27686_22_gram741_right_eq : splitChild? row27686Orientation.signs box27686_22_gram741_run0 0 0 3 7 (42124539886282) true = box27686_22_gram741_right := by decide +kernel

private def box27686_22_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram741_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_22_gram742_run0 : Option (Grid 12) := box27686_22_gram742_run0Rows.map Grid.ofRows
private theorem box27686_22_gram742_run0_eq : (box27686_22_gram741_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_22_gram742_run0 := by decide +kernel

private theorem box27686_22_gram742_run : box27686_22_gram741_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_22_gram742_run0 :=
  box27686_22_gram742_run0_eq

private def box27686_22_gram742_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram742_run0 0 0 1 10 (48313523612990) false).map Grid.toRows)
private def box27686_22_gram742_left : Option (Grid 12) := box27686_22_gram742_leftRows.map Grid.ofRows
private theorem box27686_22_gram742_left_eq : splitChild? row27686Orientation.signs box27686_22_gram742_run0 0 0 1 10 (48313523612990) false = box27686_22_gram742_left := by decide +kernel

private def box27686_22_gram742_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram742_run0 0 0 1 10 (48313523612990) true).map Grid.toRows)
private def box27686_22_gram742_right : Option (Grid 12) := box27686_22_gram742_rightRows.map Grid.ofRows
private theorem box27686_22_gram742_right_eq : splitChild? row27686Orientation.signs box27686_22_gram742_run0 0 0 1 10 (48313523612990) true = box27686_22_gram742_right := by decide +kernel

private def box27686_22_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram742_left.bind (run row27686Orientation.signs 16 0x637061a5a6757563765363706320637576536072765275a154a152a1a2716320))).map Grid.toRows)
private def box27686_22_gram743_run0 : Option (Grid 12) := box27686_22_gram743_run0Rows.map Grid.ofRows
private theorem box27686_22_gram743_run0_eq : (box27686_22_gram742_left.bind (run row27686Orientation.signs 16 0x637061a5a6757563765363706320637576536072765275a154a152a1a2716320)) = box27686_22_gram743_run0 := by decide +kernel

private theorem box27686_22_gram743_run : box27686_22_gram742_left.bind (run row27686Orientation.signs 16 0x637061a5a6757563765363706320637576536072765275a154a152a1a2716320) = box27686_22_gram743_run0 :=
  box27686_22_gram743_run0_eq

private def box27686_22_gram743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram743_run0 0 0 1 7 (-133676432210161) false).map Grid.toRows)
private def box27686_22_gram743_left : Option (Grid 12) := box27686_22_gram743_leftRows.map Grid.ofRows
private theorem box27686_22_gram743_left_eq : splitChild? row27686Orientation.signs box27686_22_gram743_run0 0 0 1 7 (-133676432210161) false = box27686_22_gram743_left := by decide +kernel

private def box27686_22_gram743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram743_run0 0 0 1 7 (-133676432210161) true).map Grid.toRows)
private def box27686_22_gram743_right : Option (Grid 12) := box27686_22_gram743_rightRows.map Grid.ofRows
private theorem box27686_22_gram743_right_eq : splitChild? row27686Orientation.signs box27686_22_gram743_run0 0 0 1 7 (-133676432210161) true = box27686_22_gram743_right := by decide +kernel

private def box27686_22_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram743_left.bind (run row27686Orientation.signs 32 0xa094a983a08390739863a07286a1a651a251a941a34140319670637097402130321021a7437664a561a5a67564756375a2755273617375637653607275a1a47154716371437132717031))).map Grid.toRows)
private def box27686_22_gram744_run0 : Option (Grid 12) := box27686_22_gram744_run0Rows.map Grid.ofRows
private theorem box27686_22_gram744_run0_eq : (box27686_22_gram743_left.bind (run row27686Orientation.signs 32 0xa094a983a08390739863a07286a1a651a251a941a34140319670637097402130321021a7437664a561a5a67564756375a2755273617375637653607275a1a47154716371437132717031)) = box27686_22_gram744_run0 := by decide +kernel

private def box27686_22_gram744_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram744_run0.bind (run row27686Orientation.signs 5 0xa094a983a08390739863))).map Grid.toRows)
private def box27686_22_gram744_run32 : Option (Grid 12) := box27686_22_gram744_run32Rows.map Grid.ofRows
private theorem box27686_22_gram744_run32_eq : (box27686_22_gram744_run0.bind (run row27686Orientation.signs 5 0xa094a983a08390739863)) = box27686_22_gram744_run32 := by decide +kernel

private theorem box27686_22_gram744_run : box27686_22_gram743_left.bind (run row27686Orientation.signs 37 0xa094a983a08390739863a07286a1a651a251a941a34140319670637097402130321021a7437664a561a5a67564756375a2755273617375637653607275a1a47154716371437132717031) = box27686_22_gram744_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xa094a983a08390739863a07286a1a651a251a941a34140319670637097402130321021a7437664a561a5a67564756375a2755273617375637653607275a1a47154716371437132717031 box27686_22_gram744_run0_eq (box27686_22_gram744_run32_eq)

def box27686_22_gram744 : Tree 12 := .close 37 0xa094a983a08390739863a07286a1a651a251a941a34140319670637097402130321021a7437664a561a5a67564756375a2755273617375637653607275a1a47154716371437132717031
private theorem box27686_22_gram744_checked : box27686_22_gram744.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram743_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram744_run (by decide +kernel)

private def box27686_22_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram743_right.bind (run row27686Orientation.signs 13 0x987387a19870974087a380a3a083a341403143714370a4717031))).map Grid.toRows)
private def box27686_22_gram745_run0 : Option (Grid 12) := box27686_22_gram745_run0Rows.map Grid.ofRows
private theorem box27686_22_gram745_run0_eq : (box27686_22_gram743_right.bind (run row27686Orientation.signs 13 0x987387a19870974087a380a3a083a341403143714370a4717031)) = box27686_22_gram745_run0 := by decide +kernel

private theorem box27686_22_gram745_run : box27686_22_gram743_right.bind (run row27686Orientation.signs 13 0x987387a19870974087a380a3a083a341403143714370a4717031) = box27686_22_gram745_run0 :=
  box27686_22_gram745_run0_eq

def box27686_22_gram745 : Tree 12 := .close 13 0x987387a19870974087a380a3a083a341403143714370a4717031
private theorem box27686_22_gram745_checked : box27686_22_gram745.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram743_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram745_run (by decide +kernel)

def box27686_22_gram743 : Tree 12 := .split 16 0x637061a5a6757563765363706320637576536072765275a154a152a1a2716320 1 7 (-133676432210161) box27686_22_gram744 box27686_22_gram745
private theorem box27686_22_gram743_checked : box27686_22_gram743.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram742_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram743_run box27686_22_gram743_left_eq box27686_22_gram743_right_eq box27686_22_gram744_checked box27686_22_gram745_checked

private theorem box27686_22_gram746_run : box27686_22_gram742_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram742_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram742_right

private def box27686_22_gram746_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram742_right 0 0 1 7 (-133676432210161) false).map Grid.toRows)
private def box27686_22_gram746_left : Option (Grid 12) := box27686_22_gram746_leftRows.map Grid.ofRows
private theorem box27686_22_gram746_left_eq : splitChild? row27686Orientation.signs box27686_22_gram742_right 0 0 1 7 (-133676432210161) false = box27686_22_gram746_left := by decide +kernel

private def box27686_22_gram746_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram742_right 0 0 1 7 (-133676432210161) true).map Grid.toRows)
private def box27686_22_gram746_right : Option (Grid 12) := box27686_22_gram746_rightRows.map Grid.ofRows
private theorem box27686_22_gram746_right_eq : splitChild? row27686Orientation.signs box27686_22_gram742_right 0 0 1 7 (-133676432210161) true = box27686_22_gram746_right := by decide +kernel

private def box27686_22_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram746_left.bind (run row27686Orientation.signs 11 0x987387a1987087a38073a341437143709740a4717031))).map Grid.toRows)
private def box27686_22_gram747_run0 : Option (Grid 12) := box27686_22_gram747_run0Rows.map Grid.ofRows
private theorem box27686_22_gram747_run0_eq : (box27686_22_gram746_left.bind (run row27686Orientation.signs 11 0x987387a1987087a38073a341437143709740a4717031)) = box27686_22_gram747_run0 := by decide +kernel

private theorem box27686_22_gram747_run : box27686_22_gram746_left.bind (run row27686Orientation.signs 11 0x987387a1987087a38073a341437143709740a4717031) = box27686_22_gram747_run0 :=
  box27686_22_gram747_run0_eq

def box27686_22_gram747 : Tree 12 := .close 11 0x987387a1987087a38073a341437143709740a4717031
private theorem box27686_22_gram747_checked : box27686_22_gram747.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram746_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram747_run (by decide +kernel)

private def box27686_22_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram746_right.bind (run row27686Orientation.signs 12 0x987387a19870974087a3a34140314371435154a1a4717031))).map Grid.toRows)
private def box27686_22_gram748_run0 : Option (Grid 12) := box27686_22_gram748_run0Rows.map Grid.ofRows
private theorem box27686_22_gram748_run0_eq : (box27686_22_gram746_right.bind (run row27686Orientation.signs 12 0x987387a19870974087a3a34140314371435154a1a4717031)) = box27686_22_gram748_run0 := by decide +kernel

private theorem box27686_22_gram748_run : box27686_22_gram746_right.bind (run row27686Orientation.signs 12 0x987387a19870974087a3a34140314371435154a1a4717031) = box27686_22_gram748_run0 :=
  box27686_22_gram748_run0_eq

def box27686_22_gram748 : Tree 12 := .close 12 0x987387a19870974087a3a34140314371435154a1a4717031
private theorem box27686_22_gram748_checked : box27686_22_gram748.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram746_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram748_run (by decide +kernel)

def box27686_22_gram746 : Tree 12 := .split 0 0x0 1 7 (-133676432210161) box27686_22_gram747 box27686_22_gram748
private theorem box27686_22_gram746_checked : box27686_22_gram746.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram742_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram746_run box27686_22_gram746_left_eq box27686_22_gram746_right_eq box27686_22_gram747_checked box27686_22_gram748_checked

def box27686_22_gram742 : Tree 12 := .split 1 0x7031 1 10 (48313523612990) box27686_22_gram743 box27686_22_gram746
private theorem box27686_22_gram742_checked : box27686_22_gram742.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram741_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram742_run box27686_22_gram742_left_eq box27686_22_gram742_right_eq box27686_22_gram743_checked box27686_22_gram746_checked

private def box27686_22_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram741_right.bind (run row27686Orientation.signs 18 0x923132108273213032102130321021303210923082302130321091732173327187317031))).map Grid.toRows)
private def box27686_22_gram749_run0 : Option (Grid 12) := box27686_22_gram749_run0Rows.map Grid.ofRows
private theorem box27686_22_gram749_run0_eq : (box27686_22_gram741_right.bind (run row27686Orientation.signs 18 0x923132108273213032102130321021303210923082302130321091732173327187317031)) = box27686_22_gram749_run0 := by decide +kernel

private theorem box27686_22_gram749_run : box27686_22_gram741_right.bind (run row27686Orientation.signs 18 0x923132108273213032102130321021303210923082302130321091732173327187317031) = box27686_22_gram749_run0 :=
  box27686_22_gram749_run0_eq

private def box27686_22_gram749_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram749_run0 0 0 1 10 (48313523612990) false).map Grid.toRows)
private def box27686_22_gram749_left : Option (Grid 12) := box27686_22_gram749_leftRows.map Grid.ofRows
private theorem box27686_22_gram749_left_eq : splitChild? row27686Orientation.signs box27686_22_gram749_run0 0 0 1 10 (48313523612990) false = box27686_22_gram749_left := by decide +kernel

private def box27686_22_gram749_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram749_run0 0 0 1 10 (48313523612990) true).map Grid.toRows)
private def box27686_22_gram749_right : Option (Grid 12) := box27686_22_gram749_rightRows.map Grid.ofRows
private theorem box27686_22_gram749_right_eq : splitChild? row27686Orientation.signs box27686_22_gram749_run0 0 0 1 10 (48313523612990) true = box27686_22_gram749_right := by decide +kernel

private def box27686_22_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram749_left.bind (run row27686Orientation.signs 11 0x8190981091749783807398328732813282a1a271a251))).map Grid.toRows)
private def box27686_22_gram750_run0 : Option (Grid 12) := box27686_22_gram750_run0Rows.map Grid.ofRows
private theorem box27686_22_gram750_run0_eq : (box27686_22_gram749_left.bind (run row27686Orientation.signs 11 0x8190981091749783807398328732813282a1a271a251)) = box27686_22_gram750_run0 := by decide +kernel

private theorem box27686_22_gram750_run : box27686_22_gram749_left.bind (run row27686Orientation.signs 11 0x8190981091749783807398328732813282a1a271a251) = box27686_22_gram750_run0 :=
  box27686_22_gram750_run0_eq

def box27686_22_gram750 : Tree 12 := .close 11 0x8190981091749783807398328732813282a1a271a251
private theorem box27686_22_gram750_checked : box27686_22_gram750.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram749_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram750_run (by decide +kernel)

private def box27686_22_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram749_right.bind (run row27686Orientation.signs 3 0x42a1a471a251))).map Grid.toRows)
private def box27686_22_gram751_run0 : Option (Grid 12) := box27686_22_gram751_run0Rows.map Grid.ofRows
private theorem box27686_22_gram751_run0_eq : (box27686_22_gram749_right.bind (run row27686Orientation.signs 3 0x42a1a471a251)) = box27686_22_gram751_run0 := by decide +kernel

private theorem box27686_22_gram751_run : box27686_22_gram749_right.bind (run row27686Orientation.signs 3 0x42a1a471a251) = box27686_22_gram751_run0 :=
  box27686_22_gram751_run0_eq

private def box27686_22_gram751_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram751_run0 0 0 1 7 (-133676432210161) false).map Grid.toRows)
private def box27686_22_gram751_left : Option (Grid 12) := box27686_22_gram751_leftRows.map Grid.ofRows
private theorem box27686_22_gram751_left_eq : splitChild? row27686Orientation.signs box27686_22_gram751_run0 0 0 1 7 (-133676432210161) false = box27686_22_gram751_left := by decide +kernel

private def box27686_22_gram751_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram751_run0 0 0 1 7 (-133676432210161) true).map Grid.toRows)
private def box27686_22_gram751_right : Option (Grid 12) := box27686_22_gram751_rightRows.map Grid.ofRows
private theorem box27686_22_gram751_right_eq : splitChild? row27686Orientation.signs box27686_22_gram751_run0 0 0 1 7 (-133676432210161) true = box27686_22_gram751_right := by decide +kernel

private def box27686_22_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram751_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_22_gram752_run0 : Option (Grid 12) := box27686_22_gram752_run0Rows.map Grid.ofRows
private theorem box27686_22_gram752_run0_eq : (box27686_22_gram751_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_22_gram752_run0 := by decide +kernel

private theorem box27686_22_gram752_run : box27686_22_gram751_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_22_gram752_run0 :=
  box27686_22_gram752_run0_eq

def box27686_22_gram752 : Tree 12 := .close 1 0x3271
private theorem box27686_22_gram752_checked : box27686_22_gram752.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram751_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram752_run (by decide +kernel)

private def box27686_22_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram751_right.bind (run row27686Orientation.signs 15 0x90839873807387a1974087a3a3414031a3214372a4714371a27142717031))).map Grid.toRows)
private def box27686_22_gram753_run0 : Option (Grid 12) := box27686_22_gram753_run0Rows.map Grid.ofRows
private theorem box27686_22_gram753_run0_eq : (box27686_22_gram751_right.bind (run row27686Orientation.signs 15 0x90839873807387a1974087a3a3414031a3214372a4714371a27142717031)) = box27686_22_gram753_run0 := by decide +kernel

private theorem box27686_22_gram753_run : box27686_22_gram751_right.bind (run row27686Orientation.signs 15 0x90839873807387a1974087a3a3414031a3214372a4714371a27142717031) = box27686_22_gram753_run0 :=
  box27686_22_gram753_run0_eq

def box27686_22_gram753 : Tree 12 := .close 15 0x90839873807387a1974087a3a3414031a3214372a4714371a27142717031
private theorem box27686_22_gram753_checked : box27686_22_gram753.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram751_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram753_run (by decide +kernel)

def box27686_22_gram751 : Tree 12 := .split 3 0x42a1a471a251 1 7 (-133676432210161) box27686_22_gram752 box27686_22_gram753
private theorem box27686_22_gram751_checked : box27686_22_gram751.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram749_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram751_run box27686_22_gram751_left_eq box27686_22_gram751_right_eq box27686_22_gram752_checked box27686_22_gram753_checked

def box27686_22_gram749 : Tree 12 := .split 18 0x923132108273213032102130321021303210923082302130321091732173327187317031 1 10 (48313523612990) box27686_22_gram750 box27686_22_gram751
private theorem box27686_22_gram749_checked : box27686_22_gram749.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram741_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram749_run box27686_22_gram749_left_eq box27686_22_gram749_right_eq box27686_22_gram750_checked box27686_22_gram751_checked

def box27686_22_gram741 : Tree 12 := .split 1 0x9741 3 7 (42124539886282) box27686_22_gram742 box27686_22_gram749
private theorem box27686_22_gram741_checked : box27686_22_gram741.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram739_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram741_run box27686_22_gram741_left_eq box27686_22_gram741_right_eq box27686_22_gram742_checked box27686_22_gram749_checked

def box27686_22_gram739 : Tree 12 := .split 0 0x0 1 7 (-150586681183653) box27686_22_gram740 box27686_22_gram741
private theorem box27686_22_gram739_checked : box27686_22_gram739.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram738_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram739_run box27686_22_gram739_left_eq box27686_22_gram739_right_eq box27686_22_gram740_checked box27686_22_gram741_checked

private theorem box27686_22_gram754_run : box27686_22_gram738_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram738_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram738_right

private def box27686_22_gram754_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram738_right 0 0 1 7 (-150586681183653) false).map Grid.toRows)
private def box27686_22_gram754_left : Option (Grid 12) := box27686_22_gram754_leftRows.map Grid.ofRows
private theorem box27686_22_gram754_left_eq : splitChild? row27686Orientation.signs box27686_22_gram738_right 0 0 1 7 (-150586681183653) false = box27686_22_gram754_left := by decide +kernel

private def box27686_22_gram754_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram738_right 0 0 1 7 (-150586681183653) true).map Grid.toRows)
private def box27686_22_gram754_right : Option (Grid 12) := box27686_22_gram754_rightRows.map Grid.ofRows
private theorem box27686_22_gram754_right_eq : splitChild? row27686Orientation.signs box27686_22_gram738_right 0 0 1 7 (-150586681183653) true = box27686_22_gram754_right := by decide +kernel

private def box27686_22_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram754_left.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_22_gram755_run0 : Option (Grid 12) := box27686_22_gram755_run0Rows.map Grid.ofRows
private theorem box27686_22_gram755_run0_eq : (box27686_22_gram754_left.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_22_gram755_run0 := by decide +kernel

private theorem box27686_22_gram755_run : box27686_22_gram754_left.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_22_gram755_run0 :=
  box27686_22_gram755_run0_eq

def box27686_22_gram755 : Tree 12 := .close 3 0x321021733271
private theorem box27686_22_gram755_checked : box27686_22_gram755.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram754_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram755_run (by decide +kernel)

private def box27686_22_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram754_right.bind (run row27686Orientation.signs 1 0x9741))).map Grid.toRows)
private def box27686_22_gram756_run0 : Option (Grid 12) := box27686_22_gram756_run0Rows.map Grid.ofRows
private theorem box27686_22_gram756_run0_eq : (box27686_22_gram754_right.bind (run row27686Orientation.signs 1 0x9741)) = box27686_22_gram756_run0 := by decide +kernel

private theorem box27686_22_gram756_run : box27686_22_gram754_right.bind (run row27686Orientation.signs 1 0x9741) = box27686_22_gram756_run0 :=
  box27686_22_gram756_run0_eq

private def box27686_22_gram756_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram756_run0 0 0 3 7 (42124539886282) false).map Grid.toRows)
private def box27686_22_gram756_left : Option (Grid 12) := box27686_22_gram756_leftRows.map Grid.ofRows
private theorem box27686_22_gram756_left_eq : splitChild? row27686Orientation.signs box27686_22_gram756_run0 0 0 3 7 (42124539886282) false = box27686_22_gram756_left := by decide +kernel

private def box27686_22_gram756_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram756_run0 0 0 3 7 (42124539886282) true).map Grid.toRows)
private def box27686_22_gram756_right : Option (Grid 12) := box27686_22_gram756_rightRows.map Grid.ofRows
private theorem box27686_22_gram756_right_eq : splitChild? row27686Orientation.signs box27686_22_gram756_run0 0 0 3 7 (42124539886282) true = box27686_22_gram756_right := by decide +kernel

private def box27686_22_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram756_left.bind (run row27686Orientation.signs 2 0x91737031))).map Grid.toRows)
private def box27686_22_gram757_run0 : Option (Grid 12) := box27686_22_gram757_run0Rows.map Grid.ofRows
private theorem box27686_22_gram757_run0_eq : (box27686_22_gram756_left.bind (run row27686Orientation.signs 2 0x91737031)) = box27686_22_gram757_run0 := by decide +kernel

private theorem box27686_22_gram757_run : box27686_22_gram756_left.bind (run row27686Orientation.signs 2 0x91737031) = box27686_22_gram757_run0 :=
  box27686_22_gram757_run0_eq

private def box27686_22_gram757_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram757_run0 0 0 1 10 (93948630028776) false).map Grid.toRows)
private def box27686_22_gram757_left : Option (Grid 12) := box27686_22_gram757_leftRows.map Grid.ofRows
private theorem box27686_22_gram757_left_eq : splitChild? row27686Orientation.signs box27686_22_gram757_run0 0 0 1 10 (93948630028776) false = box27686_22_gram757_left := by decide +kernel

private def box27686_22_gram757_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram757_run0 0 0 1 10 (93948630028776) true).map Grid.toRows)
private def box27686_22_gram757_right : Option (Grid 12) := box27686_22_gram757_rightRows.map Grid.ofRows
private theorem box27686_22_gram757_right_eq : splitChild? row27686Orientation.signs box27686_22_gram757_run0 0 0 1 10 (93948630028776) true = box27686_22_gram757_right := by decide +kernel

private def box27686_22_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram757_left.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_22_gram758_run0 : Option (Grid 12) := box27686_22_gram758_run0Rows.map Grid.ofRows
private theorem box27686_22_gram758_run0_eq : (box27686_22_gram757_left.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_22_gram758_run0 := by decide +kernel

private theorem box27686_22_gram758_run : box27686_22_gram757_left.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_22_gram758_run0 :=
  box27686_22_gram758_run0_eq

private def box27686_22_gram758_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram758_run0 0 0 1 7 (-133676432210161) false).map Grid.toRows)
private def box27686_22_gram758_left : Option (Grid 12) := box27686_22_gram758_leftRows.map Grid.ofRows
private theorem box27686_22_gram758_left_eq : splitChild? row27686Orientation.signs box27686_22_gram758_run0 0 0 1 7 (-133676432210161) false = box27686_22_gram758_left := by decide +kernel

private def box27686_22_gram758_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram758_run0 0 0 1 7 (-133676432210161) true).map Grid.toRows)
private def box27686_22_gram758_right : Option (Grid 12) := box27686_22_gram758_rightRows.map Grid.ofRows
private theorem box27686_22_gram758_right_eq : splitChild? row27686Orientation.signs box27686_22_gram758_run0 0 0 1 7 (-133676432210161) true = box27686_22_gram758_right := by decide +kernel

private def box27686_22_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram758_left.bind (run row27686Orientation.signs 28 0xa9839873a3219870a94097402130321087a380a3a273a0739073a271a051a941a34140319740213032102173507375a1a471437132717031))).map Grid.toRows)
private def box27686_22_gram759_run0 : Option (Grid 12) := box27686_22_gram759_run0Rows.map Grid.ofRows
private theorem box27686_22_gram759_run0_eq : (box27686_22_gram758_left.bind (run row27686Orientation.signs 28 0xa9839873a3219870a94097402130321087a380a3a273a0739073a271a051a941a34140319740213032102173507375a1a471437132717031)) = box27686_22_gram759_run0 := by decide +kernel

private theorem box27686_22_gram759_run : box27686_22_gram758_left.bind (run row27686Orientation.signs 28 0xa9839873a3219870a94097402130321087a380a3a273a0739073a271a051a941a34140319740213032102173507375a1a471437132717031) = box27686_22_gram759_run0 :=
  box27686_22_gram759_run0_eq

def box27686_22_gram759 : Tree 12 := .close 28 0xa9839873a3219870a94097402130321087a380a3a273a0739073a271a051a941a34140319740213032102173507375a1a471437132717031
private theorem box27686_22_gram759_checked : box27686_22_gram759.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram758_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram759_run (by decide +kernel)

private def box27686_22_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram758_right.bind (run row27686Orientation.signs 11 0x987387a19870974087a380a3a073a341403143717031))).map Grid.toRows)
private def box27686_22_gram760_run0 : Option (Grid 12) := box27686_22_gram760_run0Rows.map Grid.ofRows
private theorem box27686_22_gram760_run0_eq : (box27686_22_gram758_right.bind (run row27686Orientation.signs 11 0x987387a19870974087a380a3a073a341403143717031)) = box27686_22_gram760_run0 := by decide +kernel

private theorem box27686_22_gram760_run : box27686_22_gram758_right.bind (run row27686Orientation.signs 11 0x987387a19870974087a380a3a073a341403143717031) = box27686_22_gram760_run0 :=
  box27686_22_gram760_run0_eq

def box27686_22_gram760 : Tree 12 := .close 11 0x987387a19870974087a380a3a073a341403143717031
private theorem box27686_22_gram760_checked : box27686_22_gram760.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram758_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram760_run (by decide +kernel)

def box27686_22_gram758 : Tree 12 := .split 3 0x435154a1a471 1 7 (-133676432210161) box27686_22_gram759 box27686_22_gram760
private theorem box27686_22_gram758_checked : box27686_22_gram758.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram757_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram758_run box27686_22_gram758_left_eq box27686_22_gram758_right_eq box27686_22_gram759_checked box27686_22_gram760_checked

private def box27686_22_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram757_right.bind (run row27686Orientation.signs 7 0x4351a051507375a154a1a471a941))).map Grid.toRows)
private def box27686_22_gram761_run0 : Option (Grid 12) := box27686_22_gram761_run0Rows.map Grid.ofRows
private theorem box27686_22_gram761_run0_eq : (box27686_22_gram757_right.bind (run row27686Orientation.signs 7 0x4351a051507375a154a1a471a941)) = box27686_22_gram761_run0 := by decide +kernel

private theorem box27686_22_gram761_run : box27686_22_gram757_right.bind (run row27686Orientation.signs 7 0x4351a051507375a154a1a471a941) = box27686_22_gram761_run0 :=
  box27686_22_gram761_run0_eq

private def box27686_22_gram761_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram761_run0 0 0 1 7 (-133676432210161) false).map Grid.toRows)
private def box27686_22_gram761_left : Option (Grid 12) := box27686_22_gram761_leftRows.map Grid.ofRows
private theorem box27686_22_gram761_left_eq : splitChild? row27686Orientation.signs box27686_22_gram761_run0 0 0 1 7 (-133676432210161) false = box27686_22_gram761_left := by decide +kernel

private def box27686_22_gram761_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram761_run0 0 0 1 7 (-133676432210161) true).map Grid.toRows)
private def box27686_22_gram761_right : Option (Grid 12) := box27686_22_gram761_rightRows.map Grid.ofRows
private theorem box27686_22_gram761_right_eq : splitChild? row27686Orientation.signs box27686_22_gram761_run0 0 0 1 7 (-133676432210161) true = box27686_22_gram761_right := by decide +kernel

private def box27686_22_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram761_left.bind (run row27686Orientation.signs 32 0xa094a9839073a341a321a4909870a94097402130321087a380a3a983a27390734031a321987097402130321087a380a3a273a073a2714351a3414031a370213032102173a4715471437132717031))).map Grid.toRows)
private def box27686_22_gram762_run0 : Option (Grid 12) := box27686_22_gram762_run0Rows.map Grid.ofRows
private theorem box27686_22_gram762_run0_eq : (box27686_22_gram761_left.bind (run row27686Orientation.signs 32 0xa094a9839073a341a321a4909870a94097402130321087a380a3a983a27390734031a321987097402130321087a380a3a273a073a2714351a3414031a370213032102173a4715471437132717031)) = box27686_22_gram762_run0 := by decide +kernel

private def box27686_22_gram762_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram762_run0.bind (run row27686Orientation.signs 7 0xa094a9839073a341a321a4909870))).map Grid.toRows)
private def box27686_22_gram762_run32 : Option (Grid 12) := box27686_22_gram762_run32Rows.map Grid.ofRows
private theorem box27686_22_gram762_run32_eq : (box27686_22_gram762_run0.bind (run row27686Orientation.signs 7 0xa094a9839073a341a321a4909870)) = box27686_22_gram762_run32 := by decide +kernel

private theorem box27686_22_gram762_run : box27686_22_gram761_left.bind (run row27686Orientation.signs 39 0xa094a9839073a341a321a4909870a94097402130321087a380a3a983a27390734031a321987097402130321087a380a3a273a073a2714351a3414031a370213032102173a4715471437132717031) = box27686_22_gram762_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xa094a9839073a341a321a4909870a94097402130321087a380a3a983a27390734031a321987097402130321087a380a3a273a073a2714351a3414031a370213032102173a4715471437132717031 box27686_22_gram762_run0_eq (box27686_22_gram762_run32_eq)

def box27686_22_gram762 : Tree 12 := .close 39 0xa094a9839073a341a321a4909870a94097402130321087a380a3a983a27390734031a321987097402130321087a380a3a273a073a2714351a3414031a370213032102173a4715471437132717031
private theorem box27686_22_gram762_checked : box27686_22_gram762.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram761_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram762_run (by decide +kernel)

private def box27686_22_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram761_right.bind (run row27686Orientation.signs 12 0xa094a9839870974087a380a3a073a3414031a47143717031))).map Grid.toRows)
private def box27686_22_gram763_run0 : Option (Grid 12) := box27686_22_gram763_run0Rows.map Grid.ofRows
private theorem box27686_22_gram763_run0_eq : (box27686_22_gram761_right.bind (run row27686Orientation.signs 12 0xa094a9839870974087a380a3a073a3414031a47143717031)) = box27686_22_gram763_run0 := by decide +kernel

private theorem box27686_22_gram763_run : box27686_22_gram761_right.bind (run row27686Orientation.signs 12 0xa094a9839870974087a380a3a073a3414031a47143717031) = box27686_22_gram763_run0 :=
  box27686_22_gram763_run0_eq

def box27686_22_gram763 : Tree 12 := .close 12 0xa094a9839870974087a380a3a073a3414031a47143717031
private theorem box27686_22_gram763_checked : box27686_22_gram763.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram761_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram763_run (by decide +kernel)

def box27686_22_gram761 : Tree 12 := .split 7 0x4351a051507375a154a1a471a941 1 7 (-133676432210161) box27686_22_gram762 box27686_22_gram763
private theorem box27686_22_gram761_checked : box27686_22_gram761.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram757_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram761_run box27686_22_gram761_left_eq box27686_22_gram761_right_eq box27686_22_gram762_checked box27686_22_gram763_checked

def box27686_22_gram757 : Tree 12 := .split 2 0x91737031 1 10 (93948630028776) box27686_22_gram758 box27686_22_gram761
private theorem box27686_22_gram757_checked : box27686_22_gram757.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram756_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram757_run box27686_22_gram757_left_eq box27686_22_gram757_right_eq box27686_22_gram758_checked box27686_22_gram761_checked

private def box27686_22_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram756_right.bind (run row27686Orientation.signs 12 0x321070322130321021303210213032102130917343713271))).map Grid.toRows)
private def box27686_22_gram764_run0 : Option (Grid 12) := box27686_22_gram764_run0Rows.map Grid.ofRows
private theorem box27686_22_gram764_run0_eq : (box27686_22_gram756_right.bind (run row27686Orientation.signs 12 0x321070322130321021303210213032102130917343713271)) = box27686_22_gram764_run0 := by decide +kernel

private theorem box27686_22_gram764_run : box27686_22_gram756_right.bind (run row27686Orientation.signs 12 0x321070322130321021303210213032102130917343713271) = box27686_22_gram764_run0 :=
  box27686_22_gram764_run0_eq

private def box27686_22_gram764_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram764_run0 0 0 1 10 (93948630028776) false).map Grid.toRows)
private def box27686_22_gram764_left : Option (Grid 12) := box27686_22_gram764_leftRows.map Grid.ofRows
private theorem box27686_22_gram764_left_eq : splitChild? row27686Orientation.signs box27686_22_gram764_run0 0 0 1 10 (93948630028776) false = box27686_22_gram764_left := by decide +kernel

private def box27686_22_gram764_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram764_run0 0 0 1 10 (93948630028776) true).map Grid.toRows)
private def box27686_22_gram764_right : Option (Grid 12) := box27686_22_gram764_rightRows.map Grid.ofRows
private theorem box27686_22_gram764_right_eq : splitChild? row27686Orientation.signs box27686_22_gram764_run0 0 0 1 10 (93948630028776) true = box27686_22_gram764_right := by decide +kernel

private def box27686_22_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram764_left.bind (run row27686Orientation.signs 4 0xa273435154a1a471))).map Grid.toRows)
private def box27686_22_gram765_run0 : Option (Grid 12) := box27686_22_gram765_run0Rows.map Grid.ofRows
private theorem box27686_22_gram765_run0_eq : (box27686_22_gram764_left.bind (run row27686Orientation.signs 4 0xa273435154a1a471)) = box27686_22_gram765_run0 := by decide +kernel

private theorem box27686_22_gram765_run : box27686_22_gram764_left.bind (run row27686Orientation.signs 4 0xa273435154a1a471) = box27686_22_gram765_run0 :=
  box27686_22_gram765_run0_eq

private def box27686_22_gram765_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram765_run0 0 0 1 7 (-133676432210161) false).map Grid.toRows)
private def box27686_22_gram765_left : Option (Grid 12) := box27686_22_gram765_leftRows.map Grid.ofRows
private theorem box27686_22_gram765_left_eq : splitChild? row27686Orientation.signs box27686_22_gram765_run0 0 0 1 7 (-133676432210161) false = box27686_22_gram765_left := by decide +kernel

private def box27686_22_gram765_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram765_run0 0 0 1 7 (-133676432210161) true).map Grid.toRows)
private def box27686_22_gram765_right : Option (Grid 12) := box27686_22_gram765_rightRows.map Grid.ofRows
private theorem box27686_22_gram765_right_eq : splitChild? row27686Orientation.signs box27686_22_gram765_run0 0 0 1 7 (-133676432210161) true = box27686_22_gram765_right := by decide +kernel

private def box27686_22_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram765_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_22_gram766_run0 : Option (Grid 12) := box27686_22_gram766_run0Rows.map Grid.ofRows
private theorem box27686_22_gram766_run0_eq : (box27686_22_gram765_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_22_gram766_run0 := by decide +kernel

private theorem box27686_22_gram766_run : box27686_22_gram765_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_22_gram766_run0 :=
  box27686_22_gram766_run0_eq

def box27686_22_gram766 : Tree 12 := .close 1 0x3271
private theorem box27686_22_gram766_checked : box27686_22_gram766.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram765_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram766_run (by decide +kernel)

private def box27686_22_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram765_right.bind (run row27686Orientation.signs 24 0x978387a198a087a09740a983a07380739871403187a34351a051a941a341a321507375a154a1a4714371a27197417031))).map Grid.toRows)
private def box27686_22_gram767_run0 : Option (Grid 12) := box27686_22_gram767_run0Rows.map Grid.ofRows
private theorem box27686_22_gram767_run0_eq : (box27686_22_gram765_right.bind (run row27686Orientation.signs 24 0x978387a198a087a09740a983a07380739871403187a34351a051a941a341a321507375a154a1a4714371a27197417031)) = box27686_22_gram767_run0 := by decide +kernel

private theorem box27686_22_gram767_run : box27686_22_gram765_right.bind (run row27686Orientation.signs 24 0x978387a198a087a09740a983a07380739871403187a34351a051a941a341a321507375a154a1a4714371a27197417031) = box27686_22_gram767_run0 :=
  box27686_22_gram767_run0_eq

def box27686_22_gram767 : Tree 12 := .close 24 0x978387a198a087a09740a983a07380739871403187a34351a051a941a341a321507375a154a1a4714371a27197417031
private theorem box27686_22_gram767_checked : box27686_22_gram767.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram765_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram767_run (by decide +kernel)

def box27686_22_gram765 : Tree 12 := .split 4 0xa273435154a1a471 1 7 (-133676432210161) box27686_22_gram766 box27686_22_gram767
private theorem box27686_22_gram765_checked : box27686_22_gram765.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram764_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram765_run box27686_22_gram765_left_eq box27686_22_gram765_right_eq box27686_22_gram766_checked box27686_22_gram767_checked

private def box27686_22_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram764_right.bind (run row27686Orientation.signs 17 0x87a3a273a321a273a321a273a341a321a2734351a051a341507375a154a1a471a941))).map Grid.toRows)
private def box27686_22_gram768_run0 : Option (Grid 12) := box27686_22_gram768_run0Rows.map Grid.ofRows
private theorem box27686_22_gram768_run0_eq : (box27686_22_gram764_right.bind (run row27686Orientation.signs 17 0x87a3a273a321a273a321a273a341a321a2734351a051a341507375a154a1a471a941)) = box27686_22_gram768_run0 := by decide +kernel

private theorem box27686_22_gram768_run : box27686_22_gram764_right.bind (run row27686Orientation.signs 17 0x87a3a273a321a273a321a273a341a321a2734351a051a341507375a154a1a471a941) = box27686_22_gram768_run0 :=
  box27686_22_gram768_run0_eq

private def box27686_22_gram768_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram768_run0 0 0 1 7 (-133676432210161) false).map Grid.toRows)
private def box27686_22_gram768_left : Option (Grid 12) := box27686_22_gram768_leftRows.map Grid.ofRows
private theorem box27686_22_gram768_left_eq : splitChild? row27686Orientation.signs box27686_22_gram768_run0 0 0 1 7 (-133676432210161) false = box27686_22_gram768_left := by decide +kernel

private def box27686_22_gram768_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram768_run0 0 0 1 7 (-133676432210161) true).map Grid.toRows)
private def box27686_22_gram768_right : Option (Grid 12) := box27686_22_gram768_rightRows.map Grid.ofRows
private theorem box27686_22_gram768_right_eq : splitChild? row27686Orientation.signs box27686_22_gram768_run0 0 0 1 7 (-133676432210161) true = box27686_22_gram768_right := by decide +kernel

private def box27686_22_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram768_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_22_gram769_run0 : Option (Grid 12) := box27686_22_gram769_run0Rows.map Grid.ofRows
private theorem box27686_22_gram769_run0_eq : (box27686_22_gram768_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_22_gram769_run0 := by decide +kernel

private theorem box27686_22_gram769_run : box27686_22_gram768_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_22_gram769_run0 :=
  box27686_22_gram769_run0_eq

def box27686_22_gram769 : Tree 12 := .close 1 0x3271
private theorem box27686_22_gram769_checked : box27686_22_gram769.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram768_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram769_run (by decide +kernel)

private def box27686_22_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram768_right.bind (run row27686Orientation.signs 30 0xa094a983a32198a09870a940974087a3a983a273a0738073a3414031a3219870974087a3a2734351a3414031a321807354a1a4714371a27187317031))).map Grid.toRows)
private def box27686_22_gram770_run0 : Option (Grid 12) := box27686_22_gram770_run0Rows.map Grid.ofRows
private theorem box27686_22_gram770_run0_eq : (box27686_22_gram768_right.bind (run row27686Orientation.signs 30 0xa094a983a32198a09870a940974087a3a983a273a0738073a3414031a3219870974087a3a2734351a3414031a321807354a1a4714371a27187317031)) = box27686_22_gram770_run0 := by decide +kernel

private theorem box27686_22_gram770_run : box27686_22_gram768_right.bind (run row27686Orientation.signs 30 0xa094a983a32198a09870a940974087a3a983a273a0738073a3414031a3219870974087a3a2734351a3414031a321807354a1a4714371a27187317031) = box27686_22_gram770_run0 :=
  box27686_22_gram770_run0_eq

def box27686_22_gram770 : Tree 12 := .close 30 0xa094a983a32198a09870a940974087a3a983a273a0738073a3414031a3219870974087a3a2734351a3414031a321807354a1a4714371a27187317031
private theorem box27686_22_gram770_checked : box27686_22_gram770.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram768_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram770_run (by decide +kernel)

def box27686_22_gram768 : Tree 12 := .split 17 0x87a3a273a321a273a321a273a341a321a2734351a051a341507375a154a1a471a941 1 7 (-133676432210161) box27686_22_gram769 box27686_22_gram770
private theorem box27686_22_gram768_checked : box27686_22_gram768.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram764_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram768_run box27686_22_gram768_left_eq box27686_22_gram768_right_eq box27686_22_gram769_checked box27686_22_gram770_checked

def box27686_22_gram764 : Tree 12 := .split 12 0x321070322130321021303210213032102130917343713271 1 10 (93948630028776) box27686_22_gram765 box27686_22_gram768
private theorem box27686_22_gram764_checked : box27686_22_gram764.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram756_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram764_run box27686_22_gram764_left_eq box27686_22_gram764_right_eq box27686_22_gram765_checked box27686_22_gram768_checked

def box27686_22_gram756 : Tree 12 := .split 1 0x9741 3 7 (42124539886282) box27686_22_gram757 box27686_22_gram764
private theorem box27686_22_gram756_checked : box27686_22_gram756.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram754_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram756_run box27686_22_gram756_left_eq box27686_22_gram756_right_eq box27686_22_gram757_checked box27686_22_gram764_checked

def box27686_22_gram754 : Tree 12 := .split 0 0x0 1 7 (-150586681183653) box27686_22_gram755 box27686_22_gram756
private theorem box27686_22_gram754_checked : box27686_22_gram754.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram738_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram754_run box27686_22_gram754_left_eq box27686_22_gram754_right_eq box27686_22_gram755_checked box27686_22_gram756_checked

def box27686_22_gram738 : Tree 12 := .split 0 0x0 1 10 (71131076820883) box27686_22_gram739 box27686_22_gram754
private theorem box27686_22_gram738_checked : box27686_22_gram738.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram737_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram738_run box27686_22_gram738_left_eq box27686_22_gram738_right_eq box27686_22_gram739_checked box27686_22_gram754_checked

private def box27686_22_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram737_right.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_22_gram771_run0 : Option (Grid 12) := box27686_22_gram771_run0Rows.map Grid.ofRows
private theorem box27686_22_gram771_run0_eq : (box27686_22_gram737_right.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_22_gram771_run0 := by decide +kernel

private theorem box27686_22_gram771_run : box27686_22_gram737_right.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_22_gram771_run0 :=
  box27686_22_gram771_run0_eq

def box27686_22_gram771 : Tree 12 := .close 3 0x321021733271
private theorem box27686_22_gram771_checked : box27686_22_gram771.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram737_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram771_run (by decide +kernel)

def box27686_22_gram737 : Tree 12 := .split 0 0x0 3 7 (65826233626562) box27686_22_gram738 box27686_22_gram771
theorem box27686_22_gram737_checked : box27686_22_gram737.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram736_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram737_run box27686_22_gram737_left_eq box27686_22_gram737_right_eq box27686_22_gram738_checked box27686_22_gram771_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
