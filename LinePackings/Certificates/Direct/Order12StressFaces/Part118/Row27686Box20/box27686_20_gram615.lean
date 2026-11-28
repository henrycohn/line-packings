module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_20_gram615_run : box27686_20_gram614_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram614_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram614_left

private def box27686_20_gram615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram614_left 0 0 3 7 (65107119712877) false).map Grid.toRows)
private def box27686_20_gram615_left : Option (Grid 12) := box27686_20_gram615_leftRows.map Grid.ofRows
private theorem box27686_20_gram615_left_eq : splitChild? row27686Orientation.signs box27686_20_gram614_left 0 0 3 7 (65107119712877) false = box27686_20_gram615_left := by decide +kernel

private def box27686_20_gram615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram614_left 0 0 3 7 (65107119712877) true).map Grid.toRows)
private def box27686_20_gram615_right : Option (Grid 12) := box27686_20_gram615_rightRows.map Grid.ofRows
private theorem box27686_20_gram615_right_eq : splitChild? row27686Orientation.signs box27686_20_gram614_left 0 0 3 7 (65107119712877) true = box27686_20_gram615_right := by decide +kernel

private theorem box27686_20_gram616_run : box27686_20_gram615_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram615_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram615_left

private def box27686_20_gram616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram615_left 0 0 1 10 (70221029188514) false).map Grid.toRows)
private def box27686_20_gram616_left : Option (Grid 12) := box27686_20_gram616_leftRows.map Grid.ofRows
private theorem box27686_20_gram616_left_eq : splitChild? row27686Orientation.signs box27686_20_gram615_left 0 0 1 10 (70221029188514) false = box27686_20_gram616_left := by decide +kernel

private def box27686_20_gram616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram615_left 0 0 1 10 (70221029188514) true).map Grid.toRows)
private def box27686_20_gram616_right : Option (Grid 12) := box27686_20_gram616_rightRows.map Grid.ofRows
private theorem box27686_20_gram616_right_eq : splitChild? row27686Orientation.signs box27686_20_gram615_left 0 0 1 10 (70221029188514) true = box27686_20_gram616_right := by decide +kernel

private theorem box27686_20_gram617_run : box27686_20_gram616_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram616_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram616_left

private def box27686_20_gram617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram616_left 0 0 1 7 (-151419485773518) false).map Grid.toRows)
private def box27686_20_gram617_left : Option (Grid 12) := box27686_20_gram617_leftRows.map Grid.ofRows
private theorem box27686_20_gram617_left_eq : splitChild? row27686Orientation.signs box27686_20_gram616_left 0 0 1 7 (-151419485773518) false = box27686_20_gram617_left := by decide +kernel

private def box27686_20_gram617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram616_left 0 0 1 7 (-151419485773518) true).map Grid.toRows)
private def box27686_20_gram617_right : Option (Grid 12) := box27686_20_gram617_rightRows.map Grid.ofRows
private theorem box27686_20_gram617_right_eq : splitChild? row27686Orientation.signs box27686_20_gram616_left 0 0 1 7 (-151419485773518) true = box27686_20_gram617_right := by decide +kernel

private def box27686_20_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram617_left.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_20_gram618_run0 : Option (Grid 12) := box27686_20_gram618_run0Rows.map Grid.ofRows
private theorem box27686_20_gram618_run0_eq : (box27686_20_gram617_left.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_20_gram618_run0 := by decide +kernel

private theorem box27686_20_gram618_run : box27686_20_gram617_left.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_20_gram618_run0 :=
  box27686_20_gram618_run0_eq

def box27686_20_gram618 : Tree 12 := .close 3 0x321021733271
private theorem box27686_20_gram618_checked : box27686_20_gram618.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram617_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram618_run (by decide +kernel)

private def box27686_20_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram617_right.bind (run row27686Orientation.signs 1 0x9741))).map Grid.toRows)
private def box27686_20_gram619_run0 : Option (Grid 12) := box27686_20_gram619_run0Rows.map Grid.ofRows
private theorem box27686_20_gram619_run0_eq : (box27686_20_gram617_right.bind (run row27686Orientation.signs 1 0x9741)) = box27686_20_gram619_run0 := by decide +kernel

private theorem box27686_20_gram619_run : box27686_20_gram617_right.bind (run row27686Orientation.signs 1 0x9741) = box27686_20_gram619_run0 :=
  box27686_20_gram619_run0_eq

private def box27686_20_gram619_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram619_run0 0 0 3 7 (41347146304805) false).map Grid.toRows)
private def box27686_20_gram619_left : Option (Grid 12) := box27686_20_gram619_leftRows.map Grid.ofRows
private theorem box27686_20_gram619_left_eq : splitChild? row27686Orientation.signs box27686_20_gram619_run0 0 0 3 7 (41347146304805) false = box27686_20_gram619_left := by decide +kernel

private def box27686_20_gram619_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram619_run0 0 0 3 7 (41347146304805) true).map Grid.toRows)
private def box27686_20_gram619_right : Option (Grid 12) := box27686_20_gram619_rightRows.map Grid.ofRows
private theorem box27686_20_gram619_right_eq : splitChild? row27686Orientation.signs box27686_20_gram619_run0 0 0 3 7 (41347146304805) true = box27686_20_gram619_right := by decide +kernel

private def box27686_20_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram619_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_20_gram620_run0 : Option (Grid 12) := box27686_20_gram620_run0Rows.map Grid.ofRows
private theorem box27686_20_gram620_run0_eq : (box27686_20_gram619_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_20_gram620_run0 := by decide +kernel

private theorem box27686_20_gram620_run : box27686_20_gram619_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_20_gram620_run0 :=
  box27686_20_gram620_run0_eq

private def box27686_20_gram620_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram620_run0 0 0 1 10 (47313374026382) false).map Grid.toRows)
private def box27686_20_gram620_left : Option (Grid 12) := box27686_20_gram620_leftRows.map Grid.ofRows
private theorem box27686_20_gram620_left_eq : splitChild? row27686Orientation.signs box27686_20_gram620_run0 0 0 1 10 (47313374026382) false = box27686_20_gram620_left := by decide +kernel

private def box27686_20_gram620_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram620_run0 0 0 1 10 (47313374026382) true).map Grid.toRows)
private def box27686_20_gram620_right : Option (Grid 12) := box27686_20_gram620_rightRows.map Grid.ofRows
private theorem box27686_20_gram620_right_eq : splitChild? row27686Orientation.signs box27686_20_gram620_run0 0 0 1 10 (47313374026382) true = box27686_20_gram620_right := by decide +kernel

private def box27686_20_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram620_left.bind (run row27686Orientation.signs 24 0x76536370765360726370765360726370765360726370765360726370632076536072632076536072765275a154a152a1))).map Grid.toRows)
private def box27686_20_gram621_run0 : Option (Grid 12) := box27686_20_gram621_run0Rows.map Grid.ofRows
private theorem box27686_20_gram621_run0_eq : (box27686_20_gram620_left.bind (run row27686Orientation.signs 24 0x76536370765360726370765360726370765360726370765360726370632076536072632076536072765275a154a152a1)) = box27686_20_gram621_run0 := by decide +kernel

private theorem box27686_20_gram621_run : box27686_20_gram620_left.bind (run row27686Orientation.signs 24 0x76536370765360726370765360726370765360726370765360726370632076536072632076536072765275a154a152a1) = box27686_20_gram621_run0 :=
  box27686_20_gram621_run0_eq

private def box27686_20_gram621_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram621_run0 0 0 1 7 (-133727912643149) false).map Grid.toRows)
private def box27686_20_gram621_left : Option (Grid 12) := box27686_20_gram621_leftRows.map Grid.ofRows
private theorem box27686_20_gram621_left_eq : splitChild? row27686Orientation.signs box27686_20_gram621_run0 0 0 1 7 (-133727912643149) false = box27686_20_gram621_left := by decide +kernel

private def box27686_20_gram621_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram621_run0 0 0 1 7 (-133727912643149) true).map Grid.toRows)
private def box27686_20_gram621_right : Option (Grid 12) := box27686_20_gram621_rightRows.map Grid.ofRows
private theorem box27686_20_gram621_right_eq : splitChild? row27686Orientation.signs box27686_20_gram621_run0 0 0 1 7 (-133727912643149) true = box27686_20_gram621_right := by decide +kernel

private def box27686_20_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram621_left.bind (run row27686Orientation.signs 32 0xa971973197a0a94071a5a17591a490a4a094a983a0839073986375637653a072a15286a1a271a651a251a941a341403153219670637097402130321052a721a7437664a561a5a67564756375a275527391736173756376536372607275a1a47154714371a27132717031))).map Grid.toRows)
private def box27686_20_gram622_run0 : Option (Grid 12) := box27686_20_gram622_run0Rows.map Grid.ofRows
private theorem box27686_20_gram622_run0_eq : (box27686_20_gram621_left.bind (run row27686Orientation.signs 32 0xa971973197a0a94071a5a17591a490a4a094a983a0839073986375637653a072a15286a1a271a651a251a941a341403153219670637097402130321052a721a7437664a561a5a67564756375a275527391736173756376536372607275a1a47154714371a27132717031)) = box27686_20_gram622_run0 := by decide +kernel

private def box27686_20_gram622_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram622_run0.bind (run row27686Orientation.signs 21 0xa971973197a0a94071a5a17591a490a4a094a983a0839073986375637653a072a15286a1a271a651a251))).map Grid.toRows)
private def box27686_20_gram622_run32 : Option (Grid 12) := box27686_20_gram622_run32Rows.map Grid.ofRows
private theorem box27686_20_gram622_run32_eq : (box27686_20_gram622_run0.bind (run row27686Orientation.signs 21 0xa971973197a0a94071a5a17591a490a4a094a983a0839073986375637653a072a15286a1a271a651a251)) = box27686_20_gram622_run32 := by decide +kernel

private theorem box27686_20_gram622_run : box27686_20_gram621_left.bind (run row27686Orientation.signs 53 0xa971973197a0a94071a5a17591a490a4a094a983a0839073986375637653a072a15286a1a271a651a251a941a341403153219670637097402130321052a721a7437664a561a5a67564756375a275527391736173756376536372607275a1a47154714371a27132717031) = box27686_20_gram622_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0xa971973197a0a94071a5a17591a490a4a094a983a0839073986375637653a072a15286a1a271a651a251a941a341403153219670637097402130321052a721a7437664a561a5a67564756375a275527391736173756376536372607275a1a47154714371a27132717031 box27686_20_gram622_run0_eq (box27686_20_gram622_run32_eq)

def box27686_20_gram622 : Tree 12 := .close 53 0xa971973197a0a94071a5a17591a490a4a094a983a0839073986375637653a072a15286a1a271a651a251a941a341403153219670637097402130321052a721a7437664a561a5a67564756375a275527391736173756376536372607275a1a47154714371a27132717031
private theorem box27686_20_gram622_checked : box27686_20_gram622.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram621_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram622_run (by decide +kernel)

private def box27686_20_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram621_right.bind (run row27686Orientation.signs 13 0x987387a19870974087a380a3a083a341403143714370a4717031))).map Grid.toRows)
private def box27686_20_gram623_run0 : Option (Grid 12) := box27686_20_gram623_run0Rows.map Grid.ofRows
private theorem box27686_20_gram623_run0_eq : (box27686_20_gram621_right.bind (run row27686Orientation.signs 13 0x987387a19870974087a380a3a083a341403143714370a4717031)) = box27686_20_gram623_run0 := by decide +kernel

private theorem box27686_20_gram623_run : box27686_20_gram621_right.bind (run row27686Orientation.signs 13 0x987387a19870974087a380a3a083a341403143714370a4717031) = box27686_20_gram623_run0 :=
  box27686_20_gram623_run0_eq

def box27686_20_gram623 : Tree 12 := .close 13 0x987387a19870974087a380a3a083a341403143714370a4717031
private theorem box27686_20_gram623_checked : box27686_20_gram623.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram621_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram623_run (by decide +kernel)

def box27686_20_gram621 : Tree 12 := .split 24 0x76536370765360726370765360726370765360726370765360726370632076536072632076536072765275a154a152a1 1 7 (-133727912643149) box27686_20_gram622 box27686_20_gram623
private theorem box27686_20_gram621_checked : box27686_20_gram621.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram620_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram621_run box27686_20_gram621_left_eq box27686_20_gram621_right_eq box27686_20_gram622_checked box27686_20_gram623_checked

private theorem box27686_20_gram624_run : box27686_20_gram620_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram620_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram620_right

private def box27686_20_gram624_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram620_right 0 0 1 7 (-133727912643149) false).map Grid.toRows)
private def box27686_20_gram624_left : Option (Grid 12) := box27686_20_gram624_leftRows.map Grid.ofRows
private theorem box27686_20_gram624_left_eq : splitChild? row27686Orientation.signs box27686_20_gram620_right 0 0 1 7 (-133727912643149) false = box27686_20_gram624_left := by decide +kernel

private def box27686_20_gram624_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram620_right 0 0 1 7 (-133727912643149) true).map Grid.toRows)
private def box27686_20_gram624_right : Option (Grid 12) := box27686_20_gram624_rightRows.map Grid.ofRows
private theorem box27686_20_gram624_right_eq : splitChild? row27686Orientation.signs box27686_20_gram620_right 0 0 1 7 (-133727912643149) true = box27686_20_gram624_right := by decide +kernel

private def box27686_20_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram624_left.bind (run row27686Orientation.signs 24 0x90a8a094a983a07380739871a3419870974087a380a3a07390734371a941a34140314370974091749173a47143717031))).map Grid.toRows)
private def box27686_20_gram625_run0 : Option (Grid 12) := box27686_20_gram625_run0Rows.map Grid.ofRows
private theorem box27686_20_gram625_run0_eq : (box27686_20_gram624_left.bind (run row27686Orientation.signs 24 0x90a8a094a983a07380739871a3419870974087a380a3a07390734371a941a34140314370974091749173a47143717031)) = box27686_20_gram625_run0 := by decide +kernel

private theorem box27686_20_gram625_run : box27686_20_gram624_left.bind (run row27686Orientation.signs 24 0x90a8a094a983a07380739871a3419870974087a380a3a07390734371a941a34140314370974091749173a47143717031) = box27686_20_gram625_run0 :=
  box27686_20_gram625_run0_eq

def box27686_20_gram625 : Tree 12 := .close 24 0x90a8a094a983a07380739871a3419870974087a380a3a07390734371a941a34140314370974091749173a47143717031
private theorem box27686_20_gram625_checked : box27686_20_gram625.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram624_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram625_run (by decide +kernel)

private def box27686_20_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram624_right.bind (run row27686Orientation.signs 12 0x987387a19870974087a3a34140314371435154a1a4717031))).map Grid.toRows)
private def box27686_20_gram626_run0 : Option (Grid 12) := box27686_20_gram626_run0Rows.map Grid.ofRows
private theorem box27686_20_gram626_run0_eq : (box27686_20_gram624_right.bind (run row27686Orientation.signs 12 0x987387a19870974087a3a34140314371435154a1a4717031)) = box27686_20_gram626_run0 := by decide +kernel

private theorem box27686_20_gram626_run : box27686_20_gram624_right.bind (run row27686Orientation.signs 12 0x987387a19870974087a3a34140314371435154a1a4717031) = box27686_20_gram626_run0 :=
  box27686_20_gram626_run0_eq

def box27686_20_gram626 : Tree 12 := .close 12 0x987387a19870974087a3a34140314371435154a1a4717031
private theorem box27686_20_gram626_checked : box27686_20_gram626.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram624_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram626_run (by decide +kernel)

def box27686_20_gram624 : Tree 12 := .split 0 0x0 1 7 (-133727912643149) box27686_20_gram625 box27686_20_gram626
private theorem box27686_20_gram624_checked : box27686_20_gram624.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram620_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram624_run box27686_20_gram624_left_eq box27686_20_gram624_right_eq box27686_20_gram625_checked box27686_20_gram626_checked

def box27686_20_gram620 : Tree 12 := .split 1 0x7031 1 10 (47313374026382) box27686_20_gram621 box27686_20_gram624
private theorem box27686_20_gram620_checked : box27686_20_gram620.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram619_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram620_run box27686_20_gram620_left_eq box27686_20_gram620_right_eq box27686_20_gram621_checked box27686_20_gram624_checked

private def box27686_20_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram619_right.bind (run row27686Orientation.signs 15 0x827350212130321092312130321021303210923082302130917332717031))).map Grid.toRows)
private def box27686_20_gram627_run0 : Option (Grid 12) := box27686_20_gram627_run0Rows.map Grid.ofRows
private theorem box27686_20_gram627_run0_eq : (box27686_20_gram619_right.bind (run row27686Orientation.signs 15 0x827350212130321092312130321021303210923082302130917332717031)) = box27686_20_gram627_run0 := by decide +kernel

private theorem box27686_20_gram627_run : box27686_20_gram619_right.bind (run row27686Orientation.signs 15 0x827350212130321092312130321021303210923082302130917332717031) = box27686_20_gram627_run0 :=
  box27686_20_gram627_run0_eq

private def box27686_20_gram627_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram627_run0 0 0 1 10 (47313374026382) false).map Grid.toRows)
private def box27686_20_gram627_left : Option (Grid 12) := box27686_20_gram627_leftRows.map Grid.ofRows
private theorem box27686_20_gram627_left_eq : splitChild? row27686Orientation.signs box27686_20_gram627_run0 0 0 1 10 (47313374026382) false = box27686_20_gram627_left := by decide +kernel

private def box27686_20_gram627_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram627_run0 0 0 1 10 (47313374026382) true).map Grid.toRows)
private def box27686_20_gram627_right : Option (Grid 12) := box27686_20_gram627_rightRows.map Grid.ofRows
private theorem box27686_20_gram627_right_eq : splitChild? row27686Orientation.signs box27686_20_gram627_run0 0 0 1 10 (47313374026382) true = box27686_20_gram627_right := by decide +kernel

private def box27686_20_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram627_left.bind (run row27686Orientation.signs 18 0x87a1874184a08490983084a784938073a08243729832873282a142a1a471a271a251a051))).map Grid.toRows)
private def box27686_20_gram628_run0 : Option (Grid 12) := box27686_20_gram628_run0Rows.map Grid.ofRows
private theorem box27686_20_gram628_run0_eq : (box27686_20_gram627_left.bind (run row27686Orientation.signs 18 0x87a1874184a08490983084a784938073a08243729832873282a142a1a471a271a251a051)) = box27686_20_gram628_run0 := by decide +kernel

private theorem box27686_20_gram628_run : box27686_20_gram627_left.bind (run row27686Orientation.signs 18 0x87a1874184a08490983084a784938073a08243729832873282a142a1a471a271a251a051) = box27686_20_gram628_run0 :=
  box27686_20_gram628_run0_eq

def box27686_20_gram628 : Tree 12 := .close 18 0x87a1874184a08490983084a784938073a08243729832873282a142a1a471a271a251a051
private theorem box27686_20_gram628_checked : box27686_20_gram628.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram627_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram628_run (by decide +kernel)

private def box27686_20_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram627_right.bind (run row27686Orientation.signs 3 0x42a1a471a251))).map Grid.toRows)
private def box27686_20_gram629_run0 : Option (Grid 12) := box27686_20_gram629_run0Rows.map Grid.ofRows
private theorem box27686_20_gram629_run0_eq : (box27686_20_gram627_right.bind (run row27686Orientation.signs 3 0x42a1a471a251)) = box27686_20_gram629_run0 := by decide +kernel

private theorem box27686_20_gram629_run : box27686_20_gram627_right.bind (run row27686Orientation.signs 3 0x42a1a471a251) = box27686_20_gram629_run0 :=
  box27686_20_gram629_run0_eq

private def box27686_20_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram629_run0 0 0 1 7 (-133727912643149) false).map Grid.toRows)
private def box27686_20_gram629_left : Option (Grid 12) := box27686_20_gram629_leftRows.map Grid.ofRows
private theorem box27686_20_gram629_left_eq : splitChild? row27686Orientation.signs box27686_20_gram629_run0 0 0 1 7 (-133727912643149) false = box27686_20_gram629_left := by decide +kernel

private def box27686_20_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram629_run0 0 0 1 7 (-133727912643149) true).map Grid.toRows)
private def box27686_20_gram629_right : Option (Grid 12) := box27686_20_gram629_rightRows.map Grid.ofRows
private theorem box27686_20_gram629_right_eq : splitChild? row27686Orientation.signs box27686_20_gram629_run0 0 0 1 7 (-133727912643149) true = box27686_20_gram629_right := by decide +kernel

private def box27686_20_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram629_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_20_gram630_run0 : Option (Grid 12) := box27686_20_gram630_run0Rows.map Grid.ofRows
private theorem box27686_20_gram630_run0_eq : (box27686_20_gram629_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_20_gram630_run0 := by decide +kernel

private theorem box27686_20_gram630_run : box27686_20_gram629_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_20_gram630_run0 :=
  box27686_20_gram630_run0_eq

def box27686_20_gram630 : Tree 12 := .close 1 0x3271
private theorem box27686_20_gram630_checked : box27686_20_gram630.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram629_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram630_run (by decide +kernel)

private def box27686_20_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram629_right.bind (run row27686Orientation.signs 24 0x817484938173847287a19871872187908073873282a18273974087a3a3414031a3214372a4714371a271427197417031))).map Grid.toRows)
private def box27686_20_gram631_run0 : Option (Grid 12) := box27686_20_gram631_run0Rows.map Grid.ofRows
private theorem box27686_20_gram631_run0_eq : (box27686_20_gram629_right.bind (run row27686Orientation.signs 24 0x817484938173847287a19871872187908073873282a18273974087a3a3414031a3214372a4714371a271427197417031)) = box27686_20_gram631_run0 := by decide +kernel

private theorem box27686_20_gram631_run : box27686_20_gram629_right.bind (run row27686Orientation.signs 24 0x817484938173847287a19871872187908073873282a18273974087a3a3414031a3214372a4714371a271427197417031) = box27686_20_gram631_run0 :=
  box27686_20_gram631_run0_eq

def box27686_20_gram631 : Tree 12 := .close 24 0x817484938173847287a19871872187908073873282a18273974087a3a3414031a3214372a4714371a271427197417031
private theorem box27686_20_gram631_checked : box27686_20_gram631.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram629_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram631_run (by decide +kernel)

def box27686_20_gram629 : Tree 12 := .split 3 0x42a1a471a251 1 7 (-133727912643149) box27686_20_gram630 box27686_20_gram631
private theorem box27686_20_gram629_checked : box27686_20_gram629.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram627_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram629_run box27686_20_gram629_left_eq box27686_20_gram629_right_eq box27686_20_gram630_checked box27686_20_gram631_checked

def box27686_20_gram627 : Tree 12 := .split 15 0x827350212130321092312130321021303210923082302130917332717031 1 10 (47313374026382) box27686_20_gram628 box27686_20_gram629
private theorem box27686_20_gram627_checked : box27686_20_gram627.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram619_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram627_run box27686_20_gram627_left_eq box27686_20_gram627_right_eq box27686_20_gram628_checked box27686_20_gram629_checked

def box27686_20_gram619 : Tree 12 := .split 1 0x9741 3 7 (41347146304805) box27686_20_gram620 box27686_20_gram627
private theorem box27686_20_gram619_checked : box27686_20_gram619.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram617_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram619_run box27686_20_gram619_left_eq box27686_20_gram619_right_eq box27686_20_gram620_checked box27686_20_gram627_checked

def box27686_20_gram617 : Tree 12 := .split 0 0x0 1 7 (-151419485773518) box27686_20_gram618 box27686_20_gram619
private theorem box27686_20_gram617_checked : box27686_20_gram617.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram616_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram617_run box27686_20_gram617_left_eq box27686_20_gram617_right_eq box27686_20_gram618_checked box27686_20_gram619_checked

private theorem box27686_20_gram632_run : box27686_20_gram616_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram616_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram616_right

private def box27686_20_gram632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram616_right 0 0 1 7 (-151419485773518) false).map Grid.toRows)
private def box27686_20_gram632_left : Option (Grid 12) := box27686_20_gram632_leftRows.map Grid.ofRows
private theorem box27686_20_gram632_left_eq : splitChild? row27686Orientation.signs box27686_20_gram616_right 0 0 1 7 (-151419485773518) false = box27686_20_gram632_left := by decide +kernel

private def box27686_20_gram632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram616_right 0 0 1 7 (-151419485773518) true).map Grid.toRows)
private def box27686_20_gram632_right : Option (Grid 12) := box27686_20_gram632_rightRows.map Grid.ofRows
private theorem box27686_20_gram632_right_eq : splitChild? row27686Orientation.signs box27686_20_gram616_right 0 0 1 7 (-151419485773518) true = box27686_20_gram632_right := by decide +kernel

private def box27686_20_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram632_left.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_20_gram633_run0 : Option (Grid 12) := box27686_20_gram633_run0Rows.map Grid.ofRows
private theorem box27686_20_gram633_run0_eq : (box27686_20_gram632_left.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_20_gram633_run0 := by decide +kernel

private theorem box27686_20_gram633_run : box27686_20_gram632_left.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_20_gram633_run0 :=
  box27686_20_gram633_run0_eq

def box27686_20_gram633 : Tree 12 := .close 3 0x321021733271
private theorem box27686_20_gram633_checked : box27686_20_gram633.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram632_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram633_run (by decide +kernel)

private def box27686_20_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram632_right.bind (run row27686Orientation.signs 1 0x9741))).map Grid.toRows)
private def box27686_20_gram634_run0 : Option (Grid 12) := box27686_20_gram634_run0Rows.map Grid.ofRows
private theorem box27686_20_gram634_run0_eq : (box27686_20_gram632_right.bind (run row27686Orientation.signs 1 0x9741)) = box27686_20_gram634_run0 := by decide +kernel

private theorem box27686_20_gram634_run : box27686_20_gram632_right.bind (run row27686Orientation.signs 1 0x9741) = box27686_20_gram634_run0 :=
  box27686_20_gram634_run0_eq

private def box27686_20_gram634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram634_run0 0 0 3 7 (41347146304805) false).map Grid.toRows)
private def box27686_20_gram634_left : Option (Grid 12) := box27686_20_gram634_leftRows.map Grid.ofRows
private theorem box27686_20_gram634_left_eq : splitChild? row27686Orientation.signs box27686_20_gram634_run0 0 0 3 7 (41347146304805) false = box27686_20_gram634_left := by decide +kernel

private def box27686_20_gram634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram634_run0 0 0 3 7 (41347146304805) true).map Grid.toRows)
private def box27686_20_gram634_right : Option (Grid 12) := box27686_20_gram634_rightRows.map Grid.ofRows
private theorem box27686_20_gram634_right_eq : splitChild? row27686Orientation.signs box27686_20_gram634_run0 0 0 3 7 (41347146304805) true = box27686_20_gram634_right := by decide +kernel

private def box27686_20_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram634_left.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_20_gram635_run0 : Option (Grid 12) := box27686_20_gram635_run0Rows.map Grid.ofRows
private theorem box27686_20_gram635_run0_eq : (box27686_20_gram634_left.bind (run row27686Orientation.signs 1 0x9173)) = box27686_20_gram635_run0 := by decide +kernel

private theorem box27686_20_gram635_run : box27686_20_gram634_left.bind (run row27686Orientation.signs 1 0x9173) = box27686_20_gram635_run0 :=
  box27686_20_gram635_run0_eq

private def box27686_20_gram635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram635_run0 0 0 1 10 (93128684350646) false).map Grid.toRows)
private def box27686_20_gram635_left : Option (Grid 12) := box27686_20_gram635_leftRows.map Grid.ofRows
private theorem box27686_20_gram635_left_eq : splitChild? row27686Orientation.signs box27686_20_gram635_run0 0 0 1 10 (93128684350646) false = box27686_20_gram635_left := by decide +kernel

private def box27686_20_gram635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram635_run0 0 0 1 10 (93128684350646) true).map Grid.toRows)
private def box27686_20_gram635_right : Option (Grid 12) := box27686_20_gram635_rightRows.map Grid.ofRows
private theorem box27686_20_gram635_right_eq : splitChild? row27686Orientation.signs box27686_20_gram635_run0 0 0 1 10 (93128684350646) true = box27686_20_gram635_right := by decide +kernel

private def box27686_20_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram635_left.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_20_gram636_run0 : Option (Grid 12) := box27686_20_gram636_run0Rows.map Grid.ofRows
private theorem box27686_20_gram636_run0_eq : (box27686_20_gram635_left.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_20_gram636_run0 := by decide +kernel

private theorem box27686_20_gram636_run : box27686_20_gram635_left.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_20_gram636_run0 :=
  box27686_20_gram636_run0_eq

private def box27686_20_gram636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram636_run0 0 0 1 7 (-133727912643149) false).map Grid.toRows)
private def box27686_20_gram636_left : Option (Grid 12) := box27686_20_gram636_leftRows.map Grid.ofRows
private theorem box27686_20_gram636_left_eq : splitChild? row27686Orientation.signs box27686_20_gram636_run0 0 0 1 7 (-133727912643149) false = box27686_20_gram636_left := by decide +kernel

private def box27686_20_gram636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram636_run0 0 0 1 7 (-133727912643149) true).map Grid.toRows)
private def box27686_20_gram636_right : Option (Grid 12) := box27686_20_gram636_rightRows.map Grid.ofRows
private theorem box27686_20_gram636_right_eq : splitChild? row27686Orientation.signs box27686_20_gram636_run0 0 0 1 7 (-133727912643149) true = box27686_20_gram636_right := by decide +kernel

private def box27686_20_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram636_left.bind (run row27686Orientation.signs 19 0xa9839870a94087a380a3a0739073a3414031974043714351a051a941507375a154a1a4717031))).map Grid.toRows)
private def box27686_20_gram637_run0 : Option (Grid 12) := box27686_20_gram637_run0Rows.map Grid.ofRows
private theorem box27686_20_gram637_run0_eq : (box27686_20_gram636_left.bind (run row27686Orientation.signs 19 0xa9839870a94087a380a3a0739073a3414031974043714351a051a941507375a154a1a4717031)) = box27686_20_gram637_run0 := by decide +kernel

private theorem box27686_20_gram637_run : box27686_20_gram636_left.bind (run row27686Orientation.signs 19 0xa9839870a94087a380a3a0739073a3414031974043714351a051a941507375a154a1a4717031) = box27686_20_gram637_run0 :=
  box27686_20_gram637_run0_eq

def box27686_20_gram637 : Tree 12 := .close 19 0xa9839870a94087a380a3a0739073a3414031974043714351a051a941507375a154a1a4717031
private theorem box27686_20_gram637_checked : box27686_20_gram637.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram636_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram637_run (by decide +kernel)

private def box27686_20_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram636_right.bind (run row27686Orientation.signs 11 0x987387a19870974087a380a3a073a341403143717031))).map Grid.toRows)
private def box27686_20_gram638_run0 : Option (Grid 12) := box27686_20_gram638_run0Rows.map Grid.ofRows
private theorem box27686_20_gram638_run0_eq : (box27686_20_gram636_right.bind (run row27686Orientation.signs 11 0x987387a19870974087a380a3a073a341403143717031)) = box27686_20_gram638_run0 := by decide +kernel

private theorem box27686_20_gram638_run : box27686_20_gram636_right.bind (run row27686Orientation.signs 11 0x987387a19870974087a380a3a073a341403143717031) = box27686_20_gram638_run0 :=
  box27686_20_gram638_run0_eq

def box27686_20_gram638 : Tree 12 := .close 11 0x987387a19870974087a380a3a073a341403143717031
private theorem box27686_20_gram638_checked : box27686_20_gram638.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram636_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram638_run (by decide +kernel)

def box27686_20_gram636 : Tree 12 := .split 3 0x435154a1a471 1 7 (-133727912643149) box27686_20_gram637 box27686_20_gram638
private theorem box27686_20_gram636_checked : box27686_20_gram636.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram635_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram636_run box27686_20_gram636_left_eq box27686_20_gram636_right_eq box27686_20_gram637_checked box27686_20_gram638_checked

private def box27686_20_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram635_right.bind (run row27686Orientation.signs 5 0x437575a154a1a471a941))).map Grid.toRows)
private def box27686_20_gram639_run0 : Option (Grid 12) := box27686_20_gram639_run0Rows.map Grid.ofRows
private theorem box27686_20_gram639_run0_eq : (box27686_20_gram635_right.bind (run row27686Orientation.signs 5 0x437575a154a1a471a941)) = box27686_20_gram639_run0 := by decide +kernel

private theorem box27686_20_gram639_run : box27686_20_gram635_right.bind (run row27686Orientation.signs 5 0x437575a154a1a471a941) = box27686_20_gram639_run0 :=
  box27686_20_gram639_run0_eq

private def box27686_20_gram639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram639_run0 0 0 1 7 (-133727912643149) false).map Grid.toRows)
private def box27686_20_gram639_left : Option (Grid 12) := box27686_20_gram639_leftRows.map Grid.ofRows
private theorem box27686_20_gram639_left_eq : splitChild? row27686Orientation.signs box27686_20_gram639_run0 0 0 1 7 (-133727912643149) false = box27686_20_gram639_left := by decide +kernel

private def box27686_20_gram639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram639_run0 0 0 1 7 (-133727912643149) true).map Grid.toRows)
private def box27686_20_gram639_right : Option (Grid 12) := box27686_20_gram639_rightRows.map Grid.ofRows
private theorem box27686_20_gram639_right_eq : splitChild? row27686Orientation.signs box27686_20_gram639_run0 0 0 1 7 (-133727912643149) true = box27686_20_gram639_right := by decide +kernel

private def box27686_20_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram639_left.bind (run row27686Orientation.signs 32 0xa983a341a490987080a987a38793a983907380734031a3219870a9409740321087a380a3a273a0739073a27143514031a321974021303210a2735471a2714351a051a341213032102173507375a154a1a471437132717031))).map Grid.toRows)
private def box27686_20_gram640_run0 : Option (Grid 12) := box27686_20_gram640_run0Rows.map Grid.ofRows
private theorem box27686_20_gram640_run0_eq : (box27686_20_gram639_left.bind (run row27686Orientation.signs 32 0xa983a341a490987080a987a38793a983907380734031a3219870a9409740321087a380a3a273a0739073a27143514031a321974021303210a2735471a2714351a051a341213032102173507375a154a1a471437132717031)) = box27686_20_gram640_run0 := by decide +kernel

private def box27686_20_gram640_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram640_run0.bind (run row27686Orientation.signs 12 0xa983a341a490987080a987a38793a983907380734031a321))).map Grid.toRows)
private def box27686_20_gram640_run32 : Option (Grid 12) := box27686_20_gram640_run32Rows.map Grid.ofRows
private theorem box27686_20_gram640_run32_eq : (box27686_20_gram640_run0.bind (run row27686Orientation.signs 12 0xa983a341a490987080a987a38793a983907380734031a321)) = box27686_20_gram640_run32 := by decide +kernel

private theorem box27686_20_gram640_run : box27686_20_gram639_left.bind (run row27686Orientation.signs 44 0xa983a341a490987080a987a38793a983907380734031a3219870a9409740321087a380a3a273a0739073a27143514031a321974021303210a2735471a2714351a051a341213032102173507375a154a1a471437132717031) = box27686_20_gram640_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0xa983a341a490987080a987a38793a983907380734031a3219870a9409740321087a380a3a273a0739073a27143514031a321974021303210a2735471a2714351a051a341213032102173507375a154a1a471437132717031 box27686_20_gram640_run0_eq (box27686_20_gram640_run32_eq)

def box27686_20_gram640 : Tree 12 := .close 44 0xa983a341a490987080a987a38793a983907380734031a3219870a9409740321087a380a3a273a0739073a27143514031a321974021303210a2735471a2714351a051a341213032102173507375a154a1a471437132717031
private theorem box27686_20_gram640_checked : box27686_20_gram640.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram639_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram640_run (by decide +kernel)

private def box27686_20_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram639_right.bind (run row27686Orientation.signs 16 0xa0949074a9839783987387a19870974087a380a3a073a3414031a47143717031))).map Grid.toRows)
private def box27686_20_gram641_run0 : Option (Grid 12) := box27686_20_gram641_run0Rows.map Grid.ofRows
private theorem box27686_20_gram641_run0_eq : (box27686_20_gram639_right.bind (run row27686Orientation.signs 16 0xa0949074a9839783987387a19870974087a380a3a073a3414031a47143717031)) = box27686_20_gram641_run0 := by decide +kernel

private theorem box27686_20_gram641_run : box27686_20_gram639_right.bind (run row27686Orientation.signs 16 0xa0949074a9839783987387a19870974087a380a3a073a3414031a47143717031) = box27686_20_gram641_run0 :=
  box27686_20_gram641_run0_eq

def box27686_20_gram641 : Tree 12 := .close 16 0xa0949074a9839783987387a19870974087a380a3a073a3414031a47143717031
private theorem box27686_20_gram641_checked : box27686_20_gram641.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram639_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram641_run (by decide +kernel)

def box27686_20_gram639 : Tree 12 := .split 5 0x437575a154a1a471a941 1 7 (-133727912643149) box27686_20_gram640 box27686_20_gram641
private theorem box27686_20_gram639_checked : box27686_20_gram639.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram635_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram639_run box27686_20_gram639_left_eq box27686_20_gram639_right_eq box27686_20_gram640_checked box27686_20_gram641_checked

def box27686_20_gram635 : Tree 12 := .split 1 0x9173 1 10 (93128684350646) box27686_20_gram636 box27686_20_gram639
private theorem box27686_20_gram635_checked : box27686_20_gram635.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram634_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram635_run box27686_20_gram635_left_eq box27686_20_gram635_right_eq box27686_20_gram636_checked box27686_20_gram639_checked

private def box27686_20_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram634_right.bind (run row27686Orientation.signs 12 0x213032102130321021303210213032102130917332717031))).map Grid.toRows)
private def box27686_20_gram642_run0 : Option (Grid 12) := box27686_20_gram642_run0Rows.map Grid.ofRows
private theorem box27686_20_gram642_run0_eq : (box27686_20_gram634_right.bind (run row27686Orientation.signs 12 0x213032102130321021303210213032102130917332717031)) = box27686_20_gram642_run0 := by decide +kernel

private theorem box27686_20_gram642_run : box27686_20_gram634_right.bind (run row27686Orientation.signs 12 0x213032102130321021303210213032102130917332717031) = box27686_20_gram642_run0 :=
  box27686_20_gram642_run0_eq

private def box27686_20_gram642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram642_run0 0 0 1 10 (93128684350646) false).map Grid.toRows)
private def box27686_20_gram642_left : Option (Grid 12) := box27686_20_gram642_leftRows.map Grid.ofRows
private theorem box27686_20_gram642_left_eq : splitChild? row27686Orientation.signs box27686_20_gram642_run0 0 0 1 10 (93128684350646) false = box27686_20_gram642_left := by decide +kernel

private def box27686_20_gram642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram642_run0 0 0 1 10 (93128684350646) true).map Grid.toRows)
private def box27686_20_gram642_right : Option (Grid 12) := box27686_20_gram642_rightRows.map Grid.ofRows
private theorem box27686_20_gram642_right_eq : splitChild? row27686Orientation.signs box27686_20_gram642_run0 0 0 1 10 (93128684350646) true = box27686_20_gram642_right := by decide +kernel

private def box27686_20_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram642_left.bind (run row27686Orientation.signs 5 0xa2734351a34154a1a471))).map Grid.toRows)
private def box27686_20_gram643_run0 : Option (Grid 12) := box27686_20_gram643_run0Rows.map Grid.ofRows
private theorem box27686_20_gram643_run0_eq : (box27686_20_gram642_left.bind (run row27686Orientation.signs 5 0xa2734351a34154a1a471)) = box27686_20_gram643_run0 := by decide +kernel

private theorem box27686_20_gram643_run : box27686_20_gram642_left.bind (run row27686Orientation.signs 5 0xa2734351a34154a1a471) = box27686_20_gram643_run0 :=
  box27686_20_gram643_run0_eq

private def box27686_20_gram643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram643_run0 0 0 1 7 (-133727912643149) false).map Grid.toRows)
private def box27686_20_gram643_left : Option (Grid 12) := box27686_20_gram643_leftRows.map Grid.ofRows
private theorem box27686_20_gram643_left_eq : splitChild? row27686Orientation.signs box27686_20_gram643_run0 0 0 1 7 (-133727912643149) false = box27686_20_gram643_left := by decide +kernel

private def box27686_20_gram643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram643_run0 0 0 1 7 (-133727912643149) true).map Grid.toRows)
private def box27686_20_gram643_right : Option (Grid 12) := box27686_20_gram643_rightRows.map Grid.ofRows
private theorem box27686_20_gram643_right_eq : splitChild? row27686Orientation.signs box27686_20_gram643_run0 0 0 1 7 (-133727912643149) true = box27686_20_gram643_right := by decide +kernel

private def box27686_20_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram643_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_20_gram644_run0 : Option (Grid 12) := box27686_20_gram644_run0Rows.map Grid.ofRows
private theorem box27686_20_gram644_run0_eq : (box27686_20_gram643_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_20_gram644_run0 := by decide +kernel

private theorem box27686_20_gram644_run : box27686_20_gram643_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_20_gram644_run0 :=
  box27686_20_gram644_run0_eq

def box27686_20_gram644 : Tree 12 := .close 1 0x3271
private theorem box27686_20_gram644_checked : box27686_20_gram644.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram643_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram644_run (by decide +kernel)

private def box27686_20_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram643_right.bind (run row27686Orientation.signs 27 0xa094a983a073a3219870974087a3a2738073a3414031a32187a3a2734351a051a941a341a321507375a154a1a4714371a27187317031))).map Grid.toRows)
private def box27686_20_gram645_run0 : Option (Grid 12) := box27686_20_gram645_run0Rows.map Grid.ofRows
private theorem box27686_20_gram645_run0_eq : (box27686_20_gram643_right.bind (run row27686Orientation.signs 27 0xa094a983a073a3219870974087a3a2738073a3414031a32187a3a2734351a051a941a341a321507375a154a1a4714371a27187317031)) = box27686_20_gram645_run0 := by decide +kernel

private theorem box27686_20_gram645_run : box27686_20_gram643_right.bind (run row27686Orientation.signs 27 0xa094a983a073a3219870974087a3a2738073a3414031a32187a3a2734351a051a941a341a321507375a154a1a4714371a27187317031) = box27686_20_gram645_run0 :=
  box27686_20_gram645_run0_eq

def box27686_20_gram645 : Tree 12 := .close 27 0xa094a983a073a3219870974087a3a2738073a3414031a32187a3a2734351a051a941a341a321507375a154a1a4714371a27187317031
private theorem box27686_20_gram645_checked : box27686_20_gram645.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram643_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram645_run (by decide +kernel)

def box27686_20_gram643 : Tree 12 := .split 5 0xa2734351a34154a1a471 1 7 (-133727912643149) box27686_20_gram644 box27686_20_gram645
private theorem box27686_20_gram643_checked : box27686_20_gram643.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram642_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram643_run box27686_20_gram643_left_eq box27686_20_gram643_right_eq box27686_20_gram644_checked box27686_20_gram645_checked

private def box27686_20_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram642_right.bind (run row27686Orientation.signs 4 0xa051507375a1a941))).map Grid.toRows)
private def box27686_20_gram646_run0 : Option (Grid 12) := box27686_20_gram646_run0Rows.map Grid.ofRows
private theorem box27686_20_gram646_run0_eq : (box27686_20_gram642_right.bind (run row27686Orientation.signs 4 0xa051507375a1a941)) = box27686_20_gram646_run0 := by decide +kernel

private theorem box27686_20_gram646_run : box27686_20_gram642_right.bind (run row27686Orientation.signs 4 0xa051507375a1a941) = box27686_20_gram646_run0 :=
  box27686_20_gram646_run0_eq

private def box27686_20_gram646_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram646_run0 0 0 1 7 (-133727912643149) false).map Grid.toRows)
private def box27686_20_gram646_left : Option (Grid 12) := box27686_20_gram646_leftRows.map Grid.ofRows
private theorem box27686_20_gram646_left_eq : splitChild? row27686Orientation.signs box27686_20_gram646_run0 0 0 1 7 (-133727912643149) false = box27686_20_gram646_left := by decide +kernel

private def box27686_20_gram646_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram646_run0 0 0 1 7 (-133727912643149) true).map Grid.toRows)
private def box27686_20_gram646_right : Option (Grid 12) := box27686_20_gram646_rightRows.map Grid.ofRows
private theorem box27686_20_gram646_right_eq : splitChild? row27686Orientation.signs box27686_20_gram646_run0 0 0 1 7 (-133727912643149) true = box27686_20_gram646_right := by decide +kernel

private def box27686_20_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram646_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_20_gram647_run0 : Option (Grid 12) := box27686_20_gram647_run0Rows.map Grid.ofRows
private theorem box27686_20_gram647_run0_eq : (box27686_20_gram646_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_20_gram647_run0 := by decide +kernel

private theorem box27686_20_gram647_run : box27686_20_gram646_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_20_gram647_run0 :=
  box27686_20_gram647_run0_eq

def box27686_20_gram647 : Tree 12 := .close 1 0x3271
private theorem box27686_20_gram647_checked : box27686_20_gram647.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram646_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram647_run (by decide +kernel)

private def box27686_20_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram646_right.bind (run row27686Orientation.signs 31 0xa094a983a34198a0a490a983a07380739870a940974087a38073a3414031a32187a3a2734351a341a321a273547143517051a34175a154a1a47143717031))).map Grid.toRows)
private def box27686_20_gram648_run0 : Option (Grid 12) := box27686_20_gram648_run0Rows.map Grid.ofRows
private theorem box27686_20_gram648_run0_eq : (box27686_20_gram646_right.bind (run row27686Orientation.signs 31 0xa094a983a34198a0a490a983a07380739870a940974087a38073a3414031a32187a3a2734351a341a321a273547143517051a34175a154a1a47143717031)) = box27686_20_gram648_run0 := by decide +kernel

private theorem box27686_20_gram648_run : box27686_20_gram646_right.bind (run row27686Orientation.signs 31 0xa094a983a34198a0a490a983a07380739870a940974087a38073a3414031a32187a3a2734351a341a321a273547143517051a34175a154a1a47143717031) = box27686_20_gram648_run0 :=
  box27686_20_gram648_run0_eq

def box27686_20_gram648 : Tree 12 := .close 31 0xa094a983a34198a0a490a983a07380739870a940974087a38073a3414031a32187a3a2734351a341a321a273547143517051a34175a154a1a47143717031
private theorem box27686_20_gram648_checked : box27686_20_gram648.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram646_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram648_run (by decide +kernel)

def box27686_20_gram646 : Tree 12 := .split 4 0xa051507375a1a941 1 7 (-133727912643149) box27686_20_gram647 box27686_20_gram648
private theorem box27686_20_gram646_checked : box27686_20_gram646.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram642_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram646_run box27686_20_gram646_left_eq box27686_20_gram646_right_eq box27686_20_gram647_checked box27686_20_gram648_checked

def box27686_20_gram642 : Tree 12 := .split 12 0x213032102130321021303210213032102130917332717031 1 10 (93128684350646) box27686_20_gram643 box27686_20_gram646
private theorem box27686_20_gram642_checked : box27686_20_gram642.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram634_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram642_run box27686_20_gram642_left_eq box27686_20_gram642_right_eq box27686_20_gram643_checked box27686_20_gram646_checked

def box27686_20_gram634 : Tree 12 := .split 1 0x9741 3 7 (41347146304805) box27686_20_gram635 box27686_20_gram642
private theorem box27686_20_gram634_checked : box27686_20_gram634.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram632_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram634_run box27686_20_gram634_left_eq box27686_20_gram634_right_eq box27686_20_gram635_checked box27686_20_gram642_checked

def box27686_20_gram632 : Tree 12 := .split 0 0x0 1 7 (-151419485773518) box27686_20_gram633 box27686_20_gram634
private theorem box27686_20_gram632_checked : box27686_20_gram632.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram616_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram632_run box27686_20_gram632_left_eq box27686_20_gram632_right_eq box27686_20_gram633_checked box27686_20_gram634_checked

def box27686_20_gram616 : Tree 12 := .split 0 0x0 1 10 (70221029188514) box27686_20_gram617 box27686_20_gram632
private theorem box27686_20_gram616_checked : box27686_20_gram616.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram615_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram616_run box27686_20_gram616_left_eq box27686_20_gram616_right_eq box27686_20_gram617_checked box27686_20_gram632_checked

private def box27686_20_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram615_right.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_20_gram649_run0 : Option (Grid 12) := box27686_20_gram649_run0Rows.map Grid.ofRows
private theorem box27686_20_gram649_run0_eq : (box27686_20_gram615_right.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_20_gram649_run0 := by decide +kernel

private theorem box27686_20_gram649_run : box27686_20_gram615_right.bind (run row27686Orientation.signs 2 0x31203271) = box27686_20_gram649_run0 :=
  box27686_20_gram649_run0_eq

def box27686_20_gram649 : Tree 12 := .close 2 0x31203271
private theorem box27686_20_gram649_checked : box27686_20_gram649.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram615_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram649_run (by decide +kernel)

def box27686_20_gram615 : Tree 12 := .split 0 0x0 3 7 (65107119712877) box27686_20_gram616 box27686_20_gram649
theorem box27686_20_gram615_checked : box27686_20_gram615.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram614_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram615_run box27686_20_gram615_left_eq box27686_20_gram615_right_eq box27686_20_gram616_checked box27686_20_gram649_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
