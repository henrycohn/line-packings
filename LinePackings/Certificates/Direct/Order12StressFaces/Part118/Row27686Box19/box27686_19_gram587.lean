module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_19_gram587_run : box27686_19_gram586_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram586_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram586_left

private def box27686_19_gram587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram586_left 0 0 3 7 (64748768660007) false).map Grid.toRows)
private def box27686_19_gram587_left : Option (Grid 12) := box27686_19_gram587_leftRows.map Grid.ofRows
private theorem box27686_19_gram587_left_eq : splitChild? row27686Orientation.signs box27686_19_gram586_left 0 0 3 7 (64748768660007) false = box27686_19_gram587_left := by decide +kernel

private def box27686_19_gram587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram586_left 0 0 3 7 (64748768660007) true).map Grid.toRows)
private def box27686_19_gram587_right : Option (Grid 12) := box27686_19_gram587_rightRows.map Grid.ofRows
private theorem box27686_19_gram587_right_eq : splitChild? row27686Orientation.signs box27686_19_gram586_left 0 0 3 7 (64748768660007) true = box27686_19_gram587_right := by decide +kernel

private theorem box27686_19_gram588_run : box27686_19_gram587_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram587_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram587_left

private def box27686_19_gram588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram587_left 0 0 1 10 (69766550867536) false).map Grid.toRows)
private def box27686_19_gram588_left : Option (Grid 12) := box27686_19_gram588_leftRows.map Grid.ofRows
private theorem box27686_19_gram588_left_eq : splitChild? row27686Orientation.signs box27686_19_gram587_left 0 0 1 10 (69766550867536) false = box27686_19_gram588_left := by decide +kernel

private def box27686_19_gram588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram587_left 0 0 1 10 (69766550867536) true).map Grid.toRows)
private def box27686_19_gram588_right : Option (Grid 12) := box27686_19_gram588_rightRows.map Grid.ofRows
private theorem box27686_19_gram588_right_eq : splitChild? row27686Orientation.signs box27686_19_gram587_left 0 0 1 10 (69766550867536) true = box27686_19_gram588_right := by decide +kernel

private theorem box27686_19_gram589_run : box27686_19_gram588_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram588_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram588_left

private def box27686_19_gram589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram588_left 0 0 1 7 (-151829810145469) false).map Grid.toRows)
private def box27686_19_gram589_left : Option (Grid 12) := box27686_19_gram589_leftRows.map Grid.ofRows
private theorem box27686_19_gram589_left_eq : splitChild? row27686Orientation.signs box27686_19_gram588_left 0 0 1 7 (-151829810145469) false = box27686_19_gram589_left := by decide +kernel

private def box27686_19_gram589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram588_left 0 0 1 7 (-151829810145469) true).map Grid.toRows)
private def box27686_19_gram589_right : Option (Grid 12) := box27686_19_gram589_rightRows.map Grid.ofRows
private theorem box27686_19_gram589_right_eq : splitChild? row27686Orientation.signs box27686_19_gram588_left 0 0 1 7 (-151829810145469) true = box27686_19_gram589_right := by decide +kernel

private def box27686_19_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram589_left.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_19_gram590_run0 : Option (Grid 12) := box27686_19_gram590_run0Rows.map Grid.ofRows
private theorem box27686_19_gram590_run0_eq : (box27686_19_gram589_left.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_19_gram590_run0 := by decide +kernel

private theorem box27686_19_gram590_run : box27686_19_gram589_left.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_19_gram590_run0 :=
  box27686_19_gram590_run0_eq

def box27686_19_gram590 : Tree 12 := .close 3 0x321021733271
private theorem box27686_19_gram590_checked : box27686_19_gram590.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram589_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram590_run (by decide +kernel)

private def box27686_19_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram589_right.bind (run row27686Orientation.signs 1 0x9741))).map Grid.toRows)
private def box27686_19_gram591_run0 : Option (Grid 12) := box27686_19_gram591_run0Rows.map Grid.ofRows
private theorem box27686_19_gram591_run0_eq : (box27686_19_gram589_right.bind (run row27686Orientation.signs 1 0x9741)) = box27686_19_gram591_run0 := by decide +kernel

private theorem box27686_19_gram591_run : box27686_19_gram589_right.bind (run row27686Orientation.signs 1 0x9741) = box27686_19_gram591_run0 :=
  box27686_19_gram591_run0_eq

private def box27686_19_gram591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram591_run0 0 0 3 7 (40959856402035) false).map Grid.toRows)
private def box27686_19_gram591_left : Option (Grid 12) := box27686_19_gram591_leftRows.map Grid.ofRows
private theorem box27686_19_gram591_left_eq : splitChild? row27686Orientation.signs box27686_19_gram591_run0 0 0 3 7 (40959856402035) false = box27686_19_gram591_left := by decide +kernel

private def box27686_19_gram591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram591_run0 0 0 3 7 (40959856402035) true).map Grid.toRows)
private def box27686_19_gram591_right : Option (Grid 12) := box27686_19_gram591_rightRows.map Grid.ofRows
private theorem box27686_19_gram591_right_eq : splitChild? row27686Orientation.signs box27686_19_gram591_run0 0 0 3 7 (40959856402035) true = box27686_19_gram591_right := by decide +kernel

private def box27686_19_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram591_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_19_gram592_run0 : Option (Grid 12) := box27686_19_gram592_run0Rows.map Grid.ofRows
private theorem box27686_19_gram592_run0_eq : (box27686_19_gram591_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_19_gram592_run0 := by decide +kernel

private theorem box27686_19_gram592_run : box27686_19_gram591_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_19_gram592_run0 :=
  box27686_19_gram592_run0_eq

private def box27686_19_gram592_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram592_run0 0 0 1 10 (46813935644152) false).map Grid.toRows)
private def box27686_19_gram592_left : Option (Grid 12) := box27686_19_gram592_leftRows.map Grid.ofRows
private theorem box27686_19_gram592_left_eq : splitChild? row27686Orientation.signs box27686_19_gram592_run0 0 0 1 10 (46813935644152) false = box27686_19_gram592_left := by decide +kernel

private def box27686_19_gram592_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram592_run0 0 0 1 10 (46813935644152) true).map Grid.toRows)
private def box27686_19_gram592_right : Option (Grid 12) := box27686_19_gram592_rightRows.map Grid.ofRows
private theorem box27686_19_gram592_right_eq : splitChild? row27686Orientation.signs box27686_19_gram592_run0 0 0 1 10 (46813935644152) true = box27686_19_gram592_right := by decide +kernel

private def box27686_19_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram592_left.bind (run row27686Orientation.signs 10 0x765363707653637063206072765375a154a16320))).map Grid.toRows)
private def box27686_19_gram593_run0 : Option (Grid 12) := box27686_19_gram593_run0Rows.map Grid.ofRows
private theorem box27686_19_gram593_run0_eq : (box27686_19_gram592_left.bind (run row27686Orientation.signs 10 0x765363707653637063206072765375a154a16320)) = box27686_19_gram593_run0 := by decide +kernel

private theorem box27686_19_gram593_run : box27686_19_gram592_left.bind (run row27686Orientation.signs 10 0x765363707653637063206072765375a154a16320) = box27686_19_gram593_run0 :=
  box27686_19_gram593_run0_eq

private def box27686_19_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram593_run0 0 0 1 7 (-133750795729887) false).map Grid.toRows)
private def box27686_19_gram593_left : Option (Grid 12) := box27686_19_gram593_leftRows.map Grid.ofRows
private theorem box27686_19_gram593_left_eq : splitChild? row27686Orientation.signs box27686_19_gram593_run0 0 0 1 7 (-133750795729887) false = box27686_19_gram593_left := by decide +kernel

private def box27686_19_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram593_run0 0 0 1 7 (-133750795729887) true).map Grid.toRows)
private def box27686_19_gram593_right : Option (Grid 12) := box27686_19_gram593_rightRows.map Grid.ofRows
private theorem box27686_19_gram593_right_eq : splitChild? row27686Orientation.signs box27686_19_gram593_run0 0 0 1 7 (-133750795729887) true = box27686_19_gram593_right := by decide +kernel

private def box27686_19_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram593_left.bind (run row27686Orientation.signs 32 0x82a18291a2718261a25192312130321091a4a983986386a1a651a341967063709270974082302130437664a561a5a67564756375917491736173756376536372607275a1a4715471437132717031))).map Grid.toRows)
private def box27686_19_gram594_run0 : Option (Grid 12) := box27686_19_gram594_run0Rows.map Grid.ofRows
private theorem box27686_19_gram594_run0_eq : (box27686_19_gram593_left.bind (run row27686Orientation.signs 32 0x82a18291a2718261a25192312130321091a4a983986386a1a651a341967063709270974082302130437664a561a5a67564756375917491736173756376536372607275a1a4715471437132717031)) = box27686_19_gram594_run0 := by decide +kernel

private def box27686_19_gram594_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram594_run0.bind (run row27686Orientation.signs 7 0x82a18291a2718261a25192312130))).map Grid.toRows)
private def box27686_19_gram594_run32 : Option (Grid 12) := box27686_19_gram594_run32Rows.map Grid.ofRows
private theorem box27686_19_gram594_run32_eq : (box27686_19_gram594_run0.bind (run row27686Orientation.signs 7 0x82a18291a2718261a25192312130)) = box27686_19_gram594_run32 := by decide +kernel

private theorem box27686_19_gram594_run : box27686_19_gram593_left.bind (run row27686Orientation.signs 39 0x82a18291a2718261a25192312130321091a4a983986386a1a651a341967063709270974082302130437664a561a5a67564756375917491736173756376536372607275a1a4715471437132717031) = box27686_19_gram594_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x82a18291a2718261a25192312130321091a4a983986386a1a651a341967063709270974082302130437664a561a5a67564756375917491736173756376536372607275a1a4715471437132717031 box27686_19_gram594_run0_eq (box27686_19_gram594_run32_eq)

def box27686_19_gram594 : Tree 12 := .close 39 0x82a18291a2718261a25192312130321091a4a983986386a1a651a341967063709270974082302130437664a561a5a67564756375917491736173756376536372607275a1a4715471437132717031
private theorem box27686_19_gram594_checked : box27686_19_gram594.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram593_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram594_run (by decide +kernel)

private def box27686_19_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram593_right.bind (run row27686Orientation.signs 14 0x987387a19870974087a380a3a083a073a341403143714370a4717031))).map Grid.toRows)
private def box27686_19_gram595_run0 : Option (Grid 12) := box27686_19_gram595_run0Rows.map Grid.ofRows
private theorem box27686_19_gram595_run0_eq : (box27686_19_gram593_right.bind (run row27686Orientation.signs 14 0x987387a19870974087a380a3a083a073a341403143714370a4717031)) = box27686_19_gram595_run0 := by decide +kernel

private theorem box27686_19_gram595_run : box27686_19_gram593_right.bind (run row27686Orientation.signs 14 0x987387a19870974087a380a3a083a073a341403143714370a4717031) = box27686_19_gram595_run0 :=
  box27686_19_gram595_run0_eq

def box27686_19_gram595 : Tree 12 := .close 14 0x987387a19870974087a380a3a083a073a341403143714370a4717031
private theorem box27686_19_gram595_checked : box27686_19_gram595.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram593_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram595_run (by decide +kernel)

def box27686_19_gram593 : Tree 12 := .split 10 0x765363707653637063206072765375a154a16320 1 7 (-133750795729887) box27686_19_gram594 box27686_19_gram595
private theorem box27686_19_gram593_checked : box27686_19_gram593.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram592_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram593_run box27686_19_gram593_left_eq box27686_19_gram593_right_eq box27686_19_gram594_checked box27686_19_gram595_checked

private theorem box27686_19_gram596_run : box27686_19_gram592_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram592_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram592_right

private def box27686_19_gram596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram592_right 0 0 1 7 (-133750795729887) false).map Grid.toRows)
private def box27686_19_gram596_left : Option (Grid 12) := box27686_19_gram596_leftRows.map Grid.ofRows
private theorem box27686_19_gram596_left_eq : splitChild? row27686Orientation.signs box27686_19_gram592_right 0 0 1 7 (-133750795729887) false = box27686_19_gram596_left := by decide +kernel

private def box27686_19_gram596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram592_right 0 0 1 7 (-133750795729887) true).map Grid.toRows)
private def box27686_19_gram596_right : Option (Grid 12) := box27686_19_gram596_rightRows.map Grid.ofRows
private theorem box27686_19_gram596_right_eq : splitChild? row27686Orientation.signs box27686_19_gram592_right 0 0 1 7 (-133750795729887) true = box27686_19_gram596_right := by decide +kernel

private def box27686_19_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram596_left.bind (run row27686Orientation.signs 23 0x90a8a094a983a083a07380739871a3419870974087a380a3a0734371a941a3414031437091749173a47143717031))).map Grid.toRows)
private def box27686_19_gram597_run0 : Option (Grid 12) := box27686_19_gram597_run0Rows.map Grid.ofRows
private theorem box27686_19_gram597_run0_eq : (box27686_19_gram596_left.bind (run row27686Orientation.signs 23 0x90a8a094a983a083a07380739871a3419870974087a380a3a0734371a941a3414031437091749173a47143717031)) = box27686_19_gram597_run0 := by decide +kernel

private theorem box27686_19_gram597_run : box27686_19_gram596_left.bind (run row27686Orientation.signs 23 0x90a8a094a983a083a07380739871a3419870974087a380a3a0734371a941a3414031437091749173a47143717031) = box27686_19_gram597_run0 :=
  box27686_19_gram597_run0_eq

def box27686_19_gram597 : Tree 12 := .close 23 0x90a8a094a983a083a07380739871a3419870974087a380a3a0734371a941a3414031437091749173a47143717031
private theorem box27686_19_gram597_checked : box27686_19_gram597.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram596_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram597_run (by decide +kernel)

private def box27686_19_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram596_right.bind (run row27686Orientation.signs 12 0x987387a19870974087a3a34140314371435154a1a4717031))).map Grid.toRows)
private def box27686_19_gram598_run0 : Option (Grid 12) := box27686_19_gram598_run0Rows.map Grid.ofRows
private theorem box27686_19_gram598_run0_eq : (box27686_19_gram596_right.bind (run row27686Orientation.signs 12 0x987387a19870974087a3a34140314371435154a1a4717031)) = box27686_19_gram598_run0 := by decide +kernel

private theorem box27686_19_gram598_run : box27686_19_gram596_right.bind (run row27686Orientation.signs 12 0x987387a19870974087a3a34140314371435154a1a4717031) = box27686_19_gram598_run0 :=
  box27686_19_gram598_run0_eq

def box27686_19_gram598 : Tree 12 := .close 12 0x987387a19870974087a3a34140314371435154a1a4717031
private theorem box27686_19_gram598_checked : box27686_19_gram598.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram596_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram598_run (by decide +kernel)

def box27686_19_gram596 : Tree 12 := .split 0 0x0 1 7 (-133750795729887) box27686_19_gram597 box27686_19_gram598
private theorem box27686_19_gram596_checked : box27686_19_gram596.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram592_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram596_run box27686_19_gram596_left_eq box27686_19_gram596_right_eq box27686_19_gram597_checked box27686_19_gram598_checked

def box27686_19_gram592 : Tree 12 := .split 1 0x7031 1 10 (46813935644152) box27686_19_gram593 box27686_19_gram596
private theorem box27686_19_gram592_checked : box27686_19_gram592.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram591_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram592_run box27686_19_gram592_left_eq box27686_19_gram592_right_eq box27686_19_gram593_checked box27686_19_gram596_checked

private def box27686_19_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram591_right.bind (run row27686Orientation.signs 15 0x213032108273923121303210923082302130321091732173437132717031))).map Grid.toRows)
private def box27686_19_gram599_run0 : Option (Grid 12) := box27686_19_gram599_run0Rows.map Grid.ofRows
private theorem box27686_19_gram599_run0_eq : (box27686_19_gram591_right.bind (run row27686Orientation.signs 15 0x213032108273923121303210923082302130321091732173437132717031)) = box27686_19_gram599_run0 := by decide +kernel

private theorem box27686_19_gram599_run : box27686_19_gram591_right.bind (run row27686Orientation.signs 15 0x213032108273923121303210923082302130321091732173437132717031) = box27686_19_gram599_run0 :=
  box27686_19_gram599_run0_eq

private def box27686_19_gram599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram599_run0 0 0 1 10 (46813935644152) false).map Grid.toRows)
private def box27686_19_gram599_left : Option (Grid 12) := box27686_19_gram599_leftRows.map Grid.ofRows
private theorem box27686_19_gram599_left_eq : splitChild? row27686Orientation.signs box27686_19_gram599_run0 0 0 1 10 (46813935644152) false = box27686_19_gram599_left := by decide +kernel

private def box27686_19_gram599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram599_run0 0 0 1 10 (46813935644152) true).map Grid.toRows)
private def box27686_19_gram599_right : Option (Grid 12) := box27686_19_gram599_rightRows.map Grid.ofRows
private theorem box27686_19_gram599_right_eq : splitChild? row27686Orientation.signs box27686_19_gram599_run0 0 0 1 10 (46813935644152) true = box27686_19_gram599_right := by decide +kernel

private def box27686_19_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram599_left.bind (run row27686Orientation.signs 19 0x807487a140818471874187218490983084a78493807343729832873282a142a1a471a271a251))).map Grid.toRows)
private def box27686_19_gram600_run0 : Option (Grid 12) := box27686_19_gram600_run0Rows.map Grid.ofRows
private theorem box27686_19_gram600_run0_eq : (box27686_19_gram599_left.bind (run row27686Orientation.signs 19 0x807487a140818471874187218490983084a78493807343729832873282a142a1a471a271a251)) = box27686_19_gram600_run0 := by decide +kernel

private theorem box27686_19_gram600_run : box27686_19_gram599_left.bind (run row27686Orientation.signs 19 0x807487a140818471874187218490983084a78493807343729832873282a142a1a471a271a251) = box27686_19_gram600_run0 :=
  box27686_19_gram600_run0_eq

def box27686_19_gram600 : Tree 12 := .close 19 0x807487a140818471874187218490983084a78493807343729832873282a142a1a471a271a251
private theorem box27686_19_gram600_checked : box27686_19_gram600.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram599_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram600_run (by decide +kernel)

private theorem box27686_19_gram601_run : box27686_19_gram599_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram599_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram599_right

private def box27686_19_gram601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram599_right 0 0 1 7 (-133750795729887) false).map Grid.toRows)
private def box27686_19_gram601_left : Option (Grid 12) := box27686_19_gram601_leftRows.map Grid.ofRows
private theorem box27686_19_gram601_left_eq : splitChild? row27686Orientation.signs box27686_19_gram599_right 0 0 1 7 (-133750795729887) false = box27686_19_gram601_left := by decide +kernel

private def box27686_19_gram601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram599_right 0 0 1 7 (-133750795729887) true).map Grid.toRows)
private def box27686_19_gram601_right : Option (Grid 12) := box27686_19_gram601_rightRows.map Grid.ofRows
private theorem box27686_19_gram601_right_eq : splitChild? row27686Orientation.signs box27686_19_gram599_right 0 0 1 7 (-133750795729887) true = box27686_19_gram601_right := by decide +kernel

private def box27686_19_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram601_left.bind (run row27686Orientation.signs 5 0x73a8a372a27132718731))).map Grid.toRows)
private def box27686_19_gram602_run0 : Option (Grid 12) := box27686_19_gram602_run0Rows.map Grid.ofRows
private theorem box27686_19_gram602_run0_eq : (box27686_19_gram601_left.bind (run row27686Orientation.signs 5 0x73a8a372a27132718731)) = box27686_19_gram602_run0 := by decide +kernel

private theorem box27686_19_gram602_run : box27686_19_gram601_left.bind (run row27686Orientation.signs 5 0x73a8a372a27132718731) = box27686_19_gram602_run0 :=
  box27686_19_gram602_run0_eq

def box27686_19_gram602 : Tree 12 := .close 5 0x73a8a372a27132718731
private theorem box27686_19_gram602_checked : box27686_19_gram602.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram601_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram602_run (by decide +kernel)

private def box27686_19_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram601_right.bind (run row27686Orientation.signs 5 0xa341435154a1a471a271))).map Grid.toRows)
private def box27686_19_gram603_run0 : Option (Grid 12) := box27686_19_gram603_run0Rows.map Grid.ofRows
private theorem box27686_19_gram603_run0_eq : (box27686_19_gram601_right.bind (run row27686Orientation.signs 5 0xa341435154a1a471a271)) = box27686_19_gram603_run0 := by decide +kernel

private theorem box27686_19_gram603_run : box27686_19_gram601_right.bind (run row27686Orientation.signs 5 0xa341435154a1a471a271) = box27686_19_gram603_run0 :=
  box27686_19_gram603_run0_eq

private def box27686_19_gram603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram603_run0 0 0 3 7 (52854312531021) false).map Grid.toRows)
private def box27686_19_gram603_left : Option (Grid 12) := box27686_19_gram603_leftRows.map Grid.ofRows
private theorem box27686_19_gram603_left_eq : splitChild? row27686Orientation.signs box27686_19_gram603_run0 0 0 3 7 (52854312531021) false = box27686_19_gram603_left := by decide +kernel

private def box27686_19_gram603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram603_run0 0 0 3 7 (52854312531021) true).map Grid.toRows)
private def box27686_19_gram603_right : Option (Grid 12) := box27686_19_gram603_rightRows.map Grid.ofRows
private theorem box27686_19_gram603_right_eq : splitChild? row27686Orientation.signs box27686_19_gram603_run0 0 0 3 7 (52854312531021) true = box27686_19_gram603_right := by decide +kernel

private def box27686_19_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram603_left.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031))).map Grid.toRows)
private def box27686_19_gram604_run0 : Option (Grid 12) := box27686_19_gram604_run0Rows.map Grid.ofRows
private theorem box27686_19_gram604_run0_eq : (box27686_19_gram603_left.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031)) = box27686_19_gram604_run0 := by decide +kernel

private theorem box27686_19_gram604_run : box27686_19_gram603_left.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031) = box27686_19_gram604_run0 :=
  box27686_19_gram604_run0_eq

def box27686_19_gram604 : Tree 12 := .close 8 0x90839873807387a1974087a3a3717031
private theorem box27686_19_gram604_checked : box27686_19_gram604.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram603_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram604_run (by decide +kernel)

private def box27686_19_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram603_right.bind (run row27686Orientation.signs 17 0xa98398739832873282a1a271a94197419231a32121303210a2738273917321733271))).map Grid.toRows)
private def box27686_19_gram605_run0 : Option (Grid 12) := box27686_19_gram605_run0Rows.map Grid.ofRows
private theorem box27686_19_gram605_run0_eq : (box27686_19_gram603_right.bind (run row27686Orientation.signs 17 0xa98398739832873282a1a271a94197419231a32121303210a2738273917321733271)) = box27686_19_gram605_run0 := by decide +kernel

private theorem box27686_19_gram605_run : box27686_19_gram603_right.bind (run row27686Orientation.signs 17 0xa98398739832873282a1a271a94197419231a32121303210a2738273917321733271) = box27686_19_gram605_run0 :=
  box27686_19_gram605_run0_eq

def box27686_19_gram605 : Tree 12 := .close 17 0xa98398739832873282a1a271a94197419231a32121303210a2738273917321733271
private theorem box27686_19_gram605_checked : box27686_19_gram605.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram603_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram605_run (by decide +kernel)

def box27686_19_gram603 : Tree 12 := .split 5 0xa341435154a1a471a271 3 7 (52854312531021) box27686_19_gram604 box27686_19_gram605
private theorem box27686_19_gram603_checked : box27686_19_gram603.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram601_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram603_run box27686_19_gram603_left_eq box27686_19_gram603_right_eq box27686_19_gram604_checked box27686_19_gram605_checked

def box27686_19_gram601 : Tree 12 := .split 0 0x0 1 7 (-133750795729887) box27686_19_gram602 box27686_19_gram603
private theorem box27686_19_gram601_checked : box27686_19_gram601.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram599_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram601_run box27686_19_gram601_left_eq box27686_19_gram601_right_eq box27686_19_gram602_checked box27686_19_gram603_checked

def box27686_19_gram599 : Tree 12 := .split 15 0x213032108273923121303210923082302130321091732173437132717031 1 10 (46813935644152) box27686_19_gram600 box27686_19_gram601
private theorem box27686_19_gram599_checked : box27686_19_gram599.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram591_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram599_run box27686_19_gram599_left_eq box27686_19_gram599_right_eq box27686_19_gram600_checked box27686_19_gram601_checked

def box27686_19_gram591 : Tree 12 := .split 1 0x9741 3 7 (40959856402035) box27686_19_gram592 box27686_19_gram599
private theorem box27686_19_gram591_checked : box27686_19_gram591.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram589_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram591_run box27686_19_gram591_left_eq box27686_19_gram591_right_eq box27686_19_gram592_checked box27686_19_gram599_checked

def box27686_19_gram589 : Tree 12 := .split 0 0x0 1 7 (-151829810145469) box27686_19_gram590 box27686_19_gram591
private theorem box27686_19_gram589_checked : box27686_19_gram589.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram588_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram589_run box27686_19_gram589_left_eq box27686_19_gram589_right_eq box27686_19_gram590_checked box27686_19_gram591_checked

private theorem box27686_19_gram606_run : box27686_19_gram588_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram588_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram588_right

private def box27686_19_gram606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram588_right 0 0 1 7 (-151829810145469) false).map Grid.toRows)
private def box27686_19_gram606_left : Option (Grid 12) := box27686_19_gram606_leftRows.map Grid.ofRows
private theorem box27686_19_gram606_left_eq : splitChild? row27686Orientation.signs box27686_19_gram588_right 0 0 1 7 (-151829810145469) false = box27686_19_gram606_left := by decide +kernel

private def box27686_19_gram606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram588_right 0 0 1 7 (-151829810145469) true).map Grid.toRows)
private def box27686_19_gram606_right : Option (Grid 12) := box27686_19_gram606_rightRows.map Grid.ofRows
private theorem box27686_19_gram606_right_eq : splitChild? row27686Orientation.signs box27686_19_gram588_right 0 0 1 7 (-151829810145469) true = box27686_19_gram606_right := by decide +kernel

private def box27686_19_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram606_left.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_19_gram607_run0 : Option (Grid 12) := box27686_19_gram607_run0Rows.map Grid.ofRows
private theorem box27686_19_gram607_run0_eq : (box27686_19_gram606_left.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_19_gram607_run0 := by decide +kernel

private theorem box27686_19_gram607_run : box27686_19_gram606_left.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_19_gram607_run0 :=
  box27686_19_gram607_run0_eq

def box27686_19_gram607 : Tree 12 := .close 3 0x321021733271
private theorem box27686_19_gram607_checked : box27686_19_gram607.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram606_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram607_run (by decide +kernel)

private def box27686_19_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram606_right.bind (run row27686Orientation.signs 1 0x9741))).map Grid.toRows)
private def box27686_19_gram608_run0 : Option (Grid 12) := box27686_19_gram608_run0Rows.map Grid.ofRows
private theorem box27686_19_gram608_run0_eq : (box27686_19_gram606_right.bind (run row27686Orientation.signs 1 0x9741)) = box27686_19_gram608_run0 := by decide +kernel

private theorem box27686_19_gram608_run : box27686_19_gram606_right.bind (run row27686Orientation.signs 1 0x9741) = box27686_19_gram608_run0 :=
  box27686_19_gram608_run0_eq

private def box27686_19_gram608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram608_run0 0 0 3 7 (40959856402035) false).map Grid.toRows)
private def box27686_19_gram608_left : Option (Grid 12) := box27686_19_gram608_leftRows.map Grid.ofRows
private theorem box27686_19_gram608_left_eq : splitChild? row27686Orientation.signs box27686_19_gram608_run0 0 0 3 7 (40959856402035) false = box27686_19_gram608_left := by decide +kernel

private def box27686_19_gram608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram608_run0 0 0 3 7 (40959856402035) true).map Grid.toRows)
private def box27686_19_gram608_right : Option (Grid 12) := box27686_19_gram608_rightRows.map Grid.ofRows
private theorem box27686_19_gram608_right_eq : splitChild? row27686Orientation.signs box27686_19_gram608_run0 0 0 3 7 (40959856402035) true = box27686_19_gram608_right := by decide +kernel

private def box27686_19_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram608_left.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_19_gram609_run0 : Option (Grid 12) := box27686_19_gram609_run0Rows.map Grid.ofRows
private theorem box27686_19_gram609_run0_eq : (box27686_19_gram608_left.bind (run row27686Orientation.signs 1 0x9173)) = box27686_19_gram609_run0 := by decide +kernel

private theorem box27686_19_gram609_run : box27686_19_gram608_left.bind (run row27686Orientation.signs 1 0x9173) = box27686_19_gram609_run0 :=
  box27686_19_gram609_run0_eq

private def box27686_19_gram609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram609_run0 0 0 1 10 (92719166090920) false).map Grid.toRows)
private def box27686_19_gram609_left : Option (Grid 12) := box27686_19_gram609_leftRows.map Grid.ofRows
private theorem box27686_19_gram609_left_eq : splitChild? row27686Orientation.signs box27686_19_gram609_run0 0 0 1 10 (92719166090920) false = box27686_19_gram609_left := by decide +kernel

private def box27686_19_gram609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram609_run0 0 0 1 10 (92719166090920) true).map Grid.toRows)
private def box27686_19_gram609_right : Option (Grid 12) := box27686_19_gram609_rightRows.map Grid.ofRows
private theorem box27686_19_gram609_right_eq : splitChild? row27686Orientation.signs box27686_19_gram609_run0 0 0 1 10 (92719166090920) true = box27686_19_gram609_right := by decide +kernel

private def box27686_19_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram609_left.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_19_gram610_run0 : Option (Grid 12) := box27686_19_gram610_run0Rows.map Grid.ofRows
private theorem box27686_19_gram610_run0_eq : (box27686_19_gram609_left.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_19_gram610_run0 := by decide +kernel

private theorem box27686_19_gram610_run : box27686_19_gram609_left.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_19_gram610_run0 :=
  box27686_19_gram610_run0_eq

private def box27686_19_gram610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram610_run0 0 0 1 7 (-133750795729887) false).map Grid.toRows)
private def box27686_19_gram610_left : Option (Grid 12) := box27686_19_gram610_leftRows.map Grid.ofRows
private theorem box27686_19_gram610_left_eq : splitChild? row27686Orientation.signs box27686_19_gram610_run0 0 0 1 7 (-133750795729887) false = box27686_19_gram610_left := by decide +kernel

private def box27686_19_gram610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram610_run0 0 0 1 7 (-133750795729887) true).map Grid.toRows)
private def box27686_19_gram610_right : Option (Grid 12) := box27686_19_gram610_rightRows.map Grid.ofRows
private theorem box27686_19_gram610_right_eq : splitChild? row27686Orientation.signs box27686_19_gram610_run0 0 0 1 7 (-133750795729887) true = box27686_19_gram610_right := by decide +kernel

private def box27686_19_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram610_left.bind (run row27686Orientation.signs 13 0x987387a19870974087a380a3a073a3414371435154a1a4717031))).map Grid.toRows)
private def box27686_19_gram611_run0 : Option (Grid 12) := box27686_19_gram611_run0Rows.map Grid.ofRows
private theorem box27686_19_gram611_run0_eq : (box27686_19_gram610_left.bind (run row27686Orientation.signs 13 0x987387a19870974087a380a3a073a3414371435154a1a4717031)) = box27686_19_gram611_run0 := by decide +kernel

private theorem box27686_19_gram611_run : box27686_19_gram610_left.bind (run row27686Orientation.signs 13 0x987387a19870974087a380a3a073a3414371435154a1a4717031) = box27686_19_gram611_run0 :=
  box27686_19_gram611_run0_eq

def box27686_19_gram611 : Tree 12 := .close 13 0x987387a19870974087a380a3a073a3414371435154a1a4717031
private theorem box27686_19_gram611_checked : box27686_19_gram611.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram610_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram611_run (by decide +kernel)

private def box27686_19_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram610_right.bind (run row27686Orientation.signs 11 0x987387a19870974087a380a3a073a341403143717031))).map Grid.toRows)
private def box27686_19_gram612_run0 : Option (Grid 12) := box27686_19_gram612_run0Rows.map Grid.ofRows
private theorem box27686_19_gram612_run0_eq : (box27686_19_gram610_right.bind (run row27686Orientation.signs 11 0x987387a19870974087a380a3a073a341403143717031)) = box27686_19_gram612_run0 := by decide +kernel

private theorem box27686_19_gram612_run : box27686_19_gram610_right.bind (run row27686Orientation.signs 11 0x987387a19870974087a380a3a073a341403143717031) = box27686_19_gram612_run0 :=
  box27686_19_gram612_run0_eq

def box27686_19_gram612 : Tree 12 := .close 11 0x987387a19870974087a380a3a073a341403143717031
private theorem box27686_19_gram612_checked : box27686_19_gram612.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram610_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram612_run (by decide +kernel)

def box27686_19_gram610 : Tree 12 := .split 3 0x435154a1a471 1 7 (-133750795729887) box27686_19_gram611 box27686_19_gram612
private theorem box27686_19_gram610_checked : box27686_19_gram610.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram609_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram610_run box27686_19_gram610_left_eq box27686_19_gram610_right_eq box27686_19_gram611_checked box27686_19_gram612_checked

private def box27686_19_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram609_right.bind (run row27686Orientation.signs 4 0x435154a1a471a941))).map Grid.toRows)
private def box27686_19_gram613_run0 : Option (Grid 12) := box27686_19_gram613_run0Rows.map Grid.ofRows
private theorem box27686_19_gram613_run0_eq : (box27686_19_gram609_right.bind (run row27686Orientation.signs 4 0x435154a1a471a941)) = box27686_19_gram613_run0 := by decide +kernel

private theorem box27686_19_gram613_run : box27686_19_gram609_right.bind (run row27686Orientation.signs 4 0x435154a1a471a941) = box27686_19_gram613_run0 :=
  box27686_19_gram613_run0_eq

private def box27686_19_gram613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram613_run0 0 0 1 7 (-133750795729887) false).map Grid.toRows)
private def box27686_19_gram613_left : Option (Grid 12) := box27686_19_gram613_leftRows.map Grid.ofRows
private theorem box27686_19_gram613_left_eq : splitChild? row27686Orientation.signs box27686_19_gram613_run0 0 0 1 7 (-133750795729887) false = box27686_19_gram613_left := by decide +kernel

private def box27686_19_gram613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram613_run0 0 0 1 7 (-133750795729887) true).map Grid.toRows)
private def box27686_19_gram613_right : Option (Grid 12) := box27686_19_gram613_rightRows.map Grid.ofRows
private theorem box27686_19_gram613_right_eq : splitChild? row27686Orientation.signs box27686_19_gram613_run0 0 0 1 7 (-133750795729887) true = box27686_19_gram613_right := by decide +kernel

private def box27686_19_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram613_left.bind (run row27686Orientation.signs 32 0xa983a341a4909870a94080a987a38793a983907380734031a3219870a94097402130321087a380a3a273a073907343514031a321974021303210a2735471a2714351a051a3414031213032102173507375a154a1a471437132717031))).map Grid.toRows)
private def box27686_19_gram614_run0 : Option (Grid 12) := box27686_19_gram614_run0Rows.map Grid.ofRows
private theorem box27686_19_gram614_run0_eq : (box27686_19_gram613_left.bind (run row27686Orientation.signs 32 0xa983a341a4909870a94080a987a38793a983907380734031a3219870a94097402130321087a380a3a273a073907343514031a321974021303210a2735471a2714351a051a3414031213032102173507375a154a1a471437132717031)) = box27686_19_gram614_run0 := by decide +kernel

private def box27686_19_gram614_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram614_run0.bind (run row27686Orientation.signs 14 0xa983a341a4909870a94080a987a38793a983907380734031a3219870))).map Grid.toRows)
private def box27686_19_gram614_run32 : Option (Grid 12) := box27686_19_gram614_run32Rows.map Grid.ofRows
private theorem box27686_19_gram614_run32_eq : (box27686_19_gram614_run0.bind (run row27686Orientation.signs 14 0xa983a341a4909870a94080a987a38793a983907380734031a3219870)) = box27686_19_gram614_run32 := by decide +kernel

private theorem box27686_19_gram614_run : box27686_19_gram613_left.bind (run row27686Orientation.signs 46 0xa983a341a4909870a94080a987a38793a983907380734031a3219870a94097402130321087a380a3a273a073907343514031a321974021303210a2735471a2714351a051a3414031213032102173507375a154a1a471437132717031) = box27686_19_gram614_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0xa983a341a4909870a94080a987a38793a983907380734031a3219870a94097402130321087a380a3a273a073907343514031a321974021303210a2735471a2714351a051a3414031213032102173507375a154a1a471437132717031 box27686_19_gram614_run0_eq (box27686_19_gram614_run32_eq)

def box27686_19_gram614 : Tree 12 := .close 46 0xa983a341a4909870a94080a987a38793a983907380734031a3219870a94097402130321087a380a3a273a073907343514031a321974021303210a2735471a2714351a051a3414031213032102173507375a154a1a471437132717031
private theorem box27686_19_gram614_checked : box27686_19_gram614.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram613_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram614_run (by decide +kernel)

private def box27686_19_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram613_right.bind (run row27686Orientation.signs 17 0x109491749783987387a19870974087a380a3a073a051a34150414031a47143717031))).map Grid.toRows)
private def box27686_19_gram615_run0 : Option (Grid 12) := box27686_19_gram615_run0Rows.map Grid.ofRows
private theorem box27686_19_gram615_run0_eq : (box27686_19_gram613_right.bind (run row27686Orientation.signs 17 0x109491749783987387a19870974087a380a3a073a051a34150414031a47143717031)) = box27686_19_gram615_run0 := by decide +kernel

private theorem box27686_19_gram615_run : box27686_19_gram613_right.bind (run row27686Orientation.signs 17 0x109491749783987387a19870974087a380a3a073a051a34150414031a47143717031) = box27686_19_gram615_run0 :=
  box27686_19_gram615_run0_eq

def box27686_19_gram615 : Tree 12 := .close 17 0x109491749783987387a19870974087a380a3a073a051a34150414031a47143717031
private theorem box27686_19_gram615_checked : box27686_19_gram615.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram613_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram615_run (by decide +kernel)

def box27686_19_gram613 : Tree 12 := .split 4 0x435154a1a471a941 1 7 (-133750795729887) box27686_19_gram614 box27686_19_gram615
private theorem box27686_19_gram613_checked : box27686_19_gram613.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram609_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram613_run box27686_19_gram613_left_eq box27686_19_gram613_right_eq box27686_19_gram614_checked box27686_19_gram615_checked

def box27686_19_gram609 : Tree 12 := .split 1 0x9173 1 10 (92719166090920) box27686_19_gram610 box27686_19_gram613
private theorem box27686_19_gram609_checked : box27686_19_gram609.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram608_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram609_run box27686_19_gram609_left_eq box27686_19_gram609_right_eq box27686_19_gram610_checked box27686_19_gram613_checked

private def box27686_19_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram608_right.bind (run row27686Orientation.signs 11 0x32102130321021303210213032109173217332717031))).map Grid.toRows)
private def box27686_19_gram616_run0 : Option (Grid 12) := box27686_19_gram616_run0Rows.map Grid.ofRows
private theorem box27686_19_gram616_run0_eq : (box27686_19_gram608_right.bind (run row27686Orientation.signs 11 0x32102130321021303210213032109173217332717031)) = box27686_19_gram616_run0 := by decide +kernel

private theorem box27686_19_gram616_run : box27686_19_gram608_right.bind (run row27686Orientation.signs 11 0x32102130321021303210213032109173217332717031) = box27686_19_gram616_run0 :=
  box27686_19_gram616_run0_eq

private def box27686_19_gram616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram616_run0 0 0 1 10 (92719166090920) false).map Grid.toRows)
private def box27686_19_gram616_left : Option (Grid 12) := box27686_19_gram616_leftRows.map Grid.ofRows
private theorem box27686_19_gram616_left_eq : splitChild? row27686Orientation.signs box27686_19_gram616_run0 0 0 1 10 (92719166090920) false = box27686_19_gram616_left := by decide +kernel

private def box27686_19_gram616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram616_run0 0 0 1 10 (92719166090920) true).map Grid.toRows)
private def box27686_19_gram616_right : Option (Grid 12) := box27686_19_gram616_rightRows.map Grid.ofRows
private theorem box27686_19_gram616_right_eq : splitChild? row27686Orientation.signs box27686_19_gram616_run0 0 0 1 10 (92719166090920) true = box27686_19_gram616_right := by decide +kernel

private def box27686_19_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram616_left.bind (run row27686Orientation.signs 5 0xa2734351a34154a1a471))).map Grid.toRows)
private def box27686_19_gram617_run0 : Option (Grid 12) := box27686_19_gram617_run0Rows.map Grid.ofRows
private theorem box27686_19_gram617_run0_eq : (box27686_19_gram616_left.bind (run row27686Orientation.signs 5 0xa2734351a34154a1a471)) = box27686_19_gram617_run0 := by decide +kernel

private theorem box27686_19_gram617_run : box27686_19_gram616_left.bind (run row27686Orientation.signs 5 0xa2734351a34154a1a471) = box27686_19_gram617_run0 :=
  box27686_19_gram617_run0_eq

private def box27686_19_gram617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram617_run0 0 0 1 7 (-133750795729887) false).map Grid.toRows)
private def box27686_19_gram617_left : Option (Grid 12) := box27686_19_gram617_leftRows.map Grid.ofRows
private theorem box27686_19_gram617_left_eq : splitChild? row27686Orientation.signs box27686_19_gram617_run0 0 0 1 7 (-133750795729887) false = box27686_19_gram617_left := by decide +kernel

private def box27686_19_gram617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram617_run0 0 0 1 7 (-133750795729887) true).map Grid.toRows)
private def box27686_19_gram617_right : Option (Grid 12) := box27686_19_gram617_rightRows.map Grid.ofRows
private theorem box27686_19_gram617_right_eq : splitChild? row27686Orientation.signs box27686_19_gram617_run0 0 0 1 7 (-133750795729887) true = box27686_19_gram617_right := by decide +kernel

private def box27686_19_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram617_left.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_19_gram618_run0 : Option (Grid 12) := box27686_19_gram618_run0Rows.map Grid.ofRows
private theorem box27686_19_gram618_run0_eq : (box27686_19_gram617_left.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_19_gram618_run0 := by decide +kernel

private theorem box27686_19_gram618_run : box27686_19_gram617_left.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_19_gram618_run0 :=
  box27686_19_gram618_run0_eq

def box27686_19_gram618 : Tree 12 := .close 3 0x321021733271
private theorem box27686_19_gram618_checked : box27686_19_gram618.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram617_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram618_run (by decide +kernel)

private def box27686_19_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram617_right.bind (run row27686Orientation.signs 28 0xa094a98398a09870a983a07380739870974087a38073a3414031a32187a3a2734351a051a941a341a321507375a154a1a4714371a2717031))).map Grid.toRows)
private def box27686_19_gram619_run0 : Option (Grid 12) := box27686_19_gram619_run0Rows.map Grid.ofRows
private theorem box27686_19_gram619_run0_eq : (box27686_19_gram617_right.bind (run row27686Orientation.signs 28 0xa094a98398a09870a983a07380739870974087a38073a3414031a32187a3a2734351a051a941a341a321507375a154a1a4714371a2717031)) = box27686_19_gram619_run0 := by decide +kernel

private theorem box27686_19_gram619_run : box27686_19_gram617_right.bind (run row27686Orientation.signs 28 0xa094a98398a09870a983a07380739870974087a38073a3414031a32187a3a2734351a051a941a341a321507375a154a1a4714371a2717031) = box27686_19_gram619_run0 :=
  box27686_19_gram619_run0_eq

def box27686_19_gram619 : Tree 12 := .close 28 0xa094a98398a09870a983a07380739870974087a38073a3414031a32187a3a2734351a051a941a341a321507375a154a1a4714371a2717031
private theorem box27686_19_gram619_checked : box27686_19_gram619.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram617_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram619_run (by decide +kernel)

def box27686_19_gram617 : Tree 12 := .split 5 0xa2734351a34154a1a471 1 7 (-133750795729887) box27686_19_gram618 box27686_19_gram619
private theorem box27686_19_gram617_checked : box27686_19_gram617.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram616_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram617_run box27686_19_gram617_left_eq box27686_19_gram617_right_eq box27686_19_gram618_checked box27686_19_gram619_checked

private def box27686_19_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram616_right.bind (run row27686Orientation.signs 7 0x4351a051507375a154a1a471a941))).map Grid.toRows)
private def box27686_19_gram620_run0 : Option (Grid 12) := box27686_19_gram620_run0Rows.map Grid.ofRows
private theorem box27686_19_gram620_run0_eq : (box27686_19_gram616_right.bind (run row27686Orientation.signs 7 0x4351a051507375a154a1a471a941)) = box27686_19_gram620_run0 := by decide +kernel

private theorem box27686_19_gram620_run : box27686_19_gram616_right.bind (run row27686Orientation.signs 7 0x4351a051507375a154a1a471a941) = box27686_19_gram620_run0 :=
  box27686_19_gram620_run0_eq

private def box27686_19_gram620_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram620_run0 0 0 1 7 (-133750795729887) false).map Grid.toRows)
private def box27686_19_gram620_left : Option (Grid 12) := box27686_19_gram620_leftRows.map Grid.ofRows
private theorem box27686_19_gram620_left_eq : splitChild? row27686Orientation.signs box27686_19_gram620_run0 0 0 1 7 (-133750795729887) false = box27686_19_gram620_left := by decide +kernel

private def box27686_19_gram620_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram620_run0 0 0 1 7 (-133750795729887) true).map Grid.toRows)
private def box27686_19_gram620_right : Option (Grid 12) := box27686_19_gram620_rightRows.map Grid.ofRows
private theorem box27686_19_gram620_right_eq : splitChild? row27686Orientation.signs box27686_19_gram620_run0 0 0 1 7 (-133750795729887) true = box27686_19_gram620_right := by decide +kernel

private def box27686_19_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram620_left.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_19_gram621_run0 : Option (Grid 12) := box27686_19_gram621_run0Rows.map Grid.ofRows
private theorem box27686_19_gram621_run0_eq : (box27686_19_gram620_left.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_19_gram621_run0 := by decide +kernel

private theorem box27686_19_gram621_run : box27686_19_gram620_left.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_19_gram621_run0 :=
  box27686_19_gram621_run0_eq

def box27686_19_gram621 : Tree 12 := .close 3 0x321021733271
private theorem box27686_19_gram621_checked : box27686_19_gram621.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram620_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram621_run (by decide +kernel)

private def box27686_19_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram620_right.bind (run row27686Orientation.signs 32 0xa094a983a34198a0a4909870a983a0738073a32187a09870a940a273807387a08073a3414031974087a3a0734351a3414031a321a273547143517051a34175a154a1a47143717031))).map Grid.toRows)
private def box27686_19_gram622_run0 : Option (Grid 12) := box27686_19_gram622_run0Rows.map Grid.ofRows
private theorem box27686_19_gram622_run0_eq : (box27686_19_gram620_right.bind (run row27686Orientation.signs 32 0xa094a983a34198a0a4909870a983a0738073a32187a09870a940a273807387a08073a3414031974087a3a0734351a3414031a321a273547143517051a34175a154a1a47143717031)) = box27686_19_gram622_run0 := by decide +kernel

private def box27686_19_gram622_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram622_run0.bind (run row27686Orientation.signs 4 0xa094a983a34198a0))).map Grid.toRows)
private def box27686_19_gram622_run32 : Option (Grid 12) := box27686_19_gram622_run32Rows.map Grid.ofRows
private theorem box27686_19_gram622_run32_eq : (box27686_19_gram622_run0.bind (run row27686Orientation.signs 4 0xa094a983a34198a0)) = box27686_19_gram622_run32 := by decide +kernel

private theorem box27686_19_gram622_run : box27686_19_gram620_right.bind (run row27686Orientation.signs 36 0xa094a983a34198a0a4909870a983a0738073a32187a09870a940a273807387a08073a3414031974087a3a0734351a3414031a321a273547143517051a34175a154a1a47143717031) = box27686_19_gram622_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0xa094a983a34198a0a4909870a983a0738073a32187a09870a940a273807387a08073a3414031974087a3a0734351a3414031a321a273547143517051a34175a154a1a47143717031 box27686_19_gram622_run0_eq (box27686_19_gram622_run32_eq)

def box27686_19_gram622 : Tree 12 := .close 36 0xa094a983a34198a0a4909870a983a0738073a32187a09870a940a273807387a08073a3414031974087a3a0734351a3414031a321a273547143517051a34175a154a1a47143717031
private theorem box27686_19_gram622_checked : box27686_19_gram622.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram620_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram622_run (by decide +kernel)

def box27686_19_gram620 : Tree 12 := .split 7 0x4351a051507375a154a1a471a941 1 7 (-133750795729887) box27686_19_gram621 box27686_19_gram622
private theorem box27686_19_gram620_checked : box27686_19_gram620.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram616_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram620_run box27686_19_gram620_left_eq box27686_19_gram620_right_eq box27686_19_gram621_checked box27686_19_gram622_checked

def box27686_19_gram616 : Tree 12 := .split 11 0x32102130321021303210213032109173217332717031 1 10 (92719166090920) box27686_19_gram617 box27686_19_gram620
private theorem box27686_19_gram616_checked : box27686_19_gram616.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram608_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram616_run box27686_19_gram616_left_eq box27686_19_gram616_right_eq box27686_19_gram617_checked box27686_19_gram620_checked

def box27686_19_gram608 : Tree 12 := .split 1 0x9741 3 7 (40959856402035) box27686_19_gram609 box27686_19_gram616
private theorem box27686_19_gram608_checked : box27686_19_gram608.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram606_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram608_run box27686_19_gram608_left_eq box27686_19_gram608_right_eq box27686_19_gram609_checked box27686_19_gram616_checked

def box27686_19_gram606 : Tree 12 := .split 0 0x0 1 7 (-151829810145469) box27686_19_gram607 box27686_19_gram608
private theorem box27686_19_gram606_checked : box27686_19_gram606.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram588_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram606_run box27686_19_gram606_left_eq box27686_19_gram606_right_eq box27686_19_gram607_checked box27686_19_gram608_checked

def box27686_19_gram588 : Tree 12 := .split 0 0x0 1 10 (69766550867536) box27686_19_gram589 box27686_19_gram606
private theorem box27686_19_gram588_checked : box27686_19_gram588.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram587_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram588_run box27686_19_gram588_left_eq box27686_19_gram588_right_eq box27686_19_gram589_checked box27686_19_gram606_checked

private def box27686_19_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram587_right.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_19_gram623_run0 : Option (Grid 12) := box27686_19_gram623_run0Rows.map Grid.ofRows
private theorem box27686_19_gram623_run0_eq : (box27686_19_gram587_right.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_19_gram623_run0 := by decide +kernel

private theorem box27686_19_gram623_run : box27686_19_gram587_right.bind (run row27686Orientation.signs 2 0x31203271) = box27686_19_gram623_run0 :=
  box27686_19_gram623_run0_eq

def box27686_19_gram623 : Tree 12 := .close 2 0x31203271
private theorem box27686_19_gram623_checked : box27686_19_gram623.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram587_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram623_run (by decide +kernel)

def box27686_19_gram587 : Tree 12 := .split 0 0x0 3 7 (64748768660007) box27686_19_gram588 box27686_19_gram623
theorem box27686_19_gram587_checked : box27686_19_gram587.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram586_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram587_run box27686_19_gram587_left_eq box27686_19_gram587_right_eq box27686_19_gram588_checked box27686_19_gram623_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
