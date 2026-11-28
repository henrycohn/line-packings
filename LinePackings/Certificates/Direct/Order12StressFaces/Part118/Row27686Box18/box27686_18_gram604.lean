module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_18_gram604_run : box27686_18_gram566_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram566_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram566_right

private def box27686_18_gram604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram566_right 0 0 3 7 (64391220588719) false).map Grid.toRows)
private def box27686_18_gram604_left : Option (Grid 12) := box27686_18_gram604_leftRows.map Grid.ofRows
private theorem box27686_18_gram604_left_eq : splitChild? row27686Orientation.signs box27686_18_gram566_right 0 0 3 7 (64391220588719) false = box27686_18_gram604_left := by decide +kernel

private def box27686_18_gram604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram566_right 0 0 3 7 (64391220588719) true).map Grid.toRows)
private def box27686_18_gram604_right : Option (Grid 12) := box27686_18_gram604_rightRows.map Grid.ofRows
private theorem box27686_18_gram604_right_eq : splitChild? row27686Orientation.signs box27686_18_gram566_right 0 0 3 7 (64391220588719) true = box27686_18_gram604_right := by decide +kernel

private theorem box27686_18_gram605_run : box27686_18_gram604_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram604_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram604_left

private def box27686_18_gram605_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram604_left 0 0 1 10 (161302494906259) false).map Grid.toRows)
private def box27686_18_gram605_left : Option (Grid 12) := box27686_18_gram605_leftRows.map Grid.ofRows
private theorem box27686_18_gram605_left_eq : splitChild? row27686Orientation.signs box27686_18_gram604_left 0 0 1 10 (161302494906259) false = box27686_18_gram605_left := by decide +kernel

private def box27686_18_gram605_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram604_left 0 0 1 10 (161302494906259) true).map Grid.toRows)
private def box27686_18_gram605_right : Option (Grid 12) := box27686_18_gram605_rightRows.map Grid.ofRows
private theorem box27686_18_gram605_right_eq : splitChild? row27686Orientation.signs box27686_18_gram604_left 0 0 1 10 (161302494906259) true = box27686_18_gram605_right := by decide +kernel

private theorem box27686_18_gram606_run : box27686_18_gram605_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram605_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram605_left

private def box27686_18_gram606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram605_left 0 0 1 7 (-152236157162481) false).map Grid.toRows)
private def box27686_18_gram606_left : Option (Grid 12) := box27686_18_gram606_leftRows.map Grid.ofRows
private theorem box27686_18_gram606_left_eq : splitChild? row27686Orientation.signs box27686_18_gram605_left 0 0 1 7 (-152236157162481) false = box27686_18_gram606_left := by decide +kernel

private def box27686_18_gram606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram605_left 0 0 1 7 (-152236157162481) true).map Grid.toRows)
private def box27686_18_gram606_right : Option (Grid 12) := box27686_18_gram606_rightRows.map Grid.ofRows
private theorem box27686_18_gram606_right_eq : splitChild? row27686Orientation.signs box27686_18_gram605_left 0 0 1 7 (-152236157162481) true = box27686_18_gram606_right := by decide +kernel

private def box27686_18_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram606_left.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_18_gram607_run0 : Option (Grid 12) := box27686_18_gram607_run0Rows.map Grid.ofRows
private theorem box27686_18_gram607_run0_eq : (box27686_18_gram606_left.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_18_gram607_run0 := by decide +kernel

private theorem box27686_18_gram607_run : box27686_18_gram606_left.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_18_gram607_run0 :=
  box27686_18_gram607_run0_eq

def box27686_18_gram607 : Tree 12 := .close 3 0x321021733271
private theorem box27686_18_gram607_checked : box27686_18_gram607.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram606_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram607_run (by decide +kernel)

private def box27686_18_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram606_right.bind (run row27686Orientation.signs 4 0xa94175a1a4719741))).map Grid.toRows)
private def box27686_18_gram608_run0 : Option (Grid 12) := box27686_18_gram608_run0Rows.map Grid.ofRows
private theorem box27686_18_gram608_run0_eq : (box27686_18_gram606_right.bind (run row27686Orientation.signs 4 0xa94175a1a4719741)) = box27686_18_gram608_run0 := by decide +kernel

private theorem box27686_18_gram608_run : box27686_18_gram606_right.bind (run row27686Orientation.signs 4 0xa94175a1a4719741) = box27686_18_gram608_run0 :=
  box27686_18_gram608_run0_eq

private def box27686_18_gram608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram608_run0 0 0 3 7 (40573503311110) false).map Grid.toRows)
private def box27686_18_gram608_left : Option (Grid 12) := box27686_18_gram608_leftRows.map Grid.ofRows
private theorem box27686_18_gram608_left_eq : splitChild? row27686Orientation.signs box27686_18_gram608_run0 0 0 3 7 (40573503311110) false = box27686_18_gram608_left := by decide +kernel

private def box27686_18_gram608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram608_run0 0 0 3 7 (40573503311110) true).map Grid.toRows)
private def box27686_18_gram608_right : Option (Grid 12) := box27686_18_gram608_rightRows.map Grid.ofRows
private theorem box27686_18_gram608_right_eq : splitChild? row27686Orientation.signs box27686_18_gram608_run0 0 0 3 7 (40573503311110) true = box27686_18_gram608_right := by decide +kernel

private def box27686_18_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram608_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_18_gram609_run0 : Option (Grid 12) := box27686_18_gram609_run0Rows.map Grid.ofRows
private theorem box27686_18_gram609_run0_eq : (box27686_18_gram608_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_18_gram609_run0 := by decide +kernel

private theorem box27686_18_gram609_run : box27686_18_gram608_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_18_gram609_run0 :=
  box27686_18_gram609_run0_eq

private def box27686_18_gram609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram609_run0 0 0 1 10 (138304980232201) false).map Grid.toRows)
private def box27686_18_gram609_left : Option (Grid 12) := box27686_18_gram609_leftRows.map Grid.ofRows
private theorem box27686_18_gram609_left_eq : splitChild? row27686Orientation.signs box27686_18_gram609_run0 0 0 1 10 (138304980232201) false = box27686_18_gram609_left := by decide +kernel

private def box27686_18_gram609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram609_run0 0 0 1 10 (138304980232201) true).map Grid.toRows)
private def box27686_18_gram609_right : Option (Grid 12) := box27686_18_gram609_rightRows.map Grid.ofRows
private theorem box27686_18_gram609_right_eq : splitChild? row27686Orientation.signs box27686_18_gram609_run0 0 0 1 10 (138304980232201) true = box27686_18_gram609_right := by decide +kernel

private def box27686_18_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram609_left.bind (run row27686Orientation.signs 5 0x4351a051507375a154a1))).map Grid.toRows)
private def box27686_18_gram610_run0 : Option (Grid 12) := box27686_18_gram610_run0Rows.map Grid.ofRows
private theorem box27686_18_gram610_run0_eq : (box27686_18_gram609_left.bind (run row27686Orientation.signs 5 0x4351a051507375a154a1)) = box27686_18_gram610_run0 := by decide +kernel

private theorem box27686_18_gram610_run : box27686_18_gram609_left.bind (run row27686Orientation.signs 5 0x4351a051507375a154a1) = box27686_18_gram610_run0 :=
  box27686_18_gram610_run0_eq

private def box27686_18_gram610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram610_run0 0 0 1 7 (-133771811360313) false).map Grid.toRows)
private def box27686_18_gram610_left : Option (Grid 12) := box27686_18_gram610_leftRows.map Grid.ofRows
private theorem box27686_18_gram610_left_eq : splitChild? row27686Orientation.signs box27686_18_gram610_run0 0 0 1 7 (-133771811360313) false = box27686_18_gram610_left := by decide +kernel

private def box27686_18_gram610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram610_run0 0 0 1 7 (-133771811360313) true).map Grid.toRows)
private def box27686_18_gram610_right : Option (Grid 12) := box27686_18_gram610_rightRows.map Grid.ofRows
private theorem box27686_18_gram610_right_eq : splitChild? row27686Orientation.signs box27686_18_gram610_run0 0 0 1 7 (-133771811360313) true = box27686_18_gram610_right := by decide +kernel

private def box27686_18_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram610_left.bind (run row27686Orientation.signs 29 0xa983a34198a0a4909870a940a983907380734351403198709740a37587a380a3a073547153714351a3414031a37575a1a4715471437175317031))).map Grid.toRows)
private def box27686_18_gram611_run0 : Option (Grid 12) := box27686_18_gram611_run0Rows.map Grid.ofRows
private theorem box27686_18_gram611_run0_eq : (box27686_18_gram610_left.bind (run row27686Orientation.signs 29 0xa983a34198a0a4909870a940a983907380734351403198709740a37587a380a3a073547153714351a3414031a37575a1a4715471437175317031)) = box27686_18_gram611_run0 := by decide +kernel

private theorem box27686_18_gram611_run : box27686_18_gram610_left.bind (run row27686Orientation.signs 29 0xa983a34198a0a4909870a940a983907380734351403198709740a37587a380a3a073547153714351a3414031a37575a1a4715471437175317031) = box27686_18_gram611_run0 :=
  box27686_18_gram611_run0_eq

def box27686_18_gram611 : Tree 12 := .close 29 0xa983a34198a0a4909870a940a983907380734351403198709740a37587a380a3a073547153714351a3414031a37575a1a4715471437175317031
private theorem box27686_18_gram611_checked : box27686_18_gram611.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram610_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram611_run (by decide +kernel)

private def box27686_18_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram610_right.bind (run row27686Orientation.signs 10 0x974087a37051a3414031507375a1a47143717031))).map Grid.toRows)
private def box27686_18_gram612_run0 : Option (Grid 12) := box27686_18_gram612_run0Rows.map Grid.ofRows
private theorem box27686_18_gram612_run0_eq : (box27686_18_gram610_right.bind (run row27686Orientation.signs 10 0x974087a37051a3414031507375a1a47143717031)) = box27686_18_gram612_run0 := by decide +kernel

private theorem box27686_18_gram612_run : box27686_18_gram610_right.bind (run row27686Orientation.signs 10 0x974087a37051a3414031507375a1a47143717031) = box27686_18_gram612_run0 :=
  box27686_18_gram612_run0_eq

private def box27686_18_gram612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram612_run0 0 0 3 7 (28664644672305) false).map Grid.toRows)
private def box27686_18_gram612_left : Option (Grid 12) := box27686_18_gram612_leftRows.map Grid.ofRows
private theorem box27686_18_gram612_left_eq : splitChild? row27686Orientation.signs box27686_18_gram612_run0 0 0 3 7 (28664644672305) false = box27686_18_gram612_left := by decide +kernel

private def box27686_18_gram612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram612_run0 0 0 3 7 (28664644672305) true).map Grid.toRows)
private def box27686_18_gram612_right : Option (Grid 12) := box27686_18_gram612_rightRows.map Grid.ofRows
private theorem box27686_18_gram612_right_eq : splitChild? row27686Orientation.signs box27686_18_gram612_run0 0 0 3 7 (28664644672305) true = box27686_18_gram612_right := by decide +kernel

private def box27686_18_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram612_left.bind (run row27686Orientation.signs 21 0xa094a983a34198a0a490a940984084a787938493a983a073907380739871a341974087a3917343717031))).map Grid.toRows)
private def box27686_18_gram613_run0 : Option (Grid 12) := box27686_18_gram613_run0Rows.map Grid.ofRows
private theorem box27686_18_gram613_run0_eq : (box27686_18_gram612_left.bind (run row27686Orientation.signs 21 0xa094a983a34198a0a490a940984084a787938493a983a073907380739871a341974087a3917343717031)) = box27686_18_gram613_run0 := by decide +kernel

private theorem box27686_18_gram613_run : box27686_18_gram612_left.bind (run row27686Orientation.signs 21 0xa094a983a34198a0a490a940984084a787938493a983a073907380739871a341974087a3917343717031) = box27686_18_gram613_run0 :=
  box27686_18_gram613_run0_eq

def box27686_18_gram613 : Tree 12 := .close 21 0xa094a983a34198a0a490a940984084a787938493a983a073907380739871a341974087a3917343717031
private theorem box27686_18_gram613_checked : box27686_18_gram613.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram612_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram613_run (by decide +kernel)

private def box27686_18_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram612_right.bind (run row27686Orientation.signs 18 0xa983a34198a0a490a940a983a0739073a341403198709740907380734371705175317031))).map Grid.toRows)
private def box27686_18_gram614_run0 : Option (Grid 12) := box27686_18_gram614_run0Rows.map Grid.ofRows
private theorem box27686_18_gram614_run0_eq : (box27686_18_gram612_right.bind (run row27686Orientation.signs 18 0xa983a34198a0a490a940a983a0739073a341403198709740907380734371705175317031)) = box27686_18_gram614_run0 := by decide +kernel

private theorem box27686_18_gram614_run : box27686_18_gram612_right.bind (run row27686Orientation.signs 18 0xa983a34198a0a490a940a983a0739073a341403198709740907380734371705175317031) = box27686_18_gram614_run0 :=
  box27686_18_gram614_run0_eq

def box27686_18_gram614 : Tree 12 := .close 18 0xa983a34198a0a490a940a983a0739073a341403198709740907380734371705175317031
private theorem box27686_18_gram614_checked : box27686_18_gram614.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram612_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram614_run (by decide +kernel)

def box27686_18_gram612 : Tree 12 := .split 10 0x974087a37051a3414031507375a1a47143717031 3 7 (28664644672305) box27686_18_gram613 box27686_18_gram614
private theorem box27686_18_gram612_checked : box27686_18_gram612.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram610_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram612_run box27686_18_gram612_left_eq box27686_18_gram612_right_eq box27686_18_gram613_checked box27686_18_gram614_checked

def box27686_18_gram610 : Tree 12 := .split 5 0x4351a051507375a154a1 1 7 (-133771811360313) box27686_18_gram611 box27686_18_gram612
private theorem box27686_18_gram610_checked : box27686_18_gram610.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram609_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram610_run box27686_18_gram610_left_eq box27686_18_gram610_right_eq box27686_18_gram611_checked box27686_18_gram612_checked

private def box27686_18_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram609_right.bind (run row27686Orientation.signs 4 0xa0514375507354a1))).map Grid.toRows)
private def box27686_18_gram615_run0 : Option (Grid 12) := box27686_18_gram615_run0Rows.map Grid.ofRows
private theorem box27686_18_gram615_run0_eq : (box27686_18_gram609_right.bind (run row27686Orientation.signs 4 0xa0514375507354a1)) = box27686_18_gram615_run0 := by decide +kernel

private theorem box27686_18_gram615_run : box27686_18_gram609_right.bind (run row27686Orientation.signs 4 0xa0514375507354a1) = box27686_18_gram615_run0 :=
  box27686_18_gram615_run0_eq

private def box27686_18_gram615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram615_run0 0 0 1 7 (-133771811360313) false).map Grid.toRows)
private def box27686_18_gram615_left : Option (Grid 12) := box27686_18_gram615_leftRows.map Grid.ofRows
private theorem box27686_18_gram615_left_eq : splitChild? row27686Orientation.signs box27686_18_gram615_run0 0 0 1 7 (-133771811360313) false = box27686_18_gram615_left := by decide +kernel

private def box27686_18_gram615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram615_run0 0 0 1 7 (-133771811360313) true).map Grid.toRows)
private def box27686_18_gram615_right : Option (Grid 12) := box27686_18_gram615_rightRows.map Grid.ofRows
private theorem box27686_18_gram615_right_eq : splitChild? row27686Orientation.signs box27686_18_gram615_run0 0 0 1 7 (-133771811360313) true = box27686_18_gram615_right := by decide +kernel

private def box27686_18_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram615_left.bind (run row27686Orientation.signs 4 0xa751753171a57531))).map Grid.toRows)
private def box27686_18_gram616_run0 : Option (Grid 12) := box27686_18_gram616_run0Rows.map Grid.ofRows
private theorem box27686_18_gram616_run0_eq : (box27686_18_gram615_left.bind (run row27686Orientation.signs 4 0xa751753171a57531)) = box27686_18_gram616_run0 := by decide +kernel

private theorem box27686_18_gram616_run : box27686_18_gram615_left.bind (run row27686Orientation.signs 4 0xa751753171a57531) = box27686_18_gram616_run0 :=
  box27686_18_gram616_run0_eq

def box27686_18_gram616 : Tree 12 := .close 4 0xa751753171a57531
private theorem box27686_18_gram616_checked : box27686_18_gram616.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram615_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram616_run (by decide +kernel)

private def box27686_18_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram615_right.bind (run row27686Orientation.signs 17 0x84a787938493974098a37051a94087a380a3a0735073a341403175a1a47143717031))).map Grid.toRows)
private def box27686_18_gram617_run0 : Option (Grid 12) := box27686_18_gram617_run0Rows.map Grid.ofRows
private theorem box27686_18_gram617_run0_eq : (box27686_18_gram615_right.bind (run row27686Orientation.signs 17 0x84a787938493974098a37051a94087a380a3a0735073a341403175a1a47143717031)) = box27686_18_gram617_run0 := by decide +kernel

private theorem box27686_18_gram617_run : box27686_18_gram615_right.bind (run row27686Orientation.signs 17 0x84a787938493974098a37051a94087a380a3a0735073a341403175a1a47143717031) = box27686_18_gram617_run0 :=
  box27686_18_gram617_run0_eq

private def box27686_18_gram617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram617_run0 0 0 3 7 (28664644672305) false).map Grid.toRows)
private def box27686_18_gram617_left : Option (Grid 12) := box27686_18_gram617_leftRows.map Grid.ofRows
private theorem box27686_18_gram617_left_eq : splitChild? row27686Orientation.signs box27686_18_gram617_run0 0 0 3 7 (28664644672305) false = box27686_18_gram617_left := by decide +kernel

private def box27686_18_gram617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram617_run0 0 0 3 7 (28664644672305) true).map Grid.toRows)
private def box27686_18_gram617_right : Option (Grid 12) := box27686_18_gram617_rightRows.map Grid.ofRows
private theorem box27686_18_gram617_right_eq : splitChild? row27686Orientation.signs box27686_18_gram617_run0 0 0 3 7 (28664644672305) true = box27686_18_gram617_right := by decide +kernel

private def box27686_18_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram617_left.bind (run row27686Orientation.signs 15 0x9873907387939840974084a787a380a387938493a0739073437170319840))).map Grid.toRows)
private def box27686_18_gram618_run0 : Option (Grid 12) := box27686_18_gram618_run0Rows.map Grid.ofRows
private theorem box27686_18_gram618_run0_eq : (box27686_18_gram617_left.bind (run row27686Orientation.signs 15 0x9873907387939840974084a787a380a387938493a0739073437170319840)) = box27686_18_gram618_run0 := by decide +kernel

private theorem box27686_18_gram618_run : box27686_18_gram617_left.bind (run row27686Orientation.signs 15 0x9873907387939840974084a787a380a387938493a0739073437170319840) = box27686_18_gram618_run0 :=
  box27686_18_gram618_run0_eq

private def box27686_18_gram618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram618_run0 0 0 1 10 (149803737569230) false).map Grid.toRows)
private def box27686_18_gram618_left : Option (Grid 12) := box27686_18_gram618_leftRows.map Grid.ofRows
private theorem box27686_18_gram618_left_eq : splitChild? row27686Orientation.signs box27686_18_gram618_run0 0 0 1 10 (149803737569230) false = box27686_18_gram618_left := by decide +kernel

private def box27686_18_gram618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram618_run0 0 0 1 10 (149803737569230) true).map Grid.toRows)
private def box27686_18_gram618_right : Option (Grid 12) := box27686_18_gram618_rightRows.map Grid.ofRows
private theorem box27686_18_gram618_right_eq : splitChild? row27686Orientation.signs box27686_18_gram618_run0 0 0 1 10 (149803737569230) true = box27686_18_gram618_right := by decide +kernel

private def box27686_18_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram618_left.bind (run row27686Orientation.signs 10 0xa09490a3a983a341a490a940a983a471a051a341))).map Grid.toRows)
private def box27686_18_gram619_run0 : Option (Grid 12) := box27686_18_gram619_run0Rows.map Grid.ofRows
private theorem box27686_18_gram619_run0_eq : (box27686_18_gram618_left.bind (run row27686Orientation.signs 10 0xa09490a3a983a341a490a940a983a471a051a341)) = box27686_18_gram619_run0 := by decide +kernel

private theorem box27686_18_gram619_run : box27686_18_gram618_left.bind (run row27686Orientation.signs 10 0xa09490a3a983a341a490a940a983a471a051a341) = box27686_18_gram619_run0 :=
  box27686_18_gram619_run0_eq

def box27686_18_gram619 : Tree 12 := .close 10 0xa09490a3a983a341a490a940a983a471a051a341
private theorem box27686_18_gram619_checked : box27686_18_gram619.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram618_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram619_run (by decide +kernel)

private def box27686_18_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram618_right.bind (run row27686Orientation.signs 2 0xb783a341))).map Grid.toRows)
private def box27686_18_gram620_run0 : Option (Grid 12) := box27686_18_gram620_run0Rows.map Grid.ofRows
private theorem box27686_18_gram620_run0_eq : (box27686_18_gram618_right.bind (run row27686Orientation.signs 2 0xb783a341)) = box27686_18_gram620_run0 := by decide +kernel

private theorem box27686_18_gram620_run : box27686_18_gram618_right.bind (run row27686Orientation.signs 2 0xb783a341) = box27686_18_gram620_run0 :=
  box27686_18_gram620_run0_eq

private def box27686_18_gram620_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram620_run0 0 0 1 7 (-124539638459229) false).map Grid.toRows)
private def box27686_18_gram620_left : Option (Grid 12) := box27686_18_gram620_leftRows.map Grid.ofRows
private theorem box27686_18_gram620_left_eq : splitChild? row27686Orientation.signs box27686_18_gram620_run0 0 0 1 7 (-124539638459229) false = box27686_18_gram620_left := by decide +kernel

private def box27686_18_gram620_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram620_run0 0 0 1 7 (-124539638459229) true).map Grid.toRows)
private def box27686_18_gram620_right : Option (Grid 12) := box27686_18_gram620_rightRows.map Grid.ofRows
private theorem box27686_18_gram620_right_eq : splitChild? row27686Orientation.signs box27686_18_gram620_run0 0 0 1 7 (-124539638459229) true = box27686_18_gram620_right := by decide +kernel

private def box27686_18_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram620_left.bind (run row27686Orientation.signs 6 0x73a8a37575a3879353717531))).map Grid.toRows)
private def box27686_18_gram621_run0 : Option (Grid 12) := box27686_18_gram621_run0Rows.map Grid.ofRows
private theorem box27686_18_gram621_run0_eq : (box27686_18_gram620_left.bind (run row27686Orientation.signs 6 0x73a8a37575a3879353717531)) = box27686_18_gram621_run0 := by decide +kernel

private theorem box27686_18_gram621_run : box27686_18_gram620_left.bind (run row27686Orientation.signs 6 0x73a8a37575a3879353717531) = box27686_18_gram621_run0 :=
  box27686_18_gram621_run0_eq

def box27686_18_gram621 : Tree 12 := .close 6 0x73a8a37575a3879353717531
private theorem box27686_18_gram621_checked : box27686_18_gram621.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram620_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram621_run (by decide +kernel)

private def box27686_18_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram620_right.bind (run row27686Orientation.signs 32 0x52b6b265b2a3ba83b573a27352735371a34132a0a490b3a9b398b79497a375a3a983a273a07390735371a341403132a0a9409740a273a073907375a1a47143717031))).map Grid.toRows)
private def box27686_18_gram622_run0 : Option (Grid 12) := box27686_18_gram622_run0Rows.map Grid.ofRows
private theorem box27686_18_gram622_run0_eq : (box27686_18_gram620_right.bind (run row27686Orientation.signs 32 0x52b6b265b2a3ba83b573a27352735371a34132a0a490b3a9b398b79497a375a3a983a273a07390735371a341403132a0a9409740a273a073907375a1a47143717031)) = box27686_18_gram622_run0 := by decide +kernel

private def box27686_18_gram622_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram622_run0.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_18_gram622_run32 : Option (Grid 12) := box27686_18_gram622_run32Rows.map Grid.ofRows
private theorem box27686_18_gram622_run32_eq : (box27686_18_gram622_run0.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_18_gram622_run32 := by decide +kernel

private theorem box27686_18_gram622_run : box27686_18_gram620_right.bind (run row27686Orientation.signs 33 0x52b6b265b2a3ba83b573a27352735371a34132a0a490b3a9b398b79497a375a3a983a273a07390735371a341403132a0a9409740a273a073907375a1a47143717031) = box27686_18_gram622_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x52b6b265b2a3ba83b573a27352735371a34132a0a490b3a9b398b79497a375a3a983a273a07390735371a341403132a0a9409740a273a073907375a1a47143717031 box27686_18_gram622_run0_eq (box27686_18_gram622_run32_eq)

def box27686_18_gram622 : Tree 12 := .close 33 0x52b6b265b2a3ba83b573a27352735371a34132a0a490b3a9b398b79497a375a3a983a273a07390735371a341403132a0a9409740a273a073907375a1a47143717031
private theorem box27686_18_gram622_checked : box27686_18_gram622.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram620_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram622_run (by decide +kernel)

def box27686_18_gram620 : Tree 12 := .split 2 0xb783a341 1 7 (-124539638459229) box27686_18_gram621 box27686_18_gram622
private theorem box27686_18_gram620_checked : box27686_18_gram620.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram618_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram620_run box27686_18_gram620_left_eq box27686_18_gram620_right_eq box27686_18_gram621_checked box27686_18_gram622_checked

def box27686_18_gram618 : Tree 12 := .split 15 0x9873907387939840974084a787a380a387938493a0739073437170319840 1 10 (149803737569230) box27686_18_gram619 box27686_18_gram620
private theorem box27686_18_gram618_checked : box27686_18_gram618.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram617_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram618_run box27686_18_gram618_left_eq box27686_18_gram618_right_eq box27686_18_gram619_checked box27686_18_gram620_checked

private def box27686_18_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram617_right.bind (run row27686Orientation.signs 32 0xa194917497a3a493a98398739173a341a490a940a375437597a387a375a3a983a0739073547153717051a34140319840974084a7a37575a38793849353714371753170319840))).map Grid.toRows)
private def box27686_18_gram623_run0 : Option (Grid 12) := box27686_18_gram623_run0Rows.map Grid.ofRows
private theorem box27686_18_gram623_run0_eq : (box27686_18_gram617_right.bind (run row27686Orientation.signs 32 0xa194917497a3a493a98398739173a341a490a940a375437597a387a375a3a983a0739073547153717051a34140319840974084a7a37575a38793849353714371753170319840)) = box27686_18_gram623_run0 := by decide +kernel

private def box27686_18_gram623_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram623_run0.bind (run row27686Orientation.signs 3 0xa194917497a3))).map Grid.toRows)
private def box27686_18_gram623_run32 : Option (Grid 12) := box27686_18_gram623_run32Rows.map Grid.ofRows
private theorem box27686_18_gram623_run32_eq : (box27686_18_gram623_run0.bind (run row27686Orientation.signs 3 0xa194917497a3)) = box27686_18_gram623_run32 := by decide +kernel

private theorem box27686_18_gram623_run : box27686_18_gram617_right.bind (run row27686Orientation.signs 35 0xa194917497a3a493a98398739173a341a490a940a375437597a387a375a3a983a0739073547153717051a34140319840974084a7a37575a38793849353714371753170319840) = box27686_18_gram623_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0xa194917497a3a493a98398739173a341a490a940a375437597a387a375a3a983a0739073547153717051a34140319840974084a7a37575a38793849353714371753170319840 box27686_18_gram623_run0_eq (box27686_18_gram623_run32_eq)

def box27686_18_gram623 : Tree 12 := .close 35 0xa194917497a3a493a98398739173a341a490a940a375437597a387a375a3a983a0739073547153717051a34140319840974084a7a37575a38793849353714371753170319840
private theorem box27686_18_gram623_checked : box27686_18_gram623.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram617_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram623_run (by decide +kernel)

def box27686_18_gram617 : Tree 12 := .split 17 0x84a787938493974098a37051a94087a380a3a0735073a341403175a1a47143717031 3 7 (28664644672305) box27686_18_gram618 box27686_18_gram623
private theorem box27686_18_gram617_checked : box27686_18_gram617.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram615_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram617_run box27686_18_gram617_left_eq box27686_18_gram617_right_eq box27686_18_gram618_checked box27686_18_gram623_checked

def box27686_18_gram615 : Tree 12 := .split 4 0xa0514375507354a1 1 7 (-133771811360313) box27686_18_gram616 box27686_18_gram617
private theorem box27686_18_gram615_checked : box27686_18_gram615.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram609_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram615_run box27686_18_gram615_left_eq box27686_18_gram615_right_eq box27686_18_gram616_checked box27686_18_gram617_checked

def box27686_18_gram609 : Tree 12 := .split 1 0x7031 1 10 (138304980232201) box27686_18_gram610 box27686_18_gram615
private theorem box27686_18_gram609_checked : box27686_18_gram609.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram608_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram609_run box27686_18_gram609_left_eq box27686_18_gram609_right_eq box27686_18_gram610_checked box27686_18_gram615_checked

private def box27686_18_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram608_right.bind (run row27686Orientation.signs 3 0x507375317031))).map Grid.toRows)
private def box27686_18_gram624_run0 : Option (Grid 12) := box27686_18_gram624_run0Rows.map Grid.ofRows
private theorem box27686_18_gram624_run0_eq : (box27686_18_gram608_right.bind (run row27686Orientation.signs 3 0x507375317031)) = box27686_18_gram624_run0 := by decide +kernel

private theorem box27686_18_gram624_run : box27686_18_gram608_right.bind (run row27686Orientation.signs 3 0x507375317031) = box27686_18_gram624_run0 :=
  box27686_18_gram624_run0_eq

private def box27686_18_gram624_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram624_run0 0 0 1 10 (138304980232201) false).map Grid.toRows)
private def box27686_18_gram624_left : Option (Grid 12) := box27686_18_gram624_leftRows.map Grid.ofRows
private theorem box27686_18_gram624_left_eq : splitChild? row27686Orientation.signs box27686_18_gram624_run0 0 0 1 10 (138304980232201) false = box27686_18_gram624_left := by decide +kernel

private def box27686_18_gram624_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram624_run0 0 0 1 10 (138304980232201) true).map Grid.toRows)
private def box27686_18_gram624_right : Option (Grid 12) := box27686_18_gram624_rightRows.map Grid.ofRows
private theorem box27686_18_gram624_right_eq : splitChild? row27686Orientation.signs box27686_18_gram624_run0 0 0 1 10 (138304980232201) true = box27686_18_gram624_right := by decide +kernel

private def box27686_18_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram624_left.bind (run row27686Orientation.signs 4 0x435175a154a1a051))).map Grid.toRows)
private def box27686_18_gram625_run0 : Option (Grid 12) := box27686_18_gram625_run0Rows.map Grid.ofRows
private theorem box27686_18_gram625_run0_eq : (box27686_18_gram624_left.bind (run row27686Orientation.signs 4 0x435175a154a1a051)) = box27686_18_gram625_run0 := by decide +kernel

private theorem box27686_18_gram625_run : box27686_18_gram624_left.bind (run row27686Orientation.signs 4 0x435175a154a1a051) = box27686_18_gram625_run0 :=
  box27686_18_gram625_run0_eq

private def box27686_18_gram625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram625_run0 0 0 1 7 (-133771811360313) false).map Grid.toRows)
private def box27686_18_gram625_left : Option (Grid 12) := box27686_18_gram625_leftRows.map Grid.ofRows
private theorem box27686_18_gram625_left_eq : splitChild? row27686Orientation.signs box27686_18_gram625_run0 0 0 1 7 (-133771811360313) false = box27686_18_gram625_left := by decide +kernel

private def box27686_18_gram625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram625_run0 0 0 1 7 (-133771811360313) true).map Grid.toRows)
private def box27686_18_gram625_right : Option (Grid 12) := box27686_18_gram625_rightRows.map Grid.ofRows
private theorem box27686_18_gram625_right_eq : splitChild? row27686Orientation.signs box27686_18_gram625_run0 0 0 1 7 (-133771811360313) true = box27686_18_gram625_right := by decide +kernel

private def box27686_18_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram625_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_18_gram626_run0 : Option (Grid 12) := box27686_18_gram626_run0Rows.map Grid.ofRows
private theorem box27686_18_gram626_run0_eq : (box27686_18_gram625_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_18_gram626_run0 := by decide +kernel

private theorem box27686_18_gram626_run : box27686_18_gram625_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_18_gram626_run0 :=
  box27686_18_gram626_run0_eq

def box27686_18_gram626 : Tree 12 := .close 2 0xa7517531
private theorem box27686_18_gram626_checked : box27686_18_gram626.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram625_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram626_run (by decide +kernel)

private def box27686_18_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram625_right.bind (run row27686Orientation.signs 22 0xa094a983a34198a09870a9409740a37587a380a3a983a073537143517051a3414031a37575a154a1a4714371))).map Grid.toRows)
private def box27686_18_gram627_run0 : Option (Grid 12) := box27686_18_gram627_run0Rows.map Grid.ofRows
private theorem box27686_18_gram627_run0_eq : (box27686_18_gram625_right.bind (run row27686Orientation.signs 22 0xa094a983a34198a09870a9409740a37587a380a3a983a073537143517051a3414031a37575a154a1a4714371)) = box27686_18_gram627_run0 := by decide +kernel

private theorem box27686_18_gram627_run : box27686_18_gram625_right.bind (run row27686Orientation.signs 22 0xa094a983a34198a09870a9409740a37587a380a3a983a073537143517051a3414031a37575a154a1a4714371) = box27686_18_gram627_run0 :=
  box27686_18_gram627_run0_eq

def box27686_18_gram627 : Tree 12 := .close 22 0xa094a983a34198a09870a9409740a37587a380a3a983a073537143517051a3414031a37575a154a1a4714371
private theorem box27686_18_gram627_checked : box27686_18_gram627.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram625_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram627_run (by decide +kernel)

def box27686_18_gram625 : Tree 12 := .split 4 0x435175a154a1a051 1 7 (-133771811360313) box27686_18_gram626 box27686_18_gram627
private theorem box27686_18_gram625_checked : box27686_18_gram625.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram624_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram625_run box27686_18_gram625_left_eq box27686_18_gram625_right_eq box27686_18_gram626_checked box27686_18_gram627_checked

private def box27686_18_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram624_right.bind (run row27686Orientation.signs 3 0x753171a575a1))).map Grid.toRows)
private def box27686_18_gram628_run0 : Option (Grid 12) := box27686_18_gram628_run0Rows.map Grid.ofRows
private theorem box27686_18_gram628_run0_eq : (box27686_18_gram624_right.bind (run row27686Orientation.signs 3 0x753171a575a1)) = box27686_18_gram628_run0 := by decide +kernel

private theorem box27686_18_gram628_run : box27686_18_gram624_right.bind (run row27686Orientation.signs 3 0x753171a575a1) = box27686_18_gram628_run0 :=
  box27686_18_gram628_run0_eq

def box27686_18_gram628 : Tree 12 := .close 3 0x753171a575a1
private theorem box27686_18_gram628_checked : box27686_18_gram628.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram624_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram628_run (by decide +kernel)

def box27686_18_gram624 : Tree 12 := .split 3 0x507375317031 1 10 (138304980232201) box27686_18_gram625 box27686_18_gram628
private theorem box27686_18_gram624_checked : box27686_18_gram624.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram608_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram624_run box27686_18_gram624_left_eq box27686_18_gram624_right_eq box27686_18_gram625_checked box27686_18_gram628_checked

def box27686_18_gram608 : Tree 12 := .split 4 0xa94175a1a4719741 3 7 (40573503311110) box27686_18_gram609 box27686_18_gram624
private theorem box27686_18_gram608_checked : box27686_18_gram608.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram606_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram608_run box27686_18_gram608_left_eq box27686_18_gram608_right_eq box27686_18_gram609_checked box27686_18_gram624_checked

def box27686_18_gram606 : Tree 12 := .split 0 0x0 1 7 (-152236157162481) box27686_18_gram607 box27686_18_gram608
private theorem box27686_18_gram606_checked : box27686_18_gram606.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram605_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram606_run box27686_18_gram606_left_eq box27686_18_gram606_right_eq box27686_18_gram607_checked box27686_18_gram608_checked

private def box27686_18_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram605_right.bind (run row27686Orientation.signs 7 0x73519741954175a39173a351a931))).map Grid.toRows)
private def box27686_18_gram629_run0 : Option (Grid 12) := box27686_18_gram629_run0Rows.map Grid.ofRows
private theorem box27686_18_gram629_run0_eq : (box27686_18_gram605_right.bind (run row27686Orientation.signs 7 0x73519741954175a39173a351a931)) = box27686_18_gram629_run0 := by decide +kernel

private theorem box27686_18_gram629_run : box27686_18_gram605_right.bind (run row27686Orientation.signs 7 0x73519741954175a39173a351a931) = box27686_18_gram629_run0 :=
  box27686_18_gram629_run0_eq

private def box27686_18_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram629_run0 0 0 1 7 (-141170888163514) false).map Grid.toRows)
private def box27686_18_gram629_left : Option (Grid 12) := box27686_18_gram629_leftRows.map Grid.ofRows
private theorem box27686_18_gram629_left_eq : splitChild? row27686Orientation.signs box27686_18_gram629_run0 0 0 1 7 (-141170888163514) false = box27686_18_gram629_left := by decide +kernel

private def box27686_18_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram629_run0 0 0 1 7 (-141170888163514) true).map Grid.toRows)
private def box27686_18_gram629_right : Option (Grid 12) := box27686_18_gram629_rightRows.map Grid.ofRows
private theorem box27686_18_gram629_right_eq : splitChild? row27686Orientation.signs box27686_18_gram629_run0 0 0 1 7 (-141170888163514) true = box27686_18_gram629_right := by decide +kernel

private def box27686_18_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram629_left.bind (run row27686Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27686_18_gram630_run0 : Option (Grid 12) := box27686_18_gram630_run0Rows.map Grid.ofRows
private theorem box27686_18_gram630_run0_eq : (box27686_18_gram629_left.bind (run row27686Orientation.signs 1 0x7531)) = box27686_18_gram630_run0 := by decide +kernel

private theorem box27686_18_gram630_run : box27686_18_gram629_left.bind (run row27686Orientation.signs 1 0x7531) = box27686_18_gram630_run0 :=
  box27686_18_gram630_run0_eq

def box27686_18_gram630 : Tree 12 := .close 1 0x7531
private theorem box27686_18_gram630_checked : box27686_18_gram630.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram629_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram630_run (by decide +kernel)

private def box27686_18_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram629_right.bind (run row27686Orientation.signs 32 0x4375705475a3715354715371a351735175a371535371a351735170315031403175a371535371a3517351437575a3715354715371a351735175a371535371a351735175a35371a351984084a7a47587a375a380a384935371a351a05150314031984084a7a475437587a375a380a384935371a3517351a05150314031437598a375a354715371a351735175a35371a35175a35371a3517351a940a47575a3a0735073a4715471537170319230))).map Grid.toRows)
private def box27686_18_gram631_run0 : Option (Grid 12) := box27686_18_gram631_run0Rows.map Grid.ofRows
private theorem box27686_18_gram631_run0_eq : (box27686_18_gram629_right.bind (run row27686Orientation.signs 32 0x4375705475a3715354715371a351735175a371535371a351735170315031403175a371535371a3517351437575a3715354715371a351735175a371535371a351735175a35371a351984084a7a47587a375a380a384935371a351a05150314031984084a7a475437587a375a380a384935371a3517351a05150314031437598a375a354715371a351735175a35371a35175a35371a3517351a940a47575a3a0735073a4715471537170319230)) = box27686_18_gram631_run0 := by decide +kernel

private def box27686_18_gram631_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram631_run0.bind (run row27686Orientation.signs 32 0x4375705475a3715354715371a351735175a371535371a351735170315031403175a371535371a3517351437575a3715354715371a351735175a371535371a351735175a35371a351984084a7a47587a375a380a384935371a351a05150314031984084a7a475437587a375a3))).map Grid.toRows)
private def box27686_18_gram631_run32 : Option (Grid 12) := box27686_18_gram631_run32Rows.map Grid.ofRows
private theorem box27686_18_gram631_run32_eq : (box27686_18_gram631_run0.bind (run row27686Orientation.signs 32 0x4375705475a3715354715371a351735175a371535371a351735170315031403175a371535371a3517351437575a3715354715371a351735175a371535371a351735175a35371a351984084a7a47587a375a380a384935371a351a05150314031984084a7a475437587a375a3)) = box27686_18_gram631_run32 := by decide +kernel

private def box27686_18_gram631_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram631_run32.bind (run row27686Orientation.signs 22 0x4375705475a3715354715371a351735175a371535371a351735170315031403175a371535371a35173514375))).map Grid.toRows)
private def box27686_18_gram631_run64 : Option (Grid 12) := box27686_18_gram631_run64Rows.map Grid.ofRows
private theorem box27686_18_gram631_run64_eq : (box27686_18_gram631_run32.bind (run row27686Orientation.signs 22 0x4375705475a3715354715371a351735175a371535371a351735170315031403175a371535371a35173514375)) = box27686_18_gram631_run64 := by decide +kernel

private theorem box27686_18_gram631_run : box27686_18_gram629_right.bind (run row27686Orientation.signs 86 0x4375705475a3715354715371a351735175a371535371a351735170315031403175a371535371a3517351437575a3715354715371a351735175a371535371a351735175a35371a351984084a7a47587a375a380a384935371a351a05150314031984084a7a475437587a375a380a384935371a3517351a05150314031437598a375a354715371a351735175a35371a35175a35371a3517351a940a47575a3a0735073a4715471537170319230) = box27686_18_gram631_run64 :=
  run_from_eq row27686Orientation.signs 32 54 0x4375705475a3715354715371a351735175a371535371a351735170315031403175a371535371a3517351437575a3715354715371a351735175a371535371a351735175a35371a351984084a7a47587a375a380a384935371a351a05150314031984084a7a475437587a375a380a384935371a3517351a05150314031437598a375a354715371a351735175a35371a35175a35371a3517351a940a47575a3a0735073a4715471537170319230 box27686_18_gram631_run0_eq (run_from_eq row27686Orientation.signs 32 22 0x4375705475a3715354715371a351735175a371535371a351735170315031403175a371535371a3517351437575a3715354715371a351735175a371535371a351735175a35371a351984084a7a47587a375a380a384935371a351a05150314031984084a7a475437587a375a3 box27686_18_gram631_run32_eq (box27686_18_gram631_run64_eq))

private def box27686_18_gram631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram631_run64 0 0 1 10 (177511363656371) false).map Grid.toRows)
private def box27686_18_gram631_left : Option (Grid 12) := box27686_18_gram631_leftRows.map Grid.ofRows
private theorem box27686_18_gram631_left_eq : splitChild? row27686Orientation.signs box27686_18_gram631_run64 0 0 1 10 (177511363656371) false = box27686_18_gram631_left := by decide +kernel

private def box27686_18_gram631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram631_run64 0 0 1 10 (177511363656371) true).map Grid.toRows)
private def box27686_18_gram631_right : Option (Grid 12) := box27686_18_gram631_rightRows.map Grid.ofRows
private theorem box27686_18_gram631_right_eq : splitChild? row27686Orientation.signs box27686_18_gram631_run64 0 0 1 10 (177511363656371) true = box27686_18_gram631_right := by decide +kernel

private def box27686_18_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram631_left.bind (run row27686Orientation.signs 32 0xb78585b487a375a3b7938793b4938493b573b3a2b562ba32b732857154715371b2617351a34132a0a4909740a9b8b7a8b2a8b39884a785b652b661a5a475b3754375b175b7a387a375a370a3ba93b7938793b193a9839873b573a273827352739173217390737153b3a2ba32b732a471547153718271b261a651a3517351a051703150314031a621862132a0a9409740b7a8b398b19891a561a5a675b3754375b16587a375a370a38793b193819398739573a27382739173217390737153b792ba3254715371a3517351a051703150314031a62132a0a9409740b39891a561a5a675a475b3754375b26587a375a370a39873b5739573a2735273217390737153b792a47154715371a3517351a051703150314031a62192a032a0a9409740b7a8b39861a5a6754375b26587a375a392a370a38793ba83a9839873b573a2735273217390737153b792a47154715371a3517351a051703150314031a62192a032a0a9409740b7a8b3984375b26587a375a392a370a38793ba83a9839873b573a27352732173907371536152a47154715371a3517351a05170315031403132a09740b7a8b398437587a375a370a38793ba83b7839873a273527321739073715354715371a3517351a05170315031403132a09740b398437587a375a370a387939873a2739073715354715371a3517351a05170315031403132a09740437587a375a370a38793a2739073715354715371a3517351a05170315031403132a09740437575a370a3a273715354715371a3517351a0517031503140313270))).map Grid.toRows)
private def box27686_18_gram632_run0 : Option (Grid 12) := box27686_18_gram632_run0Rows.map Grid.ofRows
private theorem box27686_18_gram632_run0_eq : (box27686_18_gram631_left.bind (run row27686Orientation.signs 32 0xb78585b487a375a3b7938793b4938493b573b3a2b562ba32b732857154715371b2617351a34132a0a4909740a9b8b7a8b2a8b39884a785b652b661a5a475b3754375b175b7a387a375a370a3ba93b7938793b193a9839873b573a273827352739173217390737153b3a2ba32b732a471547153718271b261a651a3517351a051703150314031a621862132a0a9409740b7a8b398b19891a561a5a675b3754375b16587a375a370a38793b193819398739573a27382739173217390737153b792ba3254715371a3517351a051703150314031a62132a0a9409740b39891a561a5a675a475b3754375b26587a375a370a39873b5739573a2735273217390737153b792a47154715371a3517351a051703150314031a62192a032a0a9409740b7a8b39861a5a6754375b26587a375a392a370a38793ba83a9839873b573a2735273217390737153b792a47154715371a3517351a051703150314031a62192a032a0a9409740b7a8b3984375b26587a375a392a370a38793ba83a9839873b573a27352732173907371536152a47154715371a3517351a05170315031403132a09740b7a8b398437587a375a370a38793ba83b7839873a273527321739073715354715371a3517351a05170315031403132a09740b398437587a375a370a387939873a2739073715354715371a3517351a05170315031403132a09740437587a375a370a38793a2739073715354715371a3517351a05170315031403132a09740437575a370a3a273715354715371a3517351a0517031503140313270)) = box27686_18_gram632_run0 := by decide +kernel

private def box27686_18_gram632_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram632_run0.bind (run row27686Orientation.signs 32 0xb78585b487a375a3b7938793b4938493b573b3a2b562ba32b732857154715371b2617351a34132a0a4909740a9b8b7a8b2a8b39884a785b652b661a5a475b3754375b175b7a387a375a370a3ba93b7938793b193a9839873b573a273827352739173217390737153b3a2ba32b732a471547153718271b261a651a3517351a051703150314031a621862132a0a9409740b7a8b398b19891a561a5a675b3754375b16587a375a370a38793b193819398739573a27382739173217390737153b792ba3254715371a3517351a051703150314031a62132a0a9409740b39891a561a5a675a475b3754375b26587a375a370a39873b5739573a2735273217390737153b792a47154715371a3517351a051703150314031a62192a032a0a9409740b7a8b39861a5a6754375b26587a375a392a370a38793ba83a9839873b573a2735273217390737153b792a47154715371a3517351a051703150314031a62192a032a0a9409740b7a8b3984375b26587a375a392a370a38793ba83a9839873b573a27352732173907371536152a47154715371a3517351a05170315031403132a09740b7a8b398437587a375a370a38793ba83b7839873a273527321739073715354715371a3517351a05170315031403132a09740b398437587a375a370a387939873a2739073715354715371a3517351a05170315031403132a09740))).map Grid.toRows)
private def box27686_18_gram632_run32 : Option (Grid 12) := box27686_18_gram632_run32Rows.map Grid.ofRows
private theorem box27686_18_gram632_run32_eq : (box27686_18_gram632_run0.bind (run row27686Orientation.signs 32 0xb78585b487a375a3b7938793b4938493b573b3a2b562ba32b732857154715371b2617351a34132a0a4909740a9b8b7a8b2a8b39884a785b652b661a5a475b3754375b175b7a387a375a370a3ba93b7938793b193a9839873b573a273827352739173217390737153b3a2ba32b732a471547153718271b261a651a3517351a051703150314031a621862132a0a9409740b7a8b398b19891a561a5a675b3754375b16587a375a370a38793b193819398739573a27382739173217390737153b792ba3254715371a3517351a051703150314031a62132a0a9409740b39891a561a5a675a475b3754375b26587a375a370a39873b5739573a2735273217390737153b792a47154715371a3517351a051703150314031a62192a032a0a9409740b7a8b39861a5a6754375b26587a375a392a370a38793ba83a9839873b573a2735273217390737153b792a47154715371a3517351a051703150314031a62192a032a0a9409740b7a8b3984375b26587a375a392a370a38793ba83a9839873b573a27352732173907371536152a47154715371a3517351a05170315031403132a09740b7a8b398437587a375a370a38793ba83b7839873a273527321739073715354715371a3517351a05170315031403132a09740b398437587a375a370a387939873a2739073715354715371a3517351a05170315031403132a09740)) = box27686_18_gram632_run32 := by decide +kernel

private def box27686_18_gram632_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram632_run32.bind (run row27686Orientation.signs 32 0xb78585b487a375a3b7938793b4938493b573b3a2b562ba32b732857154715371b2617351a34132a0a4909740a9b8b7a8b2a8b39884a785b652b661a5a475b3754375b175b7a387a375a370a3ba93b7938793b193a9839873b573a273827352739173217390737153b3a2ba32b732a471547153718271b261a651a3517351a051703150314031a621862132a0a9409740b7a8b398b19891a561a5a675b3754375b16587a375a370a38793b193819398739573a27382739173217390737153b792ba3254715371a3517351a051703150314031a62132a0a9409740b39891a561a5a675a475b3754375b26587a375a370a39873b5739573a2735273217390737153b792a47154715371a3517351a051703150314031a62192a032a0a9409740b7a8b39861a5a6754375b26587a375a392a370a38793ba83a9839873b573a2735273217390737153b792a47154715371a3517351a051703150314031a62192a032a0a9409740b7a8b3984375b26587a375a392a370a38793ba83a9839873b573a27352732173907371536152a47154715371a3517351a05170315031403132a09740b7a8b398437587a375a370a38793ba83b7839873a27352732173))).map Grid.toRows)
private def box27686_18_gram632_run64 : Option (Grid 12) := box27686_18_gram632_run64Rows.map Grid.ofRows
private theorem box27686_18_gram632_run64_eq : (box27686_18_gram632_run32.bind (run row27686Orientation.signs 32 0xb78585b487a375a3b7938793b4938493b573b3a2b562ba32b732857154715371b2617351a34132a0a4909740a9b8b7a8b2a8b39884a785b652b661a5a475b3754375b175b7a387a375a370a3ba93b7938793b193a9839873b573a273827352739173217390737153b3a2ba32b732a471547153718271b261a651a3517351a051703150314031a621862132a0a9409740b7a8b398b19891a561a5a675b3754375b16587a375a370a38793b193819398739573a27382739173217390737153b792ba3254715371a3517351a051703150314031a62132a0a9409740b39891a561a5a675a475b3754375b26587a375a370a39873b5739573a2735273217390737153b792a47154715371a3517351a051703150314031a62192a032a0a9409740b7a8b39861a5a6754375b26587a375a392a370a38793ba83a9839873b573a2735273217390737153b792a47154715371a3517351a051703150314031a62192a032a0a9409740b7a8b3984375b26587a375a392a370a38793ba83a9839873b573a27352732173907371536152a47154715371a3517351a05170315031403132a09740b7a8b398437587a375a370a38793ba83b7839873a27352732173)) = box27686_18_gram632_run64 := by decide +kernel

private def box27686_18_gram632_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram632_run64.bind (run row27686Orientation.signs 32 0xb78585b487a375a3b7938793b4938493b573b3a2b562ba32b732857154715371b2617351a34132a0a4909740a9b8b7a8b2a8b39884a785b652b661a5a475b3754375b175b7a387a375a370a3ba93b7938793b193a9839873b573a273827352739173217390737153b3a2ba32b732a471547153718271b261a651a3517351a051703150314031a621862132a0a9409740b7a8b398b19891a561a5a675b3754375b16587a375a370a38793b193819398739573a27382739173217390737153b792ba3254715371a3517351a051703150314031a62132a0a9409740b39891a561a5a675a475b3754375b26587a375a370a39873b5739573a2735273217390737153b792a47154715371a3517351a051703150314031a62192a032a0a9409740b7a8b39861a5a6754375b26587a375a392a370a38793ba83a9839873b573a2735273217390737153b792a47154715371a3517351a051703150314031a62192a032a0a9409740b7a8b3984375b26587a375a392a370a38793ba83a983))).map Grid.toRows)
private def box27686_18_gram632_run96 : Option (Grid 12) := box27686_18_gram632_run96Rows.map Grid.ofRows
private theorem box27686_18_gram632_run96_eq : (box27686_18_gram632_run64.bind (run row27686Orientation.signs 32 0xb78585b487a375a3b7938793b4938493b573b3a2b562ba32b732857154715371b2617351a34132a0a4909740a9b8b7a8b2a8b39884a785b652b661a5a475b3754375b175b7a387a375a370a3ba93b7938793b193a9839873b573a273827352739173217390737153b3a2ba32b732a471547153718271b261a651a3517351a051703150314031a621862132a0a9409740b7a8b398b19891a561a5a675b3754375b16587a375a370a38793b193819398739573a27382739173217390737153b792ba3254715371a3517351a051703150314031a62132a0a9409740b39891a561a5a675a475b3754375b26587a375a370a39873b5739573a2735273217390737153b792a47154715371a3517351a051703150314031a62192a032a0a9409740b7a8b39861a5a6754375b26587a375a392a370a38793ba83a9839873b573a2735273217390737153b792a47154715371a3517351a051703150314031a62192a032a0a9409740b7a8b3984375b26587a375a392a370a38793ba83a983)) = box27686_18_gram632_run96 := by decide +kernel

private def box27686_18_gram632_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram632_run96.bind (run row27686Orientation.signs 32 0xb78585b487a375a3b7938793b4938493b573b3a2b562ba32b732857154715371b2617351a34132a0a4909740a9b8b7a8b2a8b39884a785b652b661a5a475b3754375b175b7a387a375a370a3ba93b7938793b193a9839873b573a273827352739173217390737153b3a2ba32b732a471547153718271b261a651a3517351a051703150314031a621862132a0a9409740b7a8b398b19891a561a5a675b3754375b16587a375a370a38793b193819398739573a27382739173217390737153b792ba3254715371a3517351a051703150314031a62132a0a9409740b39891a561a5a675a475b3754375b26587a375a370a39873b5739573a2735273217390737153b792a47154715371a3517351a051703150314031a62192a032a0a9409740b7a8b39861a5a6754375b26587a375a392a370a38793ba83a9839873))).map Grid.toRows)
private def box27686_18_gram632_run128 : Option (Grid 12) := box27686_18_gram632_run128Rows.map Grid.ofRows
private theorem box27686_18_gram632_run128_eq : (box27686_18_gram632_run96.bind (run row27686Orientation.signs 32 0xb78585b487a375a3b7938793b4938493b573b3a2b562ba32b732857154715371b2617351a34132a0a4909740a9b8b7a8b2a8b39884a785b652b661a5a475b3754375b175b7a387a375a370a3ba93b7938793b193a9839873b573a273827352739173217390737153b3a2ba32b732a471547153718271b261a651a3517351a051703150314031a621862132a0a9409740b7a8b398b19891a561a5a675b3754375b16587a375a370a38793b193819398739573a27382739173217390737153b792ba3254715371a3517351a051703150314031a62132a0a9409740b39891a561a5a675a475b3754375b26587a375a370a39873b5739573a2735273217390737153b792a47154715371a3517351a051703150314031a62192a032a0a9409740b7a8b39861a5a6754375b26587a375a392a370a38793ba83a9839873)) = box27686_18_gram632_run128 := by decide +kernel

private def box27686_18_gram632_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram632_run128.bind (run row27686Orientation.signs 32 0xb78585b487a375a3b7938793b4938493b573b3a2b562ba32b732857154715371b2617351a34132a0a4909740a9b8b7a8b2a8b39884a785b652b661a5a475b3754375b175b7a387a375a370a3ba93b7938793b193a9839873b573a273827352739173217390737153b3a2ba32b732a471547153718271b261a651a3517351a051703150314031a621862132a0a9409740b7a8b398b19891a561a5a675b3754375b16587a375a370a38793b193819398739573a27382739173217390737153b792ba3254715371a3517351a051703150314031a62132a0a9409740b39891a561a5a675a475b3754375b26587a375a370a39873b5739573a2735273))).map Grid.toRows)
private def box27686_18_gram632_run160 : Option (Grid 12) := box27686_18_gram632_run160Rows.map Grid.ofRows
private theorem box27686_18_gram632_run160_eq : (box27686_18_gram632_run128.bind (run row27686Orientation.signs 32 0xb78585b487a375a3b7938793b4938493b573b3a2b562ba32b732857154715371b2617351a34132a0a4909740a9b8b7a8b2a8b39884a785b652b661a5a475b3754375b175b7a387a375a370a3ba93b7938793b193a9839873b573a273827352739173217390737153b3a2ba32b732a471547153718271b261a651a3517351a051703150314031a621862132a0a9409740b7a8b398b19891a561a5a675b3754375b16587a375a370a38793b193819398739573a27382739173217390737153b792ba3254715371a3517351a051703150314031a62132a0a9409740b39891a561a5a675a475b3754375b26587a375a370a39873b5739573a2735273)) = box27686_18_gram632_run160 := by decide +kernel

private def box27686_18_gram632_run192Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram632_run160.bind (run row27686Orientation.signs 32 0xb78585b487a375a3b7938793b4938493b573b3a2b562ba32b732857154715371b2617351a34132a0a4909740a9b8b7a8b2a8b39884a785b652b661a5a475b3754375b175b7a387a375a370a3ba93b7938793b193a9839873b573a273827352739173217390737153b3a2ba32b732a471547153718271b261a651a3517351a051703150314031a621862132a0a9409740b7a8b398b19891a561a5a675b3754375b16587a375a370a38793b193819398739573a273827391732173))).map Grid.toRows)
private def box27686_18_gram632_run192 : Option (Grid 12) := box27686_18_gram632_run192Rows.map Grid.ofRows
private theorem box27686_18_gram632_run192_eq : (box27686_18_gram632_run160.bind (run row27686Orientation.signs 32 0xb78585b487a375a3b7938793b4938493b573b3a2b562ba32b732857154715371b2617351a34132a0a4909740a9b8b7a8b2a8b39884a785b652b661a5a475b3754375b175b7a387a375a370a3ba93b7938793b193a9839873b573a273827352739173217390737153b3a2ba32b732a471547153718271b261a651a3517351a051703150314031a621862132a0a9409740b7a8b398b19891a561a5a675b3754375b16587a375a370a38793b193819398739573a273827391732173)) = box27686_18_gram632_run192 := by decide +kernel

private def box27686_18_gram632_run224Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram632_run192.bind (run row27686Orientation.signs 32 0xb78585b487a375a3b7938793b4938493b573b3a2b562ba32b732857154715371b2617351a34132a0a4909740a9b8b7a8b2a8b39884a785b652b661a5a475b3754375b175b7a387a375a370a3ba93b7938793b193a9839873b573a273827352739173217390737153b3a2ba32b732a471547153718271b261a651))).map Grid.toRows)
private def box27686_18_gram632_run224 : Option (Grid 12) := box27686_18_gram632_run224Rows.map Grid.ofRows
private theorem box27686_18_gram632_run224_eq : (box27686_18_gram632_run192.bind (run row27686Orientation.signs 32 0xb78585b487a375a3b7938793b4938493b573b3a2b562ba32b732857154715371b2617351a34132a0a4909740a9b8b7a8b2a8b39884a785b652b661a5a475b3754375b175b7a387a375a370a3ba93b7938793b193a9839873b573a273827352739173217390737153b3a2ba32b732a471547153718271b261a651)) = box27686_18_gram632_run224 := by decide +kernel

private def box27686_18_gram632_run256Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram632_run224.bind (run row27686Orientation.signs 29 0xb78585b487a375a3b7938793b4938493b573b3a2b562ba32b732857154715371b2617351a34132a0a4909740a9b8b7a8b2a8b39884a785b652b6))).map Grid.toRows)
private def box27686_18_gram632_run256 : Option (Grid 12) := box27686_18_gram632_run256Rows.map Grid.ofRows
private theorem box27686_18_gram632_run256_eq : (box27686_18_gram632_run224.bind (run row27686Orientation.signs 29 0xb78585b487a375a3b7938793b4938493b573b3a2b562ba32b732857154715371b2617351a34132a0a4909740a9b8b7a8b2a8b39884a785b652b6)) = box27686_18_gram632_run256 := by decide +kernel

private theorem box27686_18_gram632_run : box27686_18_gram631_left.bind (run row27686Orientation.signs 285 0xb78585b487a375a3b7938793b4938493b573b3a2b562ba32b732857154715371b2617351a34132a0a4909740a9b8b7a8b2a8b39884a785b652b661a5a475b3754375b175b7a387a375a370a3ba93b7938793b193a9839873b573a273827352739173217390737153b3a2ba32b732a471547153718271b261a651a3517351a051703150314031a621862132a0a9409740b7a8b398b19891a561a5a675b3754375b16587a375a370a38793b193819398739573a27382739173217390737153b792ba3254715371a3517351a051703150314031a62132a0a9409740b39891a561a5a675a475b3754375b26587a375a370a39873b5739573a2735273217390737153b792a47154715371a3517351a051703150314031a62192a032a0a9409740b7a8b39861a5a6754375b26587a375a392a370a38793ba83a9839873b573a2735273217390737153b792a47154715371a3517351a051703150314031a62192a032a0a9409740b7a8b3984375b26587a375a392a370a38793ba83a9839873b573a27352732173907371536152a47154715371a3517351a05170315031403132a09740b7a8b398437587a375a370a38793ba83b7839873a273527321739073715354715371a3517351a05170315031403132a09740b398437587a375a370a387939873a2739073715354715371a3517351a05170315031403132a09740437587a375a370a38793a2739073715354715371a3517351a05170315031403132a09740437575a370a3a273715354715371a3517351a0517031503140313270) = box27686_18_gram632_run256 :=
  run_from_eq row27686Orientation.signs 32 253 0xb78585b487a375a3b7938793b4938493b573b3a2b562ba32b732857154715371b2617351a34132a0a4909740a9b8b7a8b2a8b39884a785b652b661a5a475b3754375b175b7a387a375a370a3ba93b7938793b193a9839873b573a273827352739173217390737153b3a2ba32b732a471547153718271b261a651a3517351a051703150314031a621862132a0a9409740b7a8b398b19891a561a5a675b3754375b16587a375a370a38793b193819398739573a27382739173217390737153b792ba3254715371a3517351a051703150314031a62132a0a9409740b39891a561a5a675a475b3754375b26587a375a370a39873b5739573a2735273217390737153b792a47154715371a3517351a051703150314031a62192a032a0a9409740b7a8b39861a5a6754375b26587a375a392a370a38793ba83a9839873b573a2735273217390737153b792a47154715371a3517351a051703150314031a62192a032a0a9409740b7a8b3984375b26587a375a392a370a38793ba83a9839873b573a27352732173907371536152a47154715371a3517351a05170315031403132a09740b7a8b398437587a375a370a38793ba83b7839873a273527321739073715354715371a3517351a05170315031403132a09740b398437587a375a370a387939873a2739073715354715371a3517351a05170315031403132a09740437587a375a370a38793a2739073715354715371a3517351a05170315031403132a09740437575a370a3a273715354715371a3517351a0517031503140313270 box27686_18_gram632_run0_eq (run_from_eq row27686Orientation.signs 32 221 0xb78585b487a375a3b7938793b4938493b573b3a2b562ba32b732857154715371b2617351a34132a0a4909740a9b8b7a8b2a8b39884a785b652b661a5a475b3754375b175b7a387a375a370a3ba93b7938793b193a9839873b573a273827352739173217390737153b3a2ba32b732a471547153718271b261a651a3517351a051703150314031a621862132a0a9409740b7a8b398b19891a561a5a675b3754375b16587a375a370a38793b193819398739573a27382739173217390737153b792ba3254715371a3517351a051703150314031a62132a0a9409740b39891a561a5a675a475b3754375b26587a375a370a39873b5739573a2735273217390737153b792a47154715371a3517351a051703150314031a62192a032a0a9409740b7a8b39861a5a6754375b26587a375a392a370a38793ba83a9839873b573a2735273217390737153b792a47154715371a3517351a051703150314031a62192a032a0a9409740b7a8b3984375b26587a375a392a370a38793ba83a9839873b573a27352732173907371536152a47154715371a3517351a05170315031403132a09740b7a8b398437587a375a370a38793ba83b7839873a273527321739073715354715371a3517351a05170315031403132a09740b398437587a375a370a387939873a2739073715354715371a3517351a05170315031403132a09740 box27686_18_gram632_run32_eq (run_from_eq row27686Orientation.signs 32 189 0xb78585b487a375a3b7938793b4938493b573b3a2b562ba32b732857154715371b2617351a34132a0a4909740a9b8b7a8b2a8b39884a785b652b661a5a475b3754375b175b7a387a375a370a3ba93b7938793b193a9839873b573a273827352739173217390737153b3a2ba32b732a471547153718271b261a651a3517351a051703150314031a621862132a0a9409740b7a8b398b19891a561a5a675b3754375b16587a375a370a38793b193819398739573a27382739173217390737153b792ba3254715371a3517351a051703150314031a62132a0a9409740b39891a561a5a675a475b3754375b26587a375a370a39873b5739573a2735273217390737153b792a47154715371a3517351a051703150314031a62192a032a0a9409740b7a8b39861a5a6754375b26587a375a392a370a38793ba83a9839873b573a2735273217390737153b792a47154715371a3517351a051703150314031a62192a032a0a9409740b7a8b3984375b26587a375a392a370a38793ba83a9839873b573a27352732173907371536152a47154715371a3517351a05170315031403132a09740b7a8b398437587a375a370a38793ba83b7839873a27352732173 box27686_18_gram632_run64_eq (run_from_eq row27686Orientation.signs 32 157 0xb78585b487a375a3b7938793b4938493b573b3a2b562ba32b732857154715371b2617351a34132a0a4909740a9b8b7a8b2a8b39884a785b652b661a5a475b3754375b175b7a387a375a370a3ba93b7938793b193a9839873b573a273827352739173217390737153b3a2ba32b732a471547153718271b261a651a3517351a051703150314031a621862132a0a9409740b7a8b398b19891a561a5a675b3754375b16587a375a370a38793b193819398739573a27382739173217390737153b792ba3254715371a3517351a051703150314031a62132a0a9409740b39891a561a5a675a475b3754375b26587a375a370a39873b5739573a2735273217390737153b792a47154715371a3517351a051703150314031a62192a032a0a9409740b7a8b39861a5a6754375b26587a375a392a370a38793ba83a9839873b573a2735273217390737153b792a47154715371a3517351a051703150314031a62192a032a0a9409740b7a8b3984375b26587a375a392a370a38793ba83a983 box27686_18_gram632_run96_eq (run_from_eq row27686Orientation.signs 32 125 0xb78585b487a375a3b7938793b4938493b573b3a2b562ba32b732857154715371b2617351a34132a0a4909740a9b8b7a8b2a8b39884a785b652b661a5a475b3754375b175b7a387a375a370a3ba93b7938793b193a9839873b573a273827352739173217390737153b3a2ba32b732a471547153718271b261a651a3517351a051703150314031a621862132a0a9409740b7a8b398b19891a561a5a675b3754375b16587a375a370a38793b193819398739573a27382739173217390737153b792ba3254715371a3517351a051703150314031a62132a0a9409740b39891a561a5a675a475b3754375b26587a375a370a39873b5739573a2735273217390737153b792a47154715371a3517351a051703150314031a62192a032a0a9409740b7a8b39861a5a6754375b26587a375a392a370a38793ba83a9839873 box27686_18_gram632_run128_eq (run_from_eq row27686Orientation.signs 32 93 0xb78585b487a375a3b7938793b4938493b573b3a2b562ba32b732857154715371b2617351a34132a0a4909740a9b8b7a8b2a8b39884a785b652b661a5a475b3754375b175b7a387a375a370a3ba93b7938793b193a9839873b573a273827352739173217390737153b3a2ba32b732a471547153718271b261a651a3517351a051703150314031a621862132a0a9409740b7a8b398b19891a561a5a675b3754375b16587a375a370a38793b193819398739573a27382739173217390737153b792ba3254715371a3517351a051703150314031a62132a0a9409740b39891a561a5a675a475b3754375b26587a375a370a39873b5739573a2735273 box27686_18_gram632_run160_eq (run_from_eq row27686Orientation.signs 32 61 0xb78585b487a375a3b7938793b4938493b573b3a2b562ba32b732857154715371b2617351a34132a0a4909740a9b8b7a8b2a8b39884a785b652b661a5a475b3754375b175b7a387a375a370a3ba93b7938793b193a9839873b573a273827352739173217390737153b3a2ba32b732a471547153718271b261a651a3517351a051703150314031a621862132a0a9409740b7a8b398b19891a561a5a675b3754375b16587a375a370a38793b193819398739573a273827391732173 box27686_18_gram632_run192_eq (run_from_eq row27686Orientation.signs 32 29 0xb78585b487a375a3b7938793b4938493b573b3a2b562ba32b732857154715371b2617351a34132a0a4909740a9b8b7a8b2a8b39884a785b652b661a5a475b3754375b175b7a387a375a370a3ba93b7938793b193a9839873b573a273827352739173217390737153b3a2ba32b732a471547153718271b261a651 box27686_18_gram632_run224_eq (box27686_18_gram632_run256_eq))))))))

def box27686_18_gram632 : Tree 12 := .close 285 0xb78585b487a375a3b7938793b4938493b573b3a2b562ba32b732857154715371b2617351a34132a0a4909740a9b8b7a8b2a8b39884a785b652b661a5a475b3754375b175b7a387a375a370a3ba93b7938793b193a9839873b573a273827352739173217390737153b3a2ba32b732a471547153718271b261a651a3517351a051703150314031a621862132a0a9409740b7a8b398b19891a561a5a675b3754375b16587a375a370a38793b193819398739573a27382739173217390737153b792ba3254715371a3517351a051703150314031a62132a0a9409740b39891a561a5a675a475b3754375b26587a375a370a39873b5739573a2735273217390737153b792a47154715371a3517351a051703150314031a62192a032a0a9409740b7a8b39861a5a6754375b26587a375a392a370a38793ba83a9839873b573a2735273217390737153b792a47154715371a3517351a051703150314031a62192a032a0a9409740b7a8b3984375b26587a375a392a370a38793ba83a9839873b573a27352732173907371536152a47154715371a3517351a05170315031403132a09740b7a8b398437587a375a370a38793ba83b7839873a273527321739073715354715371a3517351a05170315031403132a09740b398437587a375a370a387939873a2739073715354715371a3517351a05170315031403132a09740437587a375a370a38793a2739073715354715371a3517351a05170315031403132a09740437575a370a3a273715354715371a3517351a0517031503140313270
private theorem box27686_18_gram632_checked : box27686_18_gram632.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram631_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram632_run (by decide +kernel)

private def box27686_18_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram631_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_18_gram633_run0 : Option (Grid 12) := box27686_18_gram633_run0Rows.map Grid.ofRows
private theorem box27686_18_gram633_run0_eq : (box27686_18_gram631_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_18_gram633_run0 := by decide +kernel

private theorem box27686_18_gram633_run : box27686_18_gram631_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_18_gram633_run0 :=
  box27686_18_gram633_run0_eq

def box27686_18_gram633 : Tree 12 := .close 1 0xa031
private theorem box27686_18_gram633_checked : box27686_18_gram633.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram631_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram633_run (by decide +kernel)

def box27686_18_gram631 : Tree 12 := .split 86 0x4375705475a3715354715371a351735175a371535371a351735170315031403175a371535371a3517351437575a3715354715371a351735175a371535371a351735175a35371a351984084a7a47587a375a380a384935371a351a05150314031984084a7a475437587a375a380a384935371a3517351a05150314031437598a375a354715371a351735175a35371a35175a35371a3517351a940a47575a3a0735073a4715471537170319230 1 10 (177511363656371) box27686_18_gram632 box27686_18_gram633
private theorem box27686_18_gram631_checked : box27686_18_gram631.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram629_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram631_run box27686_18_gram631_left_eq box27686_18_gram631_right_eq box27686_18_gram632_checked box27686_18_gram633_checked

def box27686_18_gram629 : Tree 12 := .split 7 0x73519741954175a39173a351a931 1 7 (-141170888163514) box27686_18_gram630 box27686_18_gram631
private theorem box27686_18_gram629_checked : box27686_18_gram629.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram605_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram629_run box27686_18_gram629_left_eq box27686_18_gram629_right_eq box27686_18_gram630_checked box27686_18_gram631_checked

def box27686_18_gram605 : Tree 12 := .split 0 0x0 1 10 (161302494906259) box27686_18_gram606 box27686_18_gram629
private theorem box27686_18_gram605_checked : box27686_18_gram605.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram604_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram605_run box27686_18_gram605_left_eq box27686_18_gram605_right_eq box27686_18_gram606_checked box27686_18_gram629_checked

private def box27686_18_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram604_right.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_18_gram634_run0 : Option (Grid 12) := box27686_18_gram634_run0Rows.map Grid.ofRows
private theorem box27686_18_gram634_run0_eq : (box27686_18_gram604_right.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_18_gram634_run0 := by decide +kernel

private theorem box27686_18_gram634_run : box27686_18_gram604_right.bind (run row27686Orientation.signs 2 0x31203271) = box27686_18_gram634_run0 :=
  box27686_18_gram634_run0_eq

def box27686_18_gram634 : Tree 12 := .close 2 0x31203271
private theorem box27686_18_gram634_checked : box27686_18_gram634.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram604_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram634_run (by decide +kernel)

def box27686_18_gram604 : Tree 12 := .split 0 0x0 3 7 (64391220588719) box27686_18_gram605 box27686_18_gram634
theorem box27686_18_gram604_checked : box27686_18_gram604.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram566_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram604_run box27686_18_gram604_left_eq box27686_18_gram604_right_eq box27686_18_gram605_checked box27686_18_gram634_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
