module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box08.Bounds

/-! # Gram checks for row 8141 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8141_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram0_right.bind (run row8141Orientation.signs 7 0x76b996b776b996b776b996b776b9))).map Grid.toRows)
private def box8141_8_gram18_run0 : Option (Grid 12) := box8141_8_gram18_run0Rows.map Grid.ofRows
private theorem box8141_8_gram18_run0_eq : (box8141_8_gram0_right.bind (run row8141Orientation.signs 7 0x76b996b776b996b776b996b776b9)) = box8141_8_gram18_run0 := by decide +kernel

private theorem box8141_8_gram18_run : box8141_8_gram0_right.bind (run row8141Orientation.signs 7 0x76b996b776b996b776b996b776b9) = box8141_8_gram18_run0 :=
  box8141_8_gram18_run0_eq

private def box8141_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_8_gram18_run0 0 0 1 7 (75568047918324) false).map Grid.toRows)
private def box8141_8_gram18_left : Option (Grid 12) := box8141_8_gram18_leftRows.map Grid.ofRows
private theorem box8141_8_gram18_left_eq : splitChild? row8141Orientation.signs box8141_8_gram18_run0 0 0 1 7 (75568047918324) false = box8141_8_gram18_left := by decide +kernel

private def box8141_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_8_gram18_run0 0 0 1 7 (75568047918324) true).map Grid.toRows)
private def box8141_8_gram18_right : Option (Grid 12) := box8141_8_gram18_rightRows.map Grid.ofRows
private theorem box8141_8_gram18_right_eq : splitChild? row8141Orientation.signs box8141_8_gram18_run0 0 0 1 7 (75568047918324) true = box8141_8_gram18_right := by decide +kernel

private def box8141_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram18_left.bind (run row8141Orientation.signs 8 0x76b996b7321076b996b7214076b996b7))).map Grid.toRows)
private def box8141_8_gram19_run0 : Option (Grid 12) := box8141_8_gram19_run0Rows.map Grid.ofRows
private theorem box8141_8_gram19_run0_eq : (box8141_8_gram18_left.bind (run row8141Orientation.signs 8 0x76b996b7321076b996b7214076b996b7)) = box8141_8_gram19_run0 := by decide +kernel

private theorem box8141_8_gram19_run : box8141_8_gram18_left.bind (run row8141Orientation.signs 8 0x76b996b7321076b996b7214076b996b7) = box8141_8_gram19_run0 :=
  box8141_8_gram19_run0_eq

private def box8141_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_8_gram19_run0 0 0 1 9 (163550123203260) false).map Grid.toRows)
private def box8141_8_gram19_left : Option (Grid 12) := box8141_8_gram19_leftRows.map Grid.ofRows
private theorem box8141_8_gram19_left_eq : splitChild? row8141Orientation.signs box8141_8_gram19_run0 0 0 1 9 (163550123203260) false = box8141_8_gram19_left := by decide +kernel

private def box8141_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_8_gram19_run0 0 0 1 9 (163550123203260) true).map Grid.toRows)
private def box8141_8_gram19_right : Option (Grid 12) := box8141_8_gram19_rightRows.map Grid.ofRows
private theorem box8141_8_gram19_right_eq : splitChild? row8141Orientation.signs box8141_8_gram19_run0 0 0 1 9 (163550123203260) true = box8141_8_gram19_right := by decide +kernel

private theorem box8141_8_gram20_run : box8141_8_gram19_left.bind (run row8141Orientation.signs 0 0x0) = box8141_8_gram19_left :=
  run_from_zero row8141Orientation.signs 0 box8141_8_gram19_left

private def box8141_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_8_gram19_left 0 0 1 7 (48899541158208) false).map Grid.toRows)
private def box8141_8_gram20_left : Option (Grid 12) := box8141_8_gram20_leftRows.map Grid.ofRows
private theorem box8141_8_gram20_left_eq : splitChild? row8141Orientation.signs box8141_8_gram19_left 0 0 1 7 (48899541158208) false = box8141_8_gram20_left := by decide +kernel

private def box8141_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_8_gram19_left 0 0 1 7 (48899541158208) true).map Grid.toRows)
private def box8141_8_gram20_right : Option (Grid 12) := box8141_8_gram20_rightRows.map Grid.ofRows
private theorem box8141_8_gram20_right_eq : splitChild? row8141Orientation.signs box8141_8_gram19_left 0 0 1 7 (48899541158208) true = box8141_8_gram20_right := by decide +kernel

private def box8141_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram20_left.bind (run row8141Orientation.signs 6 0x724032402140437140717031))).map Grid.toRows)
private def box8141_8_gram21_run0 : Option (Grid 12) := box8141_8_gram21_run0Rows.map Grid.ofRows
private theorem box8141_8_gram21_run0_eq : (box8141_8_gram20_left.bind (run row8141Orientation.signs 6 0x724032402140437140717031)) = box8141_8_gram21_run0 := by decide +kernel

private theorem box8141_8_gram21_run : box8141_8_gram20_left.bind (run row8141Orientation.signs 6 0x724032402140437140717031) = box8141_8_gram21_run0 :=
  box8141_8_gram21_run0_eq

private def box8141_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_8_gram21_run0 0 0 1 9 (141768781654436) false).map Grid.toRows)
private def box8141_8_gram21_left : Option (Grid 12) := box8141_8_gram21_leftRows.map Grid.ofRows
private theorem box8141_8_gram21_left_eq : splitChild? row8141Orientation.signs box8141_8_gram21_run0 0 0 1 9 (141768781654436) false = box8141_8_gram21_left := by decide +kernel

private def box8141_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_8_gram21_run0 0 0 1 9 (141768781654436) true).map Grid.toRows)
private def box8141_8_gram21_right : Option (Grid 12) := box8141_8_gram21_rightRows.map Grid.ofRows
private theorem box8141_8_gram21_right_eq : splitChild? row8141Orientation.signs box8141_8_gram21_run0 0 0 1 9 (141768781654436) true = box8141_8_gram21_right := by decide +kernel

private def box8141_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram21_left.bind (run row8141Orientation.signs 23 0x76b996b772b6b0626071b32176b996b7b2a5a28576b996b776b996b776b996b782b6b27696b176b1b197b198b194))).map Grid.toRows)
private def box8141_8_gram22_run0 : Option (Grid 12) := box8141_8_gram22_run0Rows.map Grid.ofRows
private theorem box8141_8_gram22_run0_eq : (box8141_8_gram21_left.bind (run row8141Orientation.signs 23 0x76b996b772b6b0626071b32176b996b7b2a5a28576b996b776b996b776b996b782b6b27696b176b1b197b198b194)) = box8141_8_gram22_run0 := by decide +kernel

private theorem box8141_8_gram22_run : box8141_8_gram21_left.bind (run row8141Orientation.signs 23 0x76b996b772b6b0626071b32176b996b7b2a5a28576b996b776b996b776b996b782b6b27696b176b1b197b198b194) = box8141_8_gram22_run0 :=
  box8141_8_gram22_run0_eq

private def box8141_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_8_gram22_run0 0 0 1 7 (35565287778150) false).map Grid.toRows)
private def box8141_8_gram22_left : Option (Grid 12) := box8141_8_gram22_leftRows.map Grid.ofRows
private theorem box8141_8_gram22_left_eq : splitChild? row8141Orientation.signs box8141_8_gram22_run0 0 0 1 7 (35565287778150) false = box8141_8_gram22_left := by decide +kernel

private def box8141_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_8_gram22_run0 0 0 1 7 (35565287778150) true).map Grid.toRows)
private def box8141_8_gram22_right : Option (Grid 12) := box8141_8_gram22_rightRows.map Grid.ofRows
private theorem box8141_8_gram22_right_eq : splitChild? row8141Orientation.signs box8141_8_gram22_run0 0 0 1 7 (35565287778150) true = box8141_8_gram22_right := by decide +kernel

private def box8141_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram22_left.bind (run row8141Orientation.signs 32 0x72b6b2a5a295a27492636371726163212130632076b9a9b874a8b598a49896b7a29772b6b2a592a5a2856194986496716071726132402130431085ba87b976b9a9b8b59896b782b6b2766194986476919671437140717240324076b996b79674617421747491437140717031))).map Grid.toRows)
private def box8141_8_gram23_run0 : Option (Grid 12) := box8141_8_gram23_run0Rows.map Grid.ofRows
private theorem box8141_8_gram23_run0_eq : (box8141_8_gram22_left.bind (run row8141Orientation.signs 32 0x72b6b2a5a295a27492636371726163212130632076b9a9b874a8b598a49896b7a29772b6b2a592a5a2856194986496716071726132402130431085ba87b976b9a9b8b59896b782b6b2766194986476919671437140717240324076b996b79674617421747491437140717031)) = box8141_8_gram23_run0 := by decide +kernel

private def box8141_8_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram23_run0.bind (run row8141Orientation.signs 22 0x72b6b2a5a295a27492636371726163212130632076b9a9b874a8b598a49896b7a29772b6b2a592a5a2856194))).map Grid.toRows)
private def box8141_8_gram23_run32 : Option (Grid 12) := box8141_8_gram23_run32Rows.map Grid.ofRows
private theorem box8141_8_gram23_run32_eq : (box8141_8_gram23_run0.bind (run row8141Orientation.signs 22 0x72b6b2a5a295a27492636371726163212130632076b9a9b874a8b598a49896b7a29772b6b2a592a5a2856194)) = box8141_8_gram23_run32 := by decide +kernel

private theorem box8141_8_gram23_run : box8141_8_gram22_left.bind (run row8141Orientation.signs 54 0x72b6b2a5a295a27492636371726163212130632076b9a9b874a8b598a49896b7a29772b6b2a592a5a2856194986496716071726132402130431085ba87b976b9a9b8b59896b782b6b2766194986476919671437140717240324076b996b79674617421747491437140717031) = box8141_8_gram23_run32 :=
  run_from_eq row8141Orientation.signs 32 22 0x72b6b2a5a295a27492636371726163212130632076b9a9b874a8b598a49896b7a29772b6b2a592a5a2856194986496716071726132402130431085ba87b976b9a9b8b59896b782b6b2766194986476919671437140717240324076b996b79674617421747491437140717031 box8141_8_gram23_run0_eq (box8141_8_gram23_run32_eq)

def box8141_8_gram23 : Tree 12 := .close 54 0x72b6b2a5a295a27492636371726163212130632076b9a9b874a8b598a49896b7a29772b6b2a592a5a2856194986496716071726132402130431085ba87b976b9a9b8b59896b782b6b2766194986476919671437140717240324076b996b79674617421747491437140717031
private theorem box8141_8_gram23_checked : box8141_8_gram23.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram22_left = true :=
  Tree.checkToFrom_close_eq box8141_8_gram23_run (by decide +kernel)

private def box8141_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram22_right.bind (run row8141Orientation.signs 28 0x721021b772b6b276b2a576b9a2b8b59896b782b5a285986476b1967196b782b6b2766174b17396b176b1b3707240b197b173b07140717031))).map Grid.toRows)
private def box8141_8_gram24_run0 : Option (Grid 12) := box8141_8_gram24_run0Rows.map Grid.ofRows
private theorem box8141_8_gram24_run0_eq : (box8141_8_gram22_right.bind (run row8141Orientation.signs 28 0x721021b772b6b276b2a576b9a2b8b59896b782b5a285986476b1967196b782b6b2766174b17396b176b1b3707240b197b173b07140717031)) = box8141_8_gram24_run0 := by decide +kernel

private theorem box8141_8_gram24_run : box8141_8_gram22_right.bind (run row8141Orientation.signs 28 0x721021b772b6b276b2a576b9a2b8b59896b782b5a285986476b1967196b782b6b2766174b17396b176b1b3707240b197b173b07140717031) = box8141_8_gram24_run0 :=
  box8141_8_gram24_run0_eq

def box8141_8_gram24 : Tree 12 := .close 28 0x721021b772b6b276b2a576b9a2b8b59896b782b5a285986476b1967196b782b6b2766174b17396b176b1b3707240b197b173b07140717031
private theorem box8141_8_gram24_checked : box8141_8_gram24.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram22_right = true :=
  Tree.checkToFrom_close_eq box8141_8_gram24_run (by decide +kernel)

def box8141_8_gram22 : Tree 12 := .split 23 0x76b996b772b6b0626071b32176b996b7b2a5a28576b996b776b996b776b996b782b6b27696b176b1b197b198b194 1 7 (35565287778150) box8141_8_gram23 box8141_8_gram24
private theorem box8141_8_gram22_checked : box8141_8_gram22.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram21_left = true :=
  Tree.checkToFrom_split_eq box8141_8_gram22_run box8141_8_gram22_left_eq box8141_8_gram22_right_eq box8141_8_gram23_checked box8141_8_gram24_checked

private def box8141_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram21_right.bind (run row8141Orientation.signs 1 0xb194))).map Grid.toRows)
private def box8141_8_gram25_run0 : Option (Grid 12) := box8141_8_gram25_run0Rows.map Grid.ofRows
private theorem box8141_8_gram25_run0_eq : (box8141_8_gram21_right.bind (run row8141Orientation.signs 1 0xb194)) = box8141_8_gram25_run0 := by decide +kernel

private theorem box8141_8_gram25_run : box8141_8_gram21_right.bind (run row8141Orientation.signs 1 0xb194) = box8141_8_gram25_run0 :=
  box8141_8_gram25_run0_eq

private def box8141_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_8_gram25_run0 0 0 1 7 (35565287778150) false).map Grid.toRows)
private def box8141_8_gram25_left : Option (Grid 12) := box8141_8_gram25_leftRows.map Grid.ofRows
private theorem box8141_8_gram25_left_eq : splitChild? row8141Orientation.signs box8141_8_gram25_run0 0 0 1 7 (35565287778150) false = box8141_8_gram25_left := by decide +kernel

private def box8141_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_8_gram25_run0 0 0 1 7 (35565287778150) true).map Grid.toRows)
private def box8141_8_gram25_right : Option (Grid 12) := box8141_8_gram25_rightRows.map Grid.ofRows
private theorem box8141_8_gram25_right_eq : splitChild? row8141Orientation.signs box8141_8_gram25_run0 0 0 1 7 (35565287778150) true = box8141_8_gram25_right := by decide +kernel

private def box8141_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram25_left.bind (run row8141Orientation.signs 3 0x76b1b197a173))).map Grid.toRows)
private def box8141_8_gram26_run0 : Option (Grid 12) := box8141_8_gram26_run0Rows.map Grid.ofRows
private theorem box8141_8_gram26_run0_eq : (box8141_8_gram25_left.bind (run row8141Orientation.signs 3 0x76b1b197a173)) = box8141_8_gram26_run0 := by decide +kernel

private theorem box8141_8_gram26_run : box8141_8_gram25_left.bind (run row8141Orientation.signs 3 0x76b1b197a173) = box8141_8_gram26_run0 :=
  box8141_8_gram26_run0_eq

private def box8141_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_8_gram26_run0 0 0 1 9 (152659452428848) false).map Grid.toRows)
private def box8141_8_gram26_left : Option (Grid 12) := box8141_8_gram26_leftRows.map Grid.ofRows
private theorem box8141_8_gram26_left_eq : splitChild? row8141Orientation.signs box8141_8_gram26_run0 0 0 1 9 (152659452428848) false = box8141_8_gram26_left := by decide +kernel

private def box8141_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_8_gram26_run0 0 0 1 9 (152659452428848) true).map Grid.toRows)
private def box8141_8_gram26_right : Option (Grid 12) := box8141_8_gram26_rightRows.map Grid.ofRows
private theorem box8141_8_gram26_right_eq : splitChild? row8141Orientation.signs box8141_8_gram26_run0 0 0 1 9 (152659452428848) true = box8141_8_gram26_right := by decide +kernel

private def box8141_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram26_left.bind (run row8141Orientation.signs 17 0x64a8a67176b9a1b896b78196a1b5816476b1967196b7617476b151b9b19761747491))).map Grid.toRows)
private def box8141_8_gram27_run0 : Option (Grid 12) := box8141_8_gram27_run0Rows.map Grid.ofRows
private theorem box8141_8_gram27_run0_eq : (box8141_8_gram26_left.bind (run row8141Orientation.signs 17 0x64a8a67176b9a1b896b78196a1b5816476b1967196b7617476b151b9b19761747491)) = box8141_8_gram27_run0 := by decide +kernel

private theorem box8141_8_gram27_run : box8141_8_gram26_left.bind (run row8141Orientation.signs 17 0x64a8a67176b9a1b896b78196a1b5816476b1967196b7617476b151b9b19761747491) = box8141_8_gram27_run0 :=
  box8141_8_gram27_run0_eq

def box8141_8_gram27 : Tree 12 := .close 17 0x64a8a67176b9a1b896b78196a1b5816476b1967196b7617476b151b9b19761747491
private theorem box8141_8_gram27_checked : box8141_8_gram27.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram26_left = true :=
  Tree.checkToFrom_close_eq box8141_8_gram27_run (by decide +kernel)

private def box8141_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram26_right.bind (run row8141Orientation.signs 32 0x64a8a671a1b88196a17476b196b7a486a6846174a671a486a1b5a6715198816476b1b194617476b1b47151b8a1b5b1948164b471b496617476b196b7617476b1b19781955194))).map Grid.toRows)
private def box8141_8_gram28_run0 : Option (Grid 12) := box8141_8_gram28_run0Rows.map Grid.ofRows
private theorem box8141_8_gram28_run0_eq : (box8141_8_gram26_right.bind (run row8141Orientation.signs 32 0x64a8a671a1b88196a17476b196b7a486a6846174a671a486a1b5a6715198816476b1b194617476b1b47151b8a1b5b1948164b471b496617476b196b7617476b1b19781955194)) = box8141_8_gram28_run0 := by decide +kernel

private def box8141_8_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram28_run0.bind (run row8141Orientation.signs 3 0x64a8a671a1b8))).map Grid.toRows)
private def box8141_8_gram28_run32 : Option (Grid 12) := box8141_8_gram28_run32Rows.map Grid.ofRows
private theorem box8141_8_gram28_run32_eq : (box8141_8_gram28_run0.bind (run row8141Orientation.signs 3 0x64a8a671a1b8)) = box8141_8_gram28_run32 := by decide +kernel

private theorem box8141_8_gram28_run : box8141_8_gram26_right.bind (run row8141Orientation.signs 35 0x64a8a671a1b88196a17476b196b7a486a6846174a671a486a1b5a6715198816476b1b194617476b1b47151b8a1b5b1948164b471b496617476b196b7617476b1b19781955194) = box8141_8_gram28_run32 :=
  run_from_eq row8141Orientation.signs 32 3 0x64a8a671a1b88196a17476b196b7a486a6846174a671a486a1b5a6715198816476b1b194617476b1b47151b8a1b5b1948164b471b496617476b196b7617476b1b19781955194 box8141_8_gram28_run0_eq (box8141_8_gram28_run32_eq)

def box8141_8_gram28 : Tree 12 := .close 35 0x64a8a671a1b88196a17476b196b7a486a6846174a671a486a1b5a6715198816476b1b194617476b1b47151b8a1b5b1948164b471b496617476b196b7617476b1b19781955194
private theorem box8141_8_gram28_checked : box8141_8_gram28.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram26_right = true :=
  Tree.checkToFrom_close_eq box8141_8_gram28_run (by decide +kernel)

def box8141_8_gram26 : Tree 12 := .split 3 0x76b1b197a173 1 9 (152659452428848) box8141_8_gram27 box8141_8_gram28
private theorem box8141_8_gram26_checked : box8141_8_gram26.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram25_left = true :=
  Tree.checkToFrom_split_eq box8141_8_gram26_run box8141_8_gram26_left_eq box8141_8_gram26_right_eq box8141_8_gram27_checked box8141_8_gram28_checked

private def box8141_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram25_right.bind (run row8141Orientation.signs 20 0xb974b492b462427192417421217072b6b2a52174a29772b6b2a592a5a28582b6b276724040717031))).map Grid.toRows)
private def box8141_8_gram29_run0 : Option (Grid 12) := box8141_8_gram29_run0Rows.map Grid.ofRows
private theorem box8141_8_gram29_run0_eq : (box8141_8_gram25_right.bind (run row8141Orientation.signs 20 0xb974b492b462427192417421217072b6b2a52174a29772b6b2a592a5a28582b6b276724040717031)) = box8141_8_gram29_run0 := by decide +kernel

private theorem box8141_8_gram29_run : box8141_8_gram25_right.bind (run row8141Orientation.signs 20 0xb974b492b462427192417421217072b6b2a52174a29772b6b2a592a5a28582b6b276724040717031) = box8141_8_gram29_run0 :=
  box8141_8_gram29_run0_eq

def box8141_8_gram29 : Tree 12 := .close 20 0xb974b492b462427192417421217072b6b2a52174a29772b6b2a592a5a28582b6b276724040717031
private theorem box8141_8_gram29_checked : box8141_8_gram29.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram25_right = true :=
  Tree.checkToFrom_close_eq box8141_8_gram29_run (by decide +kernel)

def box8141_8_gram25 : Tree 12 := .split 1 0xb194 1 7 (35565287778150) box8141_8_gram26 box8141_8_gram29
private theorem box8141_8_gram25_checked : box8141_8_gram25.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram21_right = true :=
  Tree.checkToFrom_split_eq box8141_8_gram25_run box8141_8_gram25_left_eq box8141_8_gram25_right_eq box8141_8_gram26_checked box8141_8_gram29_checked

def box8141_8_gram21 : Tree 12 := .split 6 0x724032402140437140717031 1 9 (141768781654436) box8141_8_gram22 box8141_8_gram25
private theorem box8141_8_gram21_checked : box8141_8_gram21.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram20_left = true :=
  Tree.checkToFrom_split_eq box8141_8_gram21_run box8141_8_gram21_left_eq box8141_8_gram21_right_eq box8141_8_gram22_checked box8141_8_gram25_checked

private def box8141_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram20_right.bind (run row8141Orientation.signs 9 0x217072b6b2a5a28582b6b276724040717031))).map Grid.toRows)
private def box8141_8_gram30_run0 : Option (Grid 12) := box8141_8_gram30_run0Rows.map Grid.ofRows
private theorem box8141_8_gram30_run0_eq : (box8141_8_gram20_right.bind (run row8141Orientation.signs 9 0x217072b6b2a5a28582b6b276724040717031)) = box8141_8_gram30_run0 := by decide +kernel

private theorem box8141_8_gram30_run : box8141_8_gram20_right.bind (run row8141Orientation.signs 9 0x217072b6b2a5a28582b6b276724040717031) = box8141_8_gram30_run0 :=
  box8141_8_gram30_run0_eq

private def box8141_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_8_gram30_run0 0 0 1 9 (141768781654436) false).map Grid.toRows)
private def box8141_8_gram30_left : Option (Grid 12) := box8141_8_gram30_leftRows.map Grid.ofRows
private theorem box8141_8_gram30_left_eq : splitChild? row8141Orientation.signs box8141_8_gram30_run0 0 0 1 9 (141768781654436) false = box8141_8_gram30_left := by decide +kernel

private def box8141_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_8_gram30_run0 0 0 1 9 (141768781654436) true).map Grid.toRows)
private def box8141_8_gram30_right : Option (Grid 12) := box8141_8_gram30_rightRows.map Grid.ofRows
private theorem box8141_8_gram30_right_eq : splitChild? row8141Orientation.signs box8141_8_gram30_run0 0 0 1 9 (141768781654436) true = box8141_8_gram30_right := by decide +kernel

private def box8141_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram30_left.bind (run row8141Orientation.signs 9 0xb2a5a28582b6b27676b1b173b372b198b194))).map Grid.toRows)
private def box8141_8_gram31_run0 : Option (Grid 12) := box8141_8_gram31_run0Rows.map Grid.ofRows
private theorem box8141_8_gram31_run0_eq : (box8141_8_gram30_left.bind (run row8141Orientation.signs 9 0xb2a5a28582b6b27676b1b173b372b198b194)) = box8141_8_gram31_run0 := by decide +kernel

private theorem box8141_8_gram31_run : box8141_8_gram30_left.bind (run row8141Orientation.signs 9 0xb2a5a28582b6b27676b1b173b372b198b194) = box8141_8_gram31_run0 :=
  box8141_8_gram31_run0_eq

private def box8141_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_8_gram31_run0 0 0 1 7 (62233794538266) false).map Grid.toRows)
private def box8141_8_gram31_left : Option (Grid 12) := box8141_8_gram31_leftRows.map Grid.ofRows
private theorem box8141_8_gram31_left_eq : splitChild? row8141Orientation.signs box8141_8_gram31_run0 0 0 1 7 (62233794538266) false = box8141_8_gram31_left := by decide +kernel

private def box8141_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_8_gram31_run0 0 0 1 7 (62233794538266) true).map Grid.toRows)
private def box8141_8_gram31_right : Option (Grid 12) := box8141_8_gram31_rightRows.map Grid.ofRows
private theorem box8141_8_gram31_right_eq : splitChild? row8141Orientation.signs box8141_8_gram31_run0 0 0 1 7 (62233794538266) true = box8141_8_gram31_right := by decide +kernel

private def box8141_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram31_left.bind (run row8141Orientation.signs 26 0xb974b472b4624271b2617421217072b621b6b2a5b173b370a29772b6b2a592a5a285724082b6b276b073b06276b1607140717031))).map Grid.toRows)
private def box8141_8_gram32_run0 : Option (Grid 12) := box8141_8_gram32_run0Rows.map Grid.ofRows
private theorem box8141_8_gram32_run0_eq : (box8141_8_gram31_left.bind (run row8141Orientation.signs 26 0xb974b472b4624271b2617421217072b621b6b2a5b173b370a29772b6b2a592a5a285724082b6b276b073b06276b1607140717031)) = box8141_8_gram32_run0 := by decide +kernel

private theorem box8141_8_gram32_run : box8141_8_gram31_left.bind (run row8141Orientation.signs 26 0xb974b472b4624271b2617421217072b621b6b2a5b173b370a29772b6b2a592a5a285724082b6b276b073b06276b1607140717031) = box8141_8_gram32_run0 :=
  box8141_8_gram32_run0_eq

def box8141_8_gram32 : Tree 12 := .close 26 0xb974b472b4624271b2617421217072b621b6b2a5b173b370a29772b6b2a592a5a285724082b6b276b073b06276b1607140717031
private theorem box8141_8_gram32_checked : box8141_8_gram32.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram31_left = true :=
  Tree.checkToFrom_close_eq box8141_8_gram32_run (by decide +kernel)

private def box8141_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram31_right.bind (run row8141Orientation.signs 23 0xba52a271b261217072b6a1b5b2a5a295a285b17392418241b3702170724051b88174b173b073b062607140717031))).map Grid.toRows)
private def box8141_8_gram33_run0 : Option (Grid 12) := box8141_8_gram33_run0Rows.map Grid.ofRows
private theorem box8141_8_gram33_run0_eq : (box8141_8_gram31_right.bind (run row8141Orientation.signs 23 0xba52a271b261217072b6a1b5b2a5a295a285b17392418241b3702170724051b88174b173b073b062607140717031)) = box8141_8_gram33_run0 := by decide +kernel

private theorem box8141_8_gram33_run : box8141_8_gram31_right.bind (run row8141Orientation.signs 23 0xba52a271b261217072b6a1b5b2a5a295a285b17392418241b3702170724051b88174b173b073b062607140717031) = box8141_8_gram33_run0 :=
  box8141_8_gram33_run0_eq

def box8141_8_gram33 : Tree 12 := .close 23 0xba52a271b261217072b6a1b5b2a5a295a285b17392418241b3702170724051b88174b173b073b062607140717031
private theorem box8141_8_gram33_checked : box8141_8_gram33.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram31_right = true :=
  Tree.checkToFrom_close_eq box8141_8_gram33_run (by decide +kernel)

def box8141_8_gram31 : Tree 12 := .split 9 0xb2a5a28582b6b27676b1b173b372b198b194 1 7 (62233794538266) box8141_8_gram32 box8141_8_gram33
private theorem box8141_8_gram31_checked : box8141_8_gram31.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram30_left = true :=
  Tree.checkToFrom_split_eq box8141_8_gram31_run box8141_8_gram31_left_eq box8141_8_gram31_right_eq box8141_8_gram32_checked box8141_8_gram33_checked

private def box8141_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram30_right.bind (run row8141Orientation.signs 32 0x21a7a2b5a1b5a295a1b251b2b162b2619241217072b621b6b2a5a295a2859241217072b682b5b2a5a28582b5b261217072b6b2a5a28582b6b26151b8b197b194))).map Grid.toRows)
private def box8141_8_gram34_run0 : Option (Grid 12) := box8141_8_gram34_run0Rows.map Grid.ofRows
private theorem box8141_8_gram34_run0_eq : (box8141_8_gram30_right.bind (run row8141Orientation.signs 32 0x21a7a2b5a1b5a295a1b251b2b162b2619241217072b621b6b2a5a295a2859241217072b682b5b2a5a28582b5b261217072b6b2a5a28582b6b26151b8b197b194)) = box8141_8_gram34_run0 := by decide +kernel

private theorem box8141_8_gram34_run : box8141_8_gram30_right.bind (run row8141Orientation.signs 32 0x21a7a2b5a1b5a295a1b251b2b162b2619241217072b621b6b2a5a295a2859241217072b682b5b2a5a28582b5b261217072b6b2a5a28582b6b26151b8b197b194) = box8141_8_gram34_run0 :=
  box8141_8_gram34_run0_eq

def box8141_8_gram34 : Tree 12 := .close 32 0x21a7a2b5a1b5a295a1b251b2b162b2619241217072b621b6b2a5a295a2859241217072b682b5b2a5a28582b5b261217072b6b2a5a28582b6b26151b8b197b194
private theorem box8141_8_gram34_checked : box8141_8_gram34.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram30_right = true :=
  Tree.checkToFrom_close_eq box8141_8_gram34_run (by decide +kernel)

def box8141_8_gram30 : Tree 12 := .split 9 0x217072b6b2a5a28582b6b276724040717031 1 9 (141768781654436) box8141_8_gram31 box8141_8_gram34
private theorem box8141_8_gram30_checked : box8141_8_gram30.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram20_right = true :=
  Tree.checkToFrom_split_eq box8141_8_gram30_run box8141_8_gram30_left_eq box8141_8_gram30_right_eq box8141_8_gram31_checked box8141_8_gram34_checked

def box8141_8_gram20 : Tree 12 := .split 0 0x0 1 7 (48899541158208) box8141_8_gram21 box8141_8_gram30
private theorem box8141_8_gram20_checked : box8141_8_gram20.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram19_left = true :=
  Tree.checkToFrom_split_eq box8141_8_gram20_run box8141_8_gram20_left_eq box8141_8_gram20_right_eq box8141_8_gram21_checked box8141_8_gram30_checked

private def box8141_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram19_right.bind (run row8141Orientation.signs 1 0x9041))).map Grid.toRows)
private def box8141_8_gram35_run0 : Option (Grid 12) := box8141_8_gram35_run0Rows.map Grid.ofRows
private theorem box8141_8_gram35_run0_eq : (box8141_8_gram19_right.bind (run row8141Orientation.signs 1 0x9041)) = box8141_8_gram35_run0 := by decide +kernel

private theorem box8141_8_gram35_run : box8141_8_gram19_right.bind (run row8141Orientation.signs 1 0x9041) = box8141_8_gram35_run0 :=
  box8141_8_gram35_run0_eq

private def box8141_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_8_gram35_run0 0 0 1 7 (46393169097738) false).map Grid.toRows)
private def box8141_8_gram35_left : Option (Grid 12) := box8141_8_gram35_leftRows.map Grid.ofRows
private theorem box8141_8_gram35_left_eq : splitChild? row8141Orientation.signs box8141_8_gram35_run0 0 0 1 7 (46393169097738) false = box8141_8_gram35_left := by decide +kernel

private def box8141_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_8_gram35_run0 0 0 1 7 (46393169097738) true).map Grid.toRows)
private def box8141_8_gram35_right : Option (Grid 12) := box8141_8_gram35_rightRows.map Grid.ofRows
private theorem box8141_8_gram35_right_eq : splitChild? row8141Orientation.signs box8141_8_gram35_run0 0 0 1 7 (46393169097738) true = box8141_8_gram35_right := by decide +kernel

private def box8141_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram35_left.bind (run row8141Orientation.signs 7 0x92a5a28582b6b276724040717031))).map Grid.toRows)
private def box8141_8_gram36_run0 : Option (Grid 12) := box8141_8_gram36_run0Rows.map Grid.ofRows
private theorem box8141_8_gram36_run0_eq : (box8141_8_gram35_left.bind (run row8141Orientation.signs 7 0x92a5a28582b6b276724040717031)) = box8141_8_gram36_run0 := by decide +kernel

private theorem box8141_8_gram36_run : box8141_8_gram35_left.bind (run row8141Orientation.signs 7 0x92a5a28582b6b276724040717031) = box8141_8_gram36_run0 :=
  box8141_8_gram36_run0_eq

private def box8141_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_8_gram36_run0 0 0 1 9 (185331464752084) false).map Grid.toRows)
private def box8141_8_gram36_left : Option (Grid 12) := box8141_8_gram36_leftRows.map Grid.ofRows
private theorem box8141_8_gram36_left_eq : splitChild? row8141Orientation.signs box8141_8_gram36_run0 0 0 1 9 (185331464752084) false = box8141_8_gram36_left := by decide +kernel

private def box8141_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_8_gram36_run0 0 0 1 9 (185331464752084) true).map Grid.toRows)
private def box8141_8_gram36_right : Option (Grid 12) := box8141_8_gram36_rightRows.map Grid.ofRows
private theorem box8141_8_gram36_right_eq : splitChild? row8141Orientation.signs box8141_8_gram36_run0 0 0 1 9 (185331464752084) true = box8141_8_gram36_right := by decide +kernel

private theorem box8141_8_gram37_run : box8141_8_gram36_left.bind (run row8141Orientation.signs 0 0x0) = box8141_8_gram36_left :=
  run_from_zero row8141Orientation.signs 0 box8141_8_gram36_left

private def box8141_8_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_8_gram36_left 0 0 1 7 (34312101747915) false).map Grid.toRows)
private def box8141_8_gram37_left : Option (Grid 12) := box8141_8_gram37_leftRows.map Grid.ofRows
private theorem box8141_8_gram37_left_eq : splitChild? row8141Orientation.signs box8141_8_gram36_left 0 0 1 7 (34312101747915) false = box8141_8_gram37_left := by decide +kernel

private def box8141_8_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_8_gram36_left 0 0 1 7 (34312101747915) true).map Grid.toRows)
private def box8141_8_gram37_right : Option (Grid 12) := box8141_8_gram37_rightRows.map Grid.ofRows
private theorem box8141_8_gram37_right_eq : splitChild? row8141Orientation.signs box8141_8_gram36_left 0 0 1 7 (34312101747915) true = box8141_8_gram37_right := by decide +kernel

private def box8141_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram37_left.bind (run row8141Orientation.signs 11 0xb2a5a285213082b6b27672403240b197437140717031))).map Grid.toRows)
private def box8141_8_gram38_run0 : Option (Grid 12) := box8141_8_gram38_run0Rows.map Grid.ofRows
private theorem box8141_8_gram38_run0_eq : (box8141_8_gram37_left.bind (run row8141Orientation.signs 11 0xb2a5a285213082b6b27672403240b197437140717031)) = box8141_8_gram38_run0 := by decide +kernel

private theorem box8141_8_gram38_run : box8141_8_gram37_left.bind (run row8141Orientation.signs 11 0xb2a5a285213082b6b27672403240b197437140717031) = box8141_8_gram38_run0 :=
  box8141_8_gram38_run0_eq

private def box8141_8_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_8_gram38_run0 0 0 1 9 (174440793977672) false).map Grid.toRows)
private def box8141_8_gram38_left : Option (Grid 12) := box8141_8_gram38_leftRows.map Grid.ofRows
private theorem box8141_8_gram38_left_eq : splitChild? row8141Orientation.signs box8141_8_gram38_run0 0 0 1 9 (174440793977672) false = box8141_8_gram38_left := by decide +kernel

private def box8141_8_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_8_gram38_run0 0 0 1 9 (174440793977672) true).map Grid.toRows)
private def box8141_8_gram38_right : Option (Grid 12) := box8141_8_gram38_rightRows.map Grid.ofRows
private theorem box8141_8_gram38_right_eq : splitChild? row8141Orientation.signs box8141_8_gram38_run0 0 0 1 9 (174440793977672) true = box8141_8_gram38_right := by decide +kernel

private def box8141_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram38_left.bind (run row8141Orientation.signs 32 0x2195926351b2b1626371b26163212130321096b721b6b2a5617476b16371a27172612130321072b621b6a1b5b2a5a285b194617476b1b47151b882b6b1946174816476b1b471b261b496b194617496b7b49676b196b7b1946174b49276b192408195b194519493719031))).map Grid.toRows)
private def box8141_8_gram39_run0 : Option (Grid 12) := box8141_8_gram39_run0Rows.map Grid.ofRows
private theorem box8141_8_gram39_run0_eq : (box8141_8_gram38_left.bind (run row8141Orientation.signs 32 0x2195926351b2b1626371b26163212130321096b721b6b2a5617476b16371a27172612130321072b621b6a1b5b2a5a285b194617476b1b47151b882b6b1946174816476b1b471b261b496b194617496b7b49676b196b7b1946174b49276b192408195b194519493719031)) = box8141_8_gram39_run0 := by decide +kernel

private def box8141_8_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram39_run0.bind (run row8141Orientation.signs 21 0x2195926351b2b1626371b26163212130321096b721b6b2a5617476b16371a27172612130321072b621b6))).map Grid.toRows)
private def box8141_8_gram39_run32 : Option (Grid 12) := box8141_8_gram39_run32Rows.map Grid.ofRows
private theorem box8141_8_gram39_run32_eq : (box8141_8_gram39_run0.bind (run row8141Orientation.signs 21 0x2195926351b2b1626371b26163212130321096b721b6b2a5617476b16371a27172612130321072b621b6)) = box8141_8_gram39_run32 := by decide +kernel

private theorem box8141_8_gram39_run : box8141_8_gram38_left.bind (run row8141Orientation.signs 53 0x2195926351b2b1626371b26163212130321096b721b6b2a5617476b16371a27172612130321072b621b6a1b5b2a5a285b194617476b1b47151b882b6b1946174816476b1b471b261b496b194617496b7b49676b196b7b1946174b49276b192408195b194519493719031) = box8141_8_gram39_run32 :=
  run_from_eq row8141Orientation.signs 32 21 0x2195926351b2b1626371b26163212130321096b721b6b2a5617476b16371a27172612130321072b621b6a1b5b2a5a285b194617476b1b47151b882b6b1946174816476b1b471b261b496b194617496b7b49676b196b7b1946174b49276b192408195b194519493719031 box8141_8_gram39_run0_eq (box8141_8_gram39_run32_eq)

def box8141_8_gram39 : Tree 12 := .close 53 0x2195926351b2b1626371b26163212130321096b721b6b2a5617476b16371a27172612130321072b621b6a1b5b2a5a285b194617476b1b47151b882b6b1946174816476b1b471b261b496b194617496b7b49676b196b7b1946174b49276b192408195b194519493719031
private theorem box8141_8_gram39_checked : box8141_8_gram39.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram38_left = true :=
  Tree.checkToFrom_close_eq box8141_8_gram39_run (by decide +kernel)

private def box8141_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram38_right.bind (run row8141Orientation.signs 1 0x9031))).map Grid.toRows)
private def box8141_8_gram40_run0 : Option (Grid 12) := box8141_8_gram40_run0Rows.map Grid.ofRows
private theorem box8141_8_gram40_run0_eq : (box8141_8_gram38_right.bind (run row8141Orientation.signs 1 0x9031)) = box8141_8_gram40_run0 := by decide +kernel

private theorem box8141_8_gram40_run : box8141_8_gram38_right.bind (run row8141Orientation.signs 1 0x9031) = box8141_8_gram40_run0 :=
  box8141_8_gram40_run0_eq

def box8141_8_gram40 : Tree 12 := .close 1 0x9031
private theorem box8141_8_gram40_checked : box8141_8_gram40.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram38_right = true :=
  Tree.checkToFrom_close_eq box8141_8_gram40_run (by decide +kernel)

def box8141_8_gram38 : Tree 12 := .split 11 0xb2a5a285213082b6b27672403240b197437140717031 1 9 (174440793977672) box8141_8_gram39 box8141_8_gram40
private theorem box8141_8_gram38_checked : box8141_8_gram38.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram37_left = true :=
  Tree.checkToFrom_split_eq box8141_8_gram38_run box8141_8_gram38_left_eq box8141_8_gram38_right_eq box8141_8_gram39_checked box8141_8_gram40_checked

private def box8141_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram37_right.bind (run row8141Orientation.signs 15 0x82a7a29782a5a2957295876476b192407240b19790747491907140717031))).map Grid.toRows)
private def box8141_8_gram41_run0 : Option (Grid 12) := box8141_8_gram41_run0Rows.map Grid.ofRows
private theorem box8141_8_gram41_run0_eq : (box8141_8_gram37_right.bind (run row8141Orientation.signs 15 0x82a7a29782a5a2957295876476b192407240b19790747491907140717031)) = box8141_8_gram41_run0 := by decide +kernel

private theorem box8141_8_gram41_run : box8141_8_gram37_right.bind (run row8141Orientation.signs 15 0x82a7a29782a5a2957295876476b192407240b19790747491907140717031) = box8141_8_gram41_run0 :=
  box8141_8_gram41_run0_eq

def box8141_8_gram41 : Tree 12 := .close 15 0x82a7a29782a5a2957295876476b192407240b19790747491907140717031
private theorem box8141_8_gram41_checked : box8141_8_gram41.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram37_right = true :=
  Tree.checkToFrom_close_eq box8141_8_gram41_run (by decide +kernel)

def box8141_8_gram37 : Tree 12 := .split 0 0x0 1 7 (34312101747915) box8141_8_gram38 box8141_8_gram41
private theorem box8141_8_gram37_checked : box8141_8_gram37.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram36_left = true :=
  Tree.checkToFrom_split_eq box8141_8_gram37_run box8141_8_gram37_left_eq box8141_8_gram37_right_eq box8141_8_gram38_checked box8141_8_gram41_checked

private def box8141_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram36_right.bind (run row8141Orientation.signs 1 0x9031))).map Grid.toRows)
private def box8141_8_gram42_run0 : Option (Grid 12) := box8141_8_gram42_run0Rows.map Grid.ofRows
private theorem box8141_8_gram42_run0_eq : (box8141_8_gram36_right.bind (run row8141Orientation.signs 1 0x9031)) = box8141_8_gram42_run0 := by decide +kernel

private theorem box8141_8_gram42_run : box8141_8_gram36_right.bind (run row8141Orientation.signs 1 0x9031) = box8141_8_gram42_run0 :=
  box8141_8_gram42_run0_eq

def box8141_8_gram42 : Tree 12 := .close 1 0x9031
private theorem box8141_8_gram42_checked : box8141_8_gram42.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram36_right = true :=
  Tree.checkToFrom_close_eq box8141_8_gram42_run (by decide +kernel)

def box8141_8_gram36 : Tree 12 := .split 7 0x92a5a28582b6b276724040717031 1 9 (185331464752084) box8141_8_gram37 box8141_8_gram42
private theorem box8141_8_gram36_checked : box8141_8_gram36.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram35_left = true :=
  Tree.checkToFrom_split_eq box8141_8_gram36_run box8141_8_gram36_left_eq box8141_8_gram36_right_eq box8141_8_gram37_checked box8141_8_gram42_checked

private def box8141_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram35_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_8_gram43_run0 : Option (Grid 12) := box8141_8_gram43_run0Rows.map Grid.ofRows
private theorem box8141_8_gram43_run0_eq : (box8141_8_gram35_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_8_gram43_run0 := by decide +kernel

private theorem box8141_8_gram43_run : box8141_8_gram35_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_8_gram43_run0 :=
  box8141_8_gram43_run0_eq

def box8141_8_gram43 : Tree 12 := .close 1 0x9071
private theorem box8141_8_gram43_checked : box8141_8_gram43.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram35_right = true :=
  Tree.checkToFrom_close_eq box8141_8_gram43_run (by decide +kernel)

def box8141_8_gram35 : Tree 12 := .split 1 0x9041 1 7 (46393169097738) box8141_8_gram36 box8141_8_gram43
private theorem box8141_8_gram35_checked : box8141_8_gram35.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram19_right = true :=
  Tree.checkToFrom_split_eq box8141_8_gram35_run box8141_8_gram35_left_eq box8141_8_gram35_right_eq box8141_8_gram36_checked box8141_8_gram43_checked

def box8141_8_gram19 : Tree 12 := .split 8 0x76b996b7321076b996b7214076b996b7 1 9 (163550123203260) box8141_8_gram20 box8141_8_gram35
private theorem box8141_8_gram19_checked : box8141_8_gram19.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram18_left = true :=
  Tree.checkToFrom_split_eq box8141_8_gram19_run box8141_8_gram19_left_eq box8141_8_gram19_right_eq box8141_8_gram20_checked box8141_8_gram35_checked

private def box8141_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram18_right.bind (run row8141Orientation.signs 4 0x3210214091748174))).map Grid.toRows)
private def box8141_8_gram44_run0 : Option (Grid 12) := box8141_8_gram44_run0Rows.map Grid.ofRows
private theorem box8141_8_gram44_run0_eq : (box8141_8_gram18_right.bind (run row8141Orientation.signs 4 0x3210214091748174)) = box8141_8_gram44_run0 := by decide +kernel

private theorem box8141_8_gram44_run : box8141_8_gram18_right.bind (run row8141Orientation.signs 4 0x3210214091748174) = box8141_8_gram44_run0 :=
  box8141_8_gram44_run0_eq

private def box8141_8_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_8_gram44_run0 0 0 1 7 (102236554678440) false).map Grid.toRows)
private def box8141_8_gram44_left : Option (Grid 12) := box8141_8_gram44_leftRows.map Grid.ofRows
private theorem box8141_8_gram44_left_eq : splitChild? row8141Orientation.signs box8141_8_gram44_run0 0 0 1 7 (102236554678440) false = box8141_8_gram44_left := by decide +kernel

private def box8141_8_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_8_gram44_run0 0 0 1 7 (102236554678440) true).map Grid.toRows)
private def box8141_8_gram44_right : Option (Grid 12) := box8141_8_gram44_rightRows.map Grid.ofRows
private theorem box8141_8_gram44_right_eq : splitChild? row8141Orientation.signs box8141_8_gram44_run0 0 0 1 7 (102236554678440) true = box8141_8_gram44_right := by decide +kernel

private def box8141_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram44_left.bind (run row8141Orientation.signs 26 0x82b6b261217072b6b2a5a28582b6b261217072b6b2a5a28582b6b261217072b6b2a5a28582b6b2767240b1977243437140717031))).map Grid.toRows)
private def box8141_8_gram45_run0 : Option (Grid 12) := box8141_8_gram45_run0Rows.map Grid.ofRows
private theorem box8141_8_gram45_run0_eq : (box8141_8_gram44_left.bind (run row8141Orientation.signs 26 0x82b6b261217072b6b2a5a28582b6b261217072b6b2a5a28582b6b261217072b6b2a5a28582b6b2767240b1977243437140717031)) = box8141_8_gram45_run0 := by decide +kernel

private theorem box8141_8_gram45_run : box8141_8_gram44_left.bind (run row8141Orientation.signs 26 0x82b6b261217072b6b2a5a28582b6b261217072b6b2a5a28582b6b261217072b6b2a5a28582b6b2767240b1977243437140717031) = box8141_8_gram45_run0 :=
  box8141_8_gram45_run0_eq

private def box8141_8_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_8_gram45_run0 0 0 1 9 (143862500399915) false).map Grid.toRows)
private def box8141_8_gram45_left : Option (Grid 12) := box8141_8_gram45_leftRows.map Grid.ofRows
private theorem box8141_8_gram45_left_eq : splitChild? row8141Orientation.signs box8141_8_gram45_run0 0 0 1 9 (143862500399915) false = box8141_8_gram45_left := by decide +kernel

private def box8141_8_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_8_gram45_run0 0 0 1 9 (143862500399915) true).map Grid.toRows)
private def box8141_8_gram45_right : Option (Grid 12) := box8141_8_gram45_rightRows.map Grid.ofRows
private theorem box8141_8_gram45_right_eq : splitChild? row8141Orientation.signs box8141_8_gram45_run0 0 0 1 9 (143862500399915) true = box8141_8_gram45_right := by decide +kernel

private def box8141_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram45_left.bind (run row8141Orientation.signs 32 0x82b676b1b194b261b421217072b6b2a5a285b19482b6b261b421217072b6b2a5a285b19482b6b261b421217072b6b2a5a28582b6b261217072b6b2a5a28582b6b2612170b19872b6b2a5a285))).map Grid.toRows)
private def box8141_8_gram46_run0 : Option (Grid 12) := box8141_8_gram46_run0Rows.map Grid.ofRows
private theorem box8141_8_gram46_run0_eq : (box8141_8_gram45_left.bind (run row8141Orientation.signs 32 0x82b676b1b194b261b421217072b6b2a5a285b19482b6b261b421217072b6b2a5a285b19482b6b261b421217072b6b2a5a28582b6b261217072b6b2a5a28582b6b2612170b19872b6b2a5a285)) = box8141_8_gram46_run0 := by decide +kernel

private def box8141_8_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram46_run0.bind (run row8141Orientation.signs 6 0x82b676b1b194b261b4212170))).map Grid.toRows)
private def box8141_8_gram46_run32 : Option (Grid 12) := box8141_8_gram46_run32Rows.map Grid.ofRows
private theorem box8141_8_gram46_run32_eq : (box8141_8_gram46_run0.bind (run row8141Orientation.signs 6 0x82b676b1b194b261b4212170)) = box8141_8_gram46_run32 := by decide +kernel

private theorem box8141_8_gram46_run : box8141_8_gram45_left.bind (run row8141Orientation.signs 38 0x82b676b1b194b261b421217072b6b2a5a285b19482b6b261b421217072b6b2a5a285b19482b6b261b421217072b6b2a5a28582b6b261217072b6b2a5a28582b6b2612170b19872b6b2a5a285) = box8141_8_gram46_run32 :=
  run_from_eq row8141Orientation.signs 32 6 0x82b676b1b194b261b421217072b6b2a5a285b19482b6b261b421217072b6b2a5a285b19482b6b261b421217072b6b2a5a28582b6b261217072b6b2a5a28582b6b2612170b19872b6b2a5a285 box8141_8_gram46_run0_eq (box8141_8_gram46_run32_eq)

private def box8141_8_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_8_gram46_run32 0 0 1 7 (88902301298382) false).map Grid.toRows)
private def box8141_8_gram46_left : Option (Grid 12) := box8141_8_gram46_leftRows.map Grid.ofRows
private theorem box8141_8_gram46_left_eq : splitChild? row8141Orientation.signs box8141_8_gram46_run32 0 0 1 7 (88902301298382) false = box8141_8_gram46_left := by decide +kernel

private def box8141_8_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_8_gram46_run32 0 0 1 7 (88902301298382) true).map Grid.toRows)
private def box8141_8_gram46_right : Option (Grid 12) := box8141_8_gram46_rightRows.map Grid.ofRows
private theorem box8141_8_gram46_right_eq : splitChild? row8141Orientation.signs box8141_8_gram46_run32 0 0 1 7 (88902301298382) true = box8141_8_gram46_right := by decide +kernel

private def box8141_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram46_left.bind (run row8141Orientation.signs 21 0x712072b621b6b2a5a295a285b17392418241b37021707240b09772b6b2a5a285b0629071607140717031))).map Grid.toRows)
private def box8141_8_gram47_run0 : Option (Grid 12) := box8141_8_gram47_run0Rows.map Grid.ofRows
private theorem box8141_8_gram47_run0_eq : (box8141_8_gram46_left.bind (run row8141Orientation.signs 21 0x712072b621b6b2a5a295a285b17392418241b37021707240b09772b6b2a5a285b0629071607140717031)) = box8141_8_gram47_run0 := by decide +kernel

private theorem box8141_8_gram47_run : box8141_8_gram46_left.bind (run row8141Orientation.signs 21 0x712072b621b6b2a5a295a285b17392418241b37021707240b09772b6b2a5a285b0629071607140717031) = box8141_8_gram47_run0 :=
  box8141_8_gram47_run0_eq

def box8141_8_gram47 : Tree 12 := .close 21 0x712072b621b6b2a5a295a285b17392418241b37021707240b09772b6b2a5a285b0629071607140717031
private theorem box8141_8_gram47_checked : box8141_8_gram47.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram46_left = true :=
  Tree.checkToFrom_close_eq box8141_8_gram47_run (by decide +kernel)

private def box8141_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram46_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_8_gram48_run0 : Option (Grid 12) := box8141_8_gram48_run0Rows.map Grid.ofRows
private theorem box8141_8_gram48_run0_eq : (box8141_8_gram46_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_8_gram48_run0 := by decide +kernel

private theorem box8141_8_gram48_run : box8141_8_gram46_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_8_gram48_run0 :=
  box8141_8_gram48_run0_eq

def box8141_8_gram48 : Tree 12 := .close 1 0x9071
private theorem box8141_8_gram48_checked : box8141_8_gram48.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram46_right = true :=
  Tree.checkToFrom_close_eq box8141_8_gram48_run (by decide +kernel)

def box8141_8_gram46 : Tree 12 := .split 38 0x82b676b1b194b261b421217072b6b2a5a285b19482b6b261b421217072b6b2a5a285b19482b6b261b421217072b6b2a5a28582b6b261217072b6b2a5a28582b6b2612170b19872b6b2a5a285 1 7 (88902301298382) box8141_8_gram47 box8141_8_gram48
private theorem box8141_8_gram46_checked : box8141_8_gram46.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram45_left = true :=
  Tree.checkToFrom_split_eq box8141_8_gram46_run box8141_8_gram46_left_eq box8141_8_gram46_right_eq box8141_8_gram47_checked box8141_8_gram48_checked

private def box8141_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram45_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_8_gram49_run0 : Option (Grid 12) := box8141_8_gram49_run0Rows.map Grid.ofRows
private theorem box8141_8_gram49_run0_eq : (box8141_8_gram45_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_8_gram49_run0 := by decide +kernel

private theorem box8141_8_gram49_run : box8141_8_gram45_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_8_gram49_run0 :=
  box8141_8_gram49_run0_eq

def box8141_8_gram49 : Tree 12 := .close 1 0x9071
private theorem box8141_8_gram49_checked : box8141_8_gram49.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram45_right = true :=
  Tree.checkToFrom_close_eq box8141_8_gram49_run (by decide +kernel)

def box8141_8_gram45 : Tree 12 := .split 26 0x82b6b261217072b6b2a5a28582b6b261217072b6b2a5a28582b6b261217072b6b2a5a28582b6b2767240b1977243437140717031 1 9 (143862500399915) box8141_8_gram46 box8141_8_gram49
private theorem box8141_8_gram45_checked : box8141_8_gram45.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram44_left = true :=
  Tree.checkToFrom_split_eq box8141_8_gram45_run box8141_8_gram45_left_eq box8141_8_gram45_right_eq box8141_8_gram46_checked box8141_8_gram49_checked

private def box8141_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_8_gram44_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_8_gram50_run0 : Option (Grid 12) := box8141_8_gram50_run0Rows.map Grid.ofRows
private theorem box8141_8_gram50_run0_eq : (box8141_8_gram44_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_8_gram50_run0 := by decide +kernel

private theorem box8141_8_gram50_run : box8141_8_gram44_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_8_gram50_run0 :=
  box8141_8_gram50_run0_eq

def box8141_8_gram50 : Tree 12 := .close 1 0x9071
private theorem box8141_8_gram50_checked : box8141_8_gram50.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram44_right = true :=
  Tree.checkToFrom_close_eq box8141_8_gram50_run (by decide +kernel)

def box8141_8_gram44 : Tree 12 := .split 4 0x3210214091748174 1 7 (102236554678440) box8141_8_gram45 box8141_8_gram50
private theorem box8141_8_gram44_checked : box8141_8_gram44.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram18_right = true :=
  Tree.checkToFrom_split_eq box8141_8_gram44_run box8141_8_gram44_left_eq box8141_8_gram44_right_eq box8141_8_gram45_checked box8141_8_gram50_checked

def box8141_8_gram18 : Tree 12 := .split 7 0x76b996b776b996b776b996b776b9 1 7 (75568047918324) box8141_8_gram19 box8141_8_gram44
theorem box8141_8_gram18_checked : box8141_8_gram18.checkToFrom row8141Orientation.signs (fun _ => false) box8141_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box8141_8_gram18_run box8141_8_gram18_left_eq box8141_8_gram18_right_eq box8141_8_gram19_checked box8141_8_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
