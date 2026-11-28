module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box14.Bounds

/-! # Gram checks for row 19941 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_14_gram70_run : box19941_14_gram10_right.bind (run row19941Orientation.signs 0 0x0) = box19941_14_gram10_right :=
  run_from_zero row19941Orientation.signs 0 box19941_14_gram10_right

private def box19941_14_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram10_right 0 0 1 11 (44323107843746) false).map Grid.toRows)
private def box19941_14_gram70_left : Option (Grid 12) := box19941_14_gram70_leftRows.map Grid.ofRows
private theorem box19941_14_gram70_left_eq : splitChild? row19941Orientation.signs box19941_14_gram10_right 0 0 1 11 (44323107843746) false = box19941_14_gram70_left := by decide +kernel

private def box19941_14_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram10_right 0 0 1 11 (44323107843746) true).map Grid.toRows)
private def box19941_14_gram70_right : Option (Grid 12) := box19941_14_gram70_rightRows.map Grid.ofRows
private theorem box19941_14_gram70_right_eq : splitChild? row19941Orientation.signs box19941_14_gram10_right 0 0 1 11 (44323107843746) true = box19941_14_gram70_right := by decide +kernel

private def box19941_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram70_left.bind (run row19941Orientation.signs 3 0xa1b4b251b731))).map Grid.toRows)
private def box19941_14_gram71_run0 : Option (Grid 12) := box19941_14_gram71_run0Rows.map Grid.ofRows
private theorem box19941_14_gram71_run0_eq : (box19941_14_gram70_left.bind (run row19941Orientation.signs 3 0xa1b4b251b731)) = box19941_14_gram71_run0 := by decide +kernel

private theorem box19941_14_gram71_run : box19941_14_gram70_left.bind (run row19941Orientation.signs 3 0xa1b4b251b731) = box19941_14_gram71_run0 :=
  box19941_14_gram71_run0_eq

private def box19941_14_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram71_run0 0 0 3 11 (-137029133327611) false).map Grid.toRows)
private def box19941_14_gram71_left : Option (Grid 12) := box19941_14_gram71_leftRows.map Grid.ofRows
private theorem box19941_14_gram71_left_eq : splitChild? row19941Orientation.signs box19941_14_gram71_run0 0 0 3 11 (-137029133327611) false = box19941_14_gram71_left := by decide +kernel

private def box19941_14_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram71_run0 0 0 3 11 (-137029133327611) true).map Grid.toRows)
private def box19941_14_gram71_right : Option (Grid 12) := box19941_14_gram71_rightRows.map Grid.ofRows
private theorem box19941_14_gram71_right_eq : splitChild? row19941Orientation.signs box19941_14_gram71_run0 0 0 3 11 (-137029133327611) true = box19941_14_gram71_right := by decide +kernel

private def box19941_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram71_left.bind (run row19941Orientation.signs 6 0xa7b1b7a1b74174ba71bab731))).map Grid.toRows)
private def box19941_14_gram72_run0 : Option (Grid 12) := box19941_14_gram72_run0Rows.map Grid.ofRows
private theorem box19941_14_gram72_run0_eq : (box19941_14_gram71_left.bind (run row19941Orientation.signs 6 0xa7b1b7a1b74174ba71bab731)) = box19941_14_gram72_run0 := by decide +kernel

private theorem box19941_14_gram72_run : box19941_14_gram71_left.bind (run row19941Orientation.signs 6 0xa7b1b7a1b74174ba71bab731) = box19941_14_gram72_run0 :=
  box19941_14_gram72_run0_eq

def box19941_14_gram72 : Tree 12 := .close 6 0xa7b1b7a1b74174ba71bab731
private theorem box19941_14_gram72_checked : box19941_14_gram72.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram71_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram72_run (by decide +kernel)

private theorem box19941_14_gram73_run : box19941_14_gram71_right.bind (run row19941Orientation.signs 0 0x0) = box19941_14_gram71_right :=
  run_from_zero row19941Orientation.signs 0 box19941_14_gram71_right

private def box19941_14_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram71_right 0 0 4 11 (90676120585678) false).map Grid.toRows)
private def box19941_14_gram73_left : Option (Grid 12) := box19941_14_gram73_leftRows.map Grid.ofRows
private theorem box19941_14_gram73_left_eq : splitChild? row19941Orientation.signs box19941_14_gram71_right 0 0 4 11 (90676120585678) false = box19941_14_gram73_left := by decide +kernel

private def box19941_14_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram71_right 0 0 4 11 (90676120585678) true).map Grid.toRows)
private def box19941_14_gram73_right : Option (Grid 12) := box19941_14_gram73_rightRows.map Grid.ofRows
private theorem box19941_14_gram73_right_eq : splitChild? row19941Orientation.signs box19941_14_gram71_right 0 0 4 11 (90676120585678) true = box19941_14_gram73_right := by decide +kernel

private def box19941_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram73_left.bind (run row19941Orientation.signs 5 0xb05243b7b7a1a1b474b1))).map Grid.toRows)
private def box19941_14_gram74_run0 : Option (Grid 12) := box19941_14_gram74_run0Rows.map Grid.ofRows
private theorem box19941_14_gram74_run0_eq : (box19941_14_gram73_left.bind (run row19941Orientation.signs 5 0xb05243b7b7a1a1b474b1)) = box19941_14_gram74_run0 := by decide +kernel

private theorem box19941_14_gram74_run : box19941_14_gram73_left.bind (run row19941Orientation.signs 5 0xb05243b7b7a1a1b474b1) = box19941_14_gram74_run0 :=
  box19941_14_gram74_run0_eq

private def box19941_14_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram74_run0 0 0 1 11 (32734854658263) false).map Grid.toRows)
private def box19941_14_gram74_left : Option (Grid 12) := box19941_14_gram74_leftRows.map Grid.ofRows
private theorem box19941_14_gram74_left_eq : splitChild? row19941Orientation.signs box19941_14_gram74_run0 0 0 1 11 (32734854658263) false = box19941_14_gram74_left := by decide +kernel

private def box19941_14_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram74_run0 0 0 1 11 (32734854658263) true).map Grid.toRows)
private def box19941_14_gram74_right : Option (Grid 12) := box19941_14_gram74_rightRows.map Grid.ofRows
private theorem box19941_14_gram74_right_eq : splitChild? row19941Orientation.signs box19941_14_gram74_run0 0 0 1 11 (32734854658263) true = box19941_14_gram74_right := by decide +kernel

private def box19941_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram74_left.bind (run row19941Orientation.signs 15 0x617571b3b052b7a16571b21075ba71b3b652b052a5b1b7a1a1b4b251b031))).map Grid.toRows)
private def box19941_14_gram75_run0 : Option (Grid 12) := box19941_14_gram75_run0Rows.map Grid.ofRows
private theorem box19941_14_gram75_run0_eq : (box19941_14_gram74_left.bind (run row19941Orientation.signs 15 0x617571b3b052b7a16571b21075ba71b3b652b052a5b1b7a1a1b4b251b031)) = box19941_14_gram75_run0 := by decide +kernel

private theorem box19941_14_gram75_run : box19941_14_gram74_left.bind (run row19941Orientation.signs 15 0x617571b3b052b7a16571b21075ba71b3b652b052a5b1b7a1a1b4b251b031) = box19941_14_gram75_run0 :=
  box19941_14_gram75_run0_eq

private def box19941_14_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram75_run0 0 0 3 11 (-125440880142128) false).map Grid.toRows)
private def box19941_14_gram75_left : Option (Grid 12) := box19941_14_gram75_leftRows.map Grid.ofRows
private theorem box19941_14_gram75_left_eq : splitChild? row19941Orientation.signs box19941_14_gram75_run0 0 0 3 11 (-125440880142128) false = box19941_14_gram75_left := by decide +kernel

private def box19941_14_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram75_run0 0 0 3 11 (-125440880142128) true).map Grid.toRows)
private def box19941_14_gram75_right : Option (Grid 12) := box19941_14_gram75_rightRows.map Grid.ofRows
private theorem box19941_14_gram75_right_eq : splitChild? row19941Orientation.signs box19941_14_gram75_run0 0 0 3 11 (-125440880142128) true = box19941_14_gram75_right := by decide +kernel

private def box19941_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram75_left.bind (run row19941Orientation.signs 32 0x649884b784968675869487b3653274b1b7a16430321075ba649885b784b78675637587b371b360526532a5b174b163b160b140b1b7a1b671507161b021b075ba74ba85b7a1b7617587b371b3b07343b170b1b671b731b031))).map Grid.toRows)
private def box19941_14_gram76_run0 : Option (Grid 12) := box19941_14_gram76_run0Rows.map Grid.ofRows
private theorem box19941_14_gram76_run0_eq : (box19941_14_gram75_left.bind (run row19941Orientation.signs 32 0x649884b784968675869487b3653274b1b7a16430321075ba649885b784b78675637587b371b360526532a5b174b163b160b140b1b7a1b671507161b021b075ba74ba85b7a1b7617587b371b3b07343b170b1b671b731b031)) = box19941_14_gram76_run0 := by decide +kernel

private def box19941_14_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram76_run0.bind (run row19941Orientation.signs 12 0x649884b784968675869487b3653274b1b7a16430321075ba))).map Grid.toRows)
private def box19941_14_gram76_run32 : Option (Grid 12) := box19941_14_gram76_run32Rows.map Grid.ofRows
private theorem box19941_14_gram76_run32_eq : (box19941_14_gram76_run0.bind (run row19941Orientation.signs 12 0x649884b784968675869487b3653274b1b7a16430321075ba)) = box19941_14_gram76_run32 := by decide +kernel

private theorem box19941_14_gram76_run : box19941_14_gram75_left.bind (run row19941Orientation.signs 44 0x649884b784968675869487b3653274b1b7a16430321075ba649885b784b78675637587b371b360526532a5b174b163b160b140b1b7a1b671507161b021b075ba74ba85b7a1b7617587b371b3b07343b170b1b671b731b031) = box19941_14_gram76_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0x649884b784968675869487b3653274b1b7a16430321075ba649885b784b78675637587b371b360526532a5b174b163b160b140b1b7a1b671507161b021b075ba74ba85b7a1b7617587b371b3b07343b170b1b671b731b031 box19941_14_gram76_run0_eq (box19941_14_gram76_run32_eq)

def box19941_14_gram76 : Tree 12 := .close 44 0x649884b784968675869487b3653274b1b7a16430321075ba649885b784b78675637587b371b360526532a5b174b163b160b140b1b7a1b671507161b021b075ba74ba85b7a1b7617587b371b3b07343b170b1b671b731b031
private theorem box19941_14_gram76_checked : box19941_14_gram76.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram75_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram76_run (by decide +kernel)

private def box19941_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram75_right.bind (run row19941Orientation.signs 19 0x52b3b253536232102153536221b0321021535362b05221b03210b253b052653221b0b210b031))).map Grid.toRows)
private def box19941_14_gram77_run0 : Option (Grid 12) := box19941_14_gram77_run0Rows.map Grid.ofRows
private theorem box19941_14_gram77_run0_eq : (box19941_14_gram75_right.bind (run row19941Orientation.signs 19 0x52b3b253536232102153536221b0321021535362b05221b03210b253b052653221b0b210b031)) = box19941_14_gram77_run0 := by decide +kernel

private theorem box19941_14_gram77_run : box19941_14_gram75_right.bind (run row19941Orientation.signs 19 0x52b3b253536232102153536221b0321021535362b05221b03210b253b052653221b0b210b031) = box19941_14_gram77_run0 :=
  box19941_14_gram77_run0_eq

def box19941_14_gram77 : Tree 12 := .close 19 0x52b3b253536232102153536221b0321021535362b05221b03210b253b052653221b0b210b031
private theorem box19941_14_gram77_checked : box19941_14_gram77.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram75_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram77_run (by decide +kernel)

def box19941_14_gram75 : Tree 12 := .split 15 0x617571b3b052b7a16571b21075ba71b3b652b052a5b1b7a1a1b4b251b031 3 11 (-125440880142128) box19941_14_gram76 box19941_14_gram77
private theorem box19941_14_gram75_checked : box19941_14_gram75.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram74_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram75_run box19941_14_gram75_left_eq box19941_14_gram75_right_eq box19941_14_gram76_checked box19941_14_gram77_checked

private def box19941_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram74_right.bind (run row19941Orientation.signs 13 0xb751753175ba71b571b3b7a1a57175baa1b471b3a5b1b7a1b731))).map Grid.toRows)
private def box19941_14_gram78_run0 : Option (Grid 12) := box19941_14_gram78_run0Rows.map Grid.ofRows
private theorem box19941_14_gram78_run0_eq : (box19941_14_gram74_right.bind (run row19941Orientation.signs 13 0xb751753175ba71b571b3b7a1a57175baa1b471b3a5b1b7a1b731)) = box19941_14_gram78_run0 := by decide +kernel

private theorem box19941_14_gram78_run : box19941_14_gram74_right.bind (run row19941Orientation.signs 13 0xb751753175ba71b571b3b7a1a57175baa1b471b3a5b1b7a1b731) = box19941_14_gram78_run0 :=
  box19941_14_gram78_run0_eq

def box19941_14_gram78 : Tree 12 := .close 13 0xb751753175ba71b571b3b7a1a57175baa1b471b3a5b1b7a1b731
private theorem box19941_14_gram78_checked : box19941_14_gram78.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram74_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram78_run (by decide +kernel)

def box19941_14_gram74 : Tree 12 := .split 5 0xb05243b7b7a1a1b474b1 1 11 (32734854658263) box19941_14_gram75 box19941_14_gram78
private theorem box19941_14_gram74_checked : box19941_14_gram74.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram73_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram74_run box19941_14_gram74_left_eq box19941_14_gram74_right_eq box19941_14_gram75_checked box19941_14_gram78_checked

private def box19941_14_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram73_right.bind (run row19941Orientation.signs 7 0x657143b771b374b1b7a174baa1b4))).map Grid.toRows)
private def box19941_14_gram79_run0 : Option (Grid 12) := box19941_14_gram79_run0Rows.map Grid.ofRows
private theorem box19941_14_gram79_run0_eq : (box19941_14_gram73_right.bind (run row19941Orientation.signs 7 0x657143b771b374b1b7a174baa1b4)) = box19941_14_gram79_run0 := by decide +kernel

private theorem box19941_14_gram79_run : box19941_14_gram73_right.bind (run row19941Orientation.signs 7 0x657143b771b374b1b7a174baa1b4) = box19941_14_gram79_run0 :=
  box19941_14_gram79_run0_eq

private def box19941_14_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram79_run0 0 0 1 11 (32734854658263) false).map Grid.toRows)
private def box19941_14_gram79_left : Option (Grid 12) := box19941_14_gram79_leftRows.map Grid.ofRows
private theorem box19941_14_gram79_left_eq : splitChild? row19941Orientation.signs box19941_14_gram79_run0 0 0 1 11 (32734854658263) false = box19941_14_gram79_left := by decide +kernel

private def box19941_14_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram79_run0 0 0 1 11 (32734854658263) true).map Grid.toRows)
private def box19941_14_gram79_right : Option (Grid 12) := box19941_14_gram79_rightRows.map Grid.ofRows
private theorem box19941_14_gram79_right_eq : splitChild? row19941Orientation.signs box19941_14_gram79_run0 0 0 1 11 (32734854658263) true = box19941_14_gram79_right := by decide +kernel

private def box19941_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram79_left.bind (run row19941Orientation.signs 32 0x6375425361526052653250413240213063756175653240b132406375b0734253653270b140b16375b052653274b1b21075ba85b7637575b487b371b3b073a5b174b170b1b7a175ba74baa1b491b4b052653254b143b1b731))).map Grid.toRows)
private def box19941_14_gram80_run0 : Option (Grid 12) := box19941_14_gram80_run0Rows.map Grid.ofRows
private theorem box19941_14_gram80_run0_eq : (box19941_14_gram79_left.bind (run row19941Orientation.signs 32 0x6375425361526052653250413240213063756175653240b132406375b0734253653270b140b16375b052653274b1b21075ba85b7637575b487b371b3b073a5b174b170b1b7a175ba74baa1b491b4b052653254b143b1b731)) = box19941_14_gram80_run0 := by decide +kernel

private def box19941_14_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram80_run0.bind (run row19941Orientation.signs 12 0x6375425361526052653250413240213063756175653240b1))).map Grid.toRows)
private def box19941_14_gram80_run32 : Option (Grid 12) := box19941_14_gram80_run32Rows.map Grid.ofRows
private theorem box19941_14_gram80_run32_eq : (box19941_14_gram80_run0.bind (run row19941Orientation.signs 12 0x6375425361526052653250413240213063756175653240b1)) = box19941_14_gram80_run32 := by decide +kernel

private theorem box19941_14_gram80_run : box19941_14_gram79_left.bind (run row19941Orientation.signs 44 0x6375425361526052653250413240213063756175653240b132406375b0734253653270b140b16375b052653274b1b21075ba85b7637575b487b371b3b073a5b174b170b1b7a175ba74baa1b491b4b052653254b143b1b731) = box19941_14_gram80_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0x6375425361526052653250413240213063756175653240b132406375b0734253653270b140b16375b052653274b1b21075ba85b7637575b487b371b3b073a5b174b170b1b7a175ba74baa1b491b4b052653254b143b1b731 box19941_14_gram80_run0_eq (box19941_14_gram80_run32_eq)

private def box19941_14_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram80_run32 0 0 3 11 (-125440880142128) false).map Grid.toRows)
private def box19941_14_gram80_left : Option (Grid 12) := box19941_14_gram80_leftRows.map Grid.ofRows
private theorem box19941_14_gram80_left_eq : splitChild? row19941Orientation.signs box19941_14_gram80_run32 0 0 3 11 (-125440880142128) false = box19941_14_gram80_left := by decide +kernel

private def box19941_14_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram80_run32 0 0 3 11 (-125440880142128) true).map Grid.toRows)
private def box19941_14_gram80_right : Option (Grid 12) := box19941_14_gram80_rightRows.map Grid.ofRows
private theorem box19941_14_gram80_right_eq : splitChild? row19941Orientation.signs box19941_14_gram80_run32 0 0 3 11 (-125440880142128) true = box19941_14_gram80_right := by decide +kernel

private def box19941_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram80_left.bind (run row19941Orientation.signs 5 0xb1a7a1b471b3b173b731))).map Grid.toRows)
private def box19941_14_gram81_run0 : Option (Grid 12) := box19941_14_gram81_run0Rows.map Grid.ofRows
private theorem box19941_14_gram81_run0_eq : (box19941_14_gram80_left.bind (run row19941Orientation.signs 5 0xb1a7a1b471b3b173b731)) = box19941_14_gram81_run0 := by decide +kernel

private theorem box19941_14_gram81_run : box19941_14_gram80_left.bind (run row19941Orientation.signs 5 0xb1a7a1b471b3b173b731) = box19941_14_gram81_run0 :=
  box19941_14_gram81_run0_eq

def box19941_14_gram81 : Tree 12 := .close 5 0xb1a7a1b471b3b173b731
private theorem box19941_14_gram81_checked : box19941_14_gram81.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram80_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram81_run (by decide +kernel)

private def box19941_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram80_right.bind (run row19941Orientation.signs 32 0x9164615454636453615365436152653221b063403240649891a68496867561758694a974976487b384b371b342536152653243b140b1a671b031324064302130))).map Grid.toRows)
private def box19941_14_gram82_run0 : Option (Grid 12) := box19941_14_gram82_run0Rows.map Grid.ofRows
private theorem box19941_14_gram82_run0_eq : (box19941_14_gram80_right.bind (run row19941Orientation.signs 32 0x9164615454636453615365436152653221b063403240649891a68496867561758694a974976487b384b371b342536152653243b140b1a671b031324064302130)) = box19941_14_gram82_run0 := by decide +kernel

private theorem box19941_14_gram82_run : box19941_14_gram80_right.bind (run row19941Orientation.signs 32 0x9164615454636453615365436152653221b063403240649891a68496867561758694a974976487b384b371b342536152653243b140b1a671b031324064302130) = box19941_14_gram82_run0 :=
  box19941_14_gram82_run0_eq

def box19941_14_gram82 : Tree 12 := .close 32 0x9164615454636453615365436152653221b063403240649891a68496867561758694a974976487b384b371b342536152653243b140b1a671b031324064302130
private theorem box19941_14_gram82_checked : box19941_14_gram82.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram80_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram82_run (by decide +kernel)

def box19941_14_gram80 : Tree 12 := .split 44 0x6375425361526052653250413240213063756175653240b132406375b0734253653270b140b16375b052653274b1b21075ba85b7637575b487b371b3b073a5b174b170b1b7a175ba74baa1b491b4b052653254b143b1b731 3 11 (-125440880142128) box19941_14_gram81 box19941_14_gram82
private theorem box19941_14_gram80_checked : box19941_14_gram80.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram79_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram80_run box19941_14_gram80_left_eq box19941_14_gram80_right_eq box19941_14_gram81_checked box19941_14_gram82_checked

private def box19941_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram79_right.bind (run row19941Orientation.signs 4 0x71b575b471b354b1))).map Grid.toRows)
private def box19941_14_gram83_run0 : Option (Grid 12) := box19941_14_gram83_run0Rows.map Grid.ofRows
private theorem box19941_14_gram83_run0_eq : (box19941_14_gram79_right.bind (run row19941Orientation.signs 4 0x71b575b471b354b1)) = box19941_14_gram83_run0 := by decide +kernel

private theorem box19941_14_gram83_run : box19941_14_gram79_right.bind (run row19941Orientation.signs 4 0x71b575b471b354b1) = box19941_14_gram83_run0 :=
  box19941_14_gram83_run0_eq

def box19941_14_gram83 : Tree 12 := .close 4 0x71b575b471b354b1
private theorem box19941_14_gram83_checked : box19941_14_gram83.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram79_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram83_run (by decide +kernel)

def box19941_14_gram79 : Tree 12 := .split 7 0x657143b771b374b1b7a174baa1b4 1 11 (32734854658263) box19941_14_gram80 box19941_14_gram83
private theorem box19941_14_gram79_checked : box19941_14_gram79.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram73_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram79_run box19941_14_gram79_left_eq box19941_14_gram79_right_eq box19941_14_gram80_checked box19941_14_gram83_checked

def box19941_14_gram73 : Tree 12 := .split 0 0x0 4 11 (90676120585678) box19941_14_gram74 box19941_14_gram79
private theorem box19941_14_gram73_checked : box19941_14_gram73.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram71_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram73_run box19941_14_gram73_left_eq box19941_14_gram73_right_eq box19941_14_gram74_checked box19941_14_gram79_checked

def box19941_14_gram71 : Tree 12 := .split 3 0xa1b4b251b731 3 11 (-137029133327611) box19941_14_gram72 box19941_14_gram73
private theorem box19941_14_gram71_checked : box19941_14_gram71.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram70_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram71_run box19941_14_gram71_left_eq box19941_14_gram71_right_eq box19941_14_gram72_checked box19941_14_gram73_checked

private def box19941_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram70_right.bind (run row19941Orientation.signs 2 0x74bab731))).map Grid.toRows)
private def box19941_14_gram84_run0 : Option (Grid 12) := box19941_14_gram84_run0Rows.map Grid.ofRows
private theorem box19941_14_gram84_run0_eq : (box19941_14_gram70_right.bind (run row19941Orientation.signs 2 0x74bab731)) = box19941_14_gram84_run0 := by decide +kernel

private theorem box19941_14_gram84_run : box19941_14_gram70_right.bind (run row19941Orientation.signs 2 0x74bab731) = box19941_14_gram84_run0 :=
  box19941_14_gram84_run0_eq

private def box19941_14_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram84_run0 0 0 3 11 (-137029133327611) false).map Grid.toRows)
private def box19941_14_gram84_left : Option (Grid 12) := box19941_14_gram84_leftRows.map Grid.ofRows
private theorem box19941_14_gram84_left_eq : splitChild? row19941Orientation.signs box19941_14_gram84_run0 0 0 3 11 (-137029133327611) false = box19941_14_gram84_left := by decide +kernel

private def box19941_14_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram84_run0 0 0 3 11 (-137029133327611) true).map Grid.toRows)
private def box19941_14_gram84_right : Option (Grid 12) := box19941_14_gram84_rightRows.map Grid.ofRows
private theorem box19941_14_gram84_right_eq : splitChild? row19941Orientation.signs box19941_14_gram84_run0 0 0 3 11 (-137029133327611) true = box19941_14_gram84_right := by decide +kernel

private def box19941_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram84_left.bind (run row19941Orientation.signs 7 0xb7a474b1b471b74174ba74b1b731))).map Grid.toRows)
private def box19941_14_gram85_run0 : Option (Grid 12) := box19941_14_gram85_run0Rows.map Grid.ofRows
private theorem box19941_14_gram85_run0_eq : (box19941_14_gram84_left.bind (run row19941Orientation.signs 7 0xb7a474b1b471b74174ba74b1b731)) = box19941_14_gram85_run0 := by decide +kernel

private theorem box19941_14_gram85_run : box19941_14_gram84_left.bind (run row19941Orientation.signs 7 0xb7a474b1b471b74174ba74b1b731) = box19941_14_gram85_run0 :=
  box19941_14_gram85_run0_eq

def box19941_14_gram85 : Tree 12 := .close 7 0xb7a474b1b471b74174ba74b1b731
private theorem box19941_14_gram85_checked : box19941_14_gram85.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram84_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram85_run (by decide +kernel)

private theorem box19941_14_gram86_run : box19941_14_gram84_right.bind (run row19941Orientation.signs 0 0x0) = box19941_14_gram84_right :=
  run_from_zero row19941Orientation.signs 0 box19941_14_gram84_right

private def box19941_14_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram84_right 0 0 4 11 (90676120585678) false).map Grid.toRows)
private def box19941_14_gram86_left : Option (Grid 12) := box19941_14_gram86_leftRows.map Grid.ofRows
private theorem box19941_14_gram86_left_eq : splitChild? row19941Orientation.signs box19941_14_gram84_right 0 0 4 11 (90676120585678) false = box19941_14_gram86_left := by decide +kernel

private def box19941_14_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram84_right 0 0 4 11 (90676120585678) true).map Grid.toRows)
private def box19941_14_gram86_right : Option (Grid 12) := box19941_14_gram86_rightRows.map Grid.ofRows
private theorem box19941_14_gram86_right_eq : splitChild? row19941Orientation.signs box19941_14_gram84_right 0 0 4 11 (90676120585678) true = box19941_14_gram86_right := by decide +kernel

private def box19941_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram86_left.bind (run row19941Orientation.signs 9 0x71b575b471b4b7a171baa1b4b7a474b154b1))).map Grid.toRows)
private def box19941_14_gram87_run0 : Option (Grid 12) := box19941_14_gram87_run0Rows.map Grid.ofRows
private theorem box19941_14_gram87_run0_eq : (box19941_14_gram86_left.bind (run row19941Orientation.signs 9 0x71b575b471b4b7a171baa1b4b7a474b154b1)) = box19941_14_gram87_run0 := by decide +kernel

private theorem box19941_14_gram87_run : box19941_14_gram86_left.bind (run row19941Orientation.signs 9 0x71b575b471b4b7a171baa1b4b7a474b154b1) = box19941_14_gram87_run0 :=
  box19941_14_gram87_run0_eq

def box19941_14_gram87 : Tree 12 := .close 9 0x71b575b471b4b7a171baa1b4b7a474b154b1
private theorem box19941_14_gram87_checked : box19941_14_gram87.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram86_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram87_run (by decide +kernel)

private def box19941_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram86_right.bind (run row19941Orientation.signs 8 0xb741b73174ba71bab1a7a1b4b7a474b1))).map Grid.toRows)
private def box19941_14_gram88_run0 : Option (Grid 12) := box19941_14_gram88_run0Rows.map Grid.ofRows
private theorem box19941_14_gram88_run0_eq : (box19941_14_gram86_right.bind (run row19941Orientation.signs 8 0xb741b73174ba71bab1a7a1b4b7a474b1)) = box19941_14_gram88_run0 := by decide +kernel

private theorem box19941_14_gram88_run : box19941_14_gram86_right.bind (run row19941Orientation.signs 8 0xb741b73174ba71bab1a7a1b4b7a474b1) = box19941_14_gram88_run0 :=
  box19941_14_gram88_run0_eq

def box19941_14_gram88 : Tree 12 := .close 8 0xb741b73174ba71bab1a7a1b4b7a474b1
private theorem box19941_14_gram88_checked : box19941_14_gram88.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram86_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram88_run (by decide +kernel)

def box19941_14_gram86 : Tree 12 := .split 0 0x0 4 11 (90676120585678) box19941_14_gram87 box19941_14_gram88
private theorem box19941_14_gram86_checked : box19941_14_gram86.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram84_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram86_run box19941_14_gram86_left_eq box19941_14_gram86_right_eq box19941_14_gram87_checked box19941_14_gram88_checked

def box19941_14_gram84 : Tree 12 := .split 2 0x74bab731 3 11 (-137029133327611) box19941_14_gram85 box19941_14_gram86
private theorem box19941_14_gram84_checked : box19941_14_gram84.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram70_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram84_run box19941_14_gram84_left_eq box19941_14_gram84_right_eq box19941_14_gram85_checked box19941_14_gram86_checked

def box19941_14_gram70 : Tree 12 := .split 0 0x0 1 11 (44323107843746) box19941_14_gram71 box19941_14_gram84
theorem box19941_14_gram70_checked : box19941_14_gram70.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram70_run box19941_14_gram70_left_eq box19941_14_gram70_right_eq box19941_14_gram71_checked box19941_14_gram84_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
