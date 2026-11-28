module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box15.Bounds

/-! # Gram checks for row 19941 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_15_gram72_run : box19941_15_gram10_right.bind (run row19941Orientation.signs 0 0x0) = box19941_15_gram10_right :=
  run_from_zero row19941Orientation.signs 0 box19941_15_gram10_right

private def box19941_15_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram10_right 0 0 1 11 (44820424855727) false).map Grid.toRows)
private def box19941_15_gram72_left : Option (Grid 12) := box19941_15_gram72_leftRows.map Grid.ofRows
private theorem box19941_15_gram72_left_eq : splitChild? row19941Orientation.signs box19941_15_gram10_right 0 0 1 11 (44820424855727) false = box19941_15_gram72_left := by decide +kernel

private def box19941_15_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram10_right 0 0 1 11 (44820424855727) true).map Grid.toRows)
private def box19941_15_gram72_right : Option (Grid 12) := box19941_15_gram72_rightRows.map Grid.ofRows
private theorem box19941_15_gram72_right_eq : splitChild? row19941Orientation.signs box19941_15_gram10_right 0 0 1 11 (44820424855727) true = box19941_15_gram72_right := by decide +kernel

private def box19941_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram72_left.bind (run row19941Orientation.signs 2 0xa1b4b731))).map Grid.toRows)
private def box19941_15_gram73_run0 : Option (Grid 12) := box19941_15_gram73_run0Rows.map Grid.ofRows
private theorem box19941_15_gram73_run0_eq : (box19941_15_gram72_left.bind (run row19941Orientation.signs 2 0xa1b4b731)) = box19941_15_gram73_run0 := by decide +kernel

private theorem box19941_15_gram73_run : box19941_15_gram72_left.bind (run row19941Orientation.signs 2 0xa1b4b731) = box19941_15_gram73_run0 :=
  box19941_15_gram73_run0_eq

private def box19941_15_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram73_run0 0 0 3 11 (-137347822306155) false).map Grid.toRows)
private def box19941_15_gram73_left : Option (Grid 12) := box19941_15_gram73_leftRows.map Grid.ofRows
private theorem box19941_15_gram73_left_eq : splitChild? row19941Orientation.signs box19941_15_gram73_run0 0 0 3 11 (-137347822306155) false = box19941_15_gram73_left := by decide +kernel

private def box19941_15_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram73_run0 0 0 3 11 (-137347822306155) true).map Grid.toRows)
private def box19941_15_gram73_right : Option (Grid 12) := box19941_15_gram73_rightRows.map Grid.ofRows
private theorem box19941_15_gram73_right_eq : splitChild? row19941Orientation.signs box19941_15_gram73_run0 0 0 3 11 (-137347822306155) true = box19941_15_gram73_right := by decide +kernel

private def box19941_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram73_left.bind (run row19941Orientation.signs 7 0xb7a474b1b7a1b74174ba71bab731))).map Grid.toRows)
private def box19941_15_gram74_run0 : Option (Grid 12) := box19941_15_gram74_run0Rows.map Grid.ofRows
private theorem box19941_15_gram74_run0_eq : (box19941_15_gram73_left.bind (run row19941Orientation.signs 7 0xb7a474b1b7a1b74174ba71bab731)) = box19941_15_gram74_run0 := by decide +kernel

private theorem box19941_15_gram74_run : box19941_15_gram73_left.bind (run row19941Orientation.signs 7 0xb7a474b1b7a1b74174ba71bab731) = box19941_15_gram74_run0 :=
  box19941_15_gram74_run0_eq

def box19941_15_gram74 : Tree 12 := .close 7 0xb7a474b1b7a1b74174ba71bab731
private theorem box19941_15_gram74_checked : box19941_15_gram74.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram73_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram74_run (by decide +kernel)

private theorem box19941_15_gram75_run : box19941_15_gram73_right.bind (run row19941Orientation.signs 0 0x0) = box19941_15_gram73_right :=
  run_from_zero row19941Orientation.signs 0 box19941_15_gram73_right

private def box19941_15_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram73_right 0 0 4 11 (91084123580941) false).map Grid.toRows)
private def box19941_15_gram75_left : Option (Grid 12) := box19941_15_gram75_leftRows.map Grid.ofRows
private theorem box19941_15_gram75_left_eq : splitChild? row19941Orientation.signs box19941_15_gram73_right 0 0 4 11 (91084123580941) false = box19941_15_gram75_left := by decide +kernel

private def box19941_15_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram73_right 0 0 4 11 (91084123580941) true).map Grid.toRows)
private def box19941_15_gram75_right : Option (Grid 12) := box19941_15_gram75_rightRows.map Grid.ofRows
private theorem box19941_15_gram75_right_eq : splitChild? row19941Orientation.signs box19941_15_gram73_right 0 0 4 11 (91084123580941) true = box19941_15_gram75_right := by decide +kernel

private def box19941_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram75_left.bind (run row19941Orientation.signs 4 0x43b7b7a1a1b474b1))).map Grid.toRows)
private def box19941_15_gram76_run0 : Option (Grid 12) := box19941_15_gram76_run0Rows.map Grid.ofRows
private theorem box19941_15_gram76_run0_eq : (box19941_15_gram75_left.bind (run row19941Orientation.signs 4 0x43b7b7a1a1b474b1)) = box19941_15_gram76_run0 := by decide +kernel

private theorem box19941_15_gram76_run : box19941_15_gram75_left.bind (run row19941Orientation.signs 4 0x43b7b7a1a1b474b1) = box19941_15_gram76_run0 :=
  box19941_15_gram76_run0_eq

private def box19941_15_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram76_run0 0 0 1 11 (33254500174423) false).map Grid.toRows)
private def box19941_15_gram76_left : Option (Grid 12) := box19941_15_gram76_leftRows.map Grid.ofRows
private theorem box19941_15_gram76_left_eq : splitChild? row19941Orientation.signs box19941_15_gram76_run0 0 0 1 11 (33254500174423) false = box19941_15_gram76_left := by decide +kernel

private def box19941_15_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram76_run0 0 0 1 11 (33254500174423) true).map Grid.toRows)
private def box19941_15_gram76_right : Option (Grid 12) := box19941_15_gram76_rightRows.map Grid.ofRows
private theorem box19941_15_gram76_right_eq : splitChild? row19941Orientation.signs box19941_15_gram76_run0 0 0 1 11 (33254500174423) true = box19941_15_gram76_right := by decide +kernel

private def box19941_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram76_left.bind (run row19941Orientation.signs 9 0x75baa5b1b7a1a1b471b3b652b052b251b731))).map Grid.toRows)
private def box19941_15_gram77_run0 : Option (Grid 12) := box19941_15_gram77_run0Rows.map Grid.ofRows
private theorem box19941_15_gram77_run0_eq : (box19941_15_gram76_left.bind (run row19941Orientation.signs 9 0x75baa5b1b7a1a1b471b3b652b052b251b731)) = box19941_15_gram77_run0 := by decide +kernel

private theorem box19941_15_gram77_run : box19941_15_gram76_left.bind (run row19941Orientation.signs 9 0x75baa5b1b7a1a1b471b3b652b052b251b731) = box19941_15_gram77_run0 :=
  box19941_15_gram77_run0_eq

private def box19941_15_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram77_run0 0 0 3 11 (-125781897624852) false).map Grid.toRows)
private def box19941_15_gram77_left : Option (Grid 12) := box19941_15_gram77_leftRows.map Grid.ofRows
private theorem box19941_15_gram77_left_eq : splitChild? row19941Orientation.signs box19941_15_gram77_run0 0 0 3 11 (-125781897624852) false = box19941_15_gram77_left := by decide +kernel

private def box19941_15_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram77_run0 0 0 3 11 (-125781897624852) true).map Grid.toRows)
private def box19941_15_gram77_right : Option (Grid 12) := box19941_15_gram77_rightRows.map Grid.ofRows
private theorem box19941_15_gram77_right_eq : splitChild? row19941Orientation.signs box19941_15_gram77_run0 0 0 3 11 (-125781897624852) true = box19941_15_gram77_right := by decide +kernel

private def box19941_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram77_left.bind (run row19941Orientation.signs 32 0x6430649884b784968675637586946052653260b1b7a15071643075ba85b784b76375617587b371b360526532a5b174b163b160b140b1b7a1b671507161b075ba74baa1b7617571b3b07343b170b1b671b731b031))).map Grid.toRows)
private def box19941_15_gram78_run0 : Option (Grid 12) := box19941_15_gram78_run0Rows.map Grid.ofRows
private theorem box19941_15_gram78_run0_eq : (box19941_15_gram77_left.bind (run row19941Orientation.signs 32 0x6430649884b784968675637586946052653260b1b7a15071643075ba85b784b76375617587b371b360526532a5b174b163b160b140b1b7a1b671507161b075ba74baa1b7617571b3b07343b170b1b671b731b031)) = box19941_15_gram78_run0 := by decide +kernel

private def box19941_15_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram78_run0.bind (run row19941Orientation.signs 10 0x6430649884b784968675637586946052653260b1))).map Grid.toRows)
private def box19941_15_gram78_run32 : Option (Grid 12) := box19941_15_gram78_run32Rows.map Grid.ofRows
private theorem box19941_15_gram78_run32_eq : (box19941_15_gram78_run0.bind (run row19941Orientation.signs 10 0x6430649884b784968675637586946052653260b1)) = box19941_15_gram78_run32 := by decide +kernel

private theorem box19941_15_gram78_run : box19941_15_gram77_left.bind (run row19941Orientation.signs 42 0x6430649884b784968675637586946052653260b1b7a15071643075ba85b784b76375617587b371b360526532a5b174b163b160b140b1b7a1b671507161b075ba74baa1b7617571b3b07343b170b1b671b731b031) = box19941_15_gram78_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0x6430649884b784968675637586946052653260b1b7a15071643075ba85b784b76375617587b371b360526532a5b174b163b160b140b1b7a1b671507161b075ba74baa1b7617571b3b07343b170b1b671b731b031 box19941_15_gram78_run0_eq (box19941_15_gram78_run32_eq)

def box19941_15_gram78 : Tree 12 := .close 42 0x6430649884b784968675637586946052653260b1b7a15071643075ba85b784b76375617587b371b360526532a5b174b163b160b140b1b7a1b671507161b075ba74baa1b7617571b3b07343b170b1b671b731b031
private theorem box19941_15_gram78_checked : box19941_15_gram78.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram77_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram78_run (by decide +kernel)

private def box19941_15_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram77_right.bind (run row19941Orientation.signs 19 0x52b3b253536232102153536232102153536232102153653221b063203210b05221b0b210b031))).map Grid.toRows)
private def box19941_15_gram79_run0 : Option (Grid 12) := box19941_15_gram79_run0Rows.map Grid.ofRows
private theorem box19941_15_gram79_run0_eq : (box19941_15_gram77_right.bind (run row19941Orientation.signs 19 0x52b3b253536232102153536232102153536232102153653221b063203210b05221b0b210b031)) = box19941_15_gram79_run0 := by decide +kernel

private theorem box19941_15_gram79_run : box19941_15_gram77_right.bind (run row19941Orientation.signs 19 0x52b3b253536232102153536232102153536232102153653221b063203210b05221b0b210b031) = box19941_15_gram79_run0 :=
  box19941_15_gram79_run0_eq

def box19941_15_gram79 : Tree 12 := .close 19 0x52b3b253536232102153536232102153536232102153653221b063203210b05221b0b210b031
private theorem box19941_15_gram79_checked : box19941_15_gram79.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram77_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram79_run (by decide +kernel)

def box19941_15_gram77 : Tree 12 := .split 9 0x75baa5b1b7a1a1b471b3b652b052b251b731 3 11 (-125781897624852) box19941_15_gram78 box19941_15_gram79
private theorem box19941_15_gram77_checked : box19941_15_gram77.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram76_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram77_run box19941_15_gram77_left_eq box19941_15_gram77_right_eq box19941_15_gram78_checked box19941_15_gram79_checked

private def box19941_15_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram76_right.bind (run row19941Orientation.signs 16 0xb7a1b7517531a1b771b5715375b1b7a15371b75175baa1b471b3a5b1b7a1b731))).map Grid.toRows)
private def box19941_15_gram80_run0 : Option (Grid 12) := box19941_15_gram80_run0Rows.map Grid.ofRows
private theorem box19941_15_gram80_run0_eq : (box19941_15_gram76_right.bind (run row19941Orientation.signs 16 0xb7a1b7517531a1b771b5715375b1b7a15371b75175baa1b471b3a5b1b7a1b731)) = box19941_15_gram80_run0 := by decide +kernel

private theorem box19941_15_gram80_run : box19941_15_gram76_right.bind (run row19941Orientation.signs 16 0xb7a1b7517531a1b771b5715375b1b7a15371b75175baa1b471b3a5b1b7a1b731) = box19941_15_gram80_run0 :=
  box19941_15_gram80_run0_eq

def box19941_15_gram80 : Tree 12 := .close 16 0xb7a1b7517531a1b771b5715375b1b7a15371b75175baa1b471b3a5b1b7a1b731
private theorem box19941_15_gram80_checked : box19941_15_gram80.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram76_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram80_run (by decide +kernel)

def box19941_15_gram76 : Tree 12 := .split 4 0x43b7b7a1a1b474b1 1 11 (33254500174423) box19941_15_gram77 box19941_15_gram80
private theorem box19941_15_gram76_checked : box19941_15_gram76.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram75_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram76_run box19941_15_gram76_left_eq box19941_15_gram76_right_eq box19941_15_gram77_checked box19941_15_gram80_checked

private def box19941_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram75_right.bind (run row19941Orientation.signs 6 0x657143b771b3b7a174baa1b4))).map Grid.toRows)
private def box19941_15_gram81_run0 : Option (Grid 12) := box19941_15_gram81_run0Rows.map Grid.ofRows
private theorem box19941_15_gram81_run0_eq : (box19941_15_gram75_right.bind (run row19941Orientation.signs 6 0x657143b771b3b7a174baa1b4)) = box19941_15_gram81_run0 := by decide +kernel

private theorem box19941_15_gram81_run : box19941_15_gram75_right.bind (run row19941Orientation.signs 6 0x657143b771b3b7a174baa1b4) = box19941_15_gram81_run0 :=
  box19941_15_gram81_run0_eq

private def box19941_15_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram81_run0 0 0 1 11 (33254500174423) false).map Grid.toRows)
private def box19941_15_gram81_left : Option (Grid 12) := box19941_15_gram81_leftRows.map Grid.ofRows
private theorem box19941_15_gram81_left_eq : splitChild? row19941Orientation.signs box19941_15_gram81_run0 0 0 1 11 (33254500174423) false = box19941_15_gram81_left := by decide +kernel

private def box19941_15_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram81_run0 0 0 1 11 (33254500174423) true).map Grid.toRows)
private def box19941_15_gram81_right : Option (Grid 12) := box19941_15_gram81_rightRows.map Grid.ofRows
private theorem box19941_15_gram81_right_eq : splitChild? row19941Orientation.signs box19941_15_gram81_run0 0 0 1 11 (33254500174423) true = box19941_15_gram81_right := by decide +kernel

private def box19941_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram81_left.bind (run row19941Orientation.signs 30 0x637560526532504140b175ba85b7637587b3b073653270b1b7a175ba637575b471b3b0736532a5b174b170b1b7a175ba74baa1b4b07354b1b731b031))).map Grid.toRows)
private def box19941_15_gram82_run0 : Option (Grid 12) := box19941_15_gram82_run0Rows.map Grid.ofRows
private theorem box19941_15_gram82_run0_eq : (box19941_15_gram81_left.bind (run row19941Orientation.signs 30 0x637560526532504140b175ba85b7637587b3b073653270b1b7a175ba637575b471b3b0736532a5b174b170b1b7a175ba74baa1b4b07354b1b731b031)) = box19941_15_gram82_run0 := by decide +kernel

private theorem box19941_15_gram82_run : box19941_15_gram81_left.bind (run row19941Orientation.signs 30 0x637560526532504140b175ba85b7637587b3b073653270b1b7a175ba637575b471b3b0736532a5b174b170b1b7a175ba74baa1b4b07354b1b731b031) = box19941_15_gram82_run0 :=
  box19941_15_gram82_run0_eq

private def box19941_15_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram82_run0 0 0 3 11 (-125781897624852) false).map Grid.toRows)
private def box19941_15_gram82_left : Option (Grid 12) := box19941_15_gram82_leftRows.map Grid.ofRows
private theorem box19941_15_gram82_left_eq : splitChild? row19941Orientation.signs box19941_15_gram82_run0 0 0 3 11 (-125781897624852) false = box19941_15_gram82_left := by decide +kernel

private def box19941_15_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram82_run0 0 0 3 11 (-125781897624852) true).map Grid.toRows)
private def box19941_15_gram82_right : Option (Grid 12) := box19941_15_gram82_rightRows.map Grid.ofRows
private theorem box19941_15_gram82_right_eq : splitChild? row19941Orientation.signs box19941_15_gram82_run0 0 0 3 11 (-125781897624852) true = box19941_15_gram82_right := by decide +kernel

private def box19941_15_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram82_left.bind (run row19941Orientation.signs 5 0xb1a7a1b471b3b173b731))).map Grid.toRows)
private def box19941_15_gram83_run0 : Option (Grid 12) := box19941_15_gram83_run0Rows.map Grid.ofRows
private theorem box19941_15_gram83_run0_eq : (box19941_15_gram82_left.bind (run row19941Orientation.signs 5 0xb1a7a1b471b3b173b731)) = box19941_15_gram83_run0 := by decide +kernel

private theorem box19941_15_gram83_run : box19941_15_gram82_left.bind (run row19941Orientation.signs 5 0xb1a7a1b471b3b173b731) = box19941_15_gram83_run0 :=
  box19941_15_gram83_run0_eq

def box19941_15_gram83 : Tree 12 := .close 5 0xb1a7a1b471b3b173b731
private theorem box19941_15_gram83_checked : box19941_15_gram83.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram82_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram83_run (by decide +kernel)

private def box19941_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram82_right.bind (run row19941Orientation.signs 21 0x649884968675869487b36532b7a132406430649885b78675637587b384b371b34253653243b140b1b031))).map Grid.toRows)
private def box19941_15_gram84_run0 : Option (Grid 12) := box19941_15_gram84_run0Rows.map Grid.ofRows
private theorem box19941_15_gram84_run0_eq : (box19941_15_gram82_right.bind (run row19941Orientation.signs 21 0x649884968675869487b36532b7a132406430649885b78675637587b384b371b34253653243b140b1b031)) = box19941_15_gram84_run0 := by decide +kernel

private theorem box19941_15_gram84_run : box19941_15_gram82_right.bind (run row19941Orientation.signs 21 0x649884968675869487b36532b7a132406430649885b78675637587b384b371b34253653243b140b1b031) = box19941_15_gram84_run0 :=
  box19941_15_gram84_run0_eq

def box19941_15_gram84 : Tree 12 := .close 21 0x649884968675869487b36532b7a132406430649885b78675637587b384b371b34253653243b140b1b031
private theorem box19941_15_gram84_checked : box19941_15_gram84.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram82_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram84_run (by decide +kernel)

def box19941_15_gram82 : Tree 12 := .split 30 0x637560526532504140b175ba85b7637587b3b073653270b1b7a175ba637575b471b3b0736532a5b174b170b1b7a175ba74baa1b4b07354b1b731b031 3 11 (-125781897624852) box19941_15_gram83 box19941_15_gram84
private theorem box19941_15_gram82_checked : box19941_15_gram82.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram81_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram82_run box19941_15_gram82_left_eq box19941_15_gram82_right_eq box19941_15_gram83_checked box19941_15_gram84_checked

private def box19941_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram81_right.bind (run row19941Orientation.signs 5 0x71b575b471b374b154b1))).map Grid.toRows)
private def box19941_15_gram85_run0 : Option (Grid 12) := box19941_15_gram85_run0Rows.map Grid.ofRows
private theorem box19941_15_gram85_run0_eq : (box19941_15_gram81_right.bind (run row19941Orientation.signs 5 0x71b575b471b374b154b1)) = box19941_15_gram85_run0 := by decide +kernel

private theorem box19941_15_gram85_run : box19941_15_gram81_right.bind (run row19941Orientation.signs 5 0x71b575b471b374b154b1) = box19941_15_gram85_run0 :=
  box19941_15_gram85_run0_eq

def box19941_15_gram85 : Tree 12 := .close 5 0x71b575b471b374b154b1
private theorem box19941_15_gram85_checked : box19941_15_gram85.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram81_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram85_run (by decide +kernel)

def box19941_15_gram81 : Tree 12 := .split 6 0x657143b771b3b7a174baa1b4 1 11 (33254500174423) box19941_15_gram82 box19941_15_gram85
private theorem box19941_15_gram81_checked : box19941_15_gram81.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram75_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram81_run box19941_15_gram81_left_eq box19941_15_gram81_right_eq box19941_15_gram82_checked box19941_15_gram85_checked

def box19941_15_gram75 : Tree 12 := .split 0 0x0 4 11 (91084123580941) box19941_15_gram76 box19941_15_gram81
private theorem box19941_15_gram75_checked : box19941_15_gram75.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram73_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram75_run box19941_15_gram75_left_eq box19941_15_gram75_right_eq box19941_15_gram76_checked box19941_15_gram81_checked

def box19941_15_gram73 : Tree 12 := .split 2 0xa1b4b731 3 11 (-137347822306155) box19941_15_gram74 box19941_15_gram75
private theorem box19941_15_gram73_checked : box19941_15_gram73.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram72_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram73_run box19941_15_gram73_left_eq box19941_15_gram73_right_eq box19941_15_gram74_checked box19941_15_gram75_checked

private def box19941_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram72_right.bind (run row19941Orientation.signs 3 0x74baa1b4b731))).map Grid.toRows)
private def box19941_15_gram86_run0 : Option (Grid 12) := box19941_15_gram86_run0Rows.map Grid.ofRows
private theorem box19941_15_gram86_run0_eq : (box19941_15_gram72_right.bind (run row19941Orientation.signs 3 0x74baa1b4b731)) = box19941_15_gram86_run0 := by decide +kernel

private theorem box19941_15_gram86_run : box19941_15_gram72_right.bind (run row19941Orientation.signs 3 0x74baa1b4b731) = box19941_15_gram86_run0 :=
  box19941_15_gram86_run0_eq

private def box19941_15_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram86_run0 0 0 3 11 (-137347822306155) false).map Grid.toRows)
private def box19941_15_gram86_left : Option (Grid 12) := box19941_15_gram86_leftRows.map Grid.ofRows
private theorem box19941_15_gram86_left_eq : splitChild? row19941Orientation.signs box19941_15_gram86_run0 0 0 3 11 (-137347822306155) false = box19941_15_gram86_left := by decide +kernel

private def box19941_15_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram86_run0 0 0 3 11 (-137347822306155) true).map Grid.toRows)
private def box19941_15_gram86_right : Option (Grid 12) := box19941_15_gram86_rightRows.map Grid.ofRows
private theorem box19941_15_gram86_right_eq : splitChild? row19941Orientation.signs box19941_15_gram86_run0 0 0 3 11 (-137347822306155) true = box19941_15_gram86_right := by decide +kernel

private def box19941_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram86_left.bind (run row19941Orientation.signs 7 0xb7a474b1b7a1b471b74174bab731))).map Grid.toRows)
private def box19941_15_gram87_run0 : Option (Grid 12) := box19941_15_gram87_run0Rows.map Grid.ofRows
private theorem box19941_15_gram87_run0_eq : (box19941_15_gram86_left.bind (run row19941Orientation.signs 7 0xb7a474b1b7a1b471b74174bab731)) = box19941_15_gram87_run0 := by decide +kernel

private theorem box19941_15_gram87_run : box19941_15_gram86_left.bind (run row19941Orientation.signs 7 0xb7a474b1b7a1b471b74174bab731) = box19941_15_gram87_run0 :=
  box19941_15_gram87_run0_eq

def box19941_15_gram87 : Tree 12 := .close 7 0xb7a474b1b7a1b471b74174bab731
private theorem box19941_15_gram87_checked : box19941_15_gram87.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram86_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram87_run (by decide +kernel)

private theorem box19941_15_gram88_run : box19941_15_gram86_right.bind (run row19941Orientation.signs 0 0x0) = box19941_15_gram86_right :=
  run_from_zero row19941Orientation.signs 0 box19941_15_gram86_right

private def box19941_15_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram86_right 0 0 4 11 (91084123580941) false).map Grid.toRows)
private def box19941_15_gram88_left : Option (Grid 12) := box19941_15_gram88_leftRows.map Grid.ofRows
private theorem box19941_15_gram88_left_eq : splitChild? row19941Orientation.signs box19941_15_gram86_right 0 0 4 11 (91084123580941) false = box19941_15_gram88_left := by decide +kernel

private def box19941_15_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram86_right 0 0 4 11 (91084123580941) true).map Grid.toRows)
private def box19941_15_gram88_right : Option (Grid 12) := box19941_15_gram88_rightRows.map Grid.ofRows
private theorem box19941_15_gram88_right_eq : splitChild? row19941Orientation.signs box19941_15_gram86_right 0 0 4 11 (91084123580941) true = box19941_15_gram88_right := by decide +kernel

private def box19941_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram88_left.bind (run row19941Orientation.signs 11 0x71b575b471b4b7a1b7a474b171baa1b4b7a474b154b1))).map Grid.toRows)
private def box19941_15_gram89_run0 : Option (Grid 12) := box19941_15_gram89_run0Rows.map Grid.ofRows
private theorem box19941_15_gram89_run0_eq : (box19941_15_gram88_left.bind (run row19941Orientation.signs 11 0x71b575b471b4b7a1b7a474b171baa1b4b7a474b154b1)) = box19941_15_gram89_run0 := by decide +kernel

private theorem box19941_15_gram89_run : box19941_15_gram88_left.bind (run row19941Orientation.signs 11 0x71b575b471b4b7a1b7a474b171baa1b4b7a474b154b1) = box19941_15_gram89_run0 :=
  box19941_15_gram89_run0_eq

def box19941_15_gram89 : Tree 12 := .close 11 0x71b575b471b4b7a1b7a474b171baa1b4b7a474b154b1
private theorem box19941_15_gram89_checked : box19941_15_gram89.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram88_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram89_run (by decide +kernel)

private def box19941_15_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram88_right.bind (run row19941Orientation.signs 5 0x71bab1a7a1b4b7a474b1))).map Grid.toRows)
private def box19941_15_gram90_run0 : Option (Grid 12) := box19941_15_gram90_run0Rows.map Grid.ofRows
private theorem box19941_15_gram90_run0_eq : (box19941_15_gram88_right.bind (run row19941Orientation.signs 5 0x71bab1a7a1b4b7a474b1)) = box19941_15_gram90_run0 := by decide +kernel

private theorem box19941_15_gram90_run : box19941_15_gram88_right.bind (run row19941Orientation.signs 5 0x71bab1a7a1b4b7a474b1) = box19941_15_gram90_run0 :=
  box19941_15_gram90_run0_eq

def box19941_15_gram90 : Tree 12 := .close 5 0x71bab1a7a1b4b7a474b1
private theorem box19941_15_gram90_checked : box19941_15_gram90.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram88_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram90_run (by decide +kernel)

def box19941_15_gram88 : Tree 12 := .split 0 0x0 4 11 (91084123580941) box19941_15_gram89 box19941_15_gram90
private theorem box19941_15_gram88_checked : box19941_15_gram88.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram86_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram88_run box19941_15_gram88_left_eq box19941_15_gram88_right_eq box19941_15_gram89_checked box19941_15_gram90_checked

def box19941_15_gram86 : Tree 12 := .split 3 0x74baa1b4b731 3 11 (-137347822306155) box19941_15_gram87 box19941_15_gram88
private theorem box19941_15_gram86_checked : box19941_15_gram86.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram72_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram86_run box19941_15_gram86_left_eq box19941_15_gram86_right_eq box19941_15_gram87_checked box19941_15_gram88_checked

def box19941_15_gram72 : Tree 12 := .split 0 0x0 1 11 (44820424855727) box19941_15_gram73 box19941_15_gram86
theorem box19941_15_gram72_checked : box19941_15_gram72.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram72_run box19941_15_gram72_left_eq box19941_15_gram72_right_eq box19941_15_gram73_checked box19941_15_gram86_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
