module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box00.Bounds

/-! # Gram checks for row 19941 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_0_gram20_run : box19941_0_gram4_right.bind (run row19941Orientation.signs 0 0x0) = box19941_0_gram4_right :=
  run_from_zero row19941Orientation.signs 0 box19941_0_gram4_right

private def box19941_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram4_right 0 0 4 11 (61200558828427) false).map Grid.toRows)
private def box19941_0_gram20_left : Option (Grid 12) := box19941_0_gram20_leftRows.map Grid.ofRows
private theorem box19941_0_gram20_left_eq : splitChild? row19941Orientation.signs box19941_0_gram4_right 0 0 4 11 (61200558828427) false = box19941_0_gram20_left := by decide +kernel

private def box19941_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram4_right 0 0 4 11 (61200558828427) true).map Grid.toRows)
private def box19941_0_gram20_right : Option (Grid 12) := box19941_0_gram20_rightRows.map Grid.ofRows
private theorem box19941_0_gram20_right_eq : splitChild? row19941Orientation.signs box19941_0_gram4_right 0 0 4 11 (61200558828427) true = box19941_0_gram20_right := by decide +kernel

private theorem box19941_0_gram21_run : box19941_0_gram20_left.bind (run row19941Orientation.signs 0 0x0) = box19941_0_gram20_left :=
  run_from_zero row19941Orientation.signs 0 box19941_0_gram20_left

private def box19941_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram20_left 0 0 3 11 (-132586579960204) false).map Grid.toRows)
private def box19941_0_gram21_left : Option (Grid 12) := box19941_0_gram21_leftRows.map Grid.ofRows
private theorem box19941_0_gram21_left_eq : splitChild? row19941Orientation.signs box19941_0_gram20_left 0 0 3 11 (-132586579960204) false = box19941_0_gram21_left := by decide +kernel

private def box19941_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram20_left 0 0 3 11 (-132586579960204) true).map Grid.toRows)
private def box19941_0_gram21_right : Option (Grid 12) := box19941_0_gram21_rightRows.map Grid.ofRows
private theorem box19941_0_gram21_right_eq : splitChild? row19941Orientation.signs box19941_0_gram20_left 0 0 3 11 (-132586579960204) true = box19941_0_gram21_right := by decide +kernel

private def box19941_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram21_left.bind (run row19941Orientation.signs 6 0xb0737083817393b887b3b731))).map Grid.toRows)
private def box19941_0_gram22_run0 : Option (Grid 12) := box19941_0_gram22_run0Rows.map Grid.ofRows
private theorem box19941_0_gram22_run0_eq : (box19941_0_gram21_left.bind (run row19941Orientation.signs 6 0xb0737083817393b887b3b731)) = box19941_0_gram22_run0 := by decide +kernel

private theorem box19941_0_gram22_run : box19941_0_gram21_left.bind (run row19941Orientation.signs 6 0xb0737083817393b887b3b731) = box19941_0_gram22_run0 :=
  box19941_0_gram22_run0_eq

private def box19941_0_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram22_run0 0 0 1 11 (37405218451168) false).map Grid.toRows)
private def box19941_0_gram22_left : Option (Grid 12) := box19941_0_gram22_leftRows.map Grid.ofRows
private theorem box19941_0_gram22_left_eq : splitChild? row19941Orientation.signs box19941_0_gram22_run0 0 0 1 11 (37405218451168) false = box19941_0_gram22_left := by decide +kernel

private def box19941_0_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram22_run0 0 0 1 11 (37405218451168) true).map Grid.toRows)
private def box19941_0_gram22_right : Option (Grid 12) := box19941_0_gram22_rightRows.map Grid.ofRows
private theorem box19941_0_gram22_right_eq : splitChild? row19941Orientation.signs box19941_0_gram22_run0 0 0 1 11 (37405218451168) true = box19941_0_gram22_right := by decide +kernel

private def box19941_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram22_left.bind (run row19941Orientation.signs 6 0xb65240b1b671b251b731b031))).map Grid.toRows)
private def box19941_0_gram23_run0 : Option (Grid 12) := box19941_0_gram23_run0Rows.map Grid.ofRows
private theorem box19941_0_gram23_run0_eq : (box19941_0_gram22_left.bind (run row19941Orientation.signs 6 0xb65240b1b671b251b731b031)) = box19941_0_gram23_run0 := by decide +kernel

private theorem box19941_0_gram23_run : box19941_0_gram22_left.bind (run row19941Orientation.signs 6 0xb65240b1b671b251b731b031) = box19941_0_gram23_run0 :=
  box19941_0_gram23_run0_eq

private def box19941_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram23_run0 0 0 4 11 (37405218451168) false).map Grid.toRows)
private def box19941_0_gram23_left : Option (Grid 12) := box19941_0_gram23_leftRows.map Grid.ofRows
private theorem box19941_0_gram23_left_eq : splitChild? row19941Orientation.signs box19941_0_gram23_run0 0 0 4 11 (37405218451168) false = box19941_0_gram23_left := by decide +kernel

private def box19941_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram23_run0 0 0 4 11 (37405218451168) true).map Grid.toRows)
private def box19941_0_gram23_right : Option (Grid 12) := box19941_0_gram23_rightRows.map Grid.ofRows
private theorem box19941_0_gram23_right_eq : splitChild? row19941Orientation.signs box19941_0_gram23_run0 0 0 4 11 (37405218451168) true = box19941_0_gram23_right := by decide +kernel

private def box19941_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram23_left.bind (run row19941Orientation.signs 3 0x431054b140b1))).map Grid.toRows)
private def box19941_0_gram24_run0 : Option (Grid 12) := box19941_0_gram24_run0Rows.map Grid.ofRows
private theorem box19941_0_gram24_run0_eq : (box19941_0_gram23_left.bind (run row19941Orientation.signs 3 0x431054b140b1)) = box19941_0_gram24_run0 := by decide +kernel

private theorem box19941_0_gram24_run : box19941_0_gram23_left.bind (run row19941Orientation.signs 3 0x431054b140b1) = box19941_0_gram24_run0 :=
  box19941_0_gram24_run0_eq

private def box19941_0_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram24_run0 0 0 3 11 (-144484250148834) false).map Grid.toRows)
private def box19941_0_gram24_left : Option (Grid 12) := box19941_0_gram24_leftRows.map Grid.ofRows
private theorem box19941_0_gram24_left_eq : splitChild? row19941Orientation.signs box19941_0_gram24_run0 0 0 3 11 (-144484250148834) false = box19941_0_gram24_left := by decide +kernel

private def box19941_0_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram24_run0 0 0 3 11 (-144484250148834) true).map Grid.toRows)
private def box19941_0_gram24_right : Option (Grid 12) := box19941_0_gram24_rightRows.map Grid.ofRows
private theorem box19941_0_gram24_right_eq : splitChild? row19941Orientation.signs box19941_0_gram24_run0 0 0 3 11 (-144484250148834) true = box19941_0_gram24_right := by decide +kernel

private def box19941_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram24_left.bind (run row19941Orientation.signs 32 0x8094906260526032502121303210925321539543536292316394914393b8b9839083b94364b095b893b8b943b671612093b8b94343b184b0431093b860b440b1b671b731b031))).map Grid.toRows)
private def box19941_0_gram25_run0 : Option (Grid 12) := box19941_0_gram25_run0Rows.map Grid.ofRows
private theorem box19941_0_gram25_run0_eq : (box19941_0_gram24_left.bind (run row19941Orientation.signs 32 0x8094906260526032502121303210925321539543536292316394914393b8b9839083b94364b095b893b8b943b671612093b8b94343b184b0431093b860b440b1b671b731b031)) = box19941_0_gram25_run0 := by decide +kernel

private def box19941_0_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram25_run0.bind (run row19941Orientation.signs 3 0x809490626052))).map Grid.toRows)
private def box19941_0_gram25_run32 : Option (Grid 12) := box19941_0_gram25_run32Rows.map Grid.ofRows
private theorem box19941_0_gram25_run32_eq : (box19941_0_gram25_run0.bind (run row19941Orientation.signs 3 0x809490626052)) = box19941_0_gram25_run32 := by decide +kernel

private theorem box19941_0_gram25_run : box19941_0_gram24_left.bind (run row19941Orientation.signs 35 0x8094906260526032502121303210925321539543536292316394914393b8b9839083b94364b095b893b8b943b671612093b8b94343b184b0431093b860b440b1b671b731b031) = box19941_0_gram25_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x8094906260526032502121303210925321539543536292316394914393b8b9839083b94364b095b893b8b943b671612093b8b94343b184b0431093b860b440b1b671b731b031 box19941_0_gram25_run0_eq (box19941_0_gram25_run32_eq)

def box19941_0_gram25 : Tree 12 := .close 35 0x8094906260526032502121303210925321539543536292316394914393b8b9839083b94364b095b893b8b943b671612093b8b94343b184b0431093b860b440b1b671b731b031
private theorem box19941_0_gram25_checked : box19941_0_gram25.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram24_left = true :=
  Tree.checkToFrom_close_eq box19941_0_gram25_run (by decide +kernel)

private def box19941_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram24_right.bind (run row19941Orientation.signs 16 0x20966094409390439062903193b8b9439243914364b093b84253b94343b1b031))).map Grid.toRows)
private def box19941_0_gram26_run0 : Option (Grid 12) := box19941_0_gram26_run0Rows.map Grid.ofRows
private theorem box19941_0_gram26_run0_eq : (box19941_0_gram24_right.bind (run row19941Orientation.signs 16 0x20966094409390439062903193b8b9439243914364b093b84253b94343b1b031)) = box19941_0_gram26_run0 := by decide +kernel

private theorem box19941_0_gram26_run : box19941_0_gram24_right.bind (run row19941Orientation.signs 16 0x20966094409390439062903193b8b9439243914364b093b84253b94343b1b031) = box19941_0_gram26_run0 :=
  box19941_0_gram26_run0_eq

def box19941_0_gram26 : Tree 12 := .close 16 0x20966094409390439062903193b8b9439243914364b093b84253b94343b1b031
private theorem box19941_0_gram26_checked : box19941_0_gram26.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram24_right = true :=
  Tree.checkToFrom_close_eq box19941_0_gram26_run (by decide +kernel)

def box19941_0_gram24 : Tree 12 := .split 3 0x431054b140b1 3 11 (-144484250148834) box19941_0_gram25 box19941_0_gram26
private theorem box19941_0_gram24_checked : box19941_0_gram24.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram23_left = true :=
  Tree.checkToFrom_split_eq box19941_0_gram24_run box19941_0_gram24_left_eq box19941_0_gram24_right_eq box19941_0_gram25_checked box19941_0_gram26_checked

private def box19941_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram23_right.bind (run row19941Orientation.signs 32 0x43b884968675869487b364536532649885b78496867564756375653274b1b7a184b064b075ba85b7637587b371b3b07343b170b1b7a175ba43b771b3a5b174b1b7a174baa1b4b7a474b154b1))).map Grid.toRows)
private def box19941_0_gram27_run0 : Option (Grid 12) := box19941_0_gram27_run0Rows.map Grid.ofRows
private theorem box19941_0_gram27_run0_eq : (box19941_0_gram23_right.bind (run row19941Orientation.signs 32 0x43b884968675869487b364536532649885b78496867564756375653274b1b7a184b064b075ba85b7637587b371b3b07343b170b1b7a175ba43b771b3a5b174b1b7a174baa1b4b7a474b154b1)) = box19941_0_gram27_run0 := by decide +kernel

private def box19941_0_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram27_run0.bind (run row19941Orientation.signs 6 0x43b884968675869487b36453))).map Grid.toRows)
private def box19941_0_gram27_run32 : Option (Grid 12) := box19941_0_gram27_run32Rows.map Grid.ofRows
private theorem box19941_0_gram27_run32_eq : (box19941_0_gram27_run0.bind (run row19941Orientation.signs 6 0x43b884968675869487b36453)) = box19941_0_gram27_run32 := by decide +kernel

private theorem box19941_0_gram27_run : box19941_0_gram23_right.bind (run row19941Orientation.signs 38 0x43b884968675869487b364536532649885b78496867564756375653274b1b7a184b064b075ba85b7637587b371b3b07343b170b1b7a175ba43b771b3a5b174b1b7a174baa1b4b7a474b154b1) = box19941_0_gram27_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x43b884968675869487b364536532649885b78496867564756375653274b1b7a184b064b075ba85b7637587b371b3b07343b170b1b7a175ba43b771b3a5b174b1b7a174baa1b4b7a474b154b1 box19941_0_gram27_run0_eq (box19941_0_gram27_run32_eq)

def box19941_0_gram27 : Tree 12 := .close 38 0x43b884968675869487b364536532649885b78496867564756375653274b1b7a184b064b075ba85b7637587b371b3b07343b170b1b7a175ba43b771b3a5b174b1b7a174baa1b4b7a474b154b1
private theorem box19941_0_gram27_checked : box19941_0_gram27.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram23_right = true :=
  Tree.checkToFrom_close_eq box19941_0_gram27_run (by decide +kernel)

def box19941_0_gram23 : Tree 12 := .split 6 0xb65240b1b671b251b731b031 4 11 (37405218451168) box19941_0_gram24 box19941_0_gram27
private theorem box19941_0_gram23_checked : box19941_0_gram23.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram22_left = true :=
  Tree.checkToFrom_split_eq box19941_0_gram23_run box19941_0_gram23_left_eq box19941_0_gram23_right_eq box19941_0_gram24_checked box19941_0_gram27_checked

private def box19941_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram22_right.bind (run row19941Orientation.signs 4 0x7430435154b1b731))).map Grid.toRows)
private def box19941_0_gram28_run0 : Option (Grid 12) := box19941_0_gram28_run0Rows.map Grid.ofRows
private theorem box19941_0_gram28_run0_eq : (box19941_0_gram22_right.bind (run row19941Orientation.signs 4 0x7430435154b1b731)) = box19941_0_gram28_run0 := by decide +kernel

private theorem box19941_0_gram28_run : box19941_0_gram22_right.bind (run row19941Orientation.signs 4 0x7430435154b1b731) = box19941_0_gram28_run0 :=
  box19941_0_gram28_run0_eq

private def box19941_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram28_run0 0 0 4 11 (37405218451168) false).map Grid.toRows)
private def box19941_0_gram28_left : Option (Grid 12) := box19941_0_gram28_leftRows.map Grid.ofRows
private theorem box19941_0_gram28_left_eq : splitChild? row19941Orientation.signs box19941_0_gram28_run0 0 0 4 11 (37405218451168) false = box19941_0_gram28_left := by decide +kernel

private def box19941_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram28_run0 0 0 4 11 (37405218451168) true).map Grid.toRows)
private def box19941_0_gram28_right : Option (Grid 12) := box19941_0_gram28_rightRows.map Grid.ofRows
private theorem box19941_0_gram28_right_eq : splitChild? row19941Orientation.signs box19941_0_gram28_run0 0 0 4 11 (37405218451168) true = box19941_0_gram28_right := by decide +kernel

private def box19941_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram28_left.bind (run row19941Orientation.signs 3 0x705175baa5b4))).map Grid.toRows)
private def box19941_0_gram29_run0 : Option (Grid 12) := box19941_0_gram29_run0Rows.map Grid.ofRows
private theorem box19941_0_gram29_run0_eq : (box19941_0_gram28_left.bind (run row19941Orientation.signs 3 0x705175baa5b4)) = box19941_0_gram29_run0 := by decide +kernel

private theorem box19941_0_gram29_run : box19941_0_gram28_left.bind (run row19941Orientation.signs 3 0x705175baa5b4) = box19941_0_gram29_run0 :=
  box19941_0_gram29_run0_eq

private def box19941_0_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram29_run0 0 0 1 11 (49302888639797) false).map Grid.toRows)
private def box19941_0_gram29_left : Option (Grid 12) := box19941_0_gram29_leftRows.map Grid.ofRows
private theorem box19941_0_gram29_left_eq : splitChild? row19941Orientation.signs box19941_0_gram29_run0 0 0 1 11 (49302888639797) false = box19941_0_gram29_left := by decide +kernel

private def box19941_0_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram29_run0 0 0 1 11 (49302888639797) true).map Grid.toRows)
private def box19941_0_gram29_right : Option (Grid 12) := box19941_0_gram29_rightRows.map Grid.ofRows
private theorem box19941_0_gram29_right_eq : splitChild? row19941Orientation.signs box19941_0_gram29_run0 0 0 1 11 (49302888639797) true = box19941_0_gram29_right := by decide +kernel

private def box19941_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram29_left.bind (run row19941Orientation.signs 20 0x869464b1612061b460b4653264b1b67184b063206120605250b140b1b073b65270b1b251b051b731))).map Grid.toRows)
private def box19941_0_gram30_run0 : Option (Grid 12) := box19941_0_gram30_run0Rows.map Grid.ofRows
private theorem box19941_0_gram30_run0_eq : (box19941_0_gram29_left.bind (run row19941Orientation.signs 20 0x869464b1612061b460b4653264b1b67184b063206120605250b140b1b073b65270b1b251b051b731)) = box19941_0_gram30_run0 := by decide +kernel

private theorem box19941_0_gram30_run : box19941_0_gram29_left.bind (run row19941Orientation.signs 20 0x869464b1612061b460b4653264b1b67184b063206120605250b140b1b073b65270b1b251b051b731) = box19941_0_gram30_run0 :=
  box19941_0_gram30_run0_eq

private def box19941_0_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram30_run0 0 0 3 11 (-144484250148834) false).map Grid.toRows)
private def box19941_0_gram30_left : Option (Grid 12) := box19941_0_gram30_leftRows.map Grid.ofRows
private theorem box19941_0_gram30_left_eq : splitChild? row19941Orientation.signs box19941_0_gram30_run0 0 0 3 11 (-144484250148834) false = box19941_0_gram30_left := by decide +kernel

private def box19941_0_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram30_run0 0 0 3 11 (-144484250148834) true).map Grid.toRows)
private def box19941_0_gram30_right : Option (Grid 12) := box19941_0_gram30_rightRows.map Grid.ofRows
private theorem box19941_0_gram30_right_eq : splitChild? row19941Orientation.signs box19941_0_gram30_run0 0 0 3 11 (-144484250148834) true = box19941_0_gram30_right := by decide +kernel

private def box19941_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram30_left.bind (run row19941Orientation.signs 22 0x86406498849660b48694605264b150b140b1b671867184b081b0612061b460b487b381b3b07364b1b671b731))).map Grid.toRows)
private def box19941_0_gram31_run0 : Option (Grid 12) := box19941_0_gram31_run0Rows.map Grid.ofRows
private theorem box19941_0_gram31_run0_eq : (box19941_0_gram30_left.bind (run row19941Orientation.signs 22 0x86406498849660b48694605264b150b140b1b671867184b081b0612061b460b487b381b3b07364b1b671b731)) = box19941_0_gram31_run0 := by decide +kernel

private theorem box19941_0_gram31_run : box19941_0_gram30_left.bind (run row19941Orientation.signs 22 0x86406498849660b48694605264b150b140b1b671867184b081b0612061b460b487b381b3b07364b1b671b731) = box19941_0_gram31_run0 :=
  box19941_0_gram31_run0_eq

def box19941_0_gram31 : Tree 12 := .close 22 0x86406498849660b48694605264b150b140b1b671867184b081b0612061b460b487b381b3b07364b1b671b731
private theorem box19941_0_gram31_checked : box19941_0_gram31.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram30_left = true :=
  Tree.checkToFrom_close_eq box19941_0_gram31_run (by decide +kernel)

private def box19941_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram30_right.bind (run row19941Orientation.signs 7 0xb680b64060b4605250b140b1b031))).map Grid.toRows)
private def box19941_0_gram32_run0 : Option (Grid 12) := box19941_0_gram32_run0Rows.map Grid.ofRows
private theorem box19941_0_gram32_run0_eq : (box19941_0_gram30_right.bind (run row19941Orientation.signs 7 0xb680b64060b4605250b140b1b031)) = box19941_0_gram32_run0 := by decide +kernel

private theorem box19941_0_gram32_run : box19941_0_gram30_right.bind (run row19941Orientation.signs 7 0xb680b64060b4605250b140b1b031) = box19941_0_gram32_run0 :=
  box19941_0_gram32_run0_eq

def box19941_0_gram32 : Tree 12 := .close 7 0xb680b64060b4605250b140b1b031
private theorem box19941_0_gram32_checked : box19941_0_gram32.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram30_right = true :=
  Tree.checkToFrom_close_eq box19941_0_gram32_run (by decide +kernel)

def box19941_0_gram30 : Tree 12 := .split 20 0x869464b1612061b460b4653264b1b67184b063206120605250b140b1b073b65270b1b251b051b731 3 11 (-144484250148834) box19941_0_gram31 box19941_0_gram32
private theorem box19941_0_gram30_checked : box19941_0_gram30.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram29_left = true :=
  Tree.checkToFrom_split_eq box19941_0_gram30_run box19941_0_gram30_left_eq box19941_0_gram30_right_eq box19941_0_gram31_checked box19941_0_gram32_checked

private def box19941_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram29_right.bind (run row19941Orientation.signs 25 0xb67161b4869464b1b671612061b460b464b1b671612061b460b4605264b150b140b1b67184b0b073b65270b1b251b051b731))).map Grid.toRows)
private def box19941_0_gram33_run0 : Option (Grid 12) := box19941_0_gram33_run0Rows.map Grid.ofRows
private theorem box19941_0_gram33_run0_eq : (box19941_0_gram29_right.bind (run row19941Orientation.signs 25 0xb67161b4869464b1b671612061b460b464b1b671612061b460b4605264b150b140b1b67184b0b073b65270b1b251b051b731)) = box19941_0_gram33_run0 := by decide +kernel

private theorem box19941_0_gram33_run : box19941_0_gram29_right.bind (run row19941Orientation.signs 25 0xb67161b4869464b1b671612061b460b464b1b671612061b460b4605264b150b140b1b67184b0b073b65270b1b251b051b731) = box19941_0_gram33_run0 :=
  box19941_0_gram33_run0_eq

private def box19941_0_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram33_run0 0 0 3 11 (-144484250148834) false).map Grid.toRows)
private def box19941_0_gram33_left : Option (Grid 12) := box19941_0_gram33_leftRows.map Grid.ofRows
private theorem box19941_0_gram33_left_eq : splitChild? row19941Orientation.signs box19941_0_gram33_run0 0 0 3 11 (-144484250148834) false = box19941_0_gram33_left := by decide +kernel

private def box19941_0_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram33_run0 0 0 3 11 (-144484250148834) true).map Grid.toRows)
private def box19941_0_gram33_right : Option (Grid 12) := box19941_0_gram33_rightRows.map Grid.ofRows
private theorem box19941_0_gram33_right_eq : splitChild? row19941Orientation.signs box19941_0_gram33_run0 0 0 3 11 (-144484250148834) true = box19941_0_gram33_right := by decide +kernel

private def box19941_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram33_left.bind (run row19941Orientation.signs 15 0x80949062605250b140b19231903184b093b860b4918481b3b073b671b731))).map Grid.toRows)
private def box19941_0_gram34_run0 : Option (Grid 12) := box19941_0_gram34_run0Rows.map Grid.ofRows
private theorem box19941_0_gram34_run0_eq : (box19941_0_gram33_left.bind (run row19941Orientation.signs 15 0x80949062605250b140b19231903184b093b860b4918481b3b073b671b731)) = box19941_0_gram34_run0 := by decide +kernel

private theorem box19941_0_gram34_run : box19941_0_gram33_left.bind (run row19941Orientation.signs 15 0x80949062605250b140b19231903184b093b860b4918481b3b073b671b731) = box19941_0_gram34_run0 :=
  box19941_0_gram34_run0_eq

def box19941_0_gram34 : Tree 12 := .close 15 0x80949062605250b140b19231903184b093b860b4918481b3b073b671b731
private theorem box19941_0_gram34_checked : box19941_0_gram34.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram33_left = true :=
  Tree.checkToFrom_close_eq box19941_0_gram34_run (by decide +kernel)

private def box19941_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram33_right.bind (run row19941Orientation.signs 18 0x605260b150b1b06161b0b64061b460b46052653250b140b16351b03164b061b0b680b073))).map Grid.toRows)
private def box19941_0_gram35_run0 : Option (Grid 12) := box19941_0_gram35_run0Rows.map Grid.ofRows
private theorem box19941_0_gram35_run0_eq : (box19941_0_gram33_right.bind (run row19941Orientation.signs 18 0x605260b150b1b06161b0b64061b460b46052653250b140b16351b03164b061b0b680b073)) = box19941_0_gram35_run0 := by decide +kernel

private theorem box19941_0_gram35_run : box19941_0_gram33_right.bind (run row19941Orientation.signs 18 0x605260b150b1b06161b0b64061b460b46052653250b140b16351b03164b061b0b680b073) = box19941_0_gram35_run0 :=
  box19941_0_gram35_run0_eq

def box19941_0_gram35 : Tree 12 := .close 18 0x605260b150b1b06161b0b64061b460b46052653250b140b16351b03164b061b0b680b073
private theorem box19941_0_gram35_checked : box19941_0_gram35.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram33_right = true :=
  Tree.checkToFrom_close_eq box19941_0_gram35_run (by decide +kernel)

def box19941_0_gram33 : Tree 12 := .split 25 0xb67161b4869464b1b671612061b460b464b1b671612061b460b4605264b150b140b1b67184b0b073b65270b1b251b051b731 3 11 (-144484250148834) box19941_0_gram34 box19941_0_gram35
private theorem box19941_0_gram33_checked : box19941_0_gram33.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram29_right = true :=
  Tree.checkToFrom_split_eq box19941_0_gram33_run box19941_0_gram33_left_eq box19941_0_gram33_right_eq box19941_0_gram34_checked box19941_0_gram35_checked

def box19941_0_gram29 : Tree 12 := .split 3 0x705175baa5b4 1 11 (49302888639797) box19941_0_gram30 box19941_0_gram33
private theorem box19941_0_gram29_checked : box19941_0_gram29.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram28_left = true :=
  Tree.checkToFrom_split_eq box19941_0_gram29_run box19941_0_gram29_left_eq box19941_0_gram29_right_eq box19941_0_gram30_checked box19941_0_gram33_checked

private def box19941_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram28_right.bind (run row19941Orientation.signs 15 0xb74174bab1a7b7a474b1b74174ba71bab7a474b1b74174baa1b4b7a474b1))).map Grid.toRows)
private def box19941_0_gram36_run0 : Option (Grid 12) := box19941_0_gram36_run0Rows.map Grid.ofRows
private theorem box19941_0_gram36_run0_eq : (box19941_0_gram28_right.bind (run row19941Orientation.signs 15 0xb74174bab1a7b7a474b1b74174ba71bab7a474b1b74174baa1b4b7a474b1)) = box19941_0_gram36_run0 := by decide +kernel

private theorem box19941_0_gram36_run : box19941_0_gram28_right.bind (run row19941Orientation.signs 15 0xb74174bab1a7b7a474b1b74174ba71bab7a474b1b74174baa1b4b7a474b1) = box19941_0_gram36_run0 :=
  box19941_0_gram36_run0_eq

def box19941_0_gram36 : Tree 12 := .close 15 0xb74174bab1a7b7a474b1b74174ba71bab7a474b1b74174baa1b4b7a474b1
private theorem box19941_0_gram36_checked : box19941_0_gram36.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram28_right = true :=
  Tree.checkToFrom_close_eq box19941_0_gram36_run (by decide +kernel)

def box19941_0_gram28 : Tree 12 := .split 4 0x7430435154b1b731 4 11 (37405218451168) box19941_0_gram29 box19941_0_gram36
private theorem box19941_0_gram28_checked : box19941_0_gram28.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram22_right = true :=
  Tree.checkToFrom_split_eq box19941_0_gram28_run box19941_0_gram28_left_eq box19941_0_gram28_right_eq box19941_0_gram29_checked box19941_0_gram36_checked

def box19941_0_gram22 : Tree 12 := .split 6 0xb0737083817393b887b3b731 1 11 (37405218451168) box19941_0_gram23 box19941_0_gram28
private theorem box19941_0_gram22_checked : box19941_0_gram22.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram21_left = true :=
  Tree.checkToFrom_split_eq box19941_0_gram22_run box19941_0_gram22_left_eq box19941_0_gram22_right_eq box19941_0_gram23_checked box19941_0_gram28_checked

private def box19941_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram21_right.bind (run row19941Orientation.signs 3 0xb073708387b3))).map Grid.toRows)
private def box19941_0_gram37_run0 : Option (Grid 12) := box19941_0_gram37_run0Rows.map Grid.ofRows
private theorem box19941_0_gram37_run0_eq : (box19941_0_gram21_right.bind (run row19941Orientation.signs 3 0xb073708387b3)) = box19941_0_gram37_run0 := by decide +kernel

private theorem box19941_0_gram37_run : box19941_0_gram21_right.bind (run row19941Orientation.signs 3 0xb073708387b3) = box19941_0_gram37_run0 :=
  box19941_0_gram37_run0_eq

private def box19941_0_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram37_run0 0 0 1 11 (37405218451168) false).map Grid.toRows)
private def box19941_0_gram37_left : Option (Grid 12) := box19941_0_gram37_leftRows.map Grid.ofRows
private theorem box19941_0_gram37_left_eq : splitChild? row19941Orientation.signs box19941_0_gram37_run0 0 0 1 11 (37405218451168) false = box19941_0_gram37_left := by decide +kernel

private def box19941_0_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram37_run0 0 0 1 11 (37405218451168) true).map Grid.toRows)
private def box19941_0_gram37_right : Option (Grid 12) := box19941_0_gram37_rightRows.map Grid.ofRows
private theorem box19941_0_gram37_right_eq : splitChild? row19941Orientation.signs box19941_0_gram37_run0 0 0 1 11 (37405218451168) true = box19941_0_gram37_right := by decide +kernel

private def box19941_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram37_left.bind (run row19941Orientation.signs 14 0x6120605240b150b2b652b052b253437181b0b210b05274b1b231b031))).map Grid.toRows)
private def box19941_0_gram38_run0 : Option (Grid 12) := box19941_0_gram38_run0Rows.map Grid.ofRows
private theorem box19941_0_gram38_run0_eq : (box19941_0_gram37_left.bind (run row19941Orientation.signs 14 0x6120605240b150b2b652b052b253437181b0b210b05274b1b231b031)) = box19941_0_gram38_run0 := by decide +kernel

private theorem box19941_0_gram38_run : box19941_0_gram37_left.bind (run row19941Orientation.signs 14 0x6120605240b150b2b652b052b253437181b0b210b05274b1b231b031) = box19941_0_gram38_run0 :=
  box19941_0_gram38_run0_eq

private def box19941_0_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram38_run0 0 0 4 11 (37405218451168) false).map Grid.toRows)
private def box19941_0_gram38_left : Option (Grid 12) := box19941_0_gram38_leftRows.map Grid.ofRows
private theorem box19941_0_gram38_left_eq : splitChild? row19941Orientation.signs box19941_0_gram38_run0 0 0 4 11 (37405218451168) false = box19941_0_gram38_left := by decide +kernel

private def box19941_0_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram38_run0 0 0 4 11 (37405218451168) true).map Grid.toRows)
private def box19941_0_gram38_right : Option (Grid 12) := box19941_0_gram38_rightRows.map Grid.ofRows
private theorem box19941_0_gram38_right_eq : splitChild? row19941Orientation.signs box19941_0_gram38_run0 0 0 4 11 (37405218451168) true = box19941_0_gram38_right := by decide +kernel

private def box19941_0_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram38_left.bind (run row19941Orientation.signs 3 0x42b042b140b1))).map Grid.toRows)
private def box19941_0_gram39_run0 : Option (Grid 12) := box19941_0_gram39_run0Rows.map Grid.ofRows
private theorem box19941_0_gram39_run0_eq : (box19941_0_gram38_left.bind (run row19941Orientation.signs 3 0x42b042b140b1)) = box19941_0_gram39_run0 := by decide +kernel

private theorem box19941_0_gram39_run : box19941_0_gram38_left.bind (run row19941Orientation.signs 3 0x42b042b140b1) = box19941_0_gram39_run0 :=
  box19941_0_gram39_run0_eq

private def box19941_0_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram39_run0 0 0 3 11 (-120688909771575) false).map Grid.toRows)
private def box19941_0_gram39_left : Option (Grid 12) := box19941_0_gram39_leftRows.map Grid.ofRows
private theorem box19941_0_gram39_left_eq : splitChild? row19941Orientation.signs box19941_0_gram39_run0 0 0 3 11 (-120688909771575) false = box19941_0_gram39_left := by decide +kernel

private def box19941_0_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram39_run0 0 0 3 11 (-120688909771575) true).map Grid.toRows)
private def box19941_0_gram39_right : Option (Grid 12) := box19941_0_gram39_rightRows.map Grid.ofRows
private theorem box19941_0_gram39_right_eq : splitChild? row19941Orientation.signs box19941_0_gram39_run0 0 0 3 11 (-120688909771575) true = box19941_0_gram39_right := by decide +kernel

private def box19941_0_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram39_left.bind (run row19941Orientation.signs 15 0x4093908390626032324093b84296b943924364b093b8b94343b1b671b731))).map Grid.toRows)
private def box19941_0_gram40_run0 : Option (Grid 12) := box19941_0_gram40_run0Rows.map Grid.ofRows
private theorem box19941_0_gram40_run0_eq : (box19941_0_gram39_left.bind (run row19941Orientation.signs 15 0x4093908390626032324093b84296b943924364b093b8b94343b1b671b731)) = box19941_0_gram40_run0 := by decide +kernel

private theorem box19941_0_gram40_run : box19941_0_gram39_left.bind (run row19941Orientation.signs 15 0x4093908390626032324093b84296b943924364b093b8b94343b1b671b731) = box19941_0_gram40_run0 :=
  box19941_0_gram40_run0_eq

def box19941_0_gram40 : Tree 12 := .close 15 0x4093908390626032324093b84296b943924364b093b8b94343b1b671b731
private theorem box19941_0_gram40_checked : box19941_0_gram40.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram39_left = true :=
  Tree.checkToFrom_close_eq box19941_0_gram40_run (by decide +kernel)

private def box19941_0_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram39_right.bind (run row19941Orientation.signs 1 0x10b3))).map Grid.toRows)
private def box19941_0_gram41_run0 : Option (Grid 12) := box19941_0_gram41_run0Rows.map Grid.ofRows
private theorem box19941_0_gram41_run0_eq : (box19941_0_gram39_right.bind (run row19941Orientation.signs 1 0x10b3)) = box19941_0_gram41_run0 := by decide +kernel

private theorem box19941_0_gram41_run : box19941_0_gram39_right.bind (run row19941Orientation.signs 1 0x10b3) = box19941_0_gram41_run0 :=
  box19941_0_gram41_run0_eq

def box19941_0_gram41 : Tree 12 := .close 1 0x10b3
private theorem box19941_0_gram41_checked : box19941_0_gram41.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram39_right = true :=
  Tree.checkToFrom_close_eq box19941_0_gram41_run (by decide +kernel)

def box19941_0_gram39 : Tree 12 := .split 3 0x42b042b140b1 3 11 (-120688909771575) box19941_0_gram40 box19941_0_gram41
private theorem box19941_0_gram39_checked : box19941_0_gram39.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram38_left = true :=
  Tree.checkToFrom_split_eq box19941_0_gram39_run box19941_0_gram39_left_eq box19941_0_gram39_right_eq box19941_0_gram40_checked box19941_0_gram41_checked

private def box19941_0_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram38_right.bind (run row19941Orientation.signs 5 0xa5b1b7a1a1b4b7a474b1))).map Grid.toRows)
private def box19941_0_gram42_run0 : Option (Grid 12) := box19941_0_gram42_run0Rows.map Grid.ofRows
private theorem box19941_0_gram42_run0_eq : (box19941_0_gram38_right.bind (run row19941Orientation.signs 5 0xa5b1b7a1a1b4b7a474b1)) = box19941_0_gram42_run0 := by decide +kernel

private theorem box19941_0_gram42_run : box19941_0_gram38_right.bind (run row19941Orientation.signs 5 0xa5b1b7a1a1b4b7a474b1) = box19941_0_gram42_run0 :=
  box19941_0_gram42_run0_eq

private def box19941_0_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram42_run0 0 0 3 11 (-120688909771575) false).map Grid.toRows)
private def box19941_0_gram42_left : Option (Grid 12) := box19941_0_gram42_leftRows.map Grid.ofRows
private theorem box19941_0_gram42_left_eq : splitChild? row19941Orientation.signs box19941_0_gram42_run0 0 0 3 11 (-120688909771575) false = box19941_0_gram42_left := by decide +kernel

private def box19941_0_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram42_run0 0 0 3 11 (-120688909771575) true).map Grid.toRows)
private def box19941_0_gram42_right : Option (Grid 12) := box19941_0_gram42_rightRows.map Grid.ofRows
private theorem box19941_0_gram42_right_eq : splitChild? row19941Orientation.signs box19941_0_gram42_run0 0 0 3 11 (-120688909771575) true = box19941_0_gram42_right := by decide +kernel

private def box19941_0_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram42_left.bind (run row19941Orientation.signs 32 0x436063406498849686756375869487b360436532b7a16430649886756375869487b371b360526532854184b06430637550b2653263b1543161b075ba81b3b25343b1b671b731))).map Grid.toRows)
private def box19941_0_gram43_run0 : Option (Grid 12) := box19941_0_gram43_run0Rows.map Grid.ofRows
private theorem box19941_0_gram43_run0_eq : (box19941_0_gram42_left.bind (run row19941Orientation.signs 32 0x436063406498849686756375869487b360436532b7a16430649886756375869487b371b360526532854184b06430637550b2653263b1543161b075ba81b3b25343b1b671b731)) = box19941_0_gram43_run0 := by decide +kernel

private def box19941_0_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram43_run0.bind (run row19941Orientation.signs 3 0x436063406498))).map Grid.toRows)
private def box19941_0_gram43_run32 : Option (Grid 12) := box19941_0_gram43_run32Rows.map Grid.ofRows
private theorem box19941_0_gram43_run32_eq : (box19941_0_gram43_run0.bind (run row19941Orientation.signs 3 0x436063406498)) = box19941_0_gram43_run32 := by decide +kernel

private theorem box19941_0_gram43_run : box19941_0_gram42_left.bind (run row19941Orientation.signs 35 0x436063406498849686756375869487b360436532b7a16430649886756375869487b371b360526532854184b06430637550b2653263b1543161b075ba81b3b25343b1b671b731) = box19941_0_gram43_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x436063406498849686756375869487b360436532b7a16430649886756375869487b371b360526532854184b06430637550b2653263b1543161b075ba81b3b25343b1b671b731 box19941_0_gram43_run0_eq (box19941_0_gram43_run32_eq)

def box19941_0_gram43 : Tree 12 := .close 35 0x436063406498849686756375869487b360436532b7a16430649886756375869487b371b360526532854184b06430637550b2653263b1543161b075ba81b3b25343b1b671b731
private theorem box19941_0_gram43_checked : box19941_0_gram43.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram42_left = true :=
  Tree.checkToFrom_close_eq box19941_0_gram43_run (by decide +kernel)

private def box19941_0_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram42_right.bind (run row19941Orientation.signs 1 0x10b3))).map Grid.toRows)
private def box19941_0_gram44_run0 : Option (Grid 12) := box19941_0_gram44_run0Rows.map Grid.ofRows
private theorem box19941_0_gram44_run0_eq : (box19941_0_gram42_right.bind (run row19941Orientation.signs 1 0x10b3)) = box19941_0_gram44_run0 := by decide +kernel

private theorem box19941_0_gram44_run : box19941_0_gram42_right.bind (run row19941Orientation.signs 1 0x10b3) = box19941_0_gram44_run0 :=
  box19941_0_gram44_run0_eq

def box19941_0_gram44 : Tree 12 := .close 1 0x10b3
private theorem box19941_0_gram44_checked : box19941_0_gram44.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram42_right = true :=
  Tree.checkToFrom_close_eq box19941_0_gram44_run (by decide +kernel)

def box19941_0_gram42 : Tree 12 := .split 5 0xa5b1b7a1a1b4b7a474b1 3 11 (-120688909771575) box19941_0_gram43 box19941_0_gram44
private theorem box19941_0_gram42_checked : box19941_0_gram42.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram38_right = true :=
  Tree.checkToFrom_split_eq box19941_0_gram42_run box19941_0_gram42_left_eq box19941_0_gram42_right_eq box19941_0_gram43_checked box19941_0_gram44_checked

def box19941_0_gram38 : Tree 12 := .split 14 0x6120605240b150b2b652b052b253437181b0b210b05274b1b231b031 4 11 (37405218451168) box19941_0_gram39 box19941_0_gram42
private theorem box19941_0_gram38_checked : box19941_0_gram38.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram37_left = true :=
  Tree.checkToFrom_split_eq box19941_0_gram38_run box19941_0_gram38_left_eq box19941_0_gram38_right_eq box19941_0_gram39_checked box19941_0_gram42_checked

private def box19941_0_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram37_right.bind (run row19941Orientation.signs 9 0x74304351b073b65254b1b671b251b051b731))).map Grid.toRows)
private def box19941_0_gram45_run0 : Option (Grid 12) := box19941_0_gram45_run0Rows.map Grid.ofRows
private theorem box19941_0_gram45_run0_eq : (box19941_0_gram37_right.bind (run row19941Orientation.signs 9 0x74304351b073b65254b1b671b251b051b731)) = box19941_0_gram45_run0 := by decide +kernel

private theorem box19941_0_gram45_run : box19941_0_gram37_right.bind (run row19941Orientation.signs 9 0x74304351b073b65254b1b671b251b051b731) = box19941_0_gram45_run0 :=
  box19941_0_gram45_run0_eq

private def box19941_0_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram45_run0 0 0 4 11 (37405218451168) false).map Grid.toRows)
private def box19941_0_gram45_left : Option (Grid 12) := box19941_0_gram45_leftRows.map Grid.ofRows
private theorem box19941_0_gram45_left_eq : splitChild? row19941Orientation.signs box19941_0_gram45_run0 0 0 4 11 (37405218451168) false = box19941_0_gram45_left := by decide +kernel

private def box19941_0_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram45_run0 0 0 4 11 (37405218451168) true).map Grid.toRows)
private def box19941_0_gram45_right : Option (Grid 12) := box19941_0_gram45_rightRows.map Grid.ofRows
private theorem box19941_0_gram45_right_eq : splitChild? row19941Orientation.signs box19941_0_gram45_run0 0 0 4 11 (37405218451168) true = box19941_0_gram45_right := by decide +kernel

private theorem box19941_0_gram46_run : box19941_0_gram45_left.bind (run row19941Orientation.signs 0 0x0) = box19941_0_gram45_left :=
  run_from_zero row19941Orientation.signs 0 box19941_0_gram45_left

private def box19941_0_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram45_left 0 0 1 11 (49302888639797) false).map Grid.toRows)
private def box19941_0_gram46_left : Option (Grid 12) := box19941_0_gram46_leftRows.map Grid.ofRows
private theorem box19941_0_gram46_left_eq : splitChild? row19941Orientation.signs box19941_0_gram45_left 0 0 1 11 (49302888639797) false = box19941_0_gram46_left := by decide +kernel

private def box19941_0_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram45_left 0 0 1 11 (49302888639797) true).map Grid.toRows)
private def box19941_0_gram46_right : Option (Grid 12) := box19941_0_gram46_rightRows.map Grid.ofRows
private theorem box19941_0_gram46_right_eq : splitChild? row19941Orientation.signs box19941_0_gram45_left 0 0 1 11 (49302888639797) true = box19941_0_gram46_right := by decide +kernel

private def box19941_0_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram46_left.bind (run row19941Orientation.signs 4 0x105353b150b1b031))).map Grid.toRows)
private def box19941_0_gram47_run0 : Option (Grid 12) := box19941_0_gram47_run0Rows.map Grid.ofRows
private theorem box19941_0_gram47_run0_eq : (box19941_0_gram46_left.bind (run row19941Orientation.signs 4 0x105353b150b1b031)) = box19941_0_gram47_run0 := by decide +kernel

private theorem box19941_0_gram47_run : box19941_0_gram46_left.bind (run row19941Orientation.signs 4 0x105353b150b1b031) = box19941_0_gram47_run0 :=
  box19941_0_gram47_run0_eq

def box19941_0_gram47 : Tree 12 := .close 4 0x105353b150b1b031
private theorem box19941_0_gram47_checked : box19941_0_gram47.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram46_left = true :=
  Tree.checkToFrom_close_eq box19941_0_gram47_run (by decide +kernel)

private def box19941_0_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram46_right.bind (run row19941Orientation.signs 11 0x536253b13250531050b1b031b073705175baa5b4b731))).map Grid.toRows)
private def box19941_0_gram48_run0 : Option (Grid 12) := box19941_0_gram48_run0Rows.map Grid.ofRows
private theorem box19941_0_gram48_run0_eq : (box19941_0_gram46_right.bind (run row19941Orientation.signs 11 0x536253b13250531050b1b031b073705175baa5b4b731)) = box19941_0_gram48_run0 := by decide +kernel

private theorem box19941_0_gram48_run : box19941_0_gram46_right.bind (run row19941Orientation.signs 11 0x536253b13250531050b1b031b073705175baa5b4b731) = box19941_0_gram48_run0 :=
  box19941_0_gram48_run0_eq

def box19941_0_gram48 : Tree 12 := .close 11 0x536253b13250531050b1b031b073705175baa5b4b731
private theorem box19941_0_gram48_checked : box19941_0_gram48.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram46_right = true :=
  Tree.checkToFrom_close_eq box19941_0_gram48_run (by decide +kernel)

def box19941_0_gram46 : Tree 12 := .split 0 0x0 1 11 (49302888639797) box19941_0_gram47 box19941_0_gram48
private theorem box19941_0_gram46_checked : box19941_0_gram46.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram45_left = true :=
  Tree.checkToFrom_split_eq box19941_0_gram46_run box19941_0_gram46_left_eq box19941_0_gram46_right_eq box19941_0_gram47_checked box19941_0_gram48_checked

private def box19941_0_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram45_right.bind (run row19941Orientation.signs 32 0xb671b680b640b7306130632070a48694b754b6526052653274b184b064b074306320b310b210a0b4b7a4605274b170b150b140b1b031b073705175bab7a474b1a051743043b5a5b4a1b4b7a474b154b140b1))).map Grid.toRows)
private def box19941_0_gram49_run0 : Option (Grid 12) := box19941_0_gram49_run0Rows.map Grid.ofRows
private theorem box19941_0_gram49_run0_eq : (box19941_0_gram45_right.bind (run row19941Orientation.signs 32 0xb671b680b640b7306130632070a48694b754b6526052653274b184b064b074306320b310b210a0b4b7a4605274b170b150b140b1b031b073705175bab7a474b1a051743043b5a5b4a1b4b7a474b154b140b1)) = box19941_0_gram49_run0 := by decide +kernel

private def box19941_0_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram49_run0.bind (run row19941Orientation.signs 9 0xb671b680b640b7306130632070a48694b754))).map Grid.toRows)
private def box19941_0_gram49_run32 : Option (Grid 12) := box19941_0_gram49_run32Rows.map Grid.ofRows
private theorem box19941_0_gram49_run32_eq : (box19941_0_gram49_run0.bind (run row19941Orientation.signs 9 0xb671b680b640b7306130632070a48694b754)) = box19941_0_gram49_run32 := by decide +kernel

private theorem box19941_0_gram49_run : box19941_0_gram45_right.bind (run row19941Orientation.signs 41 0xb671b680b640b7306130632070a48694b754b6526052653274b184b064b074306320b310b210a0b4b7a4605274b170b150b140b1b031b073705175bab7a474b1a051743043b5a5b4a1b4b7a474b154b140b1) = box19941_0_gram49_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0xb671b680b640b7306130632070a48694b754b6526052653274b184b064b074306320b310b210a0b4b7a4605274b170b150b140b1b031b073705175bab7a474b1a051743043b5a5b4a1b4b7a474b154b140b1 box19941_0_gram49_run0_eq (box19941_0_gram49_run32_eq)

def box19941_0_gram49 : Tree 12 := .close 41 0xb671b680b640b7306130632070a48694b754b6526052653274b184b064b074306320b310b210a0b4b7a4605274b170b150b140b1b031b073705175bab7a474b1a051743043b5a5b4a1b4b7a474b154b140b1
private theorem box19941_0_gram49_checked : box19941_0_gram49.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram45_right = true :=
  Tree.checkToFrom_close_eq box19941_0_gram49_run (by decide +kernel)

def box19941_0_gram45 : Tree 12 := .split 9 0x74304351b073b65254b1b671b251b051b731 4 11 (37405218451168) box19941_0_gram46 box19941_0_gram49
private theorem box19941_0_gram45_checked : box19941_0_gram45.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram37_right = true :=
  Tree.checkToFrom_split_eq box19941_0_gram45_run box19941_0_gram45_left_eq box19941_0_gram45_right_eq box19941_0_gram46_checked box19941_0_gram49_checked

def box19941_0_gram37 : Tree 12 := .split 3 0xb073708387b3 1 11 (37405218451168) box19941_0_gram38 box19941_0_gram45
private theorem box19941_0_gram37_checked : box19941_0_gram37.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram21_right = true :=
  Tree.checkToFrom_split_eq box19941_0_gram37_run box19941_0_gram37_left_eq box19941_0_gram37_right_eq box19941_0_gram38_checked box19941_0_gram45_checked

def box19941_0_gram21 : Tree 12 := .split 0 0x0 3 11 (-132586579960204) box19941_0_gram22 box19941_0_gram37
private theorem box19941_0_gram21_checked : box19941_0_gram21.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram20_left = true :=
  Tree.checkToFrom_split_eq box19941_0_gram21_run box19941_0_gram21_left_eq box19941_0_gram21_right_eq box19941_0_gram22_checked box19941_0_gram37_checked

private def box19941_0_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram20_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_0_gram50_run0 : Option (Grid 12) := box19941_0_gram50_run0Rows.map Grid.ofRows
private theorem box19941_0_gram50_run0_eq : (box19941_0_gram20_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_0_gram50_run0 := by decide +kernel

private theorem box19941_0_gram50_run : box19941_0_gram20_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_0_gram50_run0 :=
  box19941_0_gram50_run0_eq

private def box19941_0_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram50_run0 0 0 3 11 (-132586579960204) false).map Grid.toRows)
private def box19941_0_gram50_left : Option (Grid 12) := box19941_0_gram50_leftRows.map Grid.ofRows
private theorem box19941_0_gram50_left_eq : splitChild? row19941Orientation.signs box19941_0_gram50_run0 0 0 3 11 (-132586579960204) false = box19941_0_gram50_left := by decide +kernel

private def box19941_0_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram50_run0 0 0 3 11 (-132586579960204) true).map Grid.toRows)
private def box19941_0_gram50_right : Option (Grid 12) := box19941_0_gram50_rightRows.map Grid.ofRows
private theorem box19941_0_gram50_right_eq : splitChild? row19941Orientation.signs box19941_0_gram50_run0 0 0 3 11 (-132586579960204) true = box19941_0_gram50_right := by decide +kernel

private def box19941_0_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram50_left.bind (run row19941Orientation.signs 8 0xb7a1b74174bab7a474b1b74174bab731))).map Grid.toRows)
private def box19941_0_gram51_run0 : Option (Grid 12) := box19941_0_gram51_run0Rows.map Grid.ofRows
private theorem box19941_0_gram51_run0_eq : (box19941_0_gram50_left.bind (run row19941Orientation.signs 8 0xb7a1b74174bab7a474b1b74174bab731)) = box19941_0_gram51_run0 := by decide +kernel

private theorem box19941_0_gram51_run : box19941_0_gram50_left.bind (run row19941Orientation.signs 8 0xb7a1b74174bab7a474b1b74174bab731) = box19941_0_gram51_run0 :=
  box19941_0_gram51_run0_eq

def box19941_0_gram51 : Tree 12 := .close 8 0xb7a1b74174bab7a474b1b74174bab731
private theorem box19941_0_gram51_checked : box19941_0_gram51.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram50_left = true :=
  Tree.checkToFrom_close_eq box19941_0_gram51_run (by decide +kernel)

private theorem box19941_0_gram52_run : box19941_0_gram50_right.bind (run row19941Orientation.signs 0 0x0) = box19941_0_gram50_right :=
  run_from_zero row19941Orientation.signs 0 box19941_0_gram50_right

private def box19941_0_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram50_right 0 0 4 11 (84995899205686) false).map Grid.toRows)
private def box19941_0_gram52_left : Option (Grid 12) := box19941_0_gram52_leftRows.map Grid.ofRows
private theorem box19941_0_gram52_left_eq : splitChild? row19941Orientation.signs box19941_0_gram50_right 0 0 4 11 (84995899205686) false = box19941_0_gram52_left := by decide +kernel

private def box19941_0_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram50_right 0 0 4 11 (84995899205686) true).map Grid.toRows)
private def box19941_0_gram52_right : Option (Grid 12) := box19941_0_gram52_rightRows.map Grid.ofRows
private theorem box19941_0_gram52_right_eq : splitChild? row19941Orientation.signs box19941_0_gram50_right 0 0 4 11 (84995899205686) true = box19941_0_gram52_right := by decide +kernel

private def box19941_0_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram52_left.bind (run row19941Orientation.signs 12 0xb07370b1b073b052b27143b770b4b073b7a1a1b4b7a474b1))).map Grid.toRows)
private def box19941_0_gram53_run0 : Option (Grid 12) := box19941_0_gram53_run0Rows.map Grid.ofRows
private theorem box19941_0_gram53_run0_eq : (box19941_0_gram52_left.bind (run row19941Orientation.signs 12 0xb07370b1b073b052b27143b770b4b073b7a1a1b4b7a474b1)) = box19941_0_gram53_run0 := by decide +kernel

private theorem box19941_0_gram53_run : box19941_0_gram52_left.bind (run row19941Orientation.signs 12 0xb07370b1b073b052b27143b770b4b073b7a1a1b4b7a474b1) = box19941_0_gram53_run0 :=
  box19941_0_gram53_run0_eq

private def box19941_0_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram53_run0 0 0 1 11 (37405218451168) false).map Grid.toRows)
private def box19941_0_gram53_left : Option (Grid 12) := box19941_0_gram53_leftRows.map Grid.ofRows
private theorem box19941_0_gram53_left_eq : splitChild? row19941Orientation.signs box19941_0_gram53_run0 0 0 1 11 (37405218451168) false = box19941_0_gram53_left := by decide +kernel

private def box19941_0_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram53_run0 0 0 1 11 (37405218451168) true).map Grid.toRows)
private def box19941_0_gram53_right : Option (Grid 12) := box19941_0_gram53_rightRows.map Grid.ofRows
private theorem box19941_0_gram53_right_eq : splitChild? row19941Orientation.signs box19941_0_gram53_run0 0 0 1 11 (37405218451168) true = box19941_0_gram53_right := by decide +kernel

private def box19941_0_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram53_left.bind (run row19941Orientation.signs 32 0x85b7a087b073215350b26152b0527532653221b0b780632087b3b073b253b05260523210b253215350b221b0b780321087b3b07372b170b1a8b021b0b78087b3b073b052a0b170b1b7a171b3a073b253b052a5b1b7a1b210a3b4a1b4b05243b1b731b031b210))).map Grid.toRows)
private def box19941_0_gram54_run0 : Option (Grid 12) := box19941_0_gram54_run0Rows.map Grid.ofRows
private theorem box19941_0_gram54_run0_eq : (box19941_0_gram53_left.bind (run row19941Orientation.signs 32 0x85b7a087b073215350b26152b0527532653221b0b780632087b3b073b253b05260523210b253215350b221b0b780321087b3b07372b170b1a8b021b0b78087b3b073b052a0b170b1b7a171b3a073b253b052a5b1b7a1b210a3b4a1b4b05243b1b731b031b210)) = box19941_0_gram54_run0 := by decide +kernel

private def box19941_0_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram54_run0.bind (run row19941Orientation.signs 19 0x85b7a087b073215350b26152b0527532653221b0b780632087b3b073b253b05260523210b253))).map Grid.toRows)
private def box19941_0_gram54_run32 : Option (Grid 12) := box19941_0_gram54_run32Rows.map Grid.ofRows
private theorem box19941_0_gram54_run32_eq : (box19941_0_gram54_run0.bind (run row19941Orientation.signs 19 0x85b7a087b073215350b26152b0527532653221b0b780632087b3b073b253b05260523210b253)) = box19941_0_gram54_run32 := by decide +kernel

private theorem box19941_0_gram54_run : box19941_0_gram53_left.bind (run row19941Orientation.signs 51 0x85b7a087b073215350b26152b0527532653221b0b780632087b3b073b253b05260523210b253215350b221b0b780321087b3b07372b170b1a8b021b0b78087b3b073b052a0b170b1b7a171b3a073b253b052a5b1b7a1b210a3b4a1b4b05243b1b731b031b210) = box19941_0_gram54_run32 :=
  run_from_eq row19941Orientation.signs 32 19 0x85b7a087b073215350b26152b0527532653221b0b780632087b3b073b253b05260523210b253215350b221b0b780321087b3b07372b170b1a8b021b0b78087b3b073b052a0b170b1b7a171b3a073b253b052a5b1b7a1b210a3b4a1b4b05243b1b731b031b210 box19941_0_gram54_run0_eq (box19941_0_gram54_run32_eq)

private def box19941_0_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram54_run32 0 0 3 11 (-120688909771575) false).map Grid.toRows)
private def box19941_0_gram54_left : Option (Grid 12) := box19941_0_gram54_leftRows.map Grid.ofRows
private theorem box19941_0_gram54_left_eq : splitChild? row19941Orientation.signs box19941_0_gram54_run32 0 0 3 11 (-120688909771575) false = box19941_0_gram54_left := by decide +kernel

private def box19941_0_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram54_run32 0 0 3 11 (-120688909771575) true).map Grid.toRows)
private def box19941_0_gram54_right : Option (Grid 12) := box19941_0_gram54_rightRows.map Grid.ofRows
private theorem box19941_0_gram54_right_eq : splitChild? row19941Orientation.signs box19941_0_gram54_run32 0 0 3 11 (-120688909771575) true = box19941_0_gram54_right := by decide +kernel

private def box19941_0_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram54_left.bind (run row19941Orientation.signs 32 0x643263403210649884b7427686756375869487b360526532603274b163b140b1b7a1502184b042b061b021b064306320321075ba74ba85b7a58787b371b3b0732153b65260527532603243b172b170b140b1b671b731a8b021b03210))).map Grid.toRows)
private def box19941_0_gram55_run0 : Option (Grid 12) := box19941_0_gram55_run0Rows.map Grid.ofRows
private theorem box19941_0_gram55_run0_eq : (box19941_0_gram54_left.bind (run row19941Orientation.signs 32 0x643263403210649884b7427686756375869487b360526532603274b163b140b1b7a1502184b042b061b021b064306320321075ba74ba85b7a58787b371b3b0732153b65260527532603243b172b170b140b1b671b731a8b021b03210)) = box19941_0_gram55_run0 := by decide +kernel

private def box19941_0_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram55_run0.bind (run row19941Orientation.signs 14 0x643263403210649884b7427686756375869487b360526532603274b1))).map Grid.toRows)
private def box19941_0_gram55_run32 : Option (Grid 12) := box19941_0_gram55_run32Rows.map Grid.ofRows
private theorem box19941_0_gram55_run32_eq : (box19941_0_gram55_run0.bind (run row19941Orientation.signs 14 0x643263403210649884b7427686756375869487b360526532603274b1)) = box19941_0_gram55_run32 := by decide +kernel

private theorem box19941_0_gram55_run : box19941_0_gram54_left.bind (run row19941Orientation.signs 46 0x643263403210649884b7427686756375869487b360526532603274b163b140b1b7a1502184b042b061b021b064306320321075ba74ba85b7a58787b371b3b0732153b65260527532603243b172b170b140b1b671b731a8b021b03210) = box19941_0_gram55_run32 :=
  run_from_eq row19941Orientation.signs 32 14 0x643263403210649884b7427686756375869487b360526532603274b163b140b1b7a1502184b042b061b021b064306320321075ba74ba85b7a58787b371b3b0732153b65260527532603243b172b170b140b1b671b731a8b021b03210 box19941_0_gram55_run0_eq (box19941_0_gram55_run32_eq)

def box19941_0_gram55 : Tree 12 := .close 46 0x643263403210649884b7427686756375869487b360526532603274b163b140b1b7a1502184b042b061b021b064306320321075ba74ba85b7a58787b371b3b0732153b65260527532603243b172b170b140b1b671b731a8b021b03210
private theorem box19941_0_gram55_checked : box19941_0_gram55.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram54_left = true :=
  Tree.checkToFrom_close_eq box19941_0_gram55_run (by decide +kernel)

private def box19941_0_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram54_right.bind (run row19941Orientation.signs 1 0x10b3))).map Grid.toRows)
private def box19941_0_gram56_run0 : Option (Grid 12) := box19941_0_gram56_run0Rows.map Grid.ofRows
private theorem box19941_0_gram56_run0_eq : (box19941_0_gram54_right.bind (run row19941Orientation.signs 1 0x10b3)) = box19941_0_gram56_run0 := by decide +kernel

private theorem box19941_0_gram56_run : box19941_0_gram54_right.bind (run row19941Orientation.signs 1 0x10b3) = box19941_0_gram56_run0 :=
  box19941_0_gram56_run0_eq

def box19941_0_gram56 : Tree 12 := .close 1 0x10b3
private theorem box19941_0_gram56_checked : box19941_0_gram56.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram54_right = true :=
  Tree.checkToFrom_close_eq box19941_0_gram56_run (by decide +kernel)

def box19941_0_gram54 : Tree 12 := .split 51 0x85b7a087b073215350b26152b0527532653221b0b780632087b3b073b253b05260523210b253215350b221b0b780321087b3b07372b170b1a8b021b0b78087b3b073b052a0b170b1b7a171b3a073b253b052a5b1b7a1b210a3b4a1b4b05243b1b731b031b210 3 11 (-120688909771575) box19941_0_gram55 box19941_0_gram56
private theorem box19941_0_gram54_checked : box19941_0_gram54.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram53_left = true :=
  Tree.checkToFrom_split_eq box19941_0_gram54_run box19941_0_gram54_left_eq box19941_0_gram54_right_eq box19941_0_gram55_checked box19941_0_gram56_checked

private def box19941_0_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram53_right.bind (run row19941Orientation.signs 5 0x10b5b07370b150b1b051))).map Grid.toRows)
private def box19941_0_gram57_run0 : Option (Grid 12) := box19941_0_gram57_run0Rows.map Grid.ofRows
private theorem box19941_0_gram57_run0_eq : (box19941_0_gram53_right.bind (run row19941Orientation.signs 5 0x10b5b07370b150b1b051)) = box19941_0_gram57_run0 := by decide +kernel

private theorem box19941_0_gram57_run : box19941_0_gram53_right.bind (run row19941Orientation.signs 5 0x10b5b07370b150b1b051) = box19941_0_gram57_run0 :=
  box19941_0_gram57_run0_eq

def box19941_0_gram57 : Tree 12 := .close 5 0x10b5b07370b150b1b051
private theorem box19941_0_gram57_checked : box19941_0_gram57.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram53_right = true :=
  Tree.checkToFrom_close_eq box19941_0_gram57_run (by decide +kernel)

def box19941_0_gram53 : Tree 12 := .split 12 0xb07370b1b073b052b27143b770b4b073b7a1a1b4b7a474b1 1 11 (37405218451168) box19941_0_gram54 box19941_0_gram57
private theorem box19941_0_gram53_checked : box19941_0_gram53.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram52_left = true :=
  Tree.checkToFrom_split_eq box19941_0_gram53_run box19941_0_gram53_left_eq box19941_0_gram53_right_eq box19941_0_gram54_checked box19941_0_gram57_checked

private def box19941_0_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram52_right.bind (run row19941Orientation.signs 32 0x85b784b7637575b4a1b487b374b371b3b173b073b052653274b170b1b7a1b21054b7637575b4a1b474b371b3b173b073b052653274b170b1b7a154b7637575b4a1b474b371b3b173653274b1b7a1b210637575b4a1b474b371b3b173b073b052653274b170b1b7a1b21054b7637575b4a1b474b371b3b173b0526532b7a1b210637575b4a1b474b354b371b3b173b0736532637575b4653274b143b170b1b7a1637575b4a1b474b354b371b3b173b7a1a1b471b3b173b052753274b143b172b1b7a1b27154b743b7a1b474b371b3b173753274b172b1b7a1a1b454b1))).map Grid.toRows)
private def box19941_0_gram58_run0 : Option (Grid 12) := box19941_0_gram58_run0Rows.map Grid.ofRows
private theorem box19941_0_gram58_run0_eq : (box19941_0_gram52_right.bind (run row19941Orientation.signs 32 0x85b784b7637575b4a1b487b374b371b3b173b073b052653274b170b1b7a1b21054b7637575b4a1b474b371b3b173b073b052653274b170b1b7a154b7637575b4a1b474b371b3b173653274b1b7a1b210637575b4a1b474b371b3b173b073b052653274b170b1b7a1b21054b7637575b4a1b474b371b3b173b0526532b7a1b210637575b4a1b474b354b371b3b173b0736532637575b4653274b143b170b1b7a1637575b4a1b474b354b371b3b173b7a1a1b471b3b173b052753274b143b172b1b7a1b27154b743b7a1b474b371b3b173753274b172b1b7a1a1b454b1)) = box19941_0_gram58_run0 := by decide +kernel

private def box19941_0_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram58_run0.bind (run row19941Orientation.signs 32 0x85b784b7637575b4a1b487b374b371b3b173b073b052653274b170b1b7a1b21054b7637575b4a1b474b371b3b173b073b052653274b170b1b7a154b7637575b4a1b474b371b3b173653274b1b7a1b210637575b4a1b474b371b3b173b073b052653274b170b1b7a1b21054b7637575b4a1b474b371b3b173b0526532b7a1b210637575b4a1b474b354b371b3b173b0736532637575b4653274b143b1))).map Grid.toRows)
private def box19941_0_gram58_run32 : Option (Grid 12) := box19941_0_gram58_run32Rows.map Grid.ofRows
private theorem box19941_0_gram58_run32_eq : (box19941_0_gram58_run0.bind (run row19941Orientation.signs 32 0x85b784b7637575b4a1b487b374b371b3b173b073b052653274b170b1b7a1b21054b7637575b4a1b474b371b3b173b073b052653274b170b1b7a154b7637575b4a1b474b371b3b173653274b1b7a1b210637575b4a1b474b371b3b173b073b052653274b170b1b7a1b21054b7637575b4a1b474b371b3b173b0526532b7a1b210637575b4a1b474b354b371b3b173b0736532637575b4653274b143b1)) = box19941_0_gram58_run32 := by decide +kernel

private def box19941_0_gram58_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram58_run32.bind (run row19941Orientation.signs 32 0x85b784b7637575b4a1b487b374b371b3b173b073b052653274b170b1b7a1b21054b7637575b4a1b474b371b3b173b073b052653274b170b1b7a154b7637575b4a1b474b371b3b173653274b1b7a1b210637575b4a1b474b371b3b173))).map Grid.toRows)
private def box19941_0_gram58_run64 : Option (Grid 12) := box19941_0_gram58_run64Rows.map Grid.ofRows
private theorem box19941_0_gram58_run64_eq : (box19941_0_gram58_run32.bind (run row19941Orientation.signs 32 0x85b784b7637575b4a1b487b374b371b3b173b073b052653274b170b1b7a1b21054b7637575b4a1b474b371b3b173b073b052653274b170b1b7a154b7637575b4a1b474b371b3b173653274b1b7a1b210637575b4a1b474b371b3b173)) = box19941_0_gram58_run64 := by decide +kernel

private def box19941_0_gram58_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram58_run64.bind (run row19941Orientation.signs 14 0x85b784b7637575b4a1b487b374b371b3b173b073b052653274b170b1))).map Grid.toRows)
private def box19941_0_gram58_run96 : Option (Grid 12) := box19941_0_gram58_run96Rows.map Grid.ofRows
private theorem box19941_0_gram58_run96_eq : (box19941_0_gram58_run64.bind (run row19941Orientation.signs 14 0x85b784b7637575b4a1b487b374b371b3b173b073b052653274b170b1)) = box19941_0_gram58_run96 := by decide +kernel

private theorem box19941_0_gram58_run : box19941_0_gram52_right.bind (run row19941Orientation.signs 110 0x85b784b7637575b4a1b487b374b371b3b173b073b052653274b170b1b7a1b21054b7637575b4a1b474b371b3b173b073b052653274b170b1b7a154b7637575b4a1b474b371b3b173653274b1b7a1b210637575b4a1b474b371b3b173b073b052653274b170b1b7a1b21054b7637575b4a1b474b371b3b173b0526532b7a1b210637575b4a1b474b354b371b3b173b0736532637575b4653274b143b170b1b7a1637575b4a1b474b354b371b3b173b7a1a1b471b3b173b052753274b143b172b1b7a1b27154b743b7a1b474b371b3b173753274b172b1b7a1a1b454b1) = box19941_0_gram58_run96 :=
  run_from_eq row19941Orientation.signs 32 78 0x85b784b7637575b4a1b487b374b371b3b173b073b052653274b170b1b7a1b21054b7637575b4a1b474b371b3b173b073b052653274b170b1b7a154b7637575b4a1b474b371b3b173653274b1b7a1b210637575b4a1b474b371b3b173b073b052653274b170b1b7a1b21054b7637575b4a1b474b371b3b173b0526532b7a1b210637575b4a1b474b354b371b3b173b0736532637575b4653274b143b170b1b7a1637575b4a1b474b354b371b3b173b7a1a1b471b3b173b052753274b143b172b1b7a1b27154b743b7a1b474b371b3b173753274b172b1b7a1a1b454b1 box19941_0_gram58_run0_eq (run_from_eq row19941Orientation.signs 32 46 0x85b784b7637575b4a1b487b374b371b3b173b073b052653274b170b1b7a1b21054b7637575b4a1b474b371b3b173b073b052653274b170b1b7a154b7637575b4a1b474b371b3b173653274b1b7a1b210637575b4a1b474b371b3b173b073b052653274b170b1b7a1b21054b7637575b4a1b474b371b3b173b0526532b7a1b210637575b4a1b474b354b371b3b173b0736532637575b4653274b143b1 box19941_0_gram58_run32_eq (run_from_eq row19941Orientation.signs 32 14 0x85b784b7637575b4a1b487b374b371b3b173b073b052653274b170b1b7a1b21054b7637575b4a1b474b371b3b173b073b052653274b170b1b7a154b7637575b4a1b474b371b3b173653274b1b7a1b210637575b4a1b474b371b3b173 box19941_0_gram58_run64_eq (box19941_0_gram58_run96_eq)))

private def box19941_0_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram58_run96 0 0 1 11 (30683034093598) false).map Grid.toRows)
private def box19941_0_gram58_left : Option (Grid 12) := box19941_0_gram58_leftRows.map Grid.ofRows
private theorem box19941_0_gram58_left_eq : splitChild? row19941Orientation.signs box19941_0_gram58_run96 0 0 1 11 (30683034093598) false = box19941_0_gram58_left := by decide +kernel

private def box19941_0_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram58_run96 0 0 1 11 (30683034093598) true).map Grid.toRows)
private def box19941_0_gram58_right : Option (Grid 12) := box19941_0_gram58_rightRows.map Grid.ofRows
private theorem box19941_0_gram58_right_eq : splitChild? row19941Orientation.signs box19941_0_gram58_run96 0 0 1 11 (30683034093598) true = box19941_0_gram58_right := by decide +kernel

private def box19941_0_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram58_left.bind (run row19941Orientation.signs 32 0x643064988496867575b4869487b374b3845364536052653274b1b7a150413210649885b784b78675637575b4a1b4869487b374b371b384536453653274b154b143b140b1b7a1b731b03121b0))).map Grid.toRows)
private def box19941_0_gram59_run0 : Option (Grid 12) := box19941_0_gram59_run0Rows.map Grid.ofRows
private theorem box19941_0_gram59_run0_eq : (box19941_0_gram58_left.bind (run row19941Orientation.signs 32 0x643064988496867575b4869487b374b3845364536052653274b1b7a150413210649885b784b78675637575b4a1b4869487b374b371b384536453653274b154b143b140b1b7a1b731b03121b0)) = box19941_0_gram59_run0 := by decide +kernel

private def box19941_0_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram59_run0.bind (run row19941Orientation.signs 6 0x643064988496867575b48694))).map Grid.toRows)
private def box19941_0_gram59_run32 : Option (Grid 12) := box19941_0_gram59_run32Rows.map Grid.ofRows
private theorem box19941_0_gram59_run32_eq : (box19941_0_gram59_run0.bind (run row19941Orientation.signs 6 0x643064988496867575b48694)) = box19941_0_gram59_run32 := by decide +kernel

private theorem box19941_0_gram59_run : box19941_0_gram58_left.bind (run row19941Orientation.signs 38 0x643064988496867575b4869487b374b3845364536052653274b1b7a150413210649885b784b78675637575b4a1b4869487b374b371b384536453653274b154b143b140b1b7a1b731b03121b0) = box19941_0_gram59_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x643064988496867575b4869487b374b3845364536052653274b1b7a150413210649885b784b78675637575b4a1b4869487b374b371b384536453653274b154b143b140b1b7a1b731b03121b0 box19941_0_gram59_run0_eq (box19941_0_gram59_run32_eq)

def box19941_0_gram59 : Tree 12 := .close 38 0x643064988496867575b4869487b374b3845364536052653274b1b7a150413210649885b784b78675637575b4a1b4869487b374b371b384536453653274b154b143b140b1b7a1b731b03121b0
private theorem box19941_0_gram59_checked : box19941_0_gram59.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram58_left = true :=
  Tree.checkToFrom_close_eq box19941_0_gram59_run (by decide +kernel)

private def box19941_0_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram58_right.bind (run row19941Orientation.signs 4 0xb07370b1b051b731))).map Grid.toRows)
private def box19941_0_gram60_run0 : Option (Grid 12) := box19941_0_gram60_run0Rows.map Grid.ofRows
private theorem box19941_0_gram60_run0_eq : (box19941_0_gram58_right.bind (run row19941Orientation.signs 4 0xb07370b1b051b731)) = box19941_0_gram60_run0 := by decide +kernel

private theorem box19941_0_gram60_run : box19941_0_gram58_right.bind (run row19941Orientation.signs 4 0xb07370b1b051b731) = box19941_0_gram60_run0 :=
  box19941_0_gram60_run0_eq

def box19941_0_gram60 : Tree 12 := .close 4 0xb07370b1b051b731
private theorem box19941_0_gram60_checked : box19941_0_gram60.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram58_right = true :=
  Tree.checkToFrom_close_eq box19941_0_gram60_run (by decide +kernel)

def box19941_0_gram58 : Tree 12 := .split 110 0x85b784b7637575b4a1b487b374b371b3b173b073b052653274b170b1b7a1b21054b7637575b4a1b474b371b3b173b073b052653274b170b1b7a154b7637575b4a1b474b371b3b173653274b1b7a1b210637575b4a1b474b371b3b173b073b052653274b170b1b7a1b21054b7637575b4a1b474b371b3b173b0526532b7a1b210637575b4a1b474b354b371b3b173b0736532637575b4653274b143b170b1b7a1637575b4a1b474b354b371b3b173b7a1a1b471b3b173b052753274b143b172b1b7a1b27154b743b7a1b474b371b3b173753274b172b1b7a1a1b454b1 1 11 (30683034093598) box19941_0_gram59 box19941_0_gram60
private theorem box19941_0_gram58_checked : box19941_0_gram58.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram52_right = true :=
  Tree.checkToFrom_split_eq box19941_0_gram58_run box19941_0_gram58_left_eq box19941_0_gram58_right_eq box19941_0_gram59_checked box19941_0_gram60_checked

def box19941_0_gram52 : Tree 12 := .split 0 0x0 4 11 (84995899205686) box19941_0_gram53 box19941_0_gram58
private theorem box19941_0_gram52_checked : box19941_0_gram52.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram50_right = true :=
  Tree.checkToFrom_split_eq box19941_0_gram52_run box19941_0_gram52_left_eq box19941_0_gram52_right_eq box19941_0_gram53_checked box19941_0_gram58_checked

def box19941_0_gram50 : Tree 12 := .split 1 0xa1b4 3 11 (-132586579960204) box19941_0_gram51 box19941_0_gram52
private theorem box19941_0_gram50_checked : box19941_0_gram50.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram20_right = true :=
  Tree.checkToFrom_split_eq box19941_0_gram50_run box19941_0_gram50_left_eq box19941_0_gram50_right_eq box19941_0_gram51_checked box19941_0_gram52_checked

def box19941_0_gram20 : Tree 12 := .split 0 0x0 4 11 (61200558828427) box19941_0_gram21 box19941_0_gram50
theorem box19941_0_gram20_checked : box19941_0_gram20.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box19941_0_gram20_run box19941_0_gram20_left_eq box19941_0_gram20_right_eq box19941_0_gram21_checked box19941_0_gram50_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
