module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box10.Bounds

/-! # Gram checks for row 27516 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27516_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram20_left.bind (run row27516Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27516_10_gram21_run0 : Option (Grid 12) := box27516_10_gram21_run0Rows.map Grid.ofRows
private theorem box27516_10_gram21_run0_eq : (box27516_10_gram20_left.bind (run row27516Orientation.signs 1 0x7194)) = box27516_10_gram21_run0 := by decide +kernel

private theorem box27516_10_gram21_run : box27516_10_gram20_left.bind (run row27516Orientation.signs 1 0x7194) = box27516_10_gram21_run0 :=
  box27516_10_gram21_run0_eq

private def box27516_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram21_run0 0 0 5 9 (-64483923815178) false).map Grid.toRows)
private def box27516_10_gram21_left : Option (Grid 12) := box27516_10_gram21_leftRows.map Grid.ofRows
private theorem box27516_10_gram21_left_eq : splitChild? row27516Orientation.signs box27516_10_gram21_run0 0 0 5 9 (-64483923815178) false = box27516_10_gram21_left := by decide +kernel

private def box27516_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram21_run0 0 0 5 9 (-64483923815178) true).map Grid.toRows)
private def box27516_10_gram21_right : Option (Grid 12) := box27516_10_gram21_rightRows.map Grid.ofRows
private theorem box27516_10_gram21_right_eq : splitChild? row27516Orientation.signs box27516_10_gram21_run0 0 0 5 9 (-64483923815178) true = box27516_10_gram21_right := by decide +kernel

private theorem box27516_10_gram22_run : box27516_10_gram21_left.bind (run row27516Orientation.signs 0 0x0) = box27516_10_gram21_left :=
  run_from_zero row27516Orientation.signs 0 box27516_10_gram21_left

private def box27516_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram21_left 0 0 1 9 (91454273992237) false).map Grid.toRows)
private def box27516_10_gram22_left : Option (Grid 12) := box27516_10_gram22_leftRows.map Grid.ofRows
private theorem box27516_10_gram22_left_eq : splitChild? row27516Orientation.signs box27516_10_gram21_left 0 0 1 9 (91454273992237) false = box27516_10_gram22_left := by decide +kernel

private def box27516_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram21_left 0 0 1 9 (91454273992237) true).map Grid.toRows)
private def box27516_10_gram22_right : Option (Grid 12) := box27516_10_gram22_rightRows.map Grid.ofRows
private theorem box27516_10_gram22_right_eq : splitChild? row27516Orientation.signs box27516_10_gram21_left 0 0 1 9 (91454273992237) true = box27516_10_gram22_right := by decide +kernel

private def box27516_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram22_left.bind (run row27516Orientation.signs 12 0x65b963947194609491848493819343917091409196419041))).map Grid.toRows)
private def box27516_10_gram23_run0 : Option (Grid 12) := box27516_10_gram23_run0Rows.map Grid.ofRows
private theorem box27516_10_gram23_run0_eq : (box27516_10_gram22_left.bind (run row27516Orientation.signs 12 0x65b963947194609491848493819343917091409196419041)) = box27516_10_gram23_run0 := by decide +kernel

private theorem box27516_10_gram23_run : box27516_10_gram22_left.bind (run row27516Orientation.signs 12 0x65b963947194609491848493819343917091409196419041) = box27516_10_gram23_run0 :=
  box27516_10_gram23_run0_eq

private def box27516_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram23_run0 0 0 5 9 (-84523026290642) false).map Grid.toRows)
private def box27516_10_gram23_left : Option (Grid 12) := box27516_10_gram23_leftRows.map Grid.ofRows
private theorem box27516_10_gram23_left_eq : splitChild? row27516Orientation.signs box27516_10_gram23_run0 0 0 5 9 (-84523026290642) false = box27516_10_gram23_left := by decide +kernel

private def box27516_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram23_run0 0 0 5 9 (-84523026290642) true).map Grid.toRows)
private def box27516_10_gram23_right : Option (Grid 12) := box27516_10_gram23_rightRows.map Grid.ofRows
private theorem box27516_10_gram23_right_eq : splitChild? row27516Orientation.signs box27516_10_gram23_run0 0 0 5 9 (-84523026290642) true = box27516_10_gram23_right := by decide +kernel

private def box27516_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram23_left.bind (run row27516Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27516_10_gram24_run0 : Option (Grid 12) := box27516_10_gram24_run0Rows.map Grid.ofRows
private theorem box27516_10_gram24_run0_eq : (box27516_10_gram23_left.bind (run row27516Orientation.signs 1 0x8593)) = box27516_10_gram24_run0 := by decide +kernel

private theorem box27516_10_gram24_run : box27516_10_gram23_left.bind (run row27516Orientation.signs 1 0x8593) = box27516_10_gram24_run0 :=
  box27516_10_gram24_run0_eq

private def box27516_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram24_run0 0 0 1 9 (73082236904406) false).map Grid.toRows)
private def box27516_10_gram24_left : Option (Grid 12) := box27516_10_gram24_leftRows.map Grid.ofRows
private theorem box27516_10_gram24_left_eq : splitChild? row27516Orientation.signs box27516_10_gram24_run0 0 0 1 9 (73082236904406) false = box27516_10_gram24_left := by decide +kernel

private def box27516_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram24_run0 0 0 1 9 (73082236904406) true).map Grid.toRows)
private def box27516_10_gram24_right : Option (Grid 12) := box27516_10_gram24_rightRows.map Grid.ofRows
private theorem box27516_10_gram24_right_eq : splitChild? row27516Orientation.signs box27516_10_gram24_run0 0 0 1 9 (73082236904406) true = box27516_10_gram24_right := by decide +kernel

private def box27516_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram24_left.bind (run row27516Orientation.signs 22 0x87a585938591539187417590719075a881947194918485938493706276918591539143915091874190417190))).map Grid.toRows)
private def box27516_10_gram25_run0 : Option (Grid 12) := box27516_10_gram25_run0Rows.map Grid.ofRows
private theorem box27516_10_gram25_run0_eq : (box27516_10_gram24_left.bind (run row27516Orientation.signs 22 0x87a585938591539187417590719075a881947194918485938493706276918591539143915091874190417190)) = box27516_10_gram25_run0 := by decide +kernel

private theorem box27516_10_gram25_run : box27516_10_gram24_left.bind (run row27516Orientation.signs 22 0x87a585938591539187417590719075a881947194918485938493706276918591539143915091874190417190) = box27516_10_gram25_run0 :=
  box27516_10_gram25_run0_eq

def box27516_10_gram25 : Tree 12 := .close 22 0x87a585938591539187417590719075a881947194918485938493706276918591539143915091874190417190
private theorem box27516_10_gram25_checked : box27516_10_gram25.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram24_left = true :=
  Tree.checkToFrom_close_eq box27516_10_gram25_run (by decide +kernel)

private def box27516_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram24_right.bind (run row27516Orientation.signs 24 0x6094706276919641609461749641719070627691719060946174706276919641617476918091719060948193a0839031))).map Grid.toRows)
private def box27516_10_gram26_run0 : Option (Grid 12) := box27516_10_gram26_run0Rows.map Grid.ofRows
private theorem box27516_10_gram26_run0_eq : (box27516_10_gram24_right.bind (run row27516Orientation.signs 24 0x6094706276919641609461749641719070627691719060946174706276919641617476918091719060948193a0839031)) = box27516_10_gram26_run0 := by decide +kernel

private theorem box27516_10_gram26_run : box27516_10_gram24_right.bind (run row27516Orientation.signs 24 0x6094706276919641609461749641719070627691719060946174706276919641617476918091719060948193a0839031) = box27516_10_gram26_run0 :=
  box27516_10_gram26_run0_eq

private def box27516_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram26_run0 0 0 5 9 (-94542577528374) false).map Grid.toRows)
private def box27516_10_gram26_left : Option (Grid 12) := box27516_10_gram26_leftRows.map Grid.ofRows
private theorem box27516_10_gram26_left_eq : splitChild? row27516Orientation.signs box27516_10_gram26_run0 0 0 5 9 (-94542577528374) false = box27516_10_gram26_left := by decide +kernel

private def box27516_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram26_run0 0 0 5 9 (-94542577528374) true).map Grid.toRows)
private def box27516_10_gram26_right : Option (Grid 12) := box27516_10_gram26_rightRows.map Grid.ofRows
private theorem box27516_10_gram26_right_eq : splitChild? row27516Orientation.signs box27516_10_gram26_run0 0 0 5 9 (-94542577528374) true = box27516_10_gram26_right := by decide +kernel

private theorem box27516_10_gram27_run : box27516_10_gram26_left.bind (run row27516Orientation.signs 0 0x0) = box27516_10_gram26_left :=
  run_from_zero row27516Orientation.signs 0 box27516_10_gram26_left

private def box27516_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram26_left 0 0 1 9 (82268255448321) false).map Grid.toRows)
private def box27516_10_gram27_left : Option (Grid 12) := box27516_10_gram27_leftRows.map Grid.ofRows
private theorem box27516_10_gram27_left_eq : splitChild? row27516Orientation.signs box27516_10_gram26_left 0 0 1 9 (82268255448321) false = box27516_10_gram27_left := by decide +kernel

private def box27516_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram26_left 0 0 1 9 (82268255448321) true).map Grid.toRows)
private def box27516_10_gram27_right : Option (Grid 12) := box27516_10_gram27_rightRows.map Grid.ofRows
private theorem box27516_10_gram27_right_eq : splitChild? row27516Orientation.signs box27516_10_gram26_left 0 0 1 9 (82268255448321) true = box27516_10_gram27_right := by decide +kernel

private def box27516_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram27_left.bind (run row27516Orientation.signs 8 0x80a7a097a095a9858593539150918741))).map Grid.toRows)
private def box27516_10_gram28_run0 : Option (Grid 12) := box27516_10_gram28_run0Rows.map Grid.ofRows
private theorem box27516_10_gram28_run0_eq : (box27516_10_gram27_left.bind (run row27516Orientation.signs 8 0x80a7a097a095a9858593539150918741)) = box27516_10_gram28_run0 := by decide +kernel

private theorem box27516_10_gram28_run : box27516_10_gram27_left.bind (run row27516Orientation.signs 8 0x80a7a097a095a9858593539150918741) = box27516_10_gram28_run0 :=
  box27516_10_gram28_run0_eq

def box27516_10_gram28 : Tree 12 := .close 8 0x80a7a097a095a9858593539150918741
private theorem box27516_10_gram28_checked : box27516_10_gram28.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram27_left = true :=
  Tree.checkToFrom_close_eq box27516_10_gram28_run (by decide +kernel)

private def box27516_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram27_right.bind (run row27516Orientation.signs 32 0xa08787a5a0957095a98575b3b763b7537653706276918591809150918741734175907190a97075a85098b395a095a9856394609465b385938193a083b763539143918091509140918741734190317190))).map Grid.toRows)
private def box27516_10_gram29_run0 : Option (Grid 12) := box27516_10_gram29_run0Rows.map Grid.ofRows
private theorem box27516_10_gram29_run0_eq : (box27516_10_gram27_right.bind (run row27516Orientation.signs 32 0xa08787a5a0957095a98575b3b763b7537653706276918591809150918741734175907190a97075a85098b395a095a9856394609465b385938193a083b763539143918091509140918741734190317190)) = box27516_10_gram29_run0 := by decide +kernel

private def box27516_10_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram29_run0.bind (run row27516Orientation.signs 8 0xa08787a5a0957095a98575b3b763b753))).map Grid.toRows)
private def box27516_10_gram29_run32 : Option (Grid 12) := box27516_10_gram29_run32Rows.map Grid.ofRows
private theorem box27516_10_gram29_run32_eq : (box27516_10_gram29_run0.bind (run row27516Orientation.signs 8 0xa08787a5a0957095a98575b3b763b753)) = box27516_10_gram29_run32 := by decide +kernel

private theorem box27516_10_gram29_run : box27516_10_gram27_right.bind (run row27516Orientation.signs 40 0xa08787a5a0957095a98575b3b763b7537653706276918591809150918741734175907190a97075a85098b395a095a9856394609465b385938193a083b763539143918091509140918741734190317190) = box27516_10_gram29_run32 :=
  run_from_eq row27516Orientation.signs 32 8 0xa08787a5a0957095a98575b3b763b7537653706276918591809150918741734175907190a97075a85098b395a095a9856394609465b385938193a083b763539143918091509140918741734190317190 box27516_10_gram29_run0_eq (box27516_10_gram29_run32_eq)

def box27516_10_gram29 : Tree 12 := .close 40 0xa08787a5a0957095a98575b3b763b7537653706276918591809150918741734175907190a97075a85098b395a095a9856394609465b385938193a083b763539143918091509140918741734190317190
private theorem box27516_10_gram29_checked : box27516_10_gram29.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram27_right = true :=
  Tree.checkToFrom_close_eq box27516_10_gram29_run (by decide +kernel)

def box27516_10_gram27 : Tree 12 := .split 0 0x0 1 9 (82268255448321) box27516_10_gram28 box27516_10_gram29
private theorem box27516_10_gram27_checked : box27516_10_gram27.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram26_left = true :=
  Tree.checkToFrom_split_eq box27516_10_gram27_run box27516_10_gram27_left_eq box27516_10_gram27_right_eq box27516_10_gram28_checked box27516_10_gram29_checked

private def box27516_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram26_right.bind (run row27516Orientation.signs 12 0x70a8a097a095a98585937062769185915391509187417190))).map Grid.toRows)
private def box27516_10_gram30_run0 : Option (Grid 12) := box27516_10_gram30_run0Rows.map Grid.ofRows
private theorem box27516_10_gram30_run0_eq : (box27516_10_gram26_right.bind (run row27516Orientation.signs 12 0x70a8a097a095a98585937062769185915391509187417190)) = box27516_10_gram30_run0 := by decide +kernel

private theorem box27516_10_gram30_run : box27516_10_gram26_right.bind (run row27516Orientation.signs 12 0x70a8a097a095a98585937062769185915391509187417190) = box27516_10_gram30_run0 :=
  box27516_10_gram30_run0_eq

def box27516_10_gram30 : Tree 12 := .close 12 0x70a8a097a095a98585937062769185915391509187417190
private theorem box27516_10_gram30_checked : box27516_10_gram30.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram26_right = true :=
  Tree.checkToFrom_close_eq box27516_10_gram30_run (by decide +kernel)

def box27516_10_gram26 : Tree 12 := .split 24 0x6094706276919641609461749641719070627691719060946174706276919641617476918091719060948193a0839031 5 9 (-94542577528374) box27516_10_gram27 box27516_10_gram30
private theorem box27516_10_gram26_checked : box27516_10_gram26.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram24_right = true :=
  Tree.checkToFrom_split_eq box27516_10_gram26_run box27516_10_gram26_left_eq box27516_10_gram26_right_eq box27516_10_gram27_checked box27516_10_gram30_checked

def box27516_10_gram24 : Tree 12 := .split 1 0x8593 1 9 (73082236904406) box27516_10_gram25 box27516_10_gram26
private theorem box27516_10_gram24_checked : box27516_10_gram24.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram23_left = true :=
  Tree.checkToFrom_split_eq box27516_10_gram24_run box27516_10_gram24_left_eq box27516_10_gram24_right_eq box27516_10_gram25_checked box27516_10_gram26_checked

private theorem box27516_10_gram31_run : box27516_10_gram23_right.bind (run row27516Orientation.signs 0 0x0) = box27516_10_gram23_right :=
  run_from_zero row27516Orientation.signs 0 box27516_10_gram23_right

private def box27516_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram23_right 0 0 1 9 (73082236904406) false).map Grid.toRows)
private def box27516_10_gram31_left : Option (Grid 12) := box27516_10_gram31_leftRows.map Grid.ofRows
private theorem box27516_10_gram31_left_eq : splitChild? row27516Orientation.signs box27516_10_gram23_right 0 0 1 9 (73082236904406) false = box27516_10_gram31_left := by decide +kernel

private def box27516_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram23_right 0 0 1 9 (73082236904406) true).map Grid.toRows)
private def box27516_10_gram31_right : Option (Grid 12) := box27516_10_gram31_rightRows.map Grid.ofRows
private theorem box27516_10_gram31_right_eq : splitChild? row27516Orientation.signs box27516_10_gram23_right 0 0 1 9 (73082236904406) true = box27516_10_gram31_right := by decide +kernel

private def box27516_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram31_left.bind (run row27516Orientation.signs 11 0x10b5b195b095b16565b3b09365916391509196419041))).map Grid.toRows)
private def box27516_10_gram32_run0 : Option (Grid 12) := box27516_10_gram32_run0Rows.map Grid.ofRows
private theorem box27516_10_gram32_run0_eq : (box27516_10_gram31_left.bind (run row27516Orientation.signs 11 0x10b5b195b095b16565b3b09365916391509196419041)) = box27516_10_gram32_run0 := by decide +kernel

private theorem box27516_10_gram32_run : box27516_10_gram31_left.bind (run row27516Orientation.signs 11 0x10b5b195b095b16565b3b09365916391509196419041) = box27516_10_gram32_run0 :=
  box27516_10_gram32_run0_eq

def box27516_10_gram32 : Tree 12 := .close 11 0x10b5b195b095b16565b3b09365916391509196419041
private theorem box27516_10_gram32_checked : box27516_10_gram32.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram31_left = true :=
  Tree.checkToFrom_close_eq box27516_10_gram32_run (by decide +kernel)

private def box27516_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram31_right.bind (run row27516Orientation.signs 13 0x85a787a58741759075a885938193706276915391509187419031))).map Grid.toRows)
private def box27516_10_gram33_run0 : Option (Grid 12) := box27516_10_gram33_run0Rows.map Grid.ofRows
private theorem box27516_10_gram33_run0_eq : (box27516_10_gram31_right.bind (run row27516Orientation.signs 13 0x85a787a58741759075a885938193706276915391509187419031)) = box27516_10_gram33_run0 := by decide +kernel

private theorem box27516_10_gram33_run : box27516_10_gram31_right.bind (run row27516Orientation.signs 13 0x85a787a58741759075a885938193706276915391509187419031) = box27516_10_gram33_run0 :=
  box27516_10_gram33_run0_eq

def box27516_10_gram33 : Tree 12 := .close 13 0x85a787a58741759075a885938193706276915391509187419031
private theorem box27516_10_gram33_checked : box27516_10_gram33.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram31_right = true :=
  Tree.checkToFrom_close_eq box27516_10_gram33_run (by decide +kernel)

def box27516_10_gram31 : Tree 12 := .split 0 0x0 1 9 (73082236904406) box27516_10_gram32 box27516_10_gram33
private theorem box27516_10_gram31_checked : box27516_10_gram31.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram23_right = true :=
  Tree.checkToFrom_split_eq box27516_10_gram31_run box27516_10_gram31_left_eq box27516_10_gram31_right_eq box27516_10_gram32_checked box27516_10_gram33_checked

def box27516_10_gram23 : Tree 12 := .split 12 0x65b963947194609491848493819343917091409196419041 5 9 (-84523026290642) box27516_10_gram24 box27516_10_gram31
private theorem box27516_10_gram23_checked : box27516_10_gram23.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram22_left = true :=
  Tree.checkToFrom_split_eq box27516_10_gram23_run box27516_10_gram23_left_eq box27516_10_gram23_right_eq box27516_10_gram24_checked box27516_10_gram31_checked

private def box27516_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram22_right.bind (run row27516Orientation.signs 1 0x96b1))).map Grid.toRows)
private def box27516_10_gram34_run0 : Option (Grid 12) := box27516_10_gram34_run0Rows.map Grid.ofRows
private theorem box27516_10_gram34_run0_eq : (box27516_10_gram22_right.bind (run row27516Orientation.signs 1 0x96b1)) = box27516_10_gram34_run0 := by decide +kernel

private theorem box27516_10_gram34_run : box27516_10_gram22_right.bind (run row27516Orientation.signs 1 0x96b1) = box27516_10_gram34_run0 :=
  box27516_10_gram34_run0_eq

private def box27516_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram34_run0 0 0 5 9 (-84523026290642) false).map Grid.toRows)
private def box27516_10_gram34_left : Option (Grid 12) := box27516_10_gram34_leftRows.map Grid.ofRows
private theorem box27516_10_gram34_left_eq : splitChild? row27516Orientation.signs box27516_10_gram34_run0 0 0 5 9 (-84523026290642) false = box27516_10_gram34_left := by decide +kernel

private def box27516_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram34_run0 0 0 5 9 (-84523026290642) true).map Grid.toRows)
private def box27516_10_gram34_right : Option (Grid 12) := box27516_10_gram34_rightRows.map Grid.ofRows
private theorem box27516_10_gram34_right_eq : splitChild? row27516Orientation.signs box27516_10_gram34_run0 0 0 5 9 (-84523026290642) true = box27516_10_gram34_right := by decide +kernel

private theorem box27516_10_gram35_run : box27516_10_gram34_left.bind (run row27516Orientation.signs 0 0x0) = box27516_10_gram34_left :=
  run_from_zero row27516Orientation.signs 0 box27516_10_gram34_left

private def box27516_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram34_left 0 0 1 9 (110466002830160) false).map Grid.toRows)
private def box27516_10_gram35_left : Option (Grid 12) := box27516_10_gram35_leftRows.map Grid.ofRows
private theorem box27516_10_gram35_left_eq : splitChild? row27516Orientation.signs box27516_10_gram34_left 0 0 1 9 (110466002830160) false = box27516_10_gram35_left := by decide +kernel

private def box27516_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram34_left 0 0 1 9 (110466002830160) true).map Grid.toRows)
private def box27516_10_gram35_right : Option (Grid 12) := box27516_10_gram35_rightRows.map Grid.ofRows
private theorem box27516_10_gram35_right_eq : splitChild? row27516Orientation.signs box27516_10_gram34_left 0 0 1 9 (110466002830160) true = box27516_10_gram35_right := by decide +kernel

private def box27516_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram35_left.bind (run row27516Orientation.signs 16 0x8790706276917190706276917190706276916094809140317194819343919031))).map Grid.toRows)
private def box27516_10_gram36_run0 : Option (Grid 12) := box27516_10_gram36_run0Rows.map Grid.ofRows
private theorem box27516_10_gram36_run0_eq : (box27516_10_gram35_left.bind (run row27516Orientation.signs 16 0x8790706276917190706276917190706276916094809140317194819343919031)) = box27516_10_gram36_run0 := by decide +kernel

private theorem box27516_10_gram36_run : box27516_10_gram35_left.bind (run row27516Orientation.signs 16 0x8790706276917190706276917190706276916094809140317194819343919031) = box27516_10_gram36_run0 :=
  box27516_10_gram36_run0_eq

private def box27516_10_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram36_run0 0 0 5 9 (-94542577528374) false).map Grid.toRows)
private def box27516_10_gram36_left : Option (Grid 12) := box27516_10_gram36_leftRows.map Grid.ofRows
private theorem box27516_10_gram36_left_eq : splitChild? row27516Orientation.signs box27516_10_gram36_run0 0 0 5 9 (-94542577528374) false = box27516_10_gram36_left := by decide +kernel

private def box27516_10_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram36_run0 0 0 5 9 (-94542577528374) true).map Grid.toRows)
private def box27516_10_gram36_right : Option (Grid 12) := box27516_10_gram36_rightRows.map Grid.ofRows
private theorem box27516_10_gram36_right_eq : splitChild? row27516Orientation.signs box27516_10_gram36_run0 0 0 5 9 (-94542577528374) true = box27516_10_gram36_right := by decide +kernel

private theorem box27516_10_gram37_run : box27516_10_gram36_left.bind (run row27516Orientation.signs 0 0x0) = box27516_10_gram36_left :=
  run_from_zero row27516Orientation.signs 0 box27516_10_gram36_left

private def box27516_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram36_left 0 0 1 9 (100960138411198) false).map Grid.toRows)
private def box27516_10_gram37_left : Option (Grid 12) := box27516_10_gram37_leftRows.map Grid.ofRows
private theorem box27516_10_gram37_left_eq : splitChild? row27516Orientation.signs box27516_10_gram36_left 0 0 1 9 (100960138411198) false = box27516_10_gram37_left := by decide +kernel

private def box27516_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram36_left 0 0 1 9 (100960138411198) true).map Grid.toRows)
private def box27516_10_gram37_right : Option (Grid 12) := box27516_10_gram37_rightRows.map Grid.ofRows
private theorem box27516_10_gram37_right_eq : splitChild? row27516Orientation.signs box27516_10_gram36_left 0 0 1 9 (100960138411198) true = box27516_10_gram37_right := by decide +kernel

private def box27516_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram37_left.bind (run row27516Orientation.signs 32 0x705475a354a370625461536150617341632160217190a4702160974076206120321065b9a3986094a9837062769196416341602171902180a97082709740823061203210a398a0986094a983706276918741964171902180a97082709740823061203210a3986394609470627691874196417190a9702160974061206094a05470627691849180914031719460948193a0835491439180915091964190317190))).map Grid.toRows)
private def box27516_10_gram38_run0 : Option (Grid 12) := box27516_10_gram38_run0Rows.map Grid.ofRows
private theorem box27516_10_gram38_run0_eq : (box27516_10_gram37_left.bind (run row27516Orientation.signs 32 0x705475a354a370625461536150617341632160217190a4702160974076206120321065b9a3986094a9837062769196416341602171902180a97082709740823061203210a398a0986094a983706276918741964171902180a97082709740823061203210a3986394609470627691874196417190a9702160974061206094a05470627691849180914031719460948193a0835491439180915091964190317190)) = box27516_10_gram38_run0 := by decide +kernel

private def box27516_10_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram38_run0.bind (run row27516Orientation.signs 32 0x705475a354a370625461536150617341632160217190a4702160974076206120321065b9a3986094a9837062769196416341602171902180a97082709740823061203210a398a0986094a983706276918741964171902180a970827097408230))).map Grid.toRows)
private def box27516_10_gram38_run32 : Option (Grid 12) := box27516_10_gram38_run32Rows.map Grid.ofRows
private theorem box27516_10_gram38_run32_eq : (box27516_10_gram38_run0.bind (run row27516Orientation.signs 32 0x705475a354a370625461536150617341632160217190a4702160974076206120321065b9a3986094a9837062769196416341602171902180a97082709740823061203210a398a0986094a983706276918741964171902180a970827097408230)) = box27516_10_gram38_run32 := by decide +kernel

private def box27516_10_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram38_run32.bind (run row27516Orientation.signs 16 0x705475a354a370625461536150617341632160217190a4702160974076206120))).map Grid.toRows)
private def box27516_10_gram38_run64 : Option (Grid 12) := box27516_10_gram38_run64Rows.map Grid.ofRows
private theorem box27516_10_gram38_run64_eq : (box27516_10_gram38_run32.bind (run row27516Orientation.signs 16 0x705475a354a370625461536150617341632160217190a4702160974076206120)) = box27516_10_gram38_run64 := by decide +kernel

private theorem box27516_10_gram38_run : box27516_10_gram37_left.bind (run row27516Orientation.signs 80 0x705475a354a370625461536150617341632160217190a4702160974076206120321065b9a3986094a9837062769196416341602171902180a97082709740823061203210a398a0986094a983706276918741964171902180a97082709740823061203210a3986394609470627691874196417190a9702160974061206094a05470627691849180914031719460948193a0835491439180915091964190317190) = box27516_10_gram38_run64 :=
  run_from_eq row27516Orientation.signs 32 48 0x705475a354a370625461536150617341632160217190a4702160974076206120321065b9a3986094a9837062769196416341602171902180a97082709740823061203210a398a0986094a983706276918741964171902180a97082709740823061203210a3986394609470627691874196417190a9702160974061206094a05470627691849180914031719460948193a0835491439180915091964190317190 box27516_10_gram38_run0_eq (run_from_eq row27516Orientation.signs 32 16 0x705475a354a370625461536150617341632160217190a4702160974076206120321065b9a3986094a9837062769196416341602171902180a97082709740823061203210a398a0986094a983706276918741964171902180a970827097408230 box27516_10_gram38_run32_eq (box27516_10_gram38_run64_eq))

def box27516_10_gram38 : Tree 12 := .close 80 0x705475a354a370625461536150617341632160217190a4702160974076206120321065b9a3986094a9837062769196416341602171902180a97082709740823061203210a398a0986094a983706276918741964171902180a97082709740823061203210a3986394609470627691874196417190a9702160974061206094a05470627691849180914031719460948193a0835491439180915091964190317190
private theorem box27516_10_gram38_checked : box27516_10_gram38.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram37_left = true :=
  Tree.checkToFrom_close_eq box27516_10_gram38_run (by decide +kernel)

private def box27516_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram37_right.bind (run row27516Orientation.signs 12 0x61206094964161206094964161206094403196b143919031))).map Grid.toRows)
private def box27516_10_gram39_run0 : Option (Grid 12) := box27516_10_gram39_run0Rows.map Grid.ofRows
private theorem box27516_10_gram39_run0_eq : (box27516_10_gram37_right.bind (run row27516Orientation.signs 12 0x61206094964161206094964161206094403196b143919031)) = box27516_10_gram39_run0 := by decide +kernel

private theorem box27516_10_gram39_run : box27516_10_gram37_right.bind (run row27516Orientation.signs 12 0x61206094964161206094964161206094403196b143919031) = box27516_10_gram39_run0 :=
  box27516_10_gram39_run0_eq

def box27516_10_gram39 : Tree 12 := .close 12 0x61206094964161206094964161206094403196b143919031
private theorem box27516_10_gram39_checked : box27516_10_gram39.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram37_right = true :=
  Tree.checkToFrom_close_eq box27516_10_gram39_run (by decide +kernel)

def box27516_10_gram37 : Tree 12 := .split 0 0x0 1 9 (100960138411198) box27516_10_gram38 box27516_10_gram39
private theorem box27516_10_gram37_checked : box27516_10_gram37.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram36_left = true :=
  Tree.checkToFrom_split_eq box27516_10_gram37_run box27516_10_gram37_left_eq box27516_10_gram37_right_eq box27516_10_gram38_checked box27516_10_gram39_checked

private def box27516_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram36_right.bind (run row27516Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27516_10_gram40_run0 : Option (Grid 12) := box27516_10_gram40_run0Rows.map Grid.ofRows
private theorem box27516_10_gram40_run0_eq : (box27516_10_gram36_right.bind (run row27516Orientation.signs 1 0x8593)) = box27516_10_gram40_run0 := by decide +kernel

private theorem box27516_10_gram40_run : box27516_10_gram36_right.bind (run row27516Orientation.signs 1 0x8593) = box27516_10_gram40_run0 :=
  box27516_10_gram40_run0_eq

private def box27516_10_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram40_run0 0 0 1 9 (100960138411198) false).map Grid.toRows)
private def box27516_10_gram40_left : Option (Grid 12) := box27516_10_gram40_leftRows.map Grid.ofRows
private theorem box27516_10_gram40_left_eq : splitChild? row27516Orientation.signs box27516_10_gram40_run0 0 0 1 9 (100960138411198) false = box27516_10_gram40_left := by decide +kernel

private def box27516_10_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram40_run0 0 0 1 9 (100960138411198) true).map Grid.toRows)
private def box27516_10_gram40_right : Option (Grid 12) := box27516_10_gram40_rightRows.map Grid.ofRows
private theorem box27516_10_gram40_right_eq : splitChild? row27516Orientation.signs box27516_10_gram40_run0 0 0 1 9 (100960138411198) true = box27516_10_gram40_right := by decide +kernel

private def box27516_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram40_left.bind (run row27516Orientation.signs 31 0x90649654607276915491403197a07190a980a970762070a8a095a98571946094965485935493a08370627691859154915391439180915091409190317190))).map Grid.toRows)
private def box27516_10_gram41_run0 : Option (Grid 12) := box27516_10_gram41_run0Rows.map Grid.ofRows
private theorem box27516_10_gram41_run0_eq : (box27516_10_gram40_left.bind (run row27516Orientation.signs 31 0x90649654607276915491403197a07190a980a970762070a8a095a98571946094965485935493a08370627691859154915391439180915091409190317190)) = box27516_10_gram41_run0 := by decide +kernel

private theorem box27516_10_gram41_run : box27516_10_gram40_left.bind (run row27516Orientation.signs 31 0x90649654607276915491403197a07190a980a970762070a8a095a98571946094965485935493a08370627691859154915391439180915091409190317190) = box27516_10_gram41_run0 :=
  box27516_10_gram41_run0_eq

def box27516_10_gram41 : Tree 12 := .close 31 0x90649654607276915491403197a07190a980a970762070a8a095a98571946094965485935493a08370627691859154915391439180915091409190317190
private theorem box27516_10_gram41_checked : box27516_10_gram41.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram40_left = true :=
  Tree.checkToFrom_close_eq box27516_10_gram41_run (by decide +kernel)

private def box27516_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram40_right.bind (run row27516Orientation.signs 12 0x61206094964161206094964161206094403196b143919031))).map Grid.toRows)
private def box27516_10_gram42_run0 : Option (Grid 12) := box27516_10_gram42_run0Rows.map Grid.ofRows
private theorem box27516_10_gram42_run0_eq : (box27516_10_gram40_right.bind (run row27516Orientation.signs 12 0x61206094964161206094964161206094403196b143919031)) = box27516_10_gram42_run0 := by decide +kernel

private theorem box27516_10_gram42_run : box27516_10_gram40_right.bind (run row27516Orientation.signs 12 0x61206094964161206094964161206094403196b143919031) = box27516_10_gram42_run0 :=
  box27516_10_gram42_run0_eq

def box27516_10_gram42 : Tree 12 := .close 12 0x61206094964161206094964161206094403196b143919031
private theorem box27516_10_gram42_checked : box27516_10_gram42.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram40_right = true :=
  Tree.checkToFrom_close_eq box27516_10_gram42_run (by decide +kernel)

def box27516_10_gram40 : Tree 12 := .split 1 0x8593 1 9 (100960138411198) box27516_10_gram41 box27516_10_gram42
private theorem box27516_10_gram40_checked : box27516_10_gram40.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram36_right = true :=
  Tree.checkToFrom_split_eq box27516_10_gram40_run box27516_10_gram40_left_eq box27516_10_gram40_right_eq box27516_10_gram41_checked box27516_10_gram42_checked

def box27516_10_gram36 : Tree 12 := .split 16 0x8790706276917190706276917190706276916094809140317194819343919031 5 9 (-94542577528374) box27516_10_gram37 box27516_10_gram40
private theorem box27516_10_gram36_checked : box27516_10_gram36.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram35_left = true :=
  Tree.checkToFrom_split_eq box27516_10_gram36_run box27516_10_gram36_left_eq box27516_10_gram36_right_eq box27516_10_gram37_checked box27516_10_gram40_checked

private def box27516_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram35_right.bind (run row27516Orientation.signs 10 0x60212160612060944031b09396b1439150919031))).map Grid.toRows)
private def box27516_10_gram43_run0 : Option (Grid 12) := box27516_10_gram43_run0Rows.map Grid.ofRows
private theorem box27516_10_gram43_run0_eq : (box27516_10_gram35_right.bind (run row27516Orientation.signs 10 0x60212160612060944031b09396b1439150919031)) = box27516_10_gram43_run0 := by decide +kernel

private theorem box27516_10_gram43_run : box27516_10_gram35_right.bind (run row27516Orientation.signs 10 0x60212160612060944031b09396b1439150919031) = box27516_10_gram43_run0 :=
  box27516_10_gram43_run0_eq

private def box27516_10_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram43_run0 0 0 5 9 (-94542577528374) false).map Grid.toRows)
private def box27516_10_gram43_left : Option (Grid 12) := box27516_10_gram43_leftRows.map Grid.ofRows
private theorem box27516_10_gram43_left_eq : splitChild? row27516Orientation.signs box27516_10_gram43_run0 0 0 5 9 (-94542577528374) false = box27516_10_gram43_left := by decide +kernel

private def box27516_10_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram43_run0 0 0 5 9 (-94542577528374) true).map Grid.toRows)
private def box27516_10_gram43_right : Option (Grid 12) := box27516_10_gram43_rightRows.map Grid.ofRows
private theorem box27516_10_gram43_right_eq : splitChild? row27516Orientation.signs box27516_10_gram43_run0 0 0 5 9 (-94542577528374) true = box27516_10_gram43_right := by decide +kernel

private def box27516_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram43_left.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_10_gram44_run0 : Option (Grid 12) := box27516_10_gram44_run0Rows.map Grid.ofRows
private theorem box27516_10_gram44_run0_eq : (box27516_10_gram43_left.bind (run row27516Orientation.signs 1 0x9051)) = box27516_10_gram44_run0 := by decide +kernel

private theorem box27516_10_gram44_run : box27516_10_gram43_left.bind (run row27516Orientation.signs 1 0x9051) = box27516_10_gram44_run0 :=
  box27516_10_gram44_run0_eq

def box27516_10_gram44 : Tree 12 := .close 1 0x9051
private theorem box27516_10_gram44_checked : box27516_10_gram44.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram43_left = true :=
  Tree.checkToFrom_close_eq box27516_10_gram44_run (by decide +kernel)

private def box27516_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram43_right.bind (run row27516Orientation.signs 32 0x60516021502121306120321065b952b992b652b6609465b3b2613261963192316321219063206120321092b66394609432b1b26192312190962092b6b26192316021219092b69230b2103210b095b261b0312160b19560212160))).map Grid.toRows)
private def box27516_10_gram45_run0 : Option (Grid 12) := box27516_10_gram45_run0Rows.map Grid.ofRows
private theorem box27516_10_gram45_run0_eq : (box27516_10_gram43_right.bind (run row27516Orientation.signs 32 0x60516021502121306120321065b952b992b652b6609465b3b2613261963192316321219063206120321092b66394609432b1b26192312190962092b6b26192316021219092b69230b2103210b095b261b0312160b19560212160)) = box27516_10_gram45_run0 := by decide +kernel

private def box27516_10_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram45_run0.bind (run row27516Orientation.signs 13 0x60516021502121306120321065b952b992b652b6609465b3b261))).map Grid.toRows)
private def box27516_10_gram45_run32 : Option (Grid 12) := box27516_10_gram45_run32Rows.map Grid.ofRows
private theorem box27516_10_gram45_run32_eq : (box27516_10_gram45_run0.bind (run row27516Orientation.signs 13 0x60516021502121306120321065b952b992b652b6609465b3b261)) = box27516_10_gram45_run32 := by decide +kernel

private theorem box27516_10_gram45_run : box27516_10_gram43_right.bind (run row27516Orientation.signs 45 0x60516021502121306120321065b952b992b652b6609465b3b2613261963192316321219063206120321092b66394609432b1b26192312190962092b6b26192316021219092b69230b2103210b095b261b0312160b19560212160) = box27516_10_gram45_run32 :=
  run_from_eq row27516Orientation.signs 32 13 0x60516021502121306120321065b952b992b652b6609465b3b2613261963192316321219063206120321092b66394609432b1b26192312190962092b6b26192316021219092b69230b2103210b095b261b0312160b19560212160 box27516_10_gram45_run0_eq (box27516_10_gram45_run32_eq)

def box27516_10_gram45 : Tree 12 := .close 45 0x60516021502121306120321065b952b992b652b6609465b3b2613261963192316321219063206120321092b66394609432b1b26192312190962092b6b26192316021219092b69230b2103210b095b261b0312160b19560212160
private theorem box27516_10_gram45_checked : box27516_10_gram45.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram43_right = true :=
  Tree.checkToFrom_close_eq box27516_10_gram45_run (by decide +kernel)

def box27516_10_gram43 : Tree 12 := .split 10 0x60212160612060944031b09396b1439150919031 5 9 (-94542577528374) box27516_10_gram44 box27516_10_gram45
private theorem box27516_10_gram43_checked : box27516_10_gram43.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram35_right = true :=
  Tree.checkToFrom_split_eq box27516_10_gram43_run box27516_10_gram43_left_eq box27516_10_gram43_right_eq box27516_10_gram44_checked box27516_10_gram45_checked

def box27516_10_gram35 : Tree 12 := .split 0 0x0 1 9 (110466002830160) box27516_10_gram36 box27516_10_gram43
private theorem box27516_10_gram35_checked : box27516_10_gram35.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram34_left = true :=
  Tree.checkToFrom_split_eq box27516_10_gram35_run box27516_10_gram35_left_eq box27516_10_gram35_right_eq box27516_10_gram36_checked box27516_10_gram43_checked

private theorem box27516_10_gram46_run : box27516_10_gram34_right.bind (run row27516Orientation.signs 0 0x0) = box27516_10_gram34_right :=
  run_from_zero row27516Orientation.signs 0 box27516_10_gram34_right

private def box27516_10_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram34_right 0 0 1 9 (110466002830160) false).map Grid.toRows)
private def box27516_10_gram46_left : Option (Grid 12) := box27516_10_gram46_leftRows.map Grid.ofRows
private theorem box27516_10_gram46_left_eq : splitChild? row27516Orientation.signs box27516_10_gram34_right 0 0 1 9 (110466002830160) false = box27516_10_gram46_left := by decide +kernel

private def box27516_10_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram34_right 0 0 1 9 (110466002830160) true).map Grid.toRows)
private def box27516_10_gram46_right : Option (Grid 12) := box27516_10_gram46_rightRows.map Grid.ofRows
private theorem box27516_10_gram46_right_eq : splitChild? row27516Orientation.signs box27516_10_gram34_right 0 0 1 9 (110466002830160) true = box27516_10_gram46_right := by decide +kernel

private def box27516_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram46_left.bind (run row27516Orientation.signs 22 0x87907062769171906094706276918091874173415031403171907194609485938193a0835391439180919031))).map Grid.toRows)
private def box27516_10_gram47_run0 : Option (Grid 12) := box27516_10_gram47_run0Rows.map Grid.ofRows
private theorem box27516_10_gram47_run0_eq : (box27516_10_gram46_left.bind (run row27516Orientation.signs 22 0x87907062769171906094706276918091874173415031403171907194609485938193a0835391439180919031)) = box27516_10_gram47_run0 := by decide +kernel

private theorem box27516_10_gram47_run : box27516_10_gram46_left.bind (run row27516Orientation.signs 22 0x87907062769171906094706276918091874173415031403171907194609485938193a0835391439180919031) = box27516_10_gram47_run0 :=
  box27516_10_gram47_run0_eq

private def box27516_10_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram47_run0 0 0 5 9 (-74503475052910) false).map Grid.toRows)
private def box27516_10_gram47_left : Option (Grid 12) := box27516_10_gram47_leftRows.map Grid.ofRows
private theorem box27516_10_gram47_left_eq : splitChild? row27516Orientation.signs box27516_10_gram47_run0 0 0 5 9 (-74503475052910) false = box27516_10_gram47_left := by decide +kernel

private def box27516_10_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram47_run0 0 0 5 9 (-74503475052910) true).map Grid.toRows)
private def box27516_10_gram47_right : Option (Grid 12) := box27516_10_gram47_rightRows.map Grid.ofRows
private theorem box27516_10_gram47_right_eq : splitChild? row27516Orientation.signs box27516_10_gram47_run0 0 0 5 9 (-74503475052910) true = box27516_10_gram47_right := by decide +kernel

private def box27516_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram47_left.bind (run row27516Orientation.signs 22 0xa097a073a953706253417640a3987395a0956094965454915490a980a97075a8a095a9858593859153915091))).map Grid.toRows)
private def box27516_10_gram48_run0 : Option (Grid 12) := box27516_10_gram48_run0Rows.map Grid.ofRows
private theorem box27516_10_gram48_run0_eq : (box27516_10_gram47_left.bind (run row27516Orientation.signs 22 0xa097a073a953706253417640a3987395a0956094965454915490a980a97075a8a095a9858593859153915091)) = box27516_10_gram48_run0 := by decide +kernel

private theorem box27516_10_gram48_run : box27516_10_gram47_left.bind (run row27516Orientation.signs 22 0xa097a073a953706253417640a3987395a0956094965454915490a980a97075a8a095a9858593859153915091) = box27516_10_gram48_run0 :=
  box27516_10_gram48_run0_eq

def box27516_10_gram48 : Tree 12 := .close 22 0xa097a073a953706253417640a3987395a0956094965454915490a980a97075a8a095a9858593859153915091
private theorem box27516_10_gram48_checked : box27516_10_gram48.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram47_left = true :=
  Tree.checkToFrom_close_eq box27516_10_gram48_run (by decide +kernel)

private def box27516_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram47_right.bind (run row27516Orientation.signs 20 0x908797a587a585937062769153418790759054907190a98075a870a8a095a9858593859153915091))).map Grid.toRows)
private def box27516_10_gram49_run0 : Option (Grid 12) := box27516_10_gram49_run0Rows.map Grid.ofRows
private theorem box27516_10_gram49_run0_eq : (box27516_10_gram47_right.bind (run row27516Orientation.signs 20 0x908797a587a585937062769153418790759054907190a98075a870a8a095a9858593859153915091)) = box27516_10_gram49_run0 := by decide +kernel

private theorem box27516_10_gram49_run : box27516_10_gram47_right.bind (run row27516Orientation.signs 20 0x908797a587a585937062769153418790759054907190a98075a870a8a095a9858593859153915091) = box27516_10_gram49_run0 :=
  box27516_10_gram49_run0_eq

def box27516_10_gram49 : Tree 12 := .close 20 0x908797a587a585937062769153418790759054907190a98075a870a8a095a9858593859153915091
private theorem box27516_10_gram49_checked : box27516_10_gram49.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram47_right = true :=
  Tree.checkToFrom_close_eq box27516_10_gram49_run (by decide +kernel)

def box27516_10_gram47 : Tree 12 := .split 22 0x87907062769171906094706276918091874173415031403171907194609485938193a0835391439180919031 5 9 (-74503475052910) box27516_10_gram48 box27516_10_gram49
private theorem box27516_10_gram47_checked : box27516_10_gram47.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram46_left = true :=
  Tree.checkToFrom_split_eq box27516_10_gram47_run box27516_10_gram47_left_eq box27516_10_gram47_right_eq box27516_10_gram48_checked box27516_10_gram49_checked

private def box27516_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram46_right.bind (run row27516Orientation.signs 10 0x706276406120609440318493819396b143919031))).map Grid.toRows)
private def box27516_10_gram50_run0 : Option (Grid 12) := box27516_10_gram50_run0Rows.map Grid.ofRows
private theorem box27516_10_gram50_run0_eq : (box27516_10_gram46_right.bind (run row27516Orientation.signs 10 0x706276406120609440318493819396b143919031)) = box27516_10_gram50_run0 := by decide +kernel

private theorem box27516_10_gram50_run : box27516_10_gram46_right.bind (run row27516Orientation.signs 10 0x706276406120609440318493819396b143919031) = box27516_10_gram50_run0 :=
  box27516_10_gram50_run0_eq

private def box27516_10_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram50_run0 0 0 5 9 (-74503475052910) false).map Grid.toRows)
private def box27516_10_gram50_left : Option (Grid 12) := box27516_10_gram50_leftRows.map Grid.ofRows
private theorem box27516_10_gram50_left_eq : splitChild? row27516Orientation.signs box27516_10_gram50_run0 0 0 5 9 (-74503475052910) false = box27516_10_gram50_left := by decide +kernel

private def box27516_10_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram50_run0 0 0 5 9 (-74503475052910) true).map Grid.toRows)
private def box27516_10_gram50_right : Option (Grid 12) := box27516_10_gram50_rightRows.map Grid.ofRows
private theorem box27516_10_gram50_right_eq : splitChild? row27516Orientation.signs box27516_10_gram50_run0 0 0 5 9 (-74503475052910) true = box27516_10_gram50_right := by decide +kernel

private theorem box27516_10_gram51_run : box27516_10_gram50_left.bind (run row27516Orientation.signs 0 0x0) = box27516_10_gram50_left :=
  run_from_zero row27516Orientation.signs 0 box27516_10_gram50_left

private def box27516_10_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram50_left 0 0 1 9 (119971867249121) false).map Grid.toRows)
private def box27516_10_gram51_left : Option (Grid 12) := box27516_10_gram51_leftRows.map Grid.ofRows
private theorem box27516_10_gram51_left_eq : splitChild? row27516Orientation.signs box27516_10_gram50_left 0 0 1 9 (119971867249121) false = box27516_10_gram51_left := by decide +kernel

private def box27516_10_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram50_left 0 0 1 9 (119971867249121) true).map Grid.toRows)
private def box27516_10_gram51_right : Option (Grid 12) := box27516_10_gram51_rightRows.map Grid.ofRows
private theorem box27516_10_gram51_right_eq : splitChild? row27516Orientation.signs box27516_10_gram50_left 0 0 1 9 (119971867249121) true = box27516_10_gram51_right := by decide +kernel

private def box27516_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram51_left.bind (run row27516Orientation.signs 6 0x612060949641612060949031))).map Grid.toRows)
private def box27516_10_gram52_run0 : Option (Grid 12) := box27516_10_gram52_run0Rows.map Grid.ofRows
private theorem box27516_10_gram52_run0_eq : (box27516_10_gram51_left.bind (run row27516Orientation.signs 6 0x612060949641612060949031)) = box27516_10_gram52_run0 := by decide +kernel

private theorem box27516_10_gram52_run : box27516_10_gram51_left.bind (run row27516Orientation.signs 6 0x612060949641612060949031) = box27516_10_gram52_run0 :=
  box27516_10_gram52_run0_eq

def box27516_10_gram52 : Tree 12 := .close 6 0x612060949641612060949031
private theorem box27516_10_gram52_checked : box27516_10_gram52.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram51_left = true :=
  Tree.checkToFrom_close_eq box27516_10_gram52_run (by decide +kernel)

private def box27516_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram51_right.bind (run row27516Orientation.signs 8 0x61206094964140316120609496b14391))).map Grid.toRows)
private def box27516_10_gram53_run0 : Option (Grid 12) := box27516_10_gram53_run0Rows.map Grid.ofRows
private theorem box27516_10_gram53_run0_eq : (box27516_10_gram51_right.bind (run row27516Orientation.signs 8 0x61206094964140316120609496b14391)) = box27516_10_gram53_run0 := by decide +kernel

private theorem box27516_10_gram53_run : box27516_10_gram51_right.bind (run row27516Orientation.signs 8 0x61206094964140316120609496b14391) = box27516_10_gram53_run0 :=
  box27516_10_gram53_run0_eq

def box27516_10_gram53 : Tree 12 := .close 8 0x61206094964140316120609496b14391
private theorem box27516_10_gram53_checked : box27516_10_gram53.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram51_right = true :=
  Tree.checkToFrom_close_eq box27516_10_gram53_run (by decide +kernel)

def box27516_10_gram51 : Tree 12 := .split 0 0x0 1 9 (119971867249121) box27516_10_gram52 box27516_10_gram53
private theorem box27516_10_gram51_checked : box27516_10_gram51.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram50_left = true :=
  Tree.checkToFrom_split_eq box27516_10_gram51_run box27516_10_gram51_left_eq box27516_10_gram51_right_eq box27516_10_gram52_checked box27516_10_gram53_checked

private theorem box27516_10_gram54_run : box27516_10_gram50_right.bind (run row27516Orientation.signs 0 0x0) = box27516_10_gram50_right :=
  run_from_zero row27516Orientation.signs 0 box27516_10_gram50_right

private def box27516_10_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram50_right 0 0 1 9 (119971867249121) false).map Grid.toRows)
private def box27516_10_gram54_left : Option (Grid 12) := box27516_10_gram54_leftRows.map Grid.ofRows
private theorem box27516_10_gram54_left_eq : splitChild? row27516Orientation.signs box27516_10_gram50_right 0 0 1 9 (119971867249121) false = box27516_10_gram54_left := by decide +kernel

private def box27516_10_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram50_right 0 0 1 9 (119971867249121) true).map Grid.toRows)
private def box27516_10_gram54_right : Option (Grid 12) := box27516_10_gram54_rightRows.map Grid.ofRows
private theorem box27516_10_gram54_right_eq : splitChild? row27516Orientation.signs box27516_10_gram50_right 0 0 1 9 (119971867249121) true = box27516_10_gram54_right := by decide +kernel

private def box27516_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram54_left.bind (run row27516Orientation.signs 18 0x7640762070a880a7a095a98560948593a083706276915391809150918741964190317190))).map Grid.toRows)
private def box27516_10_gram55_run0 : Option (Grid 12) := box27516_10_gram55_run0Rows.map Grid.ofRows
private theorem box27516_10_gram55_run0_eq : (box27516_10_gram54_left.bind (run row27516Orientation.signs 18 0x7640762070a880a7a095a98560948593a083706276915391809150918741964190317190)) = box27516_10_gram55_run0 := by decide +kernel

private theorem box27516_10_gram55_run : box27516_10_gram54_left.bind (run row27516Orientation.signs 18 0x7640762070a880a7a095a98560948593a083706276915391809150918741964190317190) = box27516_10_gram55_run0 :=
  box27516_10_gram55_run0_eq

def box27516_10_gram55 : Tree 12 := .close 18 0x7640762070a880a7a095a98560948593a083706276915391809150918741964190317190
private theorem box27516_10_gram55_checked : box27516_10_gram55.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram54_left = true :=
  Tree.checkToFrom_close_eq box27516_10_gram55_run (by decide +kernel)

private def box27516_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram54_right.bind (run row27516Orientation.signs 8 0x61206094964140316120609496b14391))).map Grid.toRows)
private def box27516_10_gram56_run0 : Option (Grid 12) := box27516_10_gram56_run0Rows.map Grid.ofRows
private theorem box27516_10_gram56_run0_eq : (box27516_10_gram54_right.bind (run row27516Orientation.signs 8 0x61206094964140316120609496b14391)) = box27516_10_gram56_run0 := by decide +kernel

private theorem box27516_10_gram56_run : box27516_10_gram54_right.bind (run row27516Orientation.signs 8 0x61206094964140316120609496b14391) = box27516_10_gram56_run0 :=
  box27516_10_gram56_run0_eq

def box27516_10_gram56 : Tree 12 := .close 8 0x61206094964140316120609496b14391
private theorem box27516_10_gram56_checked : box27516_10_gram56.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram54_right = true :=
  Tree.checkToFrom_close_eq box27516_10_gram56_run (by decide +kernel)

def box27516_10_gram54 : Tree 12 := .split 0 0x0 1 9 (119971867249121) box27516_10_gram55 box27516_10_gram56
private theorem box27516_10_gram54_checked : box27516_10_gram54.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram50_right = true :=
  Tree.checkToFrom_split_eq box27516_10_gram54_run box27516_10_gram54_left_eq box27516_10_gram54_right_eq box27516_10_gram55_checked box27516_10_gram56_checked

def box27516_10_gram50 : Tree 12 := .split 10 0x706276406120609440318493819396b143919031 5 9 (-74503475052910) box27516_10_gram51 box27516_10_gram54
private theorem box27516_10_gram50_checked : box27516_10_gram50.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram46_right = true :=
  Tree.checkToFrom_split_eq box27516_10_gram50_run box27516_10_gram50_left_eq box27516_10_gram50_right_eq box27516_10_gram51_checked box27516_10_gram54_checked

def box27516_10_gram46 : Tree 12 := .split 0 0x0 1 9 (110466002830160) box27516_10_gram47 box27516_10_gram50
private theorem box27516_10_gram46_checked : box27516_10_gram46.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram34_right = true :=
  Tree.checkToFrom_split_eq box27516_10_gram46_run box27516_10_gram46_left_eq box27516_10_gram46_right_eq box27516_10_gram47_checked box27516_10_gram50_checked

def box27516_10_gram34 : Tree 12 := .split 1 0x96b1 5 9 (-84523026290642) box27516_10_gram35 box27516_10_gram46
private theorem box27516_10_gram34_checked : box27516_10_gram34.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram22_right = true :=
  Tree.checkToFrom_split_eq box27516_10_gram34_run box27516_10_gram34_left_eq box27516_10_gram34_right_eq box27516_10_gram35_checked box27516_10_gram46_checked

def box27516_10_gram22 : Tree 12 := .split 0 0x0 1 9 (91454273992237) box27516_10_gram23 box27516_10_gram34
private theorem box27516_10_gram22_checked : box27516_10_gram22.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram21_left = true :=
  Tree.checkToFrom_split_eq box27516_10_gram22_run box27516_10_gram22_left_eq box27516_10_gram22_right_eq box27516_10_gram23_checked box27516_10_gram34_checked

private theorem box27516_10_gram57_run : box27516_10_gram21_right.bind (run row27516Orientation.signs 0 0x0) = box27516_10_gram21_right :=
  run_from_zero row27516Orientation.signs 0 box27516_10_gram21_right

private def box27516_10_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram21_right 0 0 1 9 (91454273992237) false).map Grid.toRows)
private def box27516_10_gram57_left : Option (Grid 12) := box27516_10_gram57_leftRows.map Grid.ofRows
private theorem box27516_10_gram57_left_eq : splitChild? row27516Orientation.signs box27516_10_gram21_right 0 0 1 9 (91454273992237) false = box27516_10_gram57_left := by decide +kernel

private def box27516_10_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram21_right 0 0 1 9 (91454273992237) true).map Grid.toRows)
private def box27516_10_gram57_right : Option (Grid 12) := box27516_10_gram57_rightRows.map Grid.ofRows
private theorem box27516_10_gram57_right_eq : splitChild? row27516Orientation.signs box27516_10_gram21_right 0 0 1 9 (91454273992237) true = box27516_10_gram57_right := by decide +kernel

private def box27516_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram57_left.bind (run row27516Orientation.signs 16 0x6591659095609650651060945061605190319184849365914391509140919641))).map Grid.toRows)
private def box27516_10_gram58_run0 : Option (Grid 12) := box27516_10_gram58_run0Rows.map Grid.ofRows
private theorem box27516_10_gram58_run0_eq : (box27516_10_gram57_left.bind (run row27516Orientation.signs 16 0x6591659095609650651060945061605190319184849365914391509140919641)) = box27516_10_gram58_run0 := by decide +kernel

private theorem box27516_10_gram58_run : box27516_10_gram57_left.bind (run row27516Orientation.signs 16 0x6591659095609650651060945061605190319184849365914391509140919641) = box27516_10_gram58_run0 :=
  box27516_10_gram58_run0_eq

def box27516_10_gram58 : Tree 12 := .close 16 0x6591659095609650651060945061605190319184849365914391509140919641
private theorem box27516_10_gram58_checked : box27516_10_gram58.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram57_left = true :=
  Tree.checkToFrom_close_eq box27516_10_gram58_run (by decide +kernel)

private def box27516_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram57_right.bind (run row27516Orientation.signs 6 0x40316094819396b143919031))).map Grid.toRows)
private def box27516_10_gram59_run0 : Option (Grid 12) := box27516_10_gram59_run0Rows.map Grid.ofRows
private theorem box27516_10_gram59_run0_eq : (box27516_10_gram57_right.bind (run row27516Orientation.signs 6 0x40316094819396b143919031)) = box27516_10_gram59_run0 := by decide +kernel

private theorem box27516_10_gram59_run : box27516_10_gram57_right.bind (run row27516Orientation.signs 6 0x40316094819396b143919031) = box27516_10_gram59_run0 :=
  box27516_10_gram59_run0_eq

private def box27516_10_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram59_run0 0 0 5 9 (-44444821339714) false).map Grid.toRows)
private def box27516_10_gram59_left : Option (Grid 12) := box27516_10_gram59_leftRows.map Grid.ofRows
private theorem box27516_10_gram59_left_eq : splitChild? row27516Orientation.signs box27516_10_gram59_run0 0 0 5 9 (-44444821339714) false = box27516_10_gram59_left := by decide +kernel

private def box27516_10_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram59_run0 0 0 5 9 (-44444821339714) true).map Grid.toRows)
private def box27516_10_gram59_right : Option (Grid 12) := box27516_10_gram59_rightRows.map Grid.ofRows
private theorem box27516_10_gram59_right_eq : splitChild? row27516Orientation.signs box27516_10_gram59_run0 0 0 5 9 (-44444821339714) true = box27516_10_gram59_right := by decide +kernel

private theorem box27516_10_gram60_run : box27516_10_gram59_left.bind (run row27516Orientation.signs 0 0x0) = box27516_10_gram59_left :=
  run_from_zero row27516Orientation.signs 0 box27516_10_gram59_left

private def box27516_10_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram59_left 0 0 1 9 (110466002830160) false).map Grid.toRows)
private def box27516_10_gram60_left : Option (Grid 12) := box27516_10_gram60_leftRows.map Grid.ofRows
private theorem box27516_10_gram60_left_eq : splitChild? row27516Orientation.signs box27516_10_gram59_left 0 0 1 9 (110466002830160) false = box27516_10_gram60_left := by decide +kernel

private def box27516_10_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram59_left 0 0 1 9 (110466002830160) true).map Grid.toRows)
private def box27516_10_gram60_right : Option (Grid 12) := box27516_10_gram60_rightRows.map Grid.ofRows
private theorem box27516_10_gram60_right_eq : splitChild? row27516Orientation.signs box27516_10_gram59_left 0 0 1 9 (110466002830160) true = box27516_10_gram60_right := by decide +kernel

private def box27516_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram60_left.bind (run row27516Orientation.signs 32 0x5074706275907640762075a870a887a5a095a9856094965485937062769154918091874153414031759054907190719460948193a0837062769154914391809150919031))).map Grid.toRows)
private def box27516_10_gram61_run0 : Option (Grid 12) := box27516_10_gram61_run0Rows.map Grid.ofRows
private theorem box27516_10_gram61_run0_eq : (box27516_10_gram60_left.bind (run row27516Orientation.signs 32 0x5074706275907640762075a870a887a5a095a9856094965485937062769154918091874153414031759054907190719460948193a0837062769154914391809150919031)) = box27516_10_gram61_run0 := by decide +kernel

private def box27516_10_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram61_run0.bind (run row27516Orientation.signs 2 0x50747062))).map Grid.toRows)
private def box27516_10_gram61_run32 : Option (Grid 12) := box27516_10_gram61_run32Rows.map Grid.ofRows
private theorem box27516_10_gram61_run32_eq : (box27516_10_gram61_run0.bind (run row27516Orientation.signs 2 0x50747062)) = box27516_10_gram61_run32 := by decide +kernel

private theorem box27516_10_gram61_run : box27516_10_gram60_left.bind (run row27516Orientation.signs 34 0x5074706275907640762075a870a887a5a095a9856094965485937062769154918091874153414031759054907190719460948193a0837062769154914391809150919031) = box27516_10_gram61_run32 :=
  run_from_eq row27516Orientation.signs 32 2 0x5074706275907640762075a870a887a5a095a9856094965485937062769154918091874153414031759054907190719460948193a0837062769154914391809150919031 box27516_10_gram61_run0_eq (box27516_10_gram61_run32_eq)

def box27516_10_gram61 : Tree 12 := .close 34 0x5074706275907640762075a870a887a5a095a9856094965485937062769154918091874153414031759054907190719460948193a0837062769154914391809150919031
private theorem box27516_10_gram61_checked : box27516_10_gram61.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram60_left = true :=
  Tree.checkToFrom_close_eq box27516_10_gram61_run (by decide +kernel)

private def box27516_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram60_right.bind (run row27516Orientation.signs 32 0x408787a57062759097408740764075a887a560947062964185418790759076406120609496547062549140315490764060948493819396b143918091509140919031))).map Grid.toRows)
private def box27516_10_gram62_run0 : Option (Grid 12) := box27516_10_gram62_run0Rows.map Grid.ofRows
private theorem box27516_10_gram62_run0_eq : (box27516_10_gram60_right.bind (run row27516Orientation.signs 32 0x408787a57062759097408740764075a887a560947062964185418790759076406120609496547062549140315490764060948493819396b143918091509140919031)) = box27516_10_gram62_run0 := by decide +kernel

private def box27516_10_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram62_run0.bind (run row27516Orientation.signs 1 0x4087))).map Grid.toRows)
private def box27516_10_gram62_run32 : Option (Grid 12) := box27516_10_gram62_run32Rows.map Grid.ofRows
private theorem box27516_10_gram62_run32_eq : (box27516_10_gram62_run0.bind (run row27516Orientation.signs 1 0x4087)) = box27516_10_gram62_run32 := by decide +kernel

private theorem box27516_10_gram62_run : box27516_10_gram60_right.bind (run row27516Orientation.signs 33 0x408787a57062759097408740764075a887a560947062964185418790759076406120609496547062549140315490764060948493819396b143918091509140919031) = box27516_10_gram62_run32 :=
  run_from_eq row27516Orientation.signs 32 1 0x408787a57062759097408740764075a887a560947062964185418790759076406120609496547062549140315490764060948493819396b143918091509140919031 box27516_10_gram62_run0_eq (box27516_10_gram62_run32_eq)

def box27516_10_gram62 : Tree 12 := .close 33 0x408787a57062759097408740764075a887a560947062964185418790759076406120609496547062549140315490764060948493819396b143918091509140919031
private theorem box27516_10_gram62_checked : box27516_10_gram62.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram60_right = true :=
  Tree.checkToFrom_close_eq box27516_10_gram62_run (by decide +kernel)

def box27516_10_gram60 : Tree 12 := .split 0 0x0 1 9 (110466002830160) box27516_10_gram61 box27516_10_gram62
private theorem box27516_10_gram60_checked : box27516_10_gram60.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram59_left = true :=
  Tree.checkToFrom_split_eq box27516_10_gram60_run box27516_10_gram60_left_eq box27516_10_gram60_right_eq box27516_10_gram61_checked box27516_10_gram62_checked

private def box27516_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram59_right.bind (run row27516Orientation.signs 32 0x75a8719887a585937062768187415341713075a887a5739585938691546187415341713075a887a5739561848593546187415341713086b975a896b587a5b8957395618465b385935461874153416350713086b975a896b587a5b8957395618465b3859354615061874153416350713086b975a896b587a57395618465b3546187416350713086b975a896b587a5b895b3957395618465b386b18741854173415341759071906350b89565b3706254615061854153415490635076406094618465b386b18691506153416350b89596b463946094968150618541b49565946094965486b163b1549160515341549086b985b9b895b19585935091))).map Grid.toRows)
private def box27516_10_gram63_run0 : Option (Grid 12) := box27516_10_gram63_run0Rows.map Grid.ofRows
private theorem box27516_10_gram63_run0_eq : (box27516_10_gram59_right.bind (run row27516Orientation.signs 32 0x75a8719887a585937062768187415341713075a887a5739585938691546187415341713075a887a5739561848593546187415341713086b975a896b587a5b8957395618465b385935461874153416350713086b975a896b587a5b8957395618465b3859354615061874153416350713086b975a896b587a57395618465b3546187416350713086b975a896b587a5b895b3957395618465b386b18741854173415341759071906350b89565b3706254615061854153415490635076406094618465b386b18691506153416350b89596b463946094968150618541b49565946094965486b163b1549160515341549086b985b9b895b19585935091)) = box27516_10_gram63_run0 := by decide +kernel

private def box27516_10_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram63_run0.bind (run row27516Orientation.signs 32 0x75a8719887a585937062768187415341713075a887a5739585938691546187415341713075a887a5739561848593546187415341713086b975a896b587a5b8957395618465b385935461874153416350713086b975a896b587a5b8957395618465b3859354615061874153416350713086b975a896b587a57395618465b3546187416350713086b975a896b587a5b895b3957395618465b386b18741854173415341759071906350b89565b37062546150618541534154906350))).map Grid.toRows)
private def box27516_10_gram63_run32 : Option (Grid 12) := box27516_10_gram63_run32Rows.map Grid.ofRows
private theorem box27516_10_gram63_run32_eq : (box27516_10_gram63_run0.bind (run row27516Orientation.signs 32 0x75a8719887a585937062768187415341713075a887a5739585938691546187415341713075a887a5739561848593546187415341713086b975a896b587a5b8957395618465b385935461874153416350713086b975a896b587a5b8957395618465b3859354615061874153416350713086b975a896b587a57395618465b3546187416350713086b975a896b587a5b895b3957395618465b386b18741854173415341759071906350b89565b37062546150618541534154906350)) = box27516_10_gram63_run32 := by decide +kernel

private def box27516_10_gram63_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram63_run32.bind (run row27516Orientation.signs 32 0x75a8719887a585937062768187415341713075a887a5739585938691546187415341713075a887a5739561848593546187415341713086b975a896b587a5b8957395618465b385935461874153416350713086b975a896b587a5b8957395618465b3859354615061874153416350713086b975a896b587a57395))).map Grid.toRows)
private def box27516_10_gram63_run64 : Option (Grid 12) := box27516_10_gram63_run64Rows.map Grid.ofRows
private theorem box27516_10_gram63_run64_eq : (box27516_10_gram63_run32.bind (run row27516Orientation.signs 32 0x75a8719887a585937062768187415341713075a887a5739585938691546187415341713075a887a5739561848593546187415341713086b975a896b587a5b8957395618465b385935461874153416350713086b975a896b587a5b8957395618465b3859354615061874153416350713086b975a896b587a57395)) = box27516_10_gram63_run64 := by decide +kernel

private def box27516_10_gram63_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram63_run64.bind (run row27516Orientation.signs 29 0x75a8719887a585937062768187415341713075a887a5739585938691546187415341713075a887a5739561848593546187415341713086b975a8))).map Grid.toRows)
private def box27516_10_gram63_run96 : Option (Grid 12) := box27516_10_gram63_run96Rows.map Grid.ofRows
private theorem box27516_10_gram63_run96_eq : (box27516_10_gram63_run64.bind (run row27516Orientation.signs 29 0x75a8719887a585937062768187415341713075a887a5739585938691546187415341713075a887a5739561848593546187415341713086b975a8)) = box27516_10_gram63_run96 := by decide +kernel

private theorem box27516_10_gram63_run : box27516_10_gram59_right.bind (run row27516Orientation.signs 125 0x75a8719887a585937062768187415341713075a887a5739585938691546187415341713075a887a5739561848593546187415341713086b975a896b587a5b8957395618465b385935461874153416350713086b975a896b587a5b8957395618465b3859354615061874153416350713086b975a896b587a57395618465b3546187416350713086b975a896b587a5b895b3957395618465b386b18741854173415341759071906350b89565b3706254615061854153415490635076406094618465b386b18691506153416350b89596b463946094968150618541b49565946094965486b163b1549160515341549086b985b9b895b19585935091) = box27516_10_gram63_run96 :=
  run_from_eq row27516Orientation.signs 32 93 0x75a8719887a585937062768187415341713075a887a5739585938691546187415341713075a887a5739561848593546187415341713086b975a896b587a5b8957395618465b385935461874153416350713086b975a896b587a5b8957395618465b3859354615061874153416350713086b975a896b587a57395618465b3546187416350713086b975a896b587a5b895b3957395618465b386b18741854173415341759071906350b89565b3706254615061854153415490635076406094618465b386b18691506153416350b89596b463946094968150618541b49565946094965486b163b1549160515341549086b985b9b895b19585935091 box27516_10_gram63_run0_eq (run_from_eq row27516Orientation.signs 32 61 0x75a8719887a585937062768187415341713075a887a5739585938691546187415341713075a887a5739561848593546187415341713086b975a896b587a5b8957395618465b385935461874153416350713086b975a896b587a5b8957395618465b3859354615061874153416350713086b975a896b587a57395618465b3546187416350713086b975a896b587a5b895b3957395618465b386b18741854173415341759071906350b89565b37062546150618541534154906350 box27516_10_gram63_run32_eq (run_from_eq row27516Orientation.signs 32 29 0x75a8719887a585937062768187415341713075a887a5739585938691546187415341713075a887a5739561848593546187415341713086b975a896b587a5b8957395618465b385935461874153416350713086b975a896b587a5b8957395618465b3859354615061874153416350713086b975a896b587a57395 box27516_10_gram63_run64_eq (box27516_10_gram63_run96_eq)))

private def box27516_10_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram63_run96 0 0 1 9 (110466002830160) false).map Grid.toRows)
private def box27516_10_gram63_left : Option (Grid 12) := box27516_10_gram63_leftRows.map Grid.ofRows
private theorem box27516_10_gram63_left_eq : splitChild? row27516Orientation.signs box27516_10_gram63_run96 0 0 1 9 (110466002830160) false = box27516_10_gram63_left := by decide +kernel

private def box27516_10_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram63_run96 0 0 1 9 (110466002830160) true).map Grid.toRows)
private def box27516_10_gram63_right : Option (Grid 12) := box27516_10_gram63_rightRows.map Grid.ofRows
private theorem box27516_10_gram63_right_eq : splitChild? row27516Orientation.signs box27516_10_gram63_run96 0 0 1 9 (110466002830160) true = box27516_10_gram63_right := by decide +kernel

private def box27516_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram63_left.bind (run row27516Orientation.signs 4 0x6054659154919651))).map Grid.toRows)
private def box27516_10_gram64_run0 : Option (Grid 12) := box27516_10_gram64_run0Rows.map Grid.ofRows
private theorem box27516_10_gram64_run0_eq : (box27516_10_gram63_left.bind (run row27516Orientation.signs 4 0x6054659154919651)) = box27516_10_gram64_run0 := by decide +kernel

private theorem box27516_10_gram64_run : box27516_10_gram63_left.bind (run row27516Orientation.signs 4 0x6054659154919651) = box27516_10_gram64_run0 :=
  box27516_10_gram64_run0_eq

def box27516_10_gram64 : Tree 12 := .close 4 0x6054659154919651
private theorem box27516_10_gram64_checked : box27516_10_gram64.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram63_left = true :=
  Tree.checkToFrom_close_eq box27516_10_gram64_run (by decide +kernel)

private def box27516_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram63_right.bind (run row27516Orientation.signs 12 0x7198819787a5718471548593849354915391439187417590))).map Grid.toRows)
private def box27516_10_gram65_run0 : Option (Grid 12) := box27516_10_gram65_run0Rows.map Grid.ofRows
private theorem box27516_10_gram65_run0_eq : (box27516_10_gram63_right.bind (run row27516Orientation.signs 12 0x7198819787a5718471548593849354915391439187417590)) = box27516_10_gram65_run0 := by decide +kernel

private theorem box27516_10_gram65_run : box27516_10_gram63_right.bind (run row27516Orientation.signs 12 0x7198819787a5718471548593849354915391439187417590) = box27516_10_gram65_run0 :=
  box27516_10_gram65_run0_eq

def box27516_10_gram65 : Tree 12 := .close 12 0x7198819787a5718471548593849354915391439187417590
private theorem box27516_10_gram65_checked : box27516_10_gram65.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram63_right = true :=
  Tree.checkToFrom_close_eq box27516_10_gram65_run (by decide +kernel)

def box27516_10_gram63 : Tree 12 := .split 125 0x75a8719887a585937062768187415341713075a887a5739585938691546187415341713075a887a5739561848593546187415341713086b975a896b587a5b8957395618465b385935461874153416350713086b975a896b587a5b8957395618465b3859354615061874153416350713086b975a896b587a57395618465b3546187416350713086b975a896b587a5b895b3957395618465b386b18741854173415341759071906350b89565b3706254615061854153415490635076406094618465b386b18691506153416350b89596b463946094968150618541b49565946094965486b163b1549160515341549086b985b9b895b19585935091 1 9 (110466002830160) box27516_10_gram64 box27516_10_gram65
private theorem box27516_10_gram63_checked : box27516_10_gram63.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram59_right = true :=
  Tree.checkToFrom_split_eq box27516_10_gram63_run box27516_10_gram63_left_eq box27516_10_gram63_right_eq box27516_10_gram64_checked box27516_10_gram65_checked

def box27516_10_gram59 : Tree 12 := .split 6 0x40316094819396b143919031 5 9 (-44444821339714) box27516_10_gram60 box27516_10_gram63
private theorem box27516_10_gram59_checked : box27516_10_gram59.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram57_right = true :=
  Tree.checkToFrom_split_eq box27516_10_gram59_run box27516_10_gram59_left_eq box27516_10_gram59_right_eq box27516_10_gram60_checked box27516_10_gram63_checked

def box27516_10_gram57 : Tree 12 := .split 0 0x0 1 9 (91454273992237) box27516_10_gram58 box27516_10_gram59
private theorem box27516_10_gram57_checked : box27516_10_gram57.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram21_right = true :=
  Tree.checkToFrom_split_eq box27516_10_gram57_run box27516_10_gram57_left_eq box27516_10_gram57_right_eq box27516_10_gram58_checked box27516_10_gram59_checked

def box27516_10_gram21 : Tree 12 := .split 1 0x7194 5 9 (-64483923815178) box27516_10_gram22 box27516_10_gram57
theorem box27516_10_gram21_checked : box27516_10_gram21.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram20_left = true :=
  Tree.checkToFrom_split_eq box27516_10_gram21_run box27516_10_gram21_left_eq box27516_10_gram21_right_eq box27516_10_gram22_checked box27516_10_gram57_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
