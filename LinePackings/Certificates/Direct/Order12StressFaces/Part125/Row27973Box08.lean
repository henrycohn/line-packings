module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27973Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27973Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27973 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27973_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27973Pattern row27973Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box27973_8_start : Option (Grid 12) := box27973_8_startRows.map Grid.ofRows
private theorem box27973_8_start_eq : (some (angleStart row27973Pattern row27973Cuts (207112806300908, 207482242207841))) = box27973_8_start := by decide +kernel

private def box27973_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_8_start.bind (run row27973Orientation.signs 1 0x3210))).map Grid.toRows)
private def box27973_8_gram0_run0 : Option (Grid 12) := box27973_8_gram0_run0Rows.map Grid.ofRows
private theorem box27973_8_gram0_run0_eq : (box27973_8_start.bind (run row27973Orientation.signs 1 0x3210)) = box27973_8_gram0_run0 := by decide +kernel

private theorem box27973_8_gram0_run : box27973_8_start.bind (run row27973Orientation.signs 1 0x3210) = box27973_8_gram0_run0 :=
  box27973_8_gram0_run0_eq

private def box27973_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_8_gram0_run0 0 0 1 9 (115545919763295) false).map Grid.toRows)
private def box27973_8_gram0_left : Option (Grid 12) := box27973_8_gram0_leftRows.map Grid.ofRows
private theorem box27973_8_gram0_left_eq : splitChild? row27973Orientation.signs box27973_8_gram0_run0 0 0 1 9 (115545919763295) false = box27973_8_gram0_left := by decide +kernel

private def box27973_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_8_gram0_run0 0 0 1 9 (115545919763295) true).map Grid.toRows)
private def box27973_8_gram0_right : Option (Grid 12) := box27973_8_gram0_rightRows.map Grid.ofRows
private theorem box27973_8_gram0_right_eq : splitChild? row27973Orientation.signs box27973_8_gram0_run0 0 0 1 9 (115545919763295) true = box27973_8_gram0_right := by decide +kernel

private theorem box27973_8_gram1_run : box27973_8_gram0_left.bind (run row27973Orientation.signs 0 0x0) = box27973_8_gram0_left :=
  run_from_zero row27973Orientation.signs 0 box27973_8_gram0_left

private def box27973_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_8_gram0_left 0 0 5 9 (-101222327570974) false).map Grid.toRows)
private def box27973_8_gram1_left : Option (Grid 12) := box27973_8_gram1_leftRows.map Grid.ofRows
private theorem box27973_8_gram1_left_eq : splitChild? row27973Orientation.signs box27973_8_gram0_left 0 0 5 9 (-101222327570974) false = box27973_8_gram1_left := by decide +kernel

private def box27973_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_8_gram0_left 0 0 5 9 (-101222327570974) true).map Grid.toRows)
private def box27973_8_gram1_right : Option (Grid 12) := box27973_8_gram1_rightRows.map Grid.ofRows
private theorem box27973_8_gram1_right_eq : splitChild? row27973Orientation.signs box27973_8_gram0_left 0 0 5 9 (-101222327570974) true = box27973_8_gram1_right := by decide +kernel

private def box27973_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_8_gram1_left.bind (run row27973Orientation.signs 4 0x2130529692409465))).map Grid.toRows)
private def box27973_8_gram2_run0 : Option (Grid 12) := box27973_8_gram2_run0Rows.map Grid.ofRows
private theorem box27973_8_gram2_run0_eq : (box27973_8_gram1_left.bind (run row27973Orientation.signs 4 0x2130529692409465)) = box27973_8_gram2_run0 := by decide +kernel

private theorem box27973_8_gram2_run : box27973_8_gram1_left.bind (run row27973Orientation.signs 4 0x2130529692409465) = box27973_8_gram2_run0 :=
  box27973_8_gram2_run0_eq

private def box27973_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_8_gram2_run0 0 0 1 9 (71560407857695) false).map Grid.toRows)
private def box27973_8_gram2_left : Option (Grid 12) := box27973_8_gram2_leftRows.map Grid.ofRows
private theorem box27973_8_gram2_left_eq : splitChild? row27973Orientation.signs box27973_8_gram2_run0 0 0 1 9 (71560407857695) false = box27973_8_gram2_left := by decide +kernel

private def box27973_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_8_gram2_run0 0 0 1 9 (71560407857695) true).map Grid.toRows)
private def box27973_8_gram2_right : Option (Grid 12) := box27973_8_gram2_rightRows.map Grid.ofRows
private theorem box27973_8_gram2_right_eq : splitChild? row27973Orientation.signs box27973_8_gram2_run0 0 0 1 9 (71560407857695) true = box27973_8_gram2_right := by decide +kernel

private def box27973_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_8_gram2_left.bind (run row27973Orientation.signs 14 0x50966094908350626042409194519541983180318193918398b18091))).map Grid.toRows)
private def box27973_8_gram3_run0 : Option (Grid 12) := box27973_8_gram3_run0Rows.map Grid.ofRows
private theorem box27973_8_gram3_run0_eq : (box27973_8_gram2_left.bind (run row27973Orientation.signs 14 0x50966094908350626042409194519541983180318193918398b18091)) = box27973_8_gram3_run0 := by decide +kernel

private theorem box27973_8_gram3_run : box27973_8_gram2_left.bind (run row27973Orientation.signs 14 0x50966094908350626042409194519541983180318193918398b18091) = box27973_8_gram3_run0 :=
  box27973_8_gram3_run0_eq

def box27973_8_gram3 : Tree 12 := .close 14 0x50966094908350626042409194519541983180318193918398b18091
private theorem box27973_8_gram3_checked : box27973_8_gram3.checkToFrom row27973Orientation.signs (fun _ => false) box27973_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box27973_8_gram3_run (by decide +kernel)

private def box27973_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_8_gram2_right.bind (run row27973Orientation.signs 14 0x51424251213032102154213052969240324043914091945190313210))).map Grid.toRows)
private def box27973_8_gram4_run0 : Option (Grid 12) := box27973_8_gram4_run0Rows.map Grid.ofRows
private theorem box27973_8_gram4_run0_eq : (box27973_8_gram2_right.bind (run row27973Orientation.signs 14 0x51424251213032102154213052969240324043914091945190313210)) = box27973_8_gram4_run0 := by decide +kernel

private theorem box27973_8_gram4_run : box27973_8_gram2_right.bind (run row27973Orientation.signs 14 0x51424251213032102154213052969240324043914091945190313210) = box27973_8_gram4_run0 :=
  box27973_8_gram4_run0_eq

def box27973_8_gram4 : Tree 12 := .close 14 0x51424251213032102154213052969240324043914091945190313210
private theorem box27973_8_gram4_checked : box27973_8_gram4.checkToFrom row27973Orientation.signs (fun _ => false) box27973_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box27973_8_gram4_run (by decide +kernel)

def box27973_8_gram2 : Tree 12 := .split 4 0x2130529692409465 1 9 (71560407857695) box27973_8_gram3 box27973_8_gram4
private theorem box27973_8_gram2_checked : box27973_8_gram2.checkToFrom row27973Orientation.signs (fun _ => false) box27973_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box27973_8_gram2_run box27973_8_gram2_left_eq box27973_8_gram2_right_eq box27973_8_gram3_checked box27973_8_gram4_checked

private def box27973_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_8_gram1_right.bind (run row27973Orientation.signs 1 0xb695))).map Grid.toRows)
private def box27973_8_gram5_run0 : Option (Grid 12) := box27973_8_gram5_run0Rows.map Grid.ofRows
private theorem box27973_8_gram5_run0_eq : (box27973_8_gram1_right.bind (run row27973Orientation.signs 1 0xb695)) = box27973_8_gram5_run0 := by decide +kernel

private theorem box27973_8_gram5_run : box27973_8_gram1_right.bind (run row27973Orientation.signs 1 0xb695) = box27973_8_gram5_run0 :=
  box27973_8_gram5_run0_eq

private def box27973_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_8_gram5_run0 0 0 1 9 (71560407857695) false).map Grid.toRows)
private def box27973_8_gram5_left : Option (Grid 12) := box27973_8_gram5_leftRows.map Grid.ofRows
private theorem box27973_8_gram5_left_eq : splitChild? row27973Orientation.signs box27973_8_gram5_run0 0 0 1 9 (71560407857695) false = box27973_8_gram5_left := by decide +kernel

private def box27973_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_8_gram5_run0 0 0 1 9 (71560407857695) true).map Grid.toRows)
private def box27973_8_gram5_right : Option (Grid 12) := box27973_8_gram5_rightRows.map Grid.ofRows
private theorem box27973_8_gram5_right_eq : splitChild? row27973Orientation.signs box27973_8_gram5_run0 0 0 1 9 (71560407857695) true = box27973_8_gram5_right := by decide +kernel

private def box27973_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_8_gram5_left.bind (run row27973Orientation.signs 19 0x8360863086b963b960b9b398b0986042b091409198319031803194a78193918398b180919731))).map Grid.toRows)
private def box27973_8_gram6_run0 : Option (Grid 12) := box27973_8_gram6_run0Rows.map Grid.ofRows
private theorem box27973_8_gram6_run0_eq : (box27973_8_gram5_left.bind (run row27973Orientation.signs 19 0x8360863086b963b960b9b398b0986042b091409198319031803194a78193918398b180919731)) = box27973_8_gram6_run0 := by decide +kernel

private theorem box27973_8_gram6_run : box27973_8_gram5_left.bind (run row27973Orientation.signs 19 0x8360863086b963b960b9b398b0986042b091409198319031803194a78193918398b180919731) = box27973_8_gram6_run0 :=
  box27973_8_gram6_run0_eq

def box27973_8_gram6 : Tree 12 := .close 19 0x8360863086b963b960b9b398b0986042b091409198319031803194a78193918398b180919731
private theorem box27973_8_gram6_checked : box27973_8_gram6.checkToFrom row27973Orientation.signs (fun _ => false) box27973_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box27973_8_gram6_run (by decide +kernel)

private theorem box27973_8_gram7_run : box27973_8_gram5_right.bind (run row27973Orientation.signs 0 0x0) = box27973_8_gram5_right :=
  run_from_zero row27973Orientation.signs 0 box27973_8_gram5_right

private def box27973_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_8_gram5_right 0 0 5 9 (-62269867216444) false).map Grid.toRows)
private def box27973_8_gram7_left : Option (Grid 12) := box27973_8_gram7_leftRows.map Grid.ofRows
private theorem box27973_8_gram7_left_eq : splitChild? row27973Orientation.signs box27973_8_gram5_right 0 0 5 9 (-62269867216444) false = box27973_8_gram7_left := by decide +kernel

private def box27973_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_8_gram5_right 0 0 5 9 (-62269867216444) true).map Grid.toRows)
private def box27973_8_gram7_right : Option (Grid 12) := box27973_8_gram7_rightRows.map Grid.ofRows
private theorem box27973_8_gram7_right_eq : splitChild? row27973Orientation.signs box27973_8_gram5_right 0 0 5 9 (-62269867216444) true = box27973_8_gram7_right := by decide +kernel

private def box27973_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_8_gram7_left.bind (run row27973Orientation.signs 2 0xb695a395))).map Grid.toRows)
private def box27973_8_gram8_run0 : Option (Grid 12) := box27973_8_gram8_run0Rows.map Grid.ofRows
private theorem box27973_8_gram8_run0_eq : (box27973_8_gram7_left.bind (run row27973Orientation.signs 2 0xb695a395)) = box27973_8_gram8_run0 := by decide +kernel

private theorem box27973_8_gram8_run : box27973_8_gram7_left.bind (run row27973Orientation.signs 2 0xb695a395) = box27973_8_gram8_run0 :=
  box27973_8_gram8_run0_eq

private def box27973_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_8_gram8_run0 0 0 1 9 (93553163810495) false).map Grid.toRows)
private def box27973_8_gram8_left : Option (Grid 12) := box27973_8_gram8_leftRows.map Grid.ofRows
private theorem box27973_8_gram8_left_eq : splitChild? row27973Orientation.signs box27973_8_gram8_run0 0 0 1 9 (93553163810495) false = box27973_8_gram8_left := by decide +kernel

private def box27973_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_8_gram8_run0 0 0 1 9 (93553163810495) true).map Grid.toRows)
private def box27973_8_gram8_right : Option (Grid 12) := box27973_8_gram8_rightRows.map Grid.ofRows
private theorem box27973_8_gram8_right_eq : splitChild? row27973Orientation.signs box27973_8_gram8_run0 0 0 1 9 (93553163810495) true = box27973_8_gram8_right := by decide +kernel

private def box27973_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_8_gram8_left.bind (run row27973Orientation.signs 26 0x213032505096509150b9b096762060b9b091b0655062529660838091924086b9a074604298b17091509140919451983197319031))).map Grid.toRows)
private def box27973_8_gram9_run0 : Option (Grid 12) := box27973_8_gram9_run0Rows.map Grid.ofRows
private theorem box27973_8_gram9_run0_eq : (box27973_8_gram8_left.bind (run row27973Orientation.signs 26 0x213032505096509150b9b096762060b9b091b0655062529660838091924086b9a074604298b17091509140919451983197319031)) = box27973_8_gram9_run0 := by decide +kernel

private theorem box27973_8_gram9_run : box27973_8_gram8_left.bind (run row27973Orientation.signs 26 0x213032505096509150b9b096762060b9b091b0655062529660838091924086b9a074604298b17091509140919451983197319031) = box27973_8_gram9_run0 :=
  box27973_8_gram9_run0_eq

private def box27973_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_8_gram9_run0 0 0 5 9 (-81746097393709) false).map Grid.toRows)
private def box27973_8_gram9_left : Option (Grid 12) := box27973_8_gram9_leftRows.map Grid.ofRows
private theorem box27973_8_gram9_left_eq : splitChild? row27973Orientation.signs box27973_8_gram9_run0 0 0 5 9 (-81746097393709) false = box27973_8_gram9_left := by decide +kernel

private def box27973_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_8_gram9_run0 0 0 5 9 (-81746097393709) true).map Grid.toRows)
private def box27973_8_gram9_right : Option (Grid 12) := box27973_8_gram9_rightRows.map Grid.ofRows
private theorem box27973_8_gram9_right_eq : splitChild? row27973Orientation.signs box27973_8_gram9_run0 0 0 5 9 (-81746097393709) true = box27973_8_gram9_right := by decide +kernel

private def box27973_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_8_gram9_left.bind (run row27973Orientation.signs 11 0x90656042403164504350509660424391509140919451))).map Grid.toRows)
private def box27973_8_gram10_run0 : Option (Grid 12) := box27973_8_gram10_run0Rows.map Grid.ofRows
private theorem box27973_8_gram10_run0_eq : (box27973_8_gram9_left.bind (run row27973Orientation.signs 11 0x90656042403164504350509660424391509140919451)) = box27973_8_gram10_run0 := by decide +kernel

private theorem box27973_8_gram10_run : box27973_8_gram9_left.bind (run row27973Orientation.signs 11 0x90656042403164504350509660424391509140919451) = box27973_8_gram10_run0 :=
  box27973_8_gram10_run0_eq

def box27973_8_gram10 : Tree 12 := .close 11 0x90656042403164504350509660424391509140919451
private theorem box27973_8_gram10_checked : box27973_8_gram10.checkToFrom row27973Orientation.signs (fun _ => false) box27973_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box27973_8_gram10_run (by decide +kernel)

private def box27973_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_8_gram9_right.bind (run row27973Orientation.signs 32 0x60546453504343525342604250424391409194a0426032505240642060b9a0b8b0a85296b09650969276a09597a4a0726042504276327091409194a092604260524080b960b973b8b0a85296b09697a4a253a0726042a2b1b7917091409132509240524080b994a7b296b695a395b195a195a095b365b06597a4a194a05360425391509140919451))).map Grid.toRows)
private def box27973_8_gram11_run0 : Option (Grid 12) := box27973_8_gram11_run0Rows.map Grid.ofRows
private theorem box27973_8_gram11_run0_eq : (box27973_8_gram9_right.bind (run row27973Orientation.signs 32 0x60546453504343525342604250424391409194a0426032505240642060b9a0b8b0a85296b09650969276a09597a4a0726042504276327091409194a092604260524080b960b973b8b0a85296b09697a4a253a0726042a2b1b7917091409132509240524080b994a7b296b695a395b195a195a095b365b06597a4a194a05360425391509140919451)) = box27973_8_gram11_run0 := by decide +kernel

private def box27973_8_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_8_gram11_run0.bind (run row27973Orientation.signs 32 0x60546453504343525342604250424391409194a0426032505240642060b9a0b8b0a85296b09650969276a09597a4a0726042504276327091409194a092604260524080b960b973b8))).map Grid.toRows)
private def box27973_8_gram11_run32 : Option (Grid 12) := box27973_8_gram11_run32Rows.map Grid.ofRows
private theorem box27973_8_gram11_run32_eq : (box27973_8_gram11_run0.bind (run row27973Orientation.signs 32 0x60546453504343525342604250424391409194a0426032505240642060b9a0b8b0a85296b09650969276a09597a4a0726042504276327091409194a092604260524080b960b973b8)) = box27973_8_gram11_run32 := by decide +kernel

private def box27973_8_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_8_gram11_run32.bind (run row27973Orientation.signs 4 0x6054645350434352))).map Grid.toRows)
private def box27973_8_gram11_run64 : Option (Grid 12) := box27973_8_gram11_run64Rows.map Grid.ofRows
private theorem box27973_8_gram11_run64_eq : (box27973_8_gram11_run32.bind (run row27973Orientation.signs 4 0x6054645350434352)) = box27973_8_gram11_run64 := by decide +kernel

private theorem box27973_8_gram11_run : box27973_8_gram9_right.bind (run row27973Orientation.signs 68 0x60546453504343525342604250424391409194a0426032505240642060b9a0b8b0a85296b09650969276a09597a4a0726042504276327091409194a092604260524080b960b973b8b0a85296b09697a4a253a0726042a2b1b7917091409132509240524080b994a7b296b695a395b195a195a095b365b06597a4a194a05360425391509140919451) = box27973_8_gram11_run64 :=
  run_from_eq row27973Orientation.signs 32 36 0x60546453504343525342604250424391409194a0426032505240642060b9a0b8b0a85296b09650969276a09597a4a0726042504276327091409194a092604260524080b960b973b8b0a85296b09697a4a253a0726042a2b1b7917091409132509240524080b994a7b296b695a395b195a195a095b365b06597a4a194a05360425391509140919451 box27973_8_gram11_run0_eq (run_from_eq row27973Orientation.signs 32 4 0x60546453504343525342604250424391409194a0426032505240642060b9a0b8b0a85296b09650969276a09597a4a0726042504276327091409194a092604260524080b960b973b8 box27973_8_gram11_run32_eq (box27973_8_gram11_run64_eq))

def box27973_8_gram11 : Tree 12 := .close 68 0x60546453504343525342604250424391409194a0426032505240642060b9a0b8b0a85296b09650969276a09597a4a0726042504276327091409194a092604260524080b960b973b8b0a85296b09697a4a253a0726042a2b1b7917091409132509240524080b994a7b296b695a395b195a195a095b365b06597a4a194a05360425391509140919451
private theorem box27973_8_gram11_checked : box27973_8_gram11.checkToFrom row27973Orientation.signs (fun _ => false) box27973_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box27973_8_gram11_run (by decide +kernel)

def box27973_8_gram9 : Tree 12 := .split 26 0x213032505096509150b9b096762060b9b091b0655062529660838091924086b9a074604298b17091509140919451983197319031 5 9 (-81746097393709) box27973_8_gram10 box27973_8_gram11
private theorem box27973_8_gram9_checked : box27973_8_gram9.checkToFrom row27973Orientation.signs (fun _ => false) box27973_8_gram8_left = true :=
  Tree.checkToFrom_split_eq box27973_8_gram9_run box27973_8_gram9_left_eq box27973_8_gram9_right_eq box27973_8_gram10_checked box27973_8_gram11_checked

private def box27973_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_8_gram8_right.bind (run row27973Orientation.signs 23 0x506260424091946060424091946060b9b091b06560b9b065506252969240604360424391b0915091409194519031))).map Grid.toRows)
private def box27973_8_gram12_run0 : Option (Grid 12) := box27973_8_gram12_run0Rows.map Grid.ofRows
private theorem box27973_8_gram12_run0_eq : (box27973_8_gram8_right.bind (run row27973Orientation.signs 23 0x506260424091946060424091946060b9b091b06560b9b065506252969240604360424391b0915091409194519031)) = box27973_8_gram12_run0 := by decide +kernel

private theorem box27973_8_gram12_run : box27973_8_gram8_right.bind (run row27973Orientation.signs 23 0x506260424091946060424091946060b9b091b06560b9b065506252969240604360424391b0915091409194519031) = box27973_8_gram12_run0 :=
  box27973_8_gram12_run0_eq

private def box27973_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_8_gram12_run0 0 0 5 9 (-81746097393709) false).map Grid.toRows)
private def box27973_8_gram12_left : Option (Grid 12) := box27973_8_gram12_leftRows.map Grid.ofRows
private theorem box27973_8_gram12_left_eq : splitChild? row27973Orientation.signs box27973_8_gram12_run0 0 0 5 9 (-81746097393709) false = box27973_8_gram12_left := by decide +kernel

private def box27973_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_8_gram12_run0 0 0 5 9 (-81746097393709) true).map Grid.toRows)
private def box27973_8_gram12_right : Option (Grid 12) := box27973_8_gram12_rightRows.map Grid.ofRows
private theorem box27973_8_gram12_right_eq : splitChild? row27973Orientation.signs box27973_8_gram12_run0 0 0 5 9 (-81746097393709) true = box27973_8_gram12_right := by decide +kernel

private def box27973_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_8_gram12_left.bind (run row27973Orientation.signs 10 0x5096506260424091946052966042509140919451))).map Grid.toRows)
private def box27973_8_gram13_run0 : Option (Grid 12) := box27973_8_gram13_run0Rows.map Grid.ofRows
private theorem box27973_8_gram13_run0_eq : (box27973_8_gram12_left.bind (run row27973Orientation.signs 10 0x5096506260424091946052966042509140919451)) = box27973_8_gram13_run0 := by decide +kernel

private theorem box27973_8_gram13_run : box27973_8_gram12_left.bind (run row27973Orientation.signs 10 0x5096506260424091946052966042509140919451) = box27973_8_gram13_run0 :=
  box27973_8_gram13_run0_eq

def box27973_8_gram13 : Tree 12 := .close 10 0x5096506260424091946052966042509140919451
private theorem box27973_8_gram13_checked : box27973_8_gram13.checkToFrom row27973Orientation.signs (fun _ => false) box27973_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box27973_8_gram13_run (by decide +kernel)

private def box27973_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_8_gram12_right.bind (run row27973Orientation.signs 14 0x54304310509640626042405160b9b0965096b6956042509140919451))).map Grid.toRows)
private def box27973_8_gram14_run0 : Option (Grid 12) := box27973_8_gram14_run0Rows.map Grid.ofRows
private theorem box27973_8_gram14_run0_eq : (box27973_8_gram12_right.bind (run row27973Orientation.signs 14 0x54304310509640626042405160b9b0965096b6956042509140919451)) = box27973_8_gram14_run0 := by decide +kernel

private theorem box27973_8_gram14_run : box27973_8_gram12_right.bind (run row27973Orientation.signs 14 0x54304310509640626042405160b9b0965096b6956042509140919451) = box27973_8_gram14_run0 :=
  box27973_8_gram14_run0_eq

def box27973_8_gram14 : Tree 12 := .close 14 0x54304310509640626042405160b9b0965096b6956042509140919451
private theorem box27973_8_gram14_checked : box27973_8_gram14.checkToFrom row27973Orientation.signs (fun _ => false) box27973_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box27973_8_gram14_run (by decide +kernel)

def box27973_8_gram12 : Tree 12 := .split 23 0x506260424091946060424091946060b9b091b06560b9b065506252969240604360424391b0915091409194519031 5 9 (-81746097393709) box27973_8_gram13 box27973_8_gram14
private theorem box27973_8_gram12_checked : box27973_8_gram12.checkToFrom row27973Orientation.signs (fun _ => false) box27973_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box27973_8_gram12_run box27973_8_gram12_left_eq box27973_8_gram12_right_eq box27973_8_gram13_checked box27973_8_gram14_checked

def box27973_8_gram8 : Tree 12 := .split 2 0xb695a395 1 9 (93553163810495) box27973_8_gram9 box27973_8_gram12
private theorem box27973_8_gram8_checked : box27973_8_gram8.checkToFrom row27973Orientation.signs (fun _ => false) box27973_8_gram7_left = true :=
  Tree.checkToFrom_split_eq box27973_8_gram8_run box27973_8_gram8_left_eq box27973_8_gram8_right_eq box27973_8_gram9_checked box27973_8_gram12_checked

private def box27973_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_8_gram7_right.bind (run row27973Orientation.signs 1 0xb695))).map Grid.toRows)
private def box27973_8_gram15_run0 : Option (Grid 12) := box27973_8_gram15_run0Rows.map Grid.ofRows
private theorem box27973_8_gram15_run0_eq : (box27973_8_gram7_right.bind (run row27973Orientation.signs 1 0xb695)) = box27973_8_gram15_run0 := by decide +kernel

private theorem box27973_8_gram15_run : box27973_8_gram7_right.bind (run row27973Orientation.signs 1 0xb695) = box27973_8_gram15_run0 :=
  box27973_8_gram15_run0_eq

def box27973_8_gram15 : Tree 12 := .close 1 0xb695
private theorem box27973_8_gram15_checked : box27973_8_gram15.checkToFrom row27973Orientation.signs (fun _ => false) box27973_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box27973_8_gram15_run (by decide +kernel)

def box27973_8_gram7 : Tree 12 := .split 0 0x0 5 9 (-62269867216444) box27973_8_gram8 box27973_8_gram15
private theorem box27973_8_gram7_checked : box27973_8_gram7.checkToFrom row27973Orientation.signs (fun _ => false) box27973_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box27973_8_gram7_run box27973_8_gram7_left_eq box27973_8_gram7_right_eq box27973_8_gram8_checked box27973_8_gram15_checked

def box27973_8_gram5 : Tree 12 := .split 1 0xb695 1 9 (71560407857695) box27973_8_gram6 box27973_8_gram7
private theorem box27973_8_gram5_checked : box27973_8_gram5.checkToFrom row27973Orientation.signs (fun _ => false) box27973_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box27973_8_gram5_run box27973_8_gram5_left_eq box27973_8_gram5_right_eq box27973_8_gram6_checked box27973_8_gram7_checked

def box27973_8_gram1 : Tree 12 := .split 0 0x0 5 9 (-101222327570974) box27973_8_gram2 box27973_8_gram5
private theorem box27973_8_gram1_checked : box27973_8_gram1.checkToFrom row27973Orientation.signs (fun _ => false) box27973_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box27973_8_gram1_run box27973_8_gram1_left_eq box27973_8_gram1_right_eq box27973_8_gram2_checked box27973_8_gram5_checked

private theorem box27973_8_gram16_run : box27973_8_gram0_right.bind (run row27973Orientation.signs 0 0x0) = box27973_8_gram0_right :=
  run_from_zero row27973Orientation.signs 0 box27973_8_gram0_right

private def box27973_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_8_gram0_right 0 0 5 9 (-69532974600248) false).map Grid.toRows)
private def box27973_8_gram16_left : Option (Grid 12) := box27973_8_gram16_leftRows.map Grid.ofRows
private theorem box27973_8_gram16_left_eq : splitChild? row27973Orientation.signs box27973_8_gram0_right 0 0 5 9 (-69532974600248) false = box27973_8_gram16_left := by decide +kernel

private def box27973_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_8_gram0_right 0 0 5 9 (-69532974600248) true).map Grid.toRows)
private def box27973_8_gram16_right : Option (Grid 12) := box27973_8_gram16_rightRows.map Grid.ofRows
private theorem box27973_8_gram16_right_eq : splitChild? row27973Orientation.signs box27973_8_gram0_right 0 0 5 9 (-69532974600248) true = box27973_8_gram16_right := by decide +kernel

private theorem box27973_8_gram17_run : box27973_8_gram16_left.bind (run row27973Orientation.signs 0 0x0) = box27973_8_gram16_left :=
  run_from_zero row27973Orientation.signs 0 box27973_8_gram16_left

private def box27973_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_8_gram16_left 0 0 1 9 (143954642360688) false).map Grid.toRows)
private def box27973_8_gram17_left : Option (Grid 12) := box27973_8_gram17_leftRows.map Grid.ofRows
private theorem box27973_8_gram17_left_eq : splitChild? row27973Orientation.signs box27973_8_gram16_left 0 0 1 9 (143954642360688) false = box27973_8_gram17_left := by decide +kernel

private def box27973_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_8_gram16_left 0 0 1 9 (143954642360688) true).map Grid.toRows)
private def box27973_8_gram17_right : Option (Grid 12) := box27973_8_gram17_rightRows.map Grid.ofRows
private theorem box27973_8_gram17_right_eq : splitChild? row27973Orientation.signs box27973_8_gram16_left 0 0 1 9 (143954642360688) true = box27973_8_gram17_right := by decide +kernel

private def box27973_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_8_gram17_left.bind (run row27973Orientation.signs 21 0x509660424051954194315021213032102154425352434352213052969240324060434391509194519031))).map Grid.toRows)
private def box27973_8_gram18_run0 : Option (Grid 12) := box27973_8_gram18_run0Rows.map Grid.ofRows
private theorem box27973_8_gram18_run0_eq : (box27973_8_gram17_left.bind (run row27973Orientation.signs 21 0x509660424051954194315021213032102154425352434352213052969240324060434391509194519031)) = box27973_8_gram18_run0 := by decide +kernel

private theorem box27973_8_gram18_run : box27973_8_gram17_left.bind (run row27973Orientation.signs 21 0x509660424051954194315021213032102154425352434352213052969240324060434391509194519031) = box27973_8_gram18_run0 :=
  box27973_8_gram18_run0_eq

def box27973_8_gram18 : Tree 12 := .close 21 0x509660424051954194315021213032102154425352434352213052969240324060434391509194519031
private theorem box27973_8_gram18_checked : box27973_8_gram18.checkToFrom row27973Orientation.signs (fun _ => false) box27973_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box27973_8_gram18_run (by decide +kernel)

private def box27973_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_8_gram17_right.bind (run row27973Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27973_8_gram19_run0 : Option (Grid 12) := box27973_8_gram19_run0Rows.map Grid.ofRows
private theorem box27973_8_gram19_run0_eq : (box27973_8_gram17_right.bind (run row27973Orientation.signs 1 0x9051)) = box27973_8_gram19_run0 := by decide +kernel

private theorem box27973_8_gram19_run : box27973_8_gram17_right.bind (run row27973Orientation.signs 1 0x9051) = box27973_8_gram19_run0 :=
  box27973_8_gram19_run0_eq

def box27973_8_gram19 : Tree 12 := .close 1 0x9051
private theorem box27973_8_gram19_checked : box27973_8_gram19.checkToFrom row27973Orientation.signs (fun _ => false) box27973_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box27973_8_gram19_run (by decide +kernel)

def box27973_8_gram17 : Tree 12 := .split 0 0x0 1 9 (143954642360688) box27973_8_gram18 box27973_8_gram19
private theorem box27973_8_gram17_checked : box27973_8_gram17.checkToFrom row27973Orientation.signs (fun _ => false) box27973_8_gram16_left = true :=
  Tree.checkToFrom_split_eq box27973_8_gram17_run box27973_8_gram17_left_eq box27973_8_gram17_right_eq box27973_8_gram18_checked box27973_8_gram19_checked

private def box27973_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_8_gram16_right.bind (run row27973Orientation.signs 21 0x10636042613063b964b5b495b39560436042b461436163b995b6b695b3956195b36595b6b69595b6b695))).map Grid.toRows)
private def box27973_8_gram20_run0 : Option (Grid 12) := box27973_8_gram20_run0Rows.map Grid.ofRows
private theorem box27973_8_gram20_run0_eq : (box27973_8_gram16_right.bind (run row27973Orientation.signs 21 0x10636042613063b964b5b495b39560436042b461436163b995b6b695b3956195b36595b6b69595b6b695)) = box27973_8_gram20_run0 := by decide +kernel

private theorem box27973_8_gram20_run : box27973_8_gram16_right.bind (run row27973Orientation.signs 21 0x10636042613063b964b5b495b39560436042b461436163b995b6b695b3956195b36595b6b69595b6b695) = box27973_8_gram20_run0 :=
  box27973_8_gram20_run0_eq

def box27973_8_gram20 : Tree 12 := .close 21 0x10636042613063b964b5b495b39560436042b461436163b995b6b695b3956195b36595b6b69595b6b695
private theorem box27973_8_gram20_checked : box27973_8_gram20.checkToFrom row27973Orientation.signs (fun _ => false) box27973_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box27973_8_gram20_run (by decide +kernel)

def box27973_8_gram16 : Tree 12 := .split 0 0x0 5 9 (-69532974600248) box27973_8_gram17 box27973_8_gram20
private theorem box27973_8_gram16_checked : box27973_8_gram16.checkToFrom row27973Orientation.signs (fun _ => false) box27973_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27973_8_gram16_run box27973_8_gram16_left_eq box27973_8_gram16_right_eq box27973_8_gram17_checked box27973_8_gram20_checked

def box27973_8_gram0 : Tree 12 := .split 1 0x3210 1 9 (115545919763295) box27973_8_gram1 box27973_8_gram16
private theorem box27973_8_gram0_checked : box27973_8_gram0.checkToFrom row27973Orientation.signs (fun _ => false) box27973_8_start = true :=
  Tree.checkToFrom_split_eq box27973_8_gram0_run box27973_8_gram0_left_eq box27973_8_gram0_right_eq box27973_8_gram1_checked box27973_8_gram16_checked

def box27973_8 : CoherenceTree 12 := .box box27973_8_gram0

theorem box27973_8_checked : box27973_8.withAngles row27973Pattern row27973Orientation.signs row27973Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27973Pattern) (s := row27973Orientation.signs) (cuts := row27973Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27973_8_gram0)
    box27973_8_start_eq box27973_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
