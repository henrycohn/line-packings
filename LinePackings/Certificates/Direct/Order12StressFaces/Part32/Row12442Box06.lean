module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12442Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12442Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12442 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12442_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12442Pattern row12442Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box12442_6_start : Option (Grid 12) := box12442_6_startRows.map Grid.ofRows
private theorem box12442_6_start_eq : (some (angleStart row12442Pattern row12442Cuts (206004498580110, 206373934487043))) = box12442_6_start := by decide +kernel

private def box12442_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_6_start.bind (run row12442Orientation.signs 3 0x2130b1a43270))).map Grid.toRows)
private def box12442_6_gram0_run0 : Option (Grid 12) := box12442_6_gram0_run0Rows.map Grid.ofRows
private theorem box12442_6_gram0_run0_eq : (box12442_6_start.bind (run row12442Orientation.signs 3 0x2130b1a43270)) = box12442_6_gram0_run0 := by decide +kernel

private theorem box12442_6_gram0_run : box12442_6_start.bind (run row12442Orientation.signs 3 0x2130b1a43270) = box12442_6_gram0_run0 :=
  box12442_6_gram0_run0_eq

private def box12442_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_6_gram0_run0 0 0 4 6 (-113219021286511) false).map Grid.toRows)
private def box12442_6_gram0_left : Option (Grid 12) := box12442_6_gram0_leftRows.map Grid.ofRows
private theorem box12442_6_gram0_left_eq : splitChild? row12442Orientation.signs box12442_6_gram0_run0 0 0 4 6 (-113219021286511) false = box12442_6_gram0_left := by decide +kernel

private def box12442_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_6_gram0_run0 0 0 4 6 (-113219021286511) true).map Grid.toRows)
private def box12442_6_gram0_right : Option (Grid 12) := box12442_6_gram0_rightRows.map Grid.ofRows
private theorem box12442_6_gram0_right_eq : splitChild? row12442Orientation.signs box12442_6_gram0_run0 0 0 4 6 (-113219021286511) true = box12442_6_gram0_right := by decide +kernel

private def box12442_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_6_gram0_left.bind (run row12442Orientation.signs 2 0x6594b264))).map Grid.toRows)
private def box12442_6_gram1_run0 : Option (Grid 12) := box12442_6_gram1_run0Rows.map Grid.ofRows
private theorem box12442_6_gram1_run0_eq : (box12442_6_gram0_left.bind (run row12442Orientation.signs 2 0x6594b264)) = box12442_6_gram1_run0 := by decide +kernel

private theorem box12442_6_gram1_run : box12442_6_gram0_left.bind (run row12442Orientation.signs 2 0x6594b264) = box12442_6_gram1_run0 :=
  box12442_6_gram1_run0_eq

private def box12442_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_6_gram1_run0 0 0 5 6 (81550258884179) false).map Grid.toRows)
private def box12442_6_gram1_left : Option (Grid 12) := box12442_6_gram1_leftRows.map Grid.ofRows
private theorem box12442_6_gram1_left_eq : splitChild? row12442Orientation.signs box12442_6_gram1_run0 0 0 5 6 (81550258884179) false = box12442_6_gram1_left := by decide +kernel

private def box12442_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_6_gram1_run0 0 0 5 6 (81550258884179) true).map Grid.toRows)
private def box12442_6_gram1_right : Option (Grid 12) := box12442_6_gram1_rightRows.map Grid.ofRows
private theorem box12442_6_gram1_right_eq : splitChild? row12442Orientation.signs box12442_6_gram1_run0 0 0 5 6 (81550258884179) true = box12442_6_gram1_right := by decide +kernel

private theorem box12442_6_gram2_run : box12442_6_gram1_left.bind (run row12442Orientation.signs 0 0x0) = box12442_6_gram1_left :=
  run_from_zero row12442Orientation.signs 0 box12442_6_gram1_left

private def box12442_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_6_gram1_left 0 0 4 6 (-159796477886777) false).map Grid.toRows)
private def box12442_6_gram2_left : Option (Grid 12) := box12442_6_gram2_leftRows.map Grid.ofRows
private theorem box12442_6_gram2_left_eq : splitChild? row12442Orientation.signs box12442_6_gram1_left 0 0 4 6 (-159796477886777) false = box12442_6_gram2_left := by decide +kernel

private def box12442_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_6_gram1_left 0 0 4 6 (-159796477886777) true).map Grid.toRows)
private def box12442_6_gram2_right : Option (Grid 12) := box12442_6_gram2_rightRows.map Grid.ofRows
private theorem box12442_6_gram2_right_eq : splitChild? row12442Orientation.signs box12442_6_gram1_left 0 0 4 6 (-159796477886777) true = box12442_6_gram2_right := by decide +kernel

private def box12442_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_6_gram2_left.bind (run row12442Orientation.signs 1 0xb264))).map Grid.toRows)
private def box12442_6_gram3_run0 : Option (Grid 12) := box12442_6_gram3_run0Rows.map Grid.ofRows
private theorem box12442_6_gram3_run0_eq : (box12442_6_gram2_left.bind (run row12442Orientation.signs 1 0xb264)) = box12442_6_gram3_run0 := by decide +kernel

private theorem box12442_6_gram3_run : box12442_6_gram2_left.bind (run row12442Orientation.signs 1 0xb264) = box12442_6_gram3_run0 :=
  box12442_6_gram3_run0_eq

def box12442_6_gram3 : Tree 12 := .close 1 0xb264
private theorem box12442_6_gram3_checked : box12442_6_gram3.checkToFrom row12442Orientation.signs (fun _ => false) box12442_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box12442_6_gram3_run (by decide +kernel)

private def box12442_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_6_gram2_right.bind (run row12442Orientation.signs 1 0xa964))).map Grid.toRows)
private def box12442_6_gram4_run0 : Option (Grid 12) := box12442_6_gram4_run0Rows.map Grid.ofRows
private theorem box12442_6_gram4_run0_eq : (box12442_6_gram2_right.bind (run row12442Orientation.signs 1 0xa964)) = box12442_6_gram4_run0 := by decide +kernel

private theorem box12442_6_gram4_run : box12442_6_gram2_right.bind (run row12442Orientation.signs 1 0xa964) = box12442_6_gram4_run0 :=
  box12442_6_gram4_run0_eq

private def box12442_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_6_gram4_run0 0 0 5 6 (51070540928570) false).map Grid.toRows)
private def box12442_6_gram4_left : Option (Grid 12) := box12442_6_gram4_leftRows.map Grid.ofRows
private theorem box12442_6_gram4_left_eq : splitChild? row12442Orientation.signs box12442_6_gram4_run0 0 0 5 6 (51070540928570) false = box12442_6_gram4_left := by decide +kernel

private def box12442_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_6_gram4_run0 0 0 5 6 (51070540928570) true).map Grid.toRows)
private def box12442_6_gram4_right : Option (Grid 12) := box12442_6_gram4_rightRows.map Grid.ofRows
private theorem box12442_6_gram4_right_eq : splitChild? row12442Orientation.signs box12442_6_gram4_run0 0 0 5 6 (51070540928570) true = box12442_6_gram4_right := by decide +kernel

private def box12442_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_6_gram4_left.bind (run row12442Orientation.signs 1 0xb652))).map Grid.toRows)
private def box12442_6_gram5_run0 : Option (Grid 12) := box12442_6_gram5_run0Rows.map Grid.ofRows
private theorem box12442_6_gram5_run0_eq : (box12442_6_gram4_left.bind (run row12442Orientation.signs 1 0xb652)) = box12442_6_gram5_run0 := by decide +kernel

private theorem box12442_6_gram5_run : box12442_6_gram4_left.bind (run row12442Orientation.signs 1 0xb652) = box12442_6_gram5_run0 :=
  box12442_6_gram5_run0_eq

def box12442_6_gram5 : Tree 12 := .close 1 0xb652
private theorem box12442_6_gram5_checked : box12442_6_gram5.checkToFrom row12442Orientation.signs (fun _ => false) box12442_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box12442_6_gram5_run (by decide +kernel)

private def box12442_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_6_gram4_right.bind (run row12442Orientation.signs 6 0x6194917297a497657465b265))).map Grid.toRows)
private def box12442_6_gram6_run0 : Option (Grid 12) := box12442_6_gram6_run0Rows.map Grid.ofRows
private theorem box12442_6_gram6_run0_eq : (box12442_6_gram4_right.bind (run row12442Orientation.signs 6 0x6194917297a497657465b265)) = box12442_6_gram6_run0 := by decide +kernel

private theorem box12442_6_gram6_run : box12442_6_gram4_right.bind (run row12442Orientation.signs 6 0x6194917297a497657465b265) = box12442_6_gram6_run0 :=
  box12442_6_gram6_run0_eq

private def box12442_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_6_gram6_run0 0 0 4 6 (-136507749586644) false).map Grid.toRows)
private def box12442_6_gram6_left : Option (Grid 12) := box12442_6_gram6_leftRows.map Grid.ofRows
private theorem box12442_6_gram6_left_eq : splitChild? row12442Orientation.signs box12442_6_gram6_run0 0 0 4 6 (-136507749586644) false = box12442_6_gram6_left := by decide +kernel

private def box12442_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_6_gram6_run0 0 0 4 6 (-136507749586644) true).map Grid.toRows)
private def box12442_6_gram6_right : Option (Grid 12) := box12442_6_gram6_rightRows.map Grid.ofRows
private theorem box12442_6_gram6_right_eq : splitChild? row12442Orientation.signs box12442_6_gram6_run0 0 0 4 6 (-136507749586644) true = box12442_6_gram6_right := by decide +kernel

private def box12442_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_6_gram6_left.bind (run row12442Orientation.signs 11 0xb162b15261522130321051a721756194a564b1645164))).map Grid.toRows)
private def box12442_6_gram7_run0 : Option (Grid 12) := box12442_6_gram7_run0Rows.map Grid.ofRows
private theorem box12442_6_gram7_run0_eq : (box12442_6_gram6_left.bind (run row12442Orientation.signs 11 0xb162b15261522130321051a721756194a564b1645164)) = box12442_6_gram7_run0 := by decide +kernel

private theorem box12442_6_gram7_run : box12442_6_gram6_left.bind (run row12442Orientation.signs 11 0xb162b15261522130321051a721756194a564b1645164) = box12442_6_gram7_run0 :=
  box12442_6_gram7_run0_eq

def box12442_6_gram7 : Tree 12 := .close 11 0xb162b15261522130321051a721756194a564b1645164
private theorem box12442_6_gram7_checked : box12442_6_gram7.checkToFrom row12442Orientation.signs (fun _ => false) box12442_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box12442_6_gram7_run (by decide +kernel)

private def box12442_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_6_gram6_right.bind (run row12442Orientation.signs 15 0x21b661b4b164b162b15261522130321051a72197a59697a46194a9645164))).map Grid.toRows)
private def box12442_6_gram8_run0 : Option (Grid 12) := box12442_6_gram8_run0Rows.map Grid.ofRows
private theorem box12442_6_gram8_run0_eq : (box12442_6_gram6_right.bind (run row12442Orientation.signs 15 0x21b661b4b164b162b15261522130321051a72197a59697a46194a9645164)) = box12442_6_gram8_run0 := by decide +kernel

private theorem box12442_6_gram8_run : box12442_6_gram6_right.bind (run row12442Orientation.signs 15 0x21b661b4b164b162b15261522130321051a72197a59697a46194a9645164) = box12442_6_gram8_run0 :=
  box12442_6_gram8_run0_eq

def box12442_6_gram8 : Tree 12 := .close 15 0x21b661b4b164b162b15261522130321051a72197a59697a46194a9645164
private theorem box12442_6_gram8_checked : box12442_6_gram8.checkToFrom row12442Orientation.signs (fun _ => false) box12442_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box12442_6_gram8_run (by decide +kernel)

def box12442_6_gram6 : Tree 12 := .split 6 0x6194917297a497657465b265 4 6 (-136507749586644) box12442_6_gram7 box12442_6_gram8
private theorem box12442_6_gram6_checked : box12442_6_gram6.checkToFrom row12442Orientation.signs (fun _ => false) box12442_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box12442_6_gram6_run box12442_6_gram6_left_eq box12442_6_gram6_right_eq box12442_6_gram7_checked box12442_6_gram8_checked

def box12442_6_gram4 : Tree 12 := .split 1 0xa964 5 6 (51070540928570) box12442_6_gram5 box12442_6_gram6
private theorem box12442_6_gram4_checked : box12442_6_gram4.checkToFrom row12442Orientation.signs (fun _ => false) box12442_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box12442_6_gram4_run box12442_6_gram4_left_eq box12442_6_gram4_right_eq box12442_6_gram5_checked box12442_6_gram6_checked

def box12442_6_gram2 : Tree 12 := .split 0 0x0 4 6 (-159796477886777) box12442_6_gram3 box12442_6_gram4
private theorem box12442_6_gram2_checked : box12442_6_gram2.checkToFrom row12442Orientation.signs (fun _ => false) box12442_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box12442_6_gram2_run box12442_6_gram2_left_eq box12442_6_gram2_right_eq box12442_6_gram3_checked box12442_6_gram4_checked

private def box12442_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_6_gram1_right.bind (run row12442Orientation.signs 32 0x61526542649142912130321021b691a651764265b1a4a1946194a9645164b1a2615265412130321064a7a2769176517621766194b152615276a121303210219751766495a96565a471546152a571213097a4516476a13240a965619461549172a571403197a451a4a574517443716495a96574654265))).map Grid.toRows)
private def box12442_6_gram9_run0 : Option (Grid 12) := box12442_6_gram9_run0Rows.map Grid.ofRows
private theorem box12442_6_gram9_run0_eq : (box12442_6_gram1_right.bind (run row12442Orientation.signs 32 0x61526542649142912130321021b691a651764265b1a4a1946194a9645164b1a2615265412130321064a7a2769176517621766194b152615276a121303210219751766495a96565a471546152a571213097a4516476a13240a965619461549172a571403197a451a4a574517443716495a96574654265)) = box12442_6_gram9_run0 := by decide +kernel

private def box12442_6_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_6_gram9_run0.bind (run row12442Orientation.signs 27 0x61526542649142912130321021b691a651764265b1a4a1946194a9645164b1a2615265412130321064a7a2769176517621766194b152))).map Grid.toRows)
private def box12442_6_gram9_run32 : Option (Grid 12) := box12442_6_gram9_run32Rows.map Grid.ofRows
private theorem box12442_6_gram9_run32_eq : (box12442_6_gram9_run0.bind (run row12442Orientation.signs 27 0x61526542649142912130321021b691a651764265b1a4a1946194a9645164b1a2615265412130321064a7a2769176517621766194b152)) = box12442_6_gram9_run32 := by decide +kernel

private theorem box12442_6_gram9_run : box12442_6_gram1_right.bind (run row12442Orientation.signs 59 0x61526542649142912130321021b691a651764265b1a4a1946194a9645164b1a2615265412130321064a7a2769176517621766194b152615276a121303210219751766495a96565a471546152a571213097a4516476a13240a965619461549172a571403197a451a4a574517443716495a96574654265) = box12442_6_gram9_run32 :=
  run_from_eq row12442Orientation.signs 32 27 0x61526542649142912130321021b691a651764265b1a4a1946194a9645164b1a2615265412130321064a7a2769176517621766194b152615276a121303210219751766495a96565a471546152a571213097a4516476a13240a965619461549172a571403197a451a4a574517443716495a96574654265 box12442_6_gram9_run0_eq (box12442_6_gram9_run32_eq)

def box12442_6_gram9 : Tree 12 := .close 59 0x61526542649142912130321021b691a651764265b1a4a1946194a9645164b1a2615265412130321064a7a2769176517621766194b152615276a121303210219751766495a96565a471546152a571213097a4516476a13240a965619461549172a571403197a451a4a574517443716495a96574654265
private theorem box12442_6_gram9_checked : box12442_6_gram9.checkToFrom row12442Orientation.signs (fun _ => false) box12442_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box12442_6_gram9_run (by decide +kernel)

def box12442_6_gram1 : Tree 12 := .split 2 0x6594b264 5 6 (81550258884179) box12442_6_gram2 box12442_6_gram9
private theorem box12442_6_gram1_checked : box12442_6_gram1.checkToFrom row12442Orientation.signs (fun _ => false) box12442_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box12442_6_gram1_run box12442_6_gram1_left_eq box12442_6_gram1_right_eq box12442_6_gram2_checked box12442_6_gram9_checked

private theorem box12442_6_gram10_run : box12442_6_gram0_right.bind (run row12442Orientation.signs 0 0x0) = box12442_6_gram0_right :=
  run_from_zero row12442Orientation.signs 0 box12442_6_gram0_right

private def box12442_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_6_gram0_right 0 0 5 6 (113219021286510) false).map Grid.toRows)
private def box12442_6_gram10_left : Option (Grid 12) := box12442_6_gram10_leftRows.map Grid.ofRows
private theorem box12442_6_gram10_left_eq : splitChild? row12442Orientation.signs box12442_6_gram0_right 0 0 5 6 (113219021286510) false = box12442_6_gram10_left := by decide +kernel

private def box12442_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_6_gram0_right 0 0 5 6 (113219021286510) true).map Grid.toRows)
private def box12442_6_gram10_right : Option (Grid 12) := box12442_6_gram10_rightRows.map Grid.ofRows
private theorem box12442_6_gram10_right_eq : splitChild? row12442Orientation.signs box12442_6_gram0_right 0 0 5 6 (113219021286510) true = box12442_6_gram10_right := by decide +kernel

private theorem box12442_6_gram11_run : box12442_6_gram10_left.bind (run row12442Orientation.signs 0 0x0) = box12442_6_gram10_left :=
  run_from_zero row12442Orientation.signs 0 box12442_6_gram10_left

private def box12442_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_6_gram10_left 0 0 4 6 (-66641564686245) false).map Grid.toRows)
private def box12442_6_gram11_left : Option (Grid 12) := box12442_6_gram11_leftRows.map Grid.ofRows
private theorem box12442_6_gram11_left_eq : splitChild? row12442Orientation.signs box12442_6_gram10_left 0 0 4 6 (-66641564686245) false = box12442_6_gram11_left := by decide +kernel

private def box12442_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_6_gram10_left 0 0 4 6 (-66641564686245) true).map Grid.toRows)
private def box12442_6_gram11_right : Option (Grid 12) := box12442_6_gram11_rightRows.map Grid.ofRows
private theorem box12442_6_gram11_right_eq : splitChild? row12442Orientation.signs box12442_6_gram10_left 0 0 4 6 (-66641564686245) true = box12442_6_gram11_right := by decide +kernel

private def box12442_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_6_gram11_left.bind (run row12442Orientation.signs 2 0x86b4a964))).map Grid.toRows)
private def box12442_6_gram12_run0 : Option (Grid 12) := box12442_6_gram12_run0Rows.map Grid.ofRows
private theorem box12442_6_gram12_run0_eq : (box12442_6_gram11_left.bind (run row12442Orientation.signs 2 0x86b4a964)) = box12442_6_gram12_run0 := by decide +kernel

private theorem box12442_6_gram12_run : box12442_6_gram11_left.bind (run row12442Orientation.signs 2 0x86b4a964) = box12442_6_gram12_run0 :=
  box12442_6_gram12_run0_eq

private def box12442_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_6_gram12_run0 0 0 5 6 (66641564686244) false).map Grid.toRows)
private def box12442_6_gram12_left : Option (Grid 12) := box12442_6_gram12_leftRows.map Grid.ofRows
private theorem box12442_6_gram12_left_eq : splitChild? row12442Orientation.signs box12442_6_gram12_run0 0 0 5 6 (66641564686244) false = box12442_6_gram12_left := by decide +kernel

private def box12442_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_6_gram12_run0 0 0 5 6 (66641564686244) true).map Grid.toRows)
private def box12442_6_gram12_right : Option (Grid 12) := box12442_6_gram12_rightRows.map Grid.ofRows
private theorem box12442_6_gram12_right_eq : splitChild? row12442Orientation.signs box12442_6_gram12_run0 0 0 5 6 (66641564686244) true = box12442_6_gram12_right := by decide +kernel

private def box12442_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_6_gram12_left.bind (run row12442Orientation.signs 23 0x86b942b6b965b465b26565b24371a596b26565b2b26565b27465b26565b2b26565b2b26565b2b26565b2b952b265))).map Grid.toRows)
private def box12442_6_gram13_run0 : Option (Grid 12) := box12442_6_gram13_run0Rows.map Grid.ofRows
private theorem box12442_6_gram13_run0_eq : (box12442_6_gram12_left.bind (run row12442Orientation.signs 23 0x86b942b6b965b465b26565b24371a596b26565b2b26565b27465b26565b2b26565b2b26565b2b26565b2b952b265)) = box12442_6_gram13_run0 := by decide +kernel

private theorem box12442_6_gram13_run : box12442_6_gram12_left.bind (run row12442Orientation.signs 23 0x86b942b6b965b465b26565b24371a596b26565b2b26565b27465b26565b2b26565b2b26565b2b26565b2b952b265) = box12442_6_gram13_run0 :=
  box12442_6_gram13_run0_eq

private def box12442_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_6_gram13_run0 0 0 4 6 (-89930292986378) false).map Grid.toRows)
private def box12442_6_gram13_left : Option (Grid 12) := box12442_6_gram13_leftRows.map Grid.ofRows
private theorem box12442_6_gram13_left_eq : splitChild? row12442Orientation.signs box12442_6_gram13_run0 0 0 4 6 (-89930292986378) false = box12442_6_gram13_left := by decide +kernel

private def box12442_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_6_gram13_run0 0 0 4 6 (-89930292986378) true).map Grid.toRows)
private def box12442_6_gram13_right : Option (Grid 12) := box12442_6_gram13_rightRows.map Grid.ofRows
private theorem box12442_6_gram13_right_eq : splitChild? row12442Orientation.signs box12442_6_gram13_run0 0 0 4 6 (-89930292986378) true = box12442_6_gram13_right := by decide +kernel

private def box12442_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_6_gram13_left.bind (run row12442Orientation.signs 27 0xb9839382b3429342432182402130321084baa8b982b993b8b398219792b682b6ba96a89697a5b9659765426597a495a4a964a5644031))).map Grid.toRows)
private def box12442_6_gram14_run0 : Option (Grid 12) := box12442_6_gram14_run0Rows.map Grid.ofRows
private theorem box12442_6_gram14_run0_eq : (box12442_6_gram13_left.bind (run row12442Orientation.signs 27 0xb9839382b3429342432182402130321084baa8b982b993b8b398219792b682b6ba96a89697a5b9659765426597a495a4a964a5644031)) = box12442_6_gram14_run0 := by decide +kernel

private theorem box12442_6_gram14_run : box12442_6_gram13_left.bind (run row12442Orientation.signs 27 0xb9839382b3429342432182402130321084baa8b982b993b8b398219792b682b6ba96a89697a5b9659765426597a495a4a964a5644031) = box12442_6_gram14_run0 :=
  box12442_6_gram14_run0_eq

def box12442_6_gram14 : Tree 12 := .close 27 0xb9839382b3429342432182402130321084baa8b982b993b8b398219792b682b6ba96a89697a5b9659765426597a495a4a964a5644031
private theorem box12442_6_gram14_checked : box12442_6_gram14.checkToFrom row12442Orientation.signs (fun _ => false) box12442_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box12442_6_gram14_run (by decide +kernel)

private def box12442_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_6_gram13_right.bind (run row12442Orientation.signs 27 0xb0a9a0b890b8b098ba969065a05490b2a892b0629052605250424031432082b992b682b6a896b965a265426595a4a964a56465b24031))).map Grid.toRows)
private def box12442_6_gram15_run0 : Option (Grid 12) := box12442_6_gram15_run0Rows.map Grid.ofRows
private theorem box12442_6_gram15_run0_eq : (box12442_6_gram13_right.bind (run row12442Orientation.signs 27 0xb0a9a0b890b8b098ba969065a05490b2a892b0629052605250424031432082b992b682b6a896b965a265426595a4a964a56465b24031)) = box12442_6_gram15_run0 := by decide +kernel

private theorem box12442_6_gram15_run : box12442_6_gram13_right.bind (run row12442Orientation.signs 27 0xb0a9a0b890b8b098ba969065a05490b2a892b0629052605250424031432082b992b682b6a896b965a265426595a4a964a56465b24031) = box12442_6_gram15_run0 :=
  box12442_6_gram15_run0_eq

def box12442_6_gram15 : Tree 12 := .close 27 0xb0a9a0b890b8b098ba969065a05490b2a892b0629052605250424031432082b992b682b6a896b965a265426595a4a964a56465b24031
private theorem box12442_6_gram15_checked : box12442_6_gram15.checkToFrom row12442Orientation.signs (fun _ => false) box12442_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box12442_6_gram15_run (by decide +kernel)

def box12442_6_gram13 : Tree 12 := .split 23 0x86b942b6b965b465b26565b24371a596b26565b2b26565b27465b26565b2b26565b2b26565b2b26565b2b952b265 4 6 (-89930292986378) box12442_6_gram14 box12442_6_gram15
private theorem box12442_6_gram13_checked : box12442_6_gram13.checkToFrom row12442Orientation.signs (fun _ => false) box12442_6_gram12_left = true :=
  Tree.checkToFrom_split_eq box12442_6_gram13_run box12442_6_gram13_left_eq box12442_6_gram13_right_eq box12442_6_gram14_checked box12442_6_gram15_checked

private def box12442_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_6_gram12_right.bind (run row12442Orientation.signs 4 0x917297a47465b265))).map Grid.toRows)
private def box12442_6_gram16_run0 : Option (Grid 12) := box12442_6_gram16_run0Rows.map Grid.ofRows
private theorem box12442_6_gram16_run0_eq : (box12442_6_gram12_right.bind (run row12442Orientation.signs 4 0x917297a47465b265)) = box12442_6_gram16_run0 := by decide +kernel

private theorem box12442_6_gram16_run : box12442_6_gram12_right.bind (run row12442Orientation.signs 4 0x917297a47465b265) = box12442_6_gram16_run0 :=
  box12442_6_gram16_run0_eq

private def box12442_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_6_gram16_run0 0 0 4 6 (-89930292986378) false).map Grid.toRows)
private def box12442_6_gram16_left : Option (Grid 12) := box12442_6_gram16_leftRows.map Grid.ofRows
private theorem box12442_6_gram16_left_eq : splitChild? row12442Orientation.signs box12442_6_gram16_run0 0 0 4 6 (-89930292986378) false = box12442_6_gram16_left := by decide +kernel

private def box12442_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_6_gram16_run0 0 0 4 6 (-89930292986378) true).map Grid.toRows)
private def box12442_6_gram16_right : Option (Grid 12) := box12442_6_gram16_rightRows.map Grid.ofRows
private theorem box12442_6_gram16_right_eq : splitChild? row12442Orientation.signs box12442_6_gram16_run0 0 0 4 6 (-89930292986378) true = box12442_6_gram16_right := by decide +kernel

private def box12442_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_6_gram16_left.bind (run row12442Orientation.signs 29 0x516261522130321021b6b1a2b1526152a26121303210b164516461522130321051a72197a27697a4619451649172746597a4a1946194a964a564))).map Grid.toRows)
private def box12442_6_gram17_run0 : Option (Grid 12) := box12442_6_gram17_run0Rows.map Grid.ofRows
private theorem box12442_6_gram17_run0_eq : (box12442_6_gram16_left.bind (run row12442Orientation.signs 29 0x516261522130321021b6b1a2b1526152a26121303210b164516461522130321051a72197a27697a4619451649172746597a4a1946194a964a564)) = box12442_6_gram17_run0 := by decide +kernel

private theorem box12442_6_gram17_run : box12442_6_gram16_left.bind (run row12442Orientation.signs 29 0x516261522130321021b6b1a2b1526152a26121303210b164516461522130321051a72197a27697a4619451649172746597a4a1946194a964a564) = box12442_6_gram17_run0 :=
  box12442_6_gram17_run0_eq

def box12442_6_gram17 : Tree 12 := .close 29 0x516261522130321021b6b1a2b1526152a26121303210b164516461522130321051a72197a27697a4619451649172746597a4a1946194a964a564
private theorem box12442_6_gram17_checked : box12442_6_gram17.checkToFrom row12442Orientation.signs (fun _ => false) box12442_6_gram16_left = true :=
  Tree.checkToFrom_close_eq box12442_6_gram17_run (by decide +kernel)

private def box12442_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_6_gram16_right.bind (run row12442Orientation.signs 5 0xb96451a7b9a4a964a564))).map Grid.toRows)
private def box12442_6_gram18_run0 : Option (Grid 12) := box12442_6_gram18_run0Rows.map Grid.ofRows
private theorem box12442_6_gram18_run0_eq : (box12442_6_gram16_right.bind (run row12442Orientation.signs 5 0xb96451a7b9a4a964a564)) = box12442_6_gram18_run0 := by decide +kernel

private theorem box12442_6_gram18_run : box12442_6_gram16_right.bind (run row12442Orientation.signs 5 0xb96451a7b9a4a964a564) = box12442_6_gram18_run0 :=
  box12442_6_gram18_run0_eq

private def box12442_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_6_gram18_run0 0 0 5 6 (89930292986377) false).map Grid.toRows)
private def box12442_6_gram18_left : Option (Grid 12) := box12442_6_gram18_leftRows.map Grid.ofRows
private theorem box12442_6_gram18_left_eq : splitChild? row12442Orientation.signs box12442_6_gram18_run0 0 0 5 6 (89930292986377) false = box12442_6_gram18_left := by decide +kernel

private def box12442_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_6_gram18_run0 0 0 5 6 (89930292986377) true).map Grid.toRows)
private def box12442_6_gram18_right : Option (Grid 12) := box12442_6_gram18_rightRows.map Grid.ofRows
private theorem box12442_6_gram18_right_eq : splitChild? row12442Orientation.signs box12442_6_gram18_run0 0 0 5 6 (89930292986377) true = box12442_6_gram18_right := by decide +kernel

private def box12442_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_6_gram18_left.bind (run row12442Orientation.signs 20 0x3241213032412130324121305164324121304320324140312130619432414265437142b6b465b265))).map Grid.toRows)
private def box12442_6_gram19_run0 : Option (Grid 12) := box12442_6_gram19_run0Rows.map Grid.ofRows
private theorem box12442_6_gram19_run0_eq : (box12442_6_gram18_left.bind (run row12442Orientation.signs 20 0x3241213032412130324121305164324121304320324140312130619432414265437142b6b465b265)) = box12442_6_gram19_run0 := by decide +kernel

private theorem box12442_6_gram19_run : box12442_6_gram18_left.bind (run row12442Orientation.signs 20 0x3241213032412130324121305164324121304320324140312130619432414265437142b6b465b265) = box12442_6_gram19_run0 :=
  box12442_6_gram19_run0_eq

private def box12442_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_6_gram19_run0 0 0 4 6 (-78285928836312) false).map Grid.toRows)
private def box12442_6_gram19_left : Option (Grid 12) := box12442_6_gram19_leftRows.map Grid.ofRows
private theorem box12442_6_gram19_left_eq : splitChild? row12442Orientation.signs box12442_6_gram19_run0 0 0 4 6 (-78285928836312) false = box12442_6_gram19_left := by decide +kernel

private def box12442_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_6_gram19_run0 0 0 4 6 (-78285928836312) true).map Grid.toRows)
private def box12442_6_gram19_right : Option (Grid 12) := box12442_6_gram19_rightRows.map Grid.ofRows
private theorem box12442_6_gram19_right_eq : splitChild? row12442Orientation.signs box12442_6_gram19_run0 0 0 4 6 (-78285928836312) true = box12442_6_gram19_right := by decide +kernel

private def box12442_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_6_gram19_left.bind (run row12442Orientation.signs 16 0x5162615251422130321021b6b1645164b152615251a742656194a56451649172))).map Grid.toRows)
private def box12442_6_gram20_run0 : Option (Grid 12) := box12442_6_gram20_run0Rows.map Grid.ofRows
private theorem box12442_6_gram20_run0_eq : (box12442_6_gram19_left.bind (run row12442Orientation.signs 16 0x5162615251422130321021b6b1645164b152615251a742656194a56451649172)) = box12442_6_gram20_run0 := by decide +kernel

private theorem box12442_6_gram20_run : box12442_6_gram19_left.bind (run row12442Orientation.signs 16 0x5162615251422130321021b6b1645164b152615251a742656194a56451649172) = box12442_6_gram20_run0 :=
  box12442_6_gram20_run0_eq

def box12442_6_gram20 : Tree 12 := .close 16 0x5162615251422130321021b6b1645164b152615251a742656194a56451649172
private theorem box12442_6_gram20_checked : box12442_6_gram20.checkToFrom row12442Orientation.signs (fun _ => false) box12442_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box12442_6_gram20_run (by decide +kernel)

private def box12442_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_6_gram19_right.bind (run row12442Orientation.signs 26 0x921090b891545162b06290416041403143214021213032102165516421546152426551a46194b964a56495645164917261522130))).map Grid.toRows)
private def box12442_6_gram21_run0 : Option (Grid 12) := box12442_6_gram21_run0Rows.map Grid.ofRows
private theorem box12442_6_gram21_run0_eq : (box12442_6_gram19_right.bind (run row12442Orientation.signs 26 0x921090b891545162b06290416041403143214021213032102165516421546152426551a46194b964a56495645164917261522130)) = box12442_6_gram21_run0 := by decide +kernel

private theorem box12442_6_gram21_run : box12442_6_gram19_right.bind (run row12442Orientation.signs 26 0x921090b891545162b06290416041403143214021213032102165516421546152426551a46194b964a56495645164917261522130) = box12442_6_gram21_run0 :=
  box12442_6_gram21_run0_eq

def box12442_6_gram21 : Tree 12 := .close 26 0x921090b891545162b06290416041403143214021213032102165516421546152426551a46194b964a56495645164917261522130
private theorem box12442_6_gram21_checked : box12442_6_gram21.checkToFrom row12442Orientation.signs (fun _ => false) box12442_6_gram19_right = true :=
  Tree.checkToFrom_close_eq box12442_6_gram21_run (by decide +kernel)

def box12442_6_gram19 : Tree 12 := .split 20 0x3241213032412130324121305164324121304320324140312130619432414265437142b6b465b265 4 6 (-78285928836312) box12442_6_gram20 box12442_6_gram21
private theorem box12442_6_gram19_checked : box12442_6_gram19.checkToFrom row12442Orientation.signs (fun _ => false) box12442_6_gram18_left = true :=
  Tree.checkToFrom_split_eq box12442_6_gram19_run box12442_6_gram19_left_eq box12442_6_gram19_right_eq box12442_6_gram20_checked box12442_6_gram21_checked

private def box12442_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_6_gram18_right.bind (run row12442Orientation.signs 21 0x61522130321021b651765164b152615276a12130321021b661949172b152615251a792b6b26551a4a564))).map Grid.toRows)
private def box12442_6_gram22_run0 : Option (Grid 12) := box12442_6_gram22_run0Rows.map Grid.ofRows
private theorem box12442_6_gram22_run0_eq : (box12442_6_gram18_right.bind (run row12442Orientation.signs 21 0x61522130321021b651765164b152615276a12130321021b661949172b152615251a792b6b26551a4a564)) = box12442_6_gram22_run0 := by decide +kernel

private theorem box12442_6_gram22_run : box12442_6_gram18_right.bind (run row12442Orientation.signs 21 0x61522130321021b651765164b152615276a12130321021b661949172b152615251a792b6b26551a4a564) = box12442_6_gram22_run0 :=
  box12442_6_gram22_run0_eq

def box12442_6_gram22 : Tree 12 := .close 21 0x61522130321021b651765164b152615276a12130321021b661949172b152615251a792b6b26551a4a564
private theorem box12442_6_gram22_checked : box12442_6_gram22.checkToFrom row12442Orientation.signs (fun _ => false) box12442_6_gram18_right = true :=
  Tree.checkToFrom_close_eq box12442_6_gram22_run (by decide +kernel)

def box12442_6_gram18 : Tree 12 := .split 5 0xb96451a7b9a4a964a564 5 6 (89930292986377) box12442_6_gram19 box12442_6_gram22
private theorem box12442_6_gram18_checked : box12442_6_gram18.checkToFrom row12442Orientation.signs (fun _ => false) box12442_6_gram16_right = true :=
  Tree.checkToFrom_split_eq box12442_6_gram18_run box12442_6_gram18_left_eq box12442_6_gram18_right_eq box12442_6_gram19_checked box12442_6_gram22_checked

def box12442_6_gram16 : Tree 12 := .split 4 0x917297a47465b265 4 6 (-89930292986378) box12442_6_gram17 box12442_6_gram18
private theorem box12442_6_gram16_checked : box12442_6_gram16.checkToFrom row12442Orientation.signs (fun _ => false) box12442_6_gram12_right = true :=
  Tree.checkToFrom_split_eq box12442_6_gram16_run box12442_6_gram16_left_eq box12442_6_gram16_right_eq box12442_6_gram17_checked box12442_6_gram18_checked

def box12442_6_gram12 : Tree 12 := .split 2 0x86b4a964 5 6 (66641564686244) box12442_6_gram13 box12442_6_gram16
private theorem box12442_6_gram12_checked : box12442_6_gram12.checkToFrom row12442Orientation.signs (fun _ => false) box12442_6_gram11_left = true :=
  Tree.checkToFrom_split_eq box12442_6_gram12_run box12442_6_gram12_left_eq box12442_6_gram12_right_eq box12442_6_gram13_checked box12442_6_gram16_checked

private def box12442_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_6_gram11_right.bind (run row12442Orientation.signs 12 0x64a9a96464a9a96464a9a96464a9a96464a9b9a461a4a964))).map Grid.toRows)
private def box12442_6_gram23_run0 : Option (Grid 12) := box12442_6_gram23_run0Rows.map Grid.ofRows
private theorem box12442_6_gram23_run0_eq : (box12442_6_gram11_right.bind (run row12442Orientation.signs 12 0x64a9a96464a9a96464a9a96464a9a96464a9b9a461a4a964)) = box12442_6_gram23_run0 := by decide +kernel

private theorem box12442_6_gram23_run : box12442_6_gram11_right.bind (run row12442Orientation.signs 12 0x64a9a96464a9a96464a9a96464a9a96464a9b9a461a4a964) = box12442_6_gram23_run0 :=
  box12442_6_gram23_run0_eq

private def box12442_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_6_gram23_run0 0 0 5 6 (66641564686244) false).map Grid.toRows)
private def box12442_6_gram23_left : Option (Grid 12) := box12442_6_gram23_leftRows.map Grid.ofRows
private theorem box12442_6_gram23_left_eq : splitChild? row12442Orientation.signs box12442_6_gram23_run0 0 0 5 6 (66641564686244) false = box12442_6_gram23_left := by decide +kernel

private def box12442_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_6_gram23_run0 0 0 5 6 (66641564686244) true).map Grid.toRows)
private def box12442_6_gram23_right : Option (Grid 12) := box12442_6_gram23_rightRows.map Grid.ofRows
private theorem box12442_6_gram23_right_eq : splitChild? row12442Orientation.signs box12442_6_gram23_run0 0 0 5 6 (66641564686244) true = box12442_6_gram23_right := by decide +kernel

private def box12442_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_6_gram23_left.bind (run row12442Orientation.signs 17 0x516261522130321051a7219792b697a597a495a4b964a56465b274a242b6a596b265))).map Grid.toRows)
private def box12442_6_gram24_run0 : Option (Grid 12) := box12442_6_gram24_run0Rows.map Grid.ofRows
private theorem box12442_6_gram24_run0_eq : (box12442_6_gram23_left.bind (run row12442Orientation.signs 17 0x516261522130321051a7219792b697a597a495a4b964a56465b274a242b6a596b265)) = box12442_6_gram24_run0 := by decide +kernel

private theorem box12442_6_gram24_run : box12442_6_gram23_left.bind (run row12442Orientation.signs 17 0x516261522130321051a7219792b697a597a495a4b964a56465b274a242b6a596b265) = box12442_6_gram24_run0 :=
  box12442_6_gram24_run0_eq

def box12442_6_gram24 : Tree 12 := .close 17 0x516261522130321051a7219792b697a597a495a4b964a56465b274a242b6a596b265
private theorem box12442_6_gram24_checked : box12442_6_gram24.checkToFrom row12442Orientation.signs (fun _ => false) box12442_6_gram23_left = true :=
  Tree.checkToFrom_close_eq box12442_6_gram24_run (by decide +kernel)

private def box12442_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_6_gram23_right.bind (run row12442Orientation.signs 28 0x516261522130321021b6b1645164b15261522130321021b6b1645164b15261525164615251a4a5645164615264a951a7b26551a4a964a564))).map Grid.toRows)
private def box12442_6_gram25_run0 : Option (Grid 12) := box12442_6_gram25_run0Rows.map Grid.ofRows
private theorem box12442_6_gram25_run0_eq : (box12442_6_gram23_right.bind (run row12442Orientation.signs 28 0x516261522130321021b6b1645164b15261522130321021b6b1645164b15261525164615251a4a5645164615264a951a7b26551a4a964a564)) = box12442_6_gram25_run0 := by decide +kernel

private theorem box12442_6_gram25_run : box12442_6_gram23_right.bind (run row12442Orientation.signs 28 0x516261522130321021b6b1645164b15261522130321021b6b1645164b15261525164615251a4a5645164615264a951a7b26551a4a964a564) = box12442_6_gram25_run0 :=
  box12442_6_gram25_run0_eq

def box12442_6_gram25 : Tree 12 := .close 28 0x516261522130321021b6b1645164b15261522130321021b6b1645164b15261525164615251a4a5645164615264a951a7b26551a4a964a564
private theorem box12442_6_gram25_checked : box12442_6_gram25.checkToFrom row12442Orientation.signs (fun _ => false) box12442_6_gram23_right = true :=
  Tree.checkToFrom_close_eq box12442_6_gram25_run (by decide +kernel)

def box12442_6_gram23 : Tree 12 := .split 12 0x64a9a96464a9a96464a9a96464a9a96464a9b9a461a4a964 5 6 (66641564686244) box12442_6_gram24 box12442_6_gram25
private theorem box12442_6_gram23_checked : box12442_6_gram23.checkToFrom row12442Orientation.signs (fun _ => false) box12442_6_gram11_right = true :=
  Tree.checkToFrom_split_eq box12442_6_gram23_run box12442_6_gram23_left_eq box12442_6_gram23_right_eq box12442_6_gram24_checked box12442_6_gram25_checked

def box12442_6_gram11 : Tree 12 := .split 0 0x0 4 6 (-66641564686245) box12442_6_gram12 box12442_6_gram23
private theorem box12442_6_gram11_checked : box12442_6_gram11.checkToFrom row12442Orientation.signs (fun _ => false) box12442_6_gram10_left = true :=
  Tree.checkToFrom_split_eq box12442_6_gram11_run box12442_6_gram11_left_eq box12442_6_gram11_right_eq box12442_6_gram12_checked box12442_6_gram23_checked

private theorem box12442_6_gram26_run : box12442_6_gram10_right.bind (run row12442Orientation.signs 0 0x0) = box12442_6_gram10_right :=
  run_from_zero row12442Orientation.signs 0 box12442_6_gram10_right

private def box12442_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_6_gram10_right 0 0 4 6 (-66641564686245) false).map Grid.toRows)
private def box12442_6_gram26_left : Option (Grid 12) := box12442_6_gram26_leftRows.map Grid.ofRows
private theorem box12442_6_gram26_left_eq : splitChild? row12442Orientation.signs box12442_6_gram10_right 0 0 4 6 (-66641564686245) false = box12442_6_gram26_left := by decide +kernel

private def box12442_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_6_gram10_right 0 0 4 6 (-66641564686245) true).map Grid.toRows)
private def box12442_6_gram26_right : Option (Grid 12) := box12442_6_gram26_rightRows.map Grid.ofRows
private theorem box12442_6_gram26_right_eq : splitChild? row12442Orientation.signs box12442_6_gram10_right 0 0 4 6 (-66641564686245) true = box12442_6_gram26_right := by decide +kernel

private def box12442_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_6_gram26_left.bind (run row12442Orientation.signs 31 0x61946152649165412130321091a651762176a154615276a1213032105176217676956194917261522130321065972197769597a451a7746551a4a964a564))).map Grid.toRows)
private def box12442_6_gram27_run0 : Option (Grid 12) := box12442_6_gram27_run0Rows.map Grid.ofRows
private theorem box12442_6_gram27_run0_eq : (box12442_6_gram26_left.bind (run row12442Orientation.signs 31 0x61946152649165412130321091a651762176a154615276a1213032105176217676956194917261522130321065972197769597a451a7746551a4a964a564)) = box12442_6_gram27_run0 := by decide +kernel

private theorem box12442_6_gram27_run : box12442_6_gram26_left.bind (run row12442Orientation.signs 31 0x61946152649165412130321091a651762176a154615276a1213032105176217676956194917261522130321065972197769597a451a7746551a4a964a564) = box12442_6_gram27_run0 :=
  box12442_6_gram27_run0_eq

def box12442_6_gram27 : Tree 12 := .close 31 0x61946152649165412130321091a651762176a154615276a1213032105176217676956194917261522130321065972197769597a451a7746551a4a964a564
private theorem box12442_6_gram27_checked : box12442_6_gram27.checkToFrom row12442Orientation.signs (fun _ => false) box12442_6_gram26_left = true :=
  Tree.checkToFrom_close_eq box12442_6_gram27_run (by decide +kernel)

private def box12442_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_6_gram26_right.bind (run row12442Orientation.signs 18 0x61522130321065a951a7217651a4a964a56476546152a57164a951a761a451a4a964a564))).map Grid.toRows)
private def box12442_6_gram28_run0 : Option (Grid 12) := box12442_6_gram28_run0Rows.map Grid.ofRows
private theorem box12442_6_gram28_run0_eq : (box12442_6_gram26_right.bind (run row12442Orientation.signs 18 0x61522130321065a951a7217651a4a964a56476546152a57164a951a761a451a4a964a564)) = box12442_6_gram28_run0 := by decide +kernel

private theorem box12442_6_gram28_run : box12442_6_gram26_right.bind (run row12442Orientation.signs 18 0x61522130321065a951a7217651a4a964a56476546152a57164a951a761a451a4a964a564) = box12442_6_gram28_run0 :=
  box12442_6_gram28_run0_eq

def box12442_6_gram28 : Tree 12 := .close 18 0x61522130321065a951a7217651a4a964a56476546152a57164a951a761a451a4a964a564
private theorem box12442_6_gram28_checked : box12442_6_gram28.checkToFrom row12442Orientation.signs (fun _ => false) box12442_6_gram26_right = true :=
  Tree.checkToFrom_close_eq box12442_6_gram28_run (by decide +kernel)

def box12442_6_gram26 : Tree 12 := .split 0 0x0 4 6 (-66641564686245) box12442_6_gram27 box12442_6_gram28
private theorem box12442_6_gram26_checked : box12442_6_gram26.checkToFrom row12442Orientation.signs (fun _ => false) box12442_6_gram10_right = true :=
  Tree.checkToFrom_split_eq box12442_6_gram26_run box12442_6_gram26_left_eq box12442_6_gram26_right_eq box12442_6_gram27_checked box12442_6_gram28_checked

def box12442_6_gram10 : Tree 12 := .split 0 0x0 5 6 (113219021286510) box12442_6_gram11 box12442_6_gram26
private theorem box12442_6_gram10_checked : box12442_6_gram10.checkToFrom row12442Orientation.signs (fun _ => false) box12442_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box12442_6_gram10_run box12442_6_gram10_left_eq box12442_6_gram10_right_eq box12442_6_gram11_checked box12442_6_gram26_checked

def box12442_6_gram0 : Tree 12 := .split 3 0x2130b1a43270 4 6 (-113219021286511) box12442_6_gram1 box12442_6_gram10
private theorem box12442_6_gram0_checked : box12442_6_gram0.checkToFrom row12442Orientation.signs (fun _ => false) box12442_6_start = true :=
  Tree.checkToFrom_split_eq box12442_6_gram0_run box12442_6_gram0_left_eq box12442_6_gram0_right_eq box12442_6_gram1_checked box12442_6_gram10_checked

def box12442_6 : CoherenceTree 12 := .box box12442_6_gram0

theorem box12442_6_checked : box12442_6.withAngles row12442Pattern row12442Orientation.signs row12442Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12442Pattern) (s := row12442Orientation.signs) (cuts := row12442Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box12442_6_gram0)
    box12442_6_start_eq box12442_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
