module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.Bounds

/-! # Gram checks for row 19941 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_23_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram272_right.bind (run row19941Orientation.signs 7 0xa3414351a5b4a1b454b1b251b051))).map Grid.toRows)
private def box19941_23_gram312_run0 : Option (Grid 12) := box19941_23_gram312_run0Rows.map Grid.ofRows
private theorem box19941_23_gram312_run0_eq : (box19941_23_gram272_right.bind (run row19941Orientation.signs 7 0xa3414351a5b4a1b454b1b251b051)) = box19941_23_gram312_run0 := by decide +kernel

private theorem box19941_23_gram312_run : box19941_23_gram272_right.bind (run row19941Orientation.signs 7 0xa3414351a5b4a1b454b1b251b051) = box19941_23_gram312_run0 :=
  box19941_23_gram312_run0_eq

private def box19941_23_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram312_run0 0 0 3 11 (-94359057447180) false).map Grid.toRows)
private def box19941_23_gram312_left : Option (Grid 12) := box19941_23_gram312_leftRows.map Grid.ofRows
private theorem box19941_23_gram312_left_eq : splitChild? row19941Orientation.signs box19941_23_gram312_run0 0 0 3 11 (-94359057447180) false = box19941_23_gram312_left := by decide +kernel

private def box19941_23_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram312_run0 0 0 3 11 (-94359057447180) true).map Grid.toRows)
private def box19941_23_gram312_right : Option (Grid 12) := box19941_23_gram312_rightRows.map Grid.ofRows
private theorem box19941_23_gram312_right_eq : splitChild? row19941Orientation.signs box19941_23_gram312_run0 0 0 3 11 (-94359057447180) true = box19941_23_gram312_right := by decide +kernel

private def box19941_23_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram312_left.bind (run row19941Orientation.signs 5 0xb073708187b381b3b731))).map Grid.toRows)
private def box19941_23_gram313_run0 : Option (Grid 12) := box19941_23_gram313_run0Rows.map Grid.ofRows
private theorem box19941_23_gram313_run0_eq : (box19941_23_gram312_left.bind (run row19941Orientation.signs 5 0xb073708187b381b3b731)) = box19941_23_gram313_run0 := by decide +kernel

private theorem box19941_23_gram313_run : box19941_23_gram312_left.bind (run row19941Orientation.signs 5 0xb073708187b381b3b731) = box19941_23_gram313_run0 :=
  box19941_23_gram313_run0_eq

private def box19941_23_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram313_run0 0 0 4 11 (48814234817367) false).map Grid.toRows)
private def box19941_23_gram313_left : Option (Grid 12) := box19941_23_gram313_leftRows.map Grid.ofRows
private theorem box19941_23_gram313_left_eq : splitChild? row19941Orientation.signs box19941_23_gram313_run0 0 0 4 11 (48814234817367) false = box19941_23_gram313_left := by decide +kernel

private def box19941_23_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram313_run0 0 0 4 11 (48814234817367) true).map Grid.toRows)
private def box19941_23_gram313_right : Option (Grid 12) := box19941_23_gram313_rightRows.map Grid.ofRows
private theorem box19941_23_gram313_right_eq : splitChild? row19941Orientation.signs box19941_23_gram313_run0 0 0 4 11 (48814234817367) true = box19941_23_gram313_right := by decide +kernel

private def box19941_23_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram313_left.bind (run row19941Orientation.signs 32 0x60b4b054a0b3506260b4b05164b0b6808694b0a380a35062b051a03184b064b0b680a13060b48694a0b3b0a380a35062b051a03164b0b680a13060b48694506264b0b68060b4869484b064b0b6a7b0a380a3a63060b4b6719541a03164b0a1306320b6a791846152605265325041a031403184b0a630a130632043baa8b3a0b3b7a3a04360526532a341b0415041a03140316520632043ba60524351a3415041403143baa1b454b143b1))).map Grid.toRows)
private def box19941_23_gram314_run0 : Option (Grid 12) := box19941_23_gram314_run0Rows.map Grid.ofRows
private theorem box19941_23_gram314_run0_eq : (box19941_23_gram313_left.bind (run row19941Orientation.signs 32 0x60b4b054a0b3506260b4b05164b0b6808694b0a380a35062b051a03184b064b0b680a13060b48694a0b3b0a380a35062b051a03164b0b680a13060b48694506264b0b68060b4869484b064b0b6a7b0a380a3a63060b4b6719541a03164b0a1306320b6a791846152605265325041a031403184b0a630a130632043baa8b3a0b3b7a3a04360526532a341b0415041a03140316520632043ba60524351a3415041403143baa1b454b143b1)) = box19941_23_gram314_run0 := by decide +kernel

private def box19941_23_gram314_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram314_run0.bind (run row19941Orientation.signs 32 0x60b4b054a0b3506260b4b05164b0b6808694b0a380a35062b051a03184b064b0b680a13060b48694a0b3b0a380a35062b051a03164b0b680a13060b48694506264b0b68060b4869484b064b0b6a7b0a380a3a63060b4b6719541a03164b0a1306320b6a7918461526052))).map Grid.toRows)
private def box19941_23_gram314_run32 : Option (Grid 12) := box19941_23_gram314_run32Rows.map Grid.ofRows
private theorem box19941_23_gram314_run32_eq : (box19941_23_gram314_run0.bind (run row19941Orientation.signs 32 0x60b4b054a0b3506260b4b05164b0b6808694b0a380a35062b051a03184b064b0b680a13060b48694a0b3b0a380a35062b051a03164b0b680a13060b48694506264b0b68060b4869484b064b0b6a7b0a380a3a63060b4b6719541a03164b0a1306320b6a7918461526052)) = box19941_23_gram314_run32 := by decide +kernel

private def box19941_23_gram314_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram314_run32.bind (run row19941Orientation.signs 21 0x60b4b054a0b3506260b4b05164b0b6808694b0a380a35062b051a03184b064b0b680a13060b48694a0b3))).map Grid.toRows)
private def box19941_23_gram314_run64 : Option (Grid 12) := box19941_23_gram314_run64Rows.map Grid.ofRows
private theorem box19941_23_gram314_run64_eq : (box19941_23_gram314_run32.bind (run row19941Orientation.signs 21 0x60b4b054a0b3506260b4b05164b0b6808694b0a380a35062b051a03184b064b0b680a13060b48694a0b3)) = box19941_23_gram314_run64 := by decide +kernel

private theorem box19941_23_gram314_run : box19941_23_gram313_left.bind (run row19941Orientation.signs 85 0x60b4b054a0b3506260b4b05164b0b6808694b0a380a35062b051a03184b064b0b680a13060b48694a0b3b0a380a35062b051a03164b0b680a13060b48694506264b0b68060b4869484b064b0b6a7b0a380a3a63060b4b6719541a03164b0a1306320b6a791846152605265325041a031403184b0a630a130632043baa8b3a0b3b7a3a04360526532a341b0415041a03140316520632043ba60524351a3415041403143baa1b454b143b1) = box19941_23_gram314_run64 :=
  run_from_eq row19941Orientation.signs 32 53 0x60b4b054a0b3506260b4b05164b0b6808694b0a380a35062b051a03184b064b0b680a13060b48694a0b3b0a380a35062b051a03164b0b680a13060b48694506264b0b68060b4869484b064b0b6a7b0a380a3a63060b4b6719541a03164b0a1306320b6a791846152605265325041a031403184b0a630a130632043baa8b3a0b3b7a3a04360526532a341b0415041a03140316520632043ba60524351a3415041403143baa1b454b143b1 box19941_23_gram314_run0_eq (run_from_eq row19941Orientation.signs 32 21 0x60b4b054a0b3506260b4b05164b0b6808694b0a380a35062b051a03184b064b0b680a13060b48694a0b3b0a380a35062b051a03164b0b680a13060b48694506264b0b68060b4869484b064b0b6a7b0a380a3a63060b4b6719541a03164b0a1306320b6a7918461526052 box19941_23_gram314_run32_eq (box19941_23_gram314_run64_eq))

private def box19941_23_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram314_run64 0 0 1 11 (105745263104631) false).map Grid.toRows)
private def box19941_23_gram314_left : Option (Grid 12) := box19941_23_gram314_leftRows.map Grid.ofRows
private theorem box19941_23_gram314_left_eq : splitChild? row19941Orientation.signs box19941_23_gram314_run64 0 0 1 11 (105745263104631) false = box19941_23_gram314_left := by decide +kernel

private def box19941_23_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram314_run64 0 0 1 11 (105745263104631) true).map Grid.toRows)
private def box19941_23_gram314_right : Option (Grid 12) := box19941_23_gram314_rightRows.map Grid.ofRows
private theorem box19941_23_gram314_right_eq : splitChild? row19941Orientation.signs box19941_23_gram314_run64 0 0 1 11 (105745263104631) true = box19941_23_gram314_right := by decide +kernel

private def box19941_23_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram314_left.bind (run row19941Orientation.signs 32 0x432121b0b240429664b521b592659564b6a3b2a3b0a3a263a063a2539543956260526532a5b150b14351b051a34164b063b043b0a260b630a6306320a0b3b0a35062605254b150b140b1b051a031a1306520))).map Grid.toRows)
private def box19941_23_gram315_run0 : Option (Grid 12) := box19941_23_gram315_run0Rows.map Grid.ofRows
private theorem box19941_23_gram315_run0_eq : (box19941_23_gram314_left.bind (run row19941Orientation.signs 32 0x432121b0b240429664b521b592659564b6a3b2a3b0a3a263a063a2539543956260526532a5b150b14351b051a34164b063b043b0a260b630a6306320a0b3b0a35062605254b150b140b1b051a031a1306520)) = box19941_23_gram315_run0 := by decide +kernel

private def box19941_23_gram315_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram315_run0.bind (run row19941Orientation.signs 9 0x432121b0b240429664b521b592659564b6a3))).map Grid.toRows)
private def box19941_23_gram315_run32 : Option (Grid 12) := box19941_23_gram315_run32Rows.map Grid.ofRows
private theorem box19941_23_gram315_run32_eq : (box19941_23_gram315_run0.bind (run row19941Orientation.signs 9 0x432121b0b240429664b521b592659564b6a3)) = box19941_23_gram315_run32 := by decide +kernel

private theorem box19941_23_gram315_run : box19941_23_gram314_left.bind (run row19941Orientation.signs 41 0x432121b0b240429664b521b592659564b6a3b2a3b0a3a263a063a2539543956260526532a5b150b14351b051a34164b063b043b0a260b630a6306320a0b3b0a35062605254b150b140b1b051a031a1306520) = box19941_23_gram315_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0x432121b0b240429664b521b592659564b6a3b2a3b0a3a263a063a2539543956260526532a5b150b14351b051a34164b063b043b0a260b630a6306320a0b3b0a35062605254b150b140b1b051a031a1306520 box19941_23_gram315_run0_eq (box19941_23_gram315_run32_eq)

def box19941_23_gram315 : Tree 12 := .close 41 0x432121b0b240429664b521b592659564b6a3b2a3b0a3a263a063a2539543956260526532a5b150b14351b051a34164b063b043b0a260b630a6306320a0b3b0a35062605254b150b140b1b051a031a1306520
private theorem box19941_23_gram315_checked : box19941_23_gram315.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram314_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram315_run (by decide +kernel)

private def box19941_23_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram314_right.bind (run row19941Orientation.signs 20 0xa63063a7a3b4a0b460b4b3a4a0b3b4a36052653263b143b150b140b1b051b341b04164b0b6806120))).map Grid.toRows)
private def box19941_23_gram316_run0 : Option (Grid 12) := box19941_23_gram316_run0Rows.map Grid.ofRows
private theorem box19941_23_gram316_run0_eq : (box19941_23_gram314_right.bind (run row19941Orientation.signs 20 0xa63063a7a3b4a0b460b4b3a4a0b3b4a36052653263b143b150b140b1b051b341b04164b0b6806120)) = box19941_23_gram316_run0 := by decide +kernel

private theorem box19941_23_gram316_run : box19941_23_gram314_right.bind (run row19941Orientation.signs 20 0xa63063a7a3b4a0b460b4b3a4a0b3b4a36052653263b143b150b140b1b051b341b04164b0b6806120) = box19941_23_gram316_run0 :=
  box19941_23_gram316_run0_eq

def box19941_23_gram316 : Tree 12 := .close 20 0xa63063a7a3b4a0b460b4b3a4a0b3b4a36052653263b143b150b140b1b051b341b04164b0b6806120
private theorem box19941_23_gram316_checked : box19941_23_gram316.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram314_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram316_run (by decide +kernel)

def box19941_23_gram314 : Tree 12 := .split 85 0x60b4b054a0b3506260b4b05164b0b6808694b0a380a35062b051a03184b064b0b680a13060b48694a0b3b0a380a35062b051a03164b0b680a13060b48694506264b0b68060b4869484b064b0b6a7b0a380a3a63060b4b6719541a03164b0a1306320b6a791846152605265325041a031403184b0a630a130632043baa8b3a0b3b7a3a04360526532a341b0415041a03140316520632043ba60524351a3415041403143baa1b454b143b1 1 11 (105745263104631) box19941_23_gram315 box19941_23_gram316
private theorem box19941_23_gram314_checked : box19941_23_gram314.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram313_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram314_run box19941_23_gram314_left_eq box19941_23_gram314_right_eq box19941_23_gram315_checked box19941_23_gram316_checked

private def box19941_23_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram313_right.bind (run row19941Orientation.signs 3 0x403143baa2b5))).map Grid.toRows)
private def box19941_23_gram317_run0 : Option (Grid 12) := box19941_23_gram317_run0Rows.map Grid.ofRows
private theorem box19941_23_gram317_run0_eq : (box19941_23_gram313_right.bind (run row19941Orientation.signs 3 0x403143baa2b5)) = box19941_23_gram317_run0 := by decide +kernel

private theorem box19941_23_gram317_run : box19941_23_gram313_right.bind (run row19941Orientation.signs 3 0x403143baa2b5) = box19941_23_gram317_run0 :=
  box19941_23_gram317_run0_eq

private def box19941_23_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram317_run0 0 0 1 11 (105745263104631) false).map Grid.toRows)
private def box19941_23_gram317_left : Option (Grid 12) := box19941_23_gram317_leftRows.map Grid.ofRows
private theorem box19941_23_gram317_left_eq : splitChild? row19941Orientation.signs box19941_23_gram317_run0 0 0 1 11 (105745263104631) false = box19941_23_gram317_left := by decide +kernel

private def box19941_23_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram317_run0 0 0 1 11 (105745263104631) true).map Grid.toRows)
private def box19941_23_gram317_right : Option (Grid 12) := box19941_23_gram317_rightRows.map Grid.ofRows
private theorem box19941_23_gram317_right_eq : splitChild? row19941Orientation.signs box19941_23_gram317_run0 0 0 1 11 (105745263104631) true = box19941_23_gram317_right := by decide +kernel

private def box19941_23_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram317_left.bind (run row19941Orientation.signs 6 0x6571612074ba605250b1b051))).map Grid.toRows)
private def box19941_23_gram318_run0 : Option (Grid 12) := box19941_23_gram318_run0Rows.map Grid.ofRows
private theorem box19941_23_gram318_run0_eq : (box19941_23_gram317_left.bind (run row19941Orientation.signs 6 0x6571612074ba605250b1b051)) = box19941_23_gram318_run0 := by decide +kernel

private theorem box19941_23_gram318_run : box19941_23_gram317_left.bind (run row19941Orientation.signs 6 0x6571612074ba605250b1b051) = box19941_23_gram318_run0 :=
  box19941_23_gram318_run0_eq

private def box19941_23_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram318_run0 0 0 4 11 (60200440474820) false).map Grid.toRows)
private def box19941_23_gram318_left : Option (Grid 12) := box19941_23_gram318_leftRows.map Grid.ofRows
private theorem box19941_23_gram318_left_eq : splitChild? row19941Orientation.signs box19941_23_gram318_run0 0 0 4 11 (60200440474820) false = box19941_23_gram318_left := by decide +kernel

private def box19941_23_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram318_run0 0 0 4 11 (60200440474820) true).map Grid.toRows)
private def box19941_23_gram318_right : Option (Grid 12) := box19941_23_gram318_rightRows.map Grid.ofRows
private theorem box19941_23_gram318_right_eq : splitChild? row19941Orientation.signs box19941_23_gram318_run0 0 0 4 11 (60200440474820) true = box19941_23_gram318_right := by decide +kernel

private def box19941_23_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram318_left.bind (run row19941Orientation.signs 32 0xb6a72153a63021306320321060b4215384b021303210b6a7b75480a3745321536052b04150414031a63021306320321043baa0b460b4a8b3b3415341b041403143bab6a7b341a63021306320a0b460b4321043bab6a7a63021306320605265326032b341a341b041504140316320321043baa0b470b4b754745321534351a0519541b3415341b041403175ba43baa5b4a1b454b1))).map Grid.toRows)
private def box19941_23_gram319_run0 : Option (Grid 12) := box19941_23_gram319_run0Rows.map Grid.ofRows
private theorem box19941_23_gram319_run0_eq : (box19941_23_gram318_left.bind (run row19941Orientation.signs 32 0xb6a72153a63021306320321060b4215384b021303210b6a7b75480a3745321536052b04150414031a63021306320321043baa0b460b4a8b3b3415341b041403143bab6a7b341a63021306320a0b460b4321043bab6a7a63021306320605265326032b341a341b041504140316320321043baa0b470b4b754745321534351a0519541b3415341b041403175ba43baa5b4a1b454b1)) = box19941_23_gram319_run0 := by decide +kernel

private def box19941_23_gram319_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram319_run0.bind (run row19941Orientation.signs 32 0xb6a72153a63021306320321060b4215384b021303210b6a7b75480a3745321536052b04150414031a63021306320321043baa0b460b4a8b3b3415341b041403143bab6a7b341a63021306320a0b460b4321043ba))).map Grid.toRows)
private def box19941_23_gram319_run32 : Option (Grid 12) := box19941_23_gram319_run32Rows.map Grid.ofRows
private theorem box19941_23_gram319_run32_eq : (box19941_23_gram319_run0.bind (run row19941Orientation.signs 32 0xb6a72153a63021306320321060b4215384b021303210b6a7b75480a3745321536052b04150414031a63021306320321043baa0b460b4a8b3b3415341b041403143bab6a7b341a63021306320a0b460b4321043ba)) = box19941_23_gram319_run32 := by decide +kernel

private def box19941_23_gram319_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram319_run32.bind (run row19941Orientation.signs 10 0xb6a72153a63021306320321060b4215384b02130))).map Grid.toRows)
private def box19941_23_gram319_run64 : Option (Grid 12) := box19941_23_gram319_run64Rows.map Grid.ofRows
private theorem box19941_23_gram319_run64_eq : (box19941_23_gram319_run32.bind (run row19941Orientation.signs 10 0xb6a72153a63021306320321060b4215384b02130)) = box19941_23_gram319_run64 := by decide +kernel

private theorem box19941_23_gram319_run : box19941_23_gram318_left.bind (run row19941Orientation.signs 74 0xb6a72153a63021306320321060b4215384b021303210b6a7b75480a3745321536052b04150414031a63021306320321043baa0b460b4a8b3b3415341b041403143bab6a7b341a63021306320a0b460b4321043bab6a7a63021306320605265326032b341a341b041504140316320321043baa0b470b4b754745321534351a0519541b3415341b041403175ba43baa5b4a1b454b1) = box19941_23_gram319_run64 :=
  run_from_eq row19941Orientation.signs 32 42 0xb6a72153a63021306320321060b4215384b021303210b6a7b75480a3745321536052b04150414031a63021306320321043baa0b460b4a8b3b3415341b041403143bab6a7b341a63021306320a0b460b4321043bab6a7a63021306320605265326032b341a341b041504140316320321043baa0b470b4b754745321534351a0519541b3415341b041403175ba43baa5b4a1b454b1 box19941_23_gram319_run0_eq (run_from_eq row19941Orientation.signs 32 10 0xb6a72153a63021306320321060b4215384b021303210b6a7b75480a3745321536052b04150414031a63021306320321043baa0b460b4a8b3b3415341b041403143bab6a7b341a63021306320a0b460b4321043ba box19941_23_gram319_run32_eq (box19941_23_gram319_run64_eq))

private def box19941_23_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram319_run64 0 0 3 11 (-104944434196644) false).map Grid.toRows)
private def box19941_23_gram319_left : Option (Grid 12) := box19941_23_gram319_leftRows.map Grid.ofRows
private theorem box19941_23_gram319_left_eq : splitChild? row19941Orientation.signs box19941_23_gram319_run64 0 0 3 11 (-104944434196644) false = box19941_23_gram319_left := by decide +kernel

private def box19941_23_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram319_run64 0 0 3 11 (-104944434196644) true).map Grid.toRows)
private def box19941_23_gram319_right : Option (Grid 12) := box19941_23_gram319_rightRows.map Grid.ofRows
private theorem box19941_23_gram319_right_eq : splitChild? row19941Orientation.signs box19941_23_gram319_run64 0 0 3 11 (-104944434196644) true = box19941_23_gram319_right := by decide +kernel

private def box19941_23_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram319_left.bind (run row19941Orientation.signs 32 0x9642926192a0a9404296907664b542b561b521b5926561b49084957470b3b6a3b2a3a263a063a2536532978190819571a341904164b063b0b63074bab6a760b4918487b381b343b1b671b73164b06120))).map Grid.toRows)
private def box19941_23_gram320_run0 : Option (Grid 12) := box19941_23_gram320_run0Rows.map Grid.ofRows
private theorem box19941_23_gram320_run0_eq : (box19941_23_gram319_left.bind (run row19941Orientation.signs 32 0x9642926192a0a9404296907664b542b561b521b5926561b49084957470b3b6a3b2a3a263a063a2536532978190819571a341904164b063b0b63074bab6a760b4918487b381b343b1b671b73164b06120)) = box19941_23_gram320_run0 := by decide +kernel

private def box19941_23_gram320_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram320_run0.bind (run row19941Orientation.signs 8 0x9642926192a0a9404296907664b542b5))).map Grid.toRows)
private def box19941_23_gram320_run32 : Option (Grid 12) := box19941_23_gram320_run32Rows.map Grid.ofRows
private theorem box19941_23_gram320_run32_eq : (box19941_23_gram320_run0.bind (run row19941Orientation.signs 8 0x9642926192a0a9404296907664b542b5)) = box19941_23_gram320_run32 := by decide +kernel

private theorem box19941_23_gram320_run : box19941_23_gram319_left.bind (run row19941Orientation.signs 40 0x9642926192a0a9404296907664b542b561b521b5926561b49084957470b3b6a3b2a3a263a063a2536532978190819571a341904164b063b0b63074bab6a760b4918487b381b343b1b671b73164b06120) = box19941_23_gram320_run32 :=
  run_from_eq row19941Orientation.signs 32 8 0x9642926192a0a9404296907664b542b561b521b5926561b49084957470b3b6a3b2a3a263a063a2536532978190819571a341904164b063b0b63074bab6a760b4918487b381b343b1b671b73164b06120 box19941_23_gram320_run0_eq (box19941_23_gram320_run32_eq)

def box19941_23_gram320 : Tree 12 := .close 40 0x9642926192a0a9404296907664b542b561b521b5926561b49084957470b3b6a3b2a3a263a063a2536532978190819571a341904164b063b0b63074bab6a760b4918487b381b343b1b671b73164b06120
private theorem box19941_23_gram320_checked : box19941_23_gram320.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram319_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram320_run (by decide +kernel)

private def box19941_23_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram319_right.bind (run row19941Orientation.signs 30 0xa16561a4a6b3a5b3b6a365a3a563b653a653536261526532534164b063b0b6302130b6206320321043bab6a721b560b4a5b3b0a3b253b73021303210))).map Grid.toRows)
private def box19941_23_gram321_run0 : Option (Grid 12) := box19941_23_gram321_run0Rows.map Grid.ofRows
private theorem box19941_23_gram321_run0_eq : (box19941_23_gram319_right.bind (run row19941Orientation.signs 30 0xa16561a4a6b3a5b3b6a365a3a563b653a653536261526532534164b063b0b6302130b6206320321043bab6a721b560b4a5b3b0a3b253b73021303210)) = box19941_23_gram321_run0 := by decide +kernel

private theorem box19941_23_gram321_run : box19941_23_gram319_right.bind (run row19941Orientation.signs 30 0xa16561a4a6b3a5b3b6a365a3a563b653a653536261526532534164b063b0b6302130b6206320321043bab6a721b560b4a5b3b0a3b253b73021303210) = box19941_23_gram321_run0 :=
  box19941_23_gram321_run0_eq

def box19941_23_gram321 : Tree 12 := .close 30 0xa16561a4a6b3a5b3b6a365a3a563b653a653536261526532534164b063b0b6302130b6206320321043bab6a721b560b4a5b3b0a3b253b73021303210
private theorem box19941_23_gram321_checked : box19941_23_gram321.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram319_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram321_run (by decide +kernel)

def box19941_23_gram319 : Tree 12 := .split 74 0xb6a72153a63021306320321060b4215384b021303210b6a7b75480a3745321536052b04150414031a63021306320321043baa0b460b4a8b3b3415341b041403143bab6a7b341a63021306320a0b460b4321043bab6a7a63021306320605265326032b341a341b041504140316320321043baa0b470b4b754745321534351a0519541b3415341b041403175ba43baa5b4a1b454b1 3 11 (-104944434196644) box19941_23_gram320 box19941_23_gram321
private theorem box19941_23_gram319_checked : box19941_23_gram319.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram318_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram319_run box19941_23_gram319_left_eq box19941_23_gram319_right_eq box19941_23_gram320_checked box19941_23_gram321_checked

private def box19941_23_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram318_right.bind (run row19941Orientation.signs 25 0x6320b6a7a65360526532b341a3415041403184b06320617560524351a05150417031403143ba71baa5b4a1b470b454b1b341))).map Grid.toRows)
private def box19941_23_gram322_run0 : Option (Grid 12) := box19941_23_gram322_run0Rows.map Grid.ofRows
private theorem box19941_23_gram322_run0_eq : (box19941_23_gram318_right.bind (run row19941Orientation.signs 25 0x6320b6a7a65360526532b341a3415041403184b06320617560524351a05150417031403143ba71baa5b4a1b470b454b1b341)) = box19941_23_gram322_run0 := by decide +kernel

private theorem box19941_23_gram322_run : box19941_23_gram318_right.bind (run row19941Orientation.signs 25 0x6320b6a7a65360526532b341a3415041403184b06320617560524351a05150417031403143ba71baa5b4a1b470b454b1b341) = box19941_23_gram322_run0 :=
  box19941_23_gram322_run0_eq

private def box19941_23_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram322_run0 0 0 3 11 (-104209686902309) false).map Grid.toRows)
private def box19941_23_gram322_left : Option (Grid 12) := box19941_23_gram322_leftRows.map Grid.ofRows
private theorem box19941_23_gram322_left_eq : splitChild? row19941Orientation.signs box19941_23_gram322_run0 0 0 3 11 (-104209686902309) false = box19941_23_gram322_left := by decide +kernel

private def box19941_23_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram322_run0 0 0 3 11 (-104209686902309) true).map Grid.toRows)
private def box19941_23_gram322_right : Option (Grid 12) := box19941_23_gram322_rightRows.map Grid.ofRows
private theorem box19941_23_gram322_right_eq : splitChild? row19941Orientation.signs box19941_23_gram322_run0 0 0 3 11 (-104209686902309) true = box19941_23_gram322_right := by decide +kernel

private def box19941_23_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram322_left.bind (run row19941Orientation.signs 32 0x4098809480739062605292b150b184b0b980b26560b49174b65487b3b07380739062653263b192719761b3419041403164b0612043bab6a761b460b4917487b3605250b19781b671b341403164b0a630612074ba43bab6a760b4918487b381b370b3b07343b1b671b73164b0))).map Grid.toRows)
private def box19941_23_gram323_run0 : Option (Grid 12) := box19941_23_gram323_run0Rows.map Grid.ofRows
private theorem box19941_23_gram323_run0_eq : (box19941_23_gram322_left.bind (run row19941Orientation.signs 32 0x4098809480739062605292b150b184b0b980b26560b49174b65487b3b07380739062653263b192719761b3419041403164b0612043bab6a761b460b4917487b3605250b19781b671b341403164b0a630612074ba43bab6a760b4918487b381b370b3b07343b1b671b73164b0)) = box19941_23_gram323_run0 := by decide +kernel

private def box19941_23_gram323_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram323_run0.bind (run row19941Orientation.signs 22 0x4098809480739062605292b150b184b0b980b26560b49174b65487b3b07380739062653263b192719761b341))).map Grid.toRows)
private def box19941_23_gram323_run32 : Option (Grid 12) := box19941_23_gram323_run32Rows.map Grid.ofRows
private theorem box19941_23_gram323_run32_eq : (box19941_23_gram323_run0.bind (run row19941Orientation.signs 22 0x4098809480739062605292b150b184b0b980b26560b49174b65487b3b07380739062653263b192719761b341)) = box19941_23_gram323_run32 := by decide +kernel

private theorem box19941_23_gram323_run : box19941_23_gram322_left.bind (run row19941Orientation.signs 54 0x4098809480739062605292b150b184b0b980b26560b49174b65487b3b07380739062653263b192719761b3419041403164b0612043bab6a761b460b4917487b3605250b19781b671b341403164b0a630612074ba43bab6a760b4918487b381b370b3b07343b1b671b73164b0) = box19941_23_gram323_run32 :=
  run_from_eq row19941Orientation.signs 32 22 0x4098809480739062605292b150b184b0b980b26560b49174b65487b3b07380739062653263b192719761b3419041403164b0612043bab6a761b460b4917487b3605250b19781b671b341403164b0a630612074ba43bab6a760b4918487b381b370b3b07343b1b671b73164b0 box19941_23_gram323_run0_eq (box19941_23_gram323_run32_eq)

def box19941_23_gram323 : Tree 12 := .close 54 0x4098809480739062605292b150b184b0b980b26560b49174b65487b3b07380739062653263b192719761b3419041403164b0612043bab6a761b460b4917487b3605250b19781b671b341403164b0a630612074ba43bab6a760b4918487b381b370b3b07343b1b671b73164b0
private theorem box19941_23_gram323_checked : box19941_23_gram323.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram322_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram323_run (by decide +kernel)

private def box19941_23_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram322_right.bind (run row19941Orientation.signs 32 0xa632a35163b03210b6a7a276a675b754a5b3a2b372b360b3b253a2537253215353626532b0517531503121306320321021b5b2535362a63021306320321074ba21b575b4b25353626052603250b1b6715341b7302130321074ba43ba21b5b073b253))).map Grid.toRows)
private def box19941_23_gram324_run0 : Option (Grid 12) := box19941_23_gram324_run0Rows.map Grid.ofRows
private theorem box19941_23_gram324_run0_eq : (box19941_23_gram322_right.bind (run row19941Orientation.signs 32 0xa632a35163b03210b6a7a276a675b754a5b3a2b372b360b3b253a2537253215353626532b0517531503121306320321021b5b2535362a63021306320321074ba21b575b4b25353626052603250b1b6715341b7302130321074ba43ba21b5b073b253)) = box19941_23_gram324_run0 := by decide +kernel

private def box19941_23_gram324_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram324_run0.bind (run row19941Orientation.signs 17 0xa632a35163b03210b6a7a276a675b754a5b3a2b372b360b3b253a253725321535362))).map Grid.toRows)
private def box19941_23_gram324_run32 : Option (Grid 12) := box19941_23_gram324_run32Rows.map Grid.ofRows
private theorem box19941_23_gram324_run32_eq : (box19941_23_gram324_run0.bind (run row19941Orientation.signs 17 0xa632a35163b03210b6a7a276a675b754a5b3a2b372b360b3b253a253725321535362)) = box19941_23_gram324_run32 := by decide +kernel

private theorem box19941_23_gram324_run : box19941_23_gram322_right.bind (run row19941Orientation.signs 49 0xa632a35163b03210b6a7a276a675b754a5b3a2b372b360b3b253a2537253215353626532b0517531503121306320321021b5b2535362a63021306320321074ba21b575b4b25353626052603250b1b6715341b7302130321074ba43ba21b5b073b253) = box19941_23_gram324_run32 :=
  run_from_eq row19941Orientation.signs 32 17 0xa632a35163b03210b6a7a276a675b754a5b3a2b372b360b3b253a2537253215353626532b0517531503121306320321021b5b2535362a63021306320321074ba21b575b4b25353626052603250b1b6715341b7302130321074ba43ba21b5b073b253 box19941_23_gram324_run0_eq (box19941_23_gram324_run32_eq)

def box19941_23_gram324 : Tree 12 := .close 49 0xa632a35163b03210b6a7a276a675b754a5b3a2b372b360b3b253a2537253215353626532b0517531503121306320321021b5b2535362a63021306320321074ba21b575b4b25353626052603250b1b6715341b7302130321074ba43ba21b5b073b253
private theorem box19941_23_gram324_checked : box19941_23_gram324.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram322_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram324_run (by decide +kernel)

def box19941_23_gram322 : Tree 12 := .split 25 0x6320b6a7a65360526532b341a3415041403184b06320617560524351a05150417031403143ba71baa5b4a1b470b454b1b341 3 11 (-104209686902309) box19941_23_gram323 box19941_23_gram324
private theorem box19941_23_gram322_checked : box19941_23_gram322.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram318_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram322_run box19941_23_gram322_left_eq box19941_23_gram322_right_eq box19941_23_gram323_checked box19941_23_gram324_checked

def box19941_23_gram318 : Tree 12 := .split 6 0x6571612074ba605250b1b051 4 11 (60200440474820) box19941_23_gram319 box19941_23_gram322
private theorem box19941_23_gram318_checked : box19941_23_gram318.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram317_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram318_run box19941_23_gram318_left_eq box19941_23_gram318_right_eq box19941_23_gram319_checked box19941_23_gram322_checked

private def box19941_23_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram317_right.bind (run row19941Orientation.signs 32 0xb42121b0429664b521b5b26592659574b6a3b2a3a263b653a653653253b19781957163b0b630b6a760b4917487b3a5b3a6536052b632653297816381b671b3415041403164b0612043bab6a761b460b4918487b381b361b3a653b253b671b341b03184b064b06320612043bab6a775b4a653605265329541b341a3415041403174ba43ba63b8a5b4a1b465b254b143b1b671b051b341b731b031))).map Grid.toRows)
private def box19941_23_gram325_run0 : Option (Grid 12) := box19941_23_gram325_run0Rows.map Grid.ofRows
private theorem box19941_23_gram325_run0_eq : (box19941_23_gram317_right.bind (run row19941Orientation.signs 32 0xb42121b0429664b521b5b26592659574b6a3b2a3a263b653a653653253b19781957163b0b630b6a760b4917487b3a5b3a6536052b632653297816381b671b3415041403164b0612043bab6a761b460b4918487b381b361b3a653b253b671b341b03184b064b06320612043bab6a775b4a653605265329541b341a3415041403174ba43ba63b8a5b4a1b465b254b143b1b671b051b341b731b031)) = box19941_23_gram325_run0 := by decide +kernel

private def box19941_23_gram325_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram325_run0.bind (run row19941Orientation.signs 32 0xb42121b0429664b521b5b26592659574b6a3b2a3a263b653a653653253b19781957163b0b630b6a760b4917487b3a5b3a6536052b632653297816381b671b3415041403164b0612043bab6a761b460b4918487b381b361b3a653))).map Grid.toRows)
private def box19941_23_gram325_run32 : Option (Grid 12) := box19941_23_gram325_run32Rows.map Grid.ofRows
private theorem box19941_23_gram325_run32_eq : (box19941_23_gram325_run0.bind (run row19941Orientation.signs 32 0xb42121b0429664b521b5b26592659574b6a3b2a3a263b653a653653253b19781957163b0b630b6a760b4917487b3a5b3a6536052b632653297816381b671b3415041403164b0612043bab6a761b460b4918487b381b361b3a653)) = box19941_23_gram325_run32 := by decide +kernel

private def box19941_23_gram325_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram325_run32.bind (run row19941Orientation.signs 13 0xb42121b0429664b521b5b26592659574b6a3b2a3a263b653a653))).map Grid.toRows)
private def box19941_23_gram325_run64 : Option (Grid 12) := box19941_23_gram325_run64Rows.map Grid.ofRows
private theorem box19941_23_gram325_run64_eq : (box19941_23_gram325_run32.bind (run row19941Orientation.signs 13 0xb42121b0429664b521b5b26592659574b6a3b2a3a263b653a653)) = box19941_23_gram325_run64 := by decide +kernel

private theorem box19941_23_gram325_run : box19941_23_gram317_right.bind (run row19941Orientation.signs 77 0xb42121b0429664b521b5b26592659574b6a3b2a3a263b653a653653253b19781957163b0b630b6a760b4917487b3a5b3a6536052b632653297816381b671b3415041403164b0612043bab6a761b460b4918487b381b361b3a653b253b671b341b03184b064b06320612043bab6a775b4a653605265329541b341a3415041403174ba43ba63b8a5b4a1b465b254b143b1b671b051b341b731b031) = box19941_23_gram325_run64 :=
  run_from_eq row19941Orientation.signs 32 45 0xb42121b0429664b521b5b26592659574b6a3b2a3a263b653a653653253b19781957163b0b630b6a760b4917487b3a5b3a6536052b632653297816381b671b3415041403164b0612043bab6a761b460b4918487b381b361b3a653b253b671b341b03184b064b06320612043bab6a775b4a653605265329541b341a3415041403174ba43ba63b8a5b4a1b465b254b143b1b671b051b341b731b031 box19941_23_gram325_run0_eq (run_from_eq row19941Orientation.signs 32 13 0xb42121b0429664b521b5b26592659574b6a3b2a3a263b653a653653253b19781957163b0b630b6a760b4917487b3a5b3a6536052b632653297816381b671b3415041403164b0612043bab6a761b460b4918487b381b361b3a653 box19941_23_gram325_run32_eq (box19941_23_gram325_run64_eq))

def box19941_23_gram325 : Tree 12 := .close 77 0xb42121b0429664b521b5b26592659574b6a3b2a3a263b653a653653253b19781957163b0b630b6a760b4917487b3a5b3a6536052b632653297816381b671b3415041403164b0612043bab6a761b460b4918487b381b361b3a653b253b671b341b03184b064b06320612043bab6a775b4a653605265329541b341a3415041403174ba43ba63b8a5b4a1b465b254b143b1b671b051b341b731b031
private theorem box19941_23_gram325_checked : box19941_23_gram325.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram317_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram325_run (by decide +kernel)

def box19941_23_gram317 : Tree 12 := .split 3 0x403143baa2b5 1 11 (105745263104631) box19941_23_gram318 box19941_23_gram325
private theorem box19941_23_gram317_checked : box19941_23_gram317.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram313_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram317_run box19941_23_gram317_left_eq box19941_23_gram317_right_eq box19941_23_gram318_checked box19941_23_gram325_checked

def box19941_23_gram313 : Tree 12 := .split 5 0xb073708187b381b3b731 4 11 (48814234817367) box19941_23_gram314 box19941_23_gram317
private theorem box19941_23_gram313_checked : box19941_23_gram313.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram312_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram313_run box19941_23_gram313_left_eq box19941_23_gram313_right_eq box19941_23_gram314_checked box19941_23_gram317_checked

private def box19941_23_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram312_right.bind (run row19941Orientation.signs 32 0xb38663a5a675a5b35362b6326532a35175316320321075bab6a721b5b754b25353626052a632a3517531502121306320321075ba54ba21b574a5b754a5b3a2b3a653b253a253536221306320321075ba21b574a5b754a5b3b25353626052a5326532743021306320321021b5a2b3b253502121303210a2b521b5b253))).map Grid.toRows)
private def box19941_23_gram326_run0 : Option (Grid 12) := box19941_23_gram326_run0Rows.map Grid.ofRows
private theorem box19941_23_gram326_run0_eq : (box19941_23_gram312_right.bind (run row19941Orientation.signs 32 0xb38663a5a675a5b35362b6326532a35175316320321075bab6a721b5b754b25353626052a632a3517531502121306320321075ba54ba21b574a5b754a5b3a2b3a653b253a253536221306320321075ba21b574a5b754a5b3b25353626052a5326532743021306320321021b5a2b3b253502121303210a2b521b5b253)) = box19941_23_gram326_run0 := by decide +kernel

private def box19941_23_gram326_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram326_run0.bind (run row19941Orientation.signs 30 0xb38663a5a675a5b35362b6326532a35175316320321075bab6a721b5b754b25353626052a632a3517531502121306320321075ba54ba21b574a5b754))).map Grid.toRows)
private def box19941_23_gram326_run32 : Option (Grid 12) := box19941_23_gram326_run32Rows.map Grid.ofRows
private theorem box19941_23_gram326_run32_eq : (box19941_23_gram326_run0.bind (run row19941Orientation.signs 30 0xb38663a5a675a5b35362b6326532a35175316320321075bab6a721b5b754b25353626052a632a3517531502121306320321075ba54ba21b574a5b754)) = box19941_23_gram326_run32 := by decide +kernel

private theorem box19941_23_gram326_run : box19941_23_gram312_right.bind (run row19941Orientation.signs 62 0xb38663a5a675a5b35362b6326532a35175316320321075bab6a721b5b754b25353626052a632a3517531502121306320321075ba54ba21b574a5b754a5b3a2b3a653b253a253536221306320321075ba21b574a5b754a5b3b25353626052a5326532743021306320321021b5a2b3b253502121303210a2b521b5b253) = box19941_23_gram326_run32 :=
  run_from_eq row19941Orientation.signs 32 30 0xb38663a5a675a5b35362b6326532a35175316320321075bab6a721b5b754b25353626052a632a3517531502121306320321075ba54ba21b574a5b754a5b3a2b3a653b253a253536221306320321075ba21b574a5b754a5b3b25353626052a5326532743021306320321021b5a2b3b253502121303210a2b521b5b253 box19941_23_gram326_run0_eq (box19941_23_gram326_run32_eq)

def box19941_23_gram326 : Tree 12 := .close 62 0xb38663a5a675a5b35362b6326532a35175316320321075bab6a721b5b754b25353626052a632a3517531502121306320321075ba54ba21b574a5b754a5b3a2b3a653b253a253536221306320321075ba21b574a5b754a5b3b25353626052a5326532743021306320321021b5a2b3b253502121303210a2b521b5b253
private theorem box19941_23_gram326_checked : box19941_23_gram326.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram312_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram326_run (by decide +kernel)

def box19941_23_gram312 : Tree 12 := .split 7 0xa3414351a5b4a1b454b1b251b051 3 11 (-94359057447180) box19941_23_gram313 box19941_23_gram326
theorem box19941_23_gram312_checked : box19941_23_gram312.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram272_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram312_run box19941_23_gram312_left_eq box19941_23_gram312_right_eq box19941_23_gram313_checked box19941_23_gram326_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
