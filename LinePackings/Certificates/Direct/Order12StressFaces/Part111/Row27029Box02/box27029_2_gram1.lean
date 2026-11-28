module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box02.Bounds

/-! # Gram checks for row 27029 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram0_left.bind (run row27029Orientation.signs 2 0xa051a1b8))).map Grid.toRows)
private def box27029_2_gram1_run0 : Option (Grid 12) := box27029_2_gram1_run0Rows.map Grid.ofRows
private theorem box27029_2_gram1_run0_eq : (box27029_2_gram0_left.bind (run row27029Orientation.signs 2 0xa051a1b8)) = box27029_2_gram1_run0 := by decide +kernel

private theorem box27029_2_gram1_run : box27029_2_gram0_left.bind (run row27029Orientation.signs 2 0xa051a1b8) = box27029_2_gram1_run0 :=
  box27029_2_gram1_run0_eq

private def box27029_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram1_run0 0 0 3 11 (-101297902790810) false).map Grid.toRows)
private def box27029_2_gram1_left : Option (Grid 12) := box27029_2_gram1_leftRows.map Grid.ofRows
private theorem box27029_2_gram1_left_eq : splitChild? row27029Orientation.signs box27029_2_gram1_run0 0 0 3 11 (-101297902790810) false = box27029_2_gram1_left := by decide +kernel

private def box27029_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram1_run0 0 0 3 11 (-101297902790810) true).map Grid.toRows)
private def box27029_2_gram1_right : Option (Grid 12) := box27029_2_gram1_rightRows.map Grid.ofRows
private theorem box27029_2_gram1_right_eq : splitChild? row27029Orientation.signs box27029_2_gram1_run0 0 0 3 11 (-101297902790810) true = box27029_2_gram1_right := by decide +kernel

private def box27029_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram1_left.bind (run row27029Orientation.signs 4 0x73b8a3b5b483b753))).map Grid.toRows)
private def box27029_2_gram2_run0 : Option (Grid 12) := box27029_2_gram2_run0Rows.map Grid.ofRows
private theorem box27029_2_gram2_run0_eq : (box27029_2_gram1_left.bind (run row27029Orientation.signs 4 0x73b8a3b5b483b753)) = box27029_2_gram2_run0 := by decide +kernel

private theorem box27029_2_gram2_run : box27029_2_gram1_left.bind (run row27029Orientation.signs 4 0x73b8a3b5b483b753) = box27029_2_gram2_run0 :=
  box27029_2_gram2_run0_eq

private def box27029_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram2_run0 0 0 1 11 (71871424499655) false).map Grid.toRows)
private def box27029_2_gram2_left : Option (Grid 12) := box27029_2_gram2_leftRows.map Grid.ofRows
private theorem box27029_2_gram2_left_eq : splitChild? row27029Orientation.signs box27029_2_gram2_run0 0 0 1 11 (71871424499655) false = box27029_2_gram2_left := by decide +kernel

private def box27029_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram2_run0 0 0 1 11 (71871424499655) true).map Grid.toRows)
private def box27029_2_gram2_right : Option (Grid 12) := box27029_2_gram2_rightRows.map Grid.ofRows
private theorem box27029_2_gram2_right_eq : splitChild? row27029Orientation.signs box27029_2_gram2_run0 0 0 1 11 (71871424499655) true = box27029_2_gram2_right := by decide +kernel

private def box27029_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram2_left.bind (run row27029Orientation.signs 8 0xa041a431a031a3b8a1b771b5b781b751))).map Grid.toRows)
private def box27029_2_gram3_run0 : Option (Grid 12) := box27029_2_gram3_run0Rows.map Grid.ofRows
private theorem box27029_2_gram3_run0_eq : (box27029_2_gram2_left.bind (run row27029Orientation.signs 8 0xa041a431a031a3b8a1b771b5b781b751)) = box27029_2_gram3_run0 := by decide +kernel

private theorem box27029_2_gram3_run : box27029_2_gram2_left.bind (run row27029Orientation.signs 8 0xa041a431a031a3b8a1b771b5b781b751) = box27029_2_gram3_run0 :=
  box27029_2_gram3_run0_eq

def box27029_2_gram3 : Tree 12 := .close 8 0xa041a431a031a3b8a1b771b5b781b751
private theorem box27029_2_gram3_checked : box27029_2_gram3.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box27029_2_gram3_run (by decide +kernel)

private theorem box27029_2_gram4_run : box27029_2_gram2_right.bind (run row27029Orientation.signs 0 0x0) = box27029_2_gram2_right :=
  run_from_zero row27029Orientation.signs 0 box27029_2_gram2_right

private def box27029_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram2_right 0 0 3 11 (-144070089224272) false).map Grid.toRows)
private def box27029_2_gram4_left : Option (Grid 12) := box27029_2_gram4_leftRows.map Grid.ofRows
private theorem box27029_2_gram4_left_eq : splitChild? row27029Orientation.signs box27029_2_gram2_right 0 0 3 11 (-144070089224272) false = box27029_2_gram4_left := by decide +kernel

private def box27029_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram2_right 0 0 3 11 (-144070089224272) true).map Grid.toRows)
private def box27029_2_gram4_right : Option (Grid 12) := box27029_2_gram4_rightRows.map Grid.ofRows
private theorem box27029_2_gram4_right_eq : splitChild? row27029Orientation.signs box27029_2_gram2_right 0 0 3 11 (-144070089224272) true = box27029_2_gram4_right := by decide +kernel

private def box27029_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram4_left.bind (run row27029Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27029_2_gram5_run0 : Option (Grid 12) := box27029_2_gram5_run0Rows.map Grid.ofRows
private theorem box27029_2_gram5_run0_eq : (box27029_2_gram4_left.bind (run row27029Orientation.signs 1 0xb031)) = box27029_2_gram5_run0 := by decide +kernel

private theorem box27029_2_gram5_run : box27029_2_gram4_left.bind (run row27029Orientation.signs 1 0xb031) = box27029_2_gram5_run0 :=
  box27029_2_gram5_run0_eq

def box27029_2_gram5 : Tree 12 := .close 1 0xb031
private theorem box27029_2_gram5_checked : box27029_2_gram5.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box27029_2_gram5_run (by decide +kernel)

private def box27029_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram4_right.bind (run row27029Orientation.signs 32 0xa341a143a341a153a481a341a153a481a341a153a481a34184b3a153a481a341b4a084b3a481a451a0515041b4a084b3b043b4715471b0417431b4a07483a153a053b041a3b884b3b043b431))).map Grid.toRows)
private def box27029_2_gram6_run0 : Option (Grid 12) := box27029_2_gram6_run0Rows.map Grid.ofRows
private theorem box27029_2_gram6_run0_eq : (box27029_2_gram4_right.bind (run row27029Orientation.signs 32 0xa341a143a341a153a481a341a153a481a341a153a481a34184b3a153a481a341b4a084b3a481a451a0515041b4a084b3b043b4715471b0417431b4a07483a153a053b041a3b884b3b043b431)) = box27029_2_gram6_run0 := by decide +kernel

private def box27029_2_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram6_run0.bind (run row27029Orientation.signs 6 0xa341a143a341a153a481a341))).map Grid.toRows)
private def box27029_2_gram6_run32 : Option (Grid 12) := box27029_2_gram6_run32Rows.map Grid.ofRows
private theorem box27029_2_gram6_run32_eq : (box27029_2_gram6_run0.bind (run row27029Orientation.signs 6 0xa341a143a341a153a481a341)) = box27029_2_gram6_run32 := by decide +kernel

private theorem box27029_2_gram6_run : box27029_2_gram4_right.bind (run row27029Orientation.signs 38 0xa341a143a341a153a481a341a153a481a341a153a481a34184b3a153a481a341b4a084b3a481a451a0515041b4a084b3b043b4715471b0417431b4a07483a153a053b041a3b884b3b043b431) = box27029_2_gram6_run32 :=
  run_from_eq row27029Orientation.signs 32 6 0xa341a143a341a153a481a341a153a481a341a153a481a34184b3a153a481a341b4a084b3a481a451a0515041b4a084b3b043b4715471b0417431b4a07483a153a053b041a3b884b3b043b431 box27029_2_gram6_run0_eq (box27029_2_gram6_run32_eq)

def box27029_2_gram6 : Tree 12 := .close 38 0xa341a143a341a153a481a341a153a481a341a153a481a34184b3a153a481a341b4a084b3a481a451a0515041b4a084b3b043b4715471b0417431b4a07483a153a053b041a3b884b3b043b431
private theorem box27029_2_gram6_checked : box27029_2_gram6.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box27029_2_gram6_run (by decide +kernel)

def box27029_2_gram4 : Tree 12 := .split 0 0x0 3 11 (-144070089224272) box27029_2_gram5 box27029_2_gram6
private theorem box27029_2_gram4_checked : box27029_2_gram4.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box27029_2_gram4_run box27029_2_gram4_left_eq box27029_2_gram4_right_eq box27029_2_gram5_checked box27029_2_gram6_checked

def box27029_2_gram2 : Tree 12 := .split 4 0x73b8a3b5b483b753 1 11 (71871424499655) box27029_2_gram3 box27029_2_gram4
private theorem box27029_2_gram2_checked : box27029_2_gram2.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box27029_2_gram2_run box27029_2_gram2_left_eq box27029_2_gram2_right_eq box27029_2_gram3_checked box27029_2_gram4_checked

private theorem box27029_2_gram7_run : box27029_2_gram1_right.bind (run row27029Orientation.signs 0 0x0) = box27029_2_gram1_right :=
  run_from_zero row27029Orientation.signs 0 box27029_2_gram1_right

private def box27029_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram1_right 0 0 1 11 (71871424499655) false).map Grid.toRows)
private def box27029_2_gram7_left : Option (Grid 12) := box27029_2_gram7_leftRows.map Grid.ofRows
private theorem box27029_2_gram7_left_eq : splitChild? row27029Orientation.signs box27029_2_gram1_right 0 0 1 11 (71871424499655) false = box27029_2_gram7_left := by decide +kernel

private def box27029_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram1_right 0 0 1 11 (71871424499655) true).map Grid.toRows)
private def box27029_2_gram7_right : Option (Grid 12) := box27029_2_gram7_rightRows.map Grid.ofRows
private theorem box27029_2_gram7_right_eq : splitChild? row27029Orientation.signs box27029_2_gram1_right 0 0 1 11 (71871424499655) true = box27029_2_gram7_right := by decide +kernel

private def box27029_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram7_left.bind (run row27029Orientation.signs 17 0x30bab3a8a8b7ba75b0a3a053a3b1a0b1b381b751b051a1b781b771b5b175b781b751))).map Grid.toRows)
private def box27029_2_gram8_run0 : Option (Grid 12) := box27029_2_gram8_run0Rows.map Grid.ofRows
private theorem box27029_2_gram8_run0_eq : (box27029_2_gram7_left.bind (run row27029Orientation.signs 17 0x30bab3a8a8b7ba75b0a3a053a3b1a0b1b381b751b051a1b781b771b5b175b781b751)) = box27029_2_gram8_run0 := by decide +kernel

private theorem box27029_2_gram8_run : box27029_2_gram7_left.bind (run row27029Orientation.signs 17 0x30bab3a8a8b7ba75b0a3a053a3b1a0b1b381b751b051a1b781b771b5b175b781b751) = box27029_2_gram8_run0 :=
  box27029_2_gram8_run0_eq

def box27029_2_gram8 : Tree 12 := .close 17 0x30bab3a8a8b7ba75b0a3a053a3b1a0b1b381b751b051a1b781b771b5b175b781b751
private theorem box27029_2_gram8_checked : box27029_2_gram8.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box27029_2_gram8_run (by decide +kernel)

private def box27029_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram7_right.bind (run row27029Orientation.signs 2 0xb451b051))).map Grid.toRows)
private def box27029_2_gram9_run0 : Option (Grid 12) := box27029_2_gram9_run0Rows.map Grid.ofRows
private theorem box27029_2_gram9_run0_eq : (box27029_2_gram7_right.bind (run row27029Orientation.signs 2 0xb451b051)) = box27029_2_gram9_run0 := by decide +kernel

private theorem box27029_2_gram9_run : box27029_2_gram7_right.bind (run row27029Orientation.signs 2 0xb451b051) = box27029_2_gram9_run0 :=
  box27029_2_gram9_run0_eq

private def box27029_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram9_run0 0 0 3 11 (-58525716357348) false).map Grid.toRows)
private def box27029_2_gram9_left : Option (Grid 12) := box27029_2_gram9_leftRows.map Grid.ofRows
private theorem box27029_2_gram9_left_eq : splitChild? row27029Orientation.signs box27029_2_gram9_run0 0 0 3 11 (-58525716357348) false = box27029_2_gram9_left := by decide +kernel

private def box27029_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram9_run0 0 0 3 11 (-58525716357348) true).map Grid.toRows)
private def box27029_2_gram9_right : Option (Grid 12) := box27029_2_gram9_rightRows.map Grid.ofRows
private theorem box27029_2_gram9_right_eq : splitChild? row27029Orientation.signs box27029_2_gram9_run0 0 0 3 11 (-58525716357348) true = box27029_2_gram9_right := by decide +kernel

private def box27029_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram9_left.bind (run row27029Orientation.signs 1 0xa3b5))).map Grid.toRows)
private def box27029_2_gram10_run0 : Option (Grid 12) := box27029_2_gram10_run0Rows.map Grid.ofRows
private theorem box27029_2_gram10_run0_eq : (box27029_2_gram9_left.bind (run row27029Orientation.signs 1 0xa3b5)) = box27029_2_gram10_run0 := by decide +kernel

private theorem box27029_2_gram10_run : box27029_2_gram9_left.bind (run row27029Orientation.signs 1 0xa3b5) = box27029_2_gram10_run0 :=
  box27029_2_gram10_run0_eq

private def box27029_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram10_run0 0 0 1 11 (94042218892931) false).map Grid.toRows)
private def box27029_2_gram10_left : Option (Grid 12) := box27029_2_gram10_leftRows.map Grid.ofRows
private theorem box27029_2_gram10_left_eq : splitChild? row27029Orientation.signs box27029_2_gram10_run0 0 0 1 11 (94042218892931) false = box27029_2_gram10_left := by decide +kernel

private def box27029_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram10_run0 0 0 1 11 (94042218892931) true).map Grid.toRows)
private def box27029_2_gram10_right : Option (Grid 12) := box27029_2_gram10_rightRows.map Grid.ofRows
private theorem box27029_2_gram10_right_eq : splitChild? row27029Orientation.signs box27029_2_gram10_run0 0 0 1 11 (94042218892931) true = box27029_2_gram10_right := by decide +kernel

private def box27029_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram10_left.bind (run row27029Orientation.signs 22 0xa041a431a130a410a310a143a043a341a041a431a451a341a3b8ba75a175b751a451a1b871b5ba75b781b751))).map Grid.toRows)
private def box27029_2_gram11_run0 : Option (Grid 12) := box27029_2_gram11_run0Rows.map Grid.ofRows
private theorem box27029_2_gram11_run0_eq : (box27029_2_gram10_left.bind (run row27029Orientation.signs 22 0xa041a431a130a410a310a143a043a341a041a431a451a341a3b8ba75a175b751a451a1b871b5ba75b781b751)) = box27029_2_gram11_run0 := by decide +kernel

private theorem box27029_2_gram11_run : box27029_2_gram10_left.bind (run row27029Orientation.signs 22 0xa041a431a130a410a310a143a043a341a041a431a451a341a3b8ba75a175b751a451a1b871b5ba75b781b751) = box27029_2_gram11_run0 :=
  box27029_2_gram11_run0_eq

def box27029_2_gram11 : Tree 12 := .close 22 0xa041a431a130a410a310a143a043a341a041a431a451a341a3b8ba75a175b751a451a1b871b5ba75b781b751
private theorem box27029_2_gram11_checked : box27029_2_gram11.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram10_left = true :=
  Tree.checkToFrom_close_eq box27029_2_gram11_run (by decide +kernel)

private def box27029_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram10_right.bind (run row27029Orientation.signs 4 0xa05150b1b051b031))).map Grid.toRows)
private def box27029_2_gram12_run0 : Option (Grid 12) := box27029_2_gram12_run0Rows.map Grid.ofRows
private theorem box27029_2_gram12_run0_eq : (box27029_2_gram10_right.bind (run row27029Orientation.signs 4 0xa05150b1b051b031)) = box27029_2_gram12_run0 := by decide +kernel

private theorem box27029_2_gram12_run : box27029_2_gram10_right.bind (run row27029Orientation.signs 4 0xa05150b1b051b031) = box27029_2_gram12_run0 :=
  box27029_2_gram12_run0_eq

private def box27029_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram12_run0 0 0 3 11 (-79911809574079) false).map Grid.toRows)
private def box27029_2_gram12_left : Option (Grid 12) := box27029_2_gram12_leftRows.map Grid.ofRows
private theorem box27029_2_gram12_left_eq : splitChild? row27029Orientation.signs box27029_2_gram12_run0 0 0 3 11 (-79911809574079) false = box27029_2_gram12_left := by decide +kernel

private def box27029_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram12_run0 0 0 3 11 (-79911809574079) true).map Grid.toRows)
private def box27029_2_gram12_right : Option (Grid 12) := box27029_2_gram12_rightRows.map Grid.ofRows
private theorem box27029_2_gram12_right_eq : splitChild? row27029Orientation.signs box27029_2_gram12_run0 0 0 3 11 (-79911809574079) true = box27029_2_gram12_right := by decide +kernel

private def box27029_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram12_left.bind (run row27029Orientation.signs 14 0xb3a4a4b3b4a3ba43a341a4b884b3b4a0a053a3b8b483a0b1b431b031))).map Grid.toRows)
private def box27029_2_gram13_run0 : Option (Grid 12) := box27029_2_gram13_run0Rows.map Grid.ofRows
private theorem box27029_2_gram13_run0_eq : (box27029_2_gram12_left.bind (run row27029Orientation.signs 14 0xb3a4a4b3b4a3ba43a341a4b884b3b4a0a053a3b8b483a0b1b431b031)) = box27029_2_gram13_run0 := by decide +kernel

private theorem box27029_2_gram13_run : box27029_2_gram12_left.bind (run row27029Orientation.signs 14 0xb3a4a4b3b4a3ba43a341a4b884b3b4a0a053a3b8b483a0b1b431b031) = box27029_2_gram13_run0 :=
  box27029_2_gram13_run0_eq

def box27029_2_gram13 : Tree 12 := .close 14 0xb3a4a4b3b4a3ba43a341a4b884b3b4a0a053a3b8b483a0b1b431b031
private theorem box27029_2_gram13_checked : box27029_2_gram13.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram12_left = true :=
  Tree.checkToFrom_close_eq box27029_2_gram13_run (by decide +kernel)

private def box27029_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram12_right.bind (run row27029Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box27029_2_gram14_run0 : Option (Grid 12) := box27029_2_gram14_run0Rows.map Grid.ofRows
private theorem box27029_2_gram14_run0_eq : (box27029_2_gram12_right.bind (run row27029Orientation.signs 1 0xa3b8)) = box27029_2_gram14_run0 := by decide +kernel

private theorem box27029_2_gram14_run : box27029_2_gram12_right.bind (run row27029Orientation.signs 1 0xa3b8) = box27029_2_gram14_run0 :=
  box27029_2_gram14_run0_eq

private def box27029_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram14_run0 0 0 1 11 (105127616089569) false).map Grid.toRows)
private def box27029_2_gram14_left : Option (Grid 12) := box27029_2_gram14_leftRows.map Grid.ofRows
private theorem box27029_2_gram14_left_eq : splitChild? row27029Orientation.signs box27029_2_gram14_run0 0 0 1 11 (105127616089569) false = box27029_2_gram14_left := by decide +kernel

private def box27029_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram14_run0 0 0 1 11 (105127616089569) true).map Grid.toRows)
private def box27029_2_gram14_right : Option (Grid 12) := box27029_2_gram14_rightRows.map Grid.ofRows
private theorem box27029_2_gram14_right_eq : splitChild? row27029Orientation.signs box27029_2_gram14_run0 0 0 1 11 (105127616089569) true = box27029_2_gram14_right := by decide +kernel

private def box27029_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram14_left.bind (run row27029Orientation.signs 32 0x40a550a4a043a07270b1a3417041a43174baa3b871b574a5ba75a4b3a253a143b781a481b751a451a341b431a4803250b4105410a1b871b5ba7584b381b380b3a05353b1a0b150b1b781b751b451b431b031))).map Grid.toRows)
private def box27029_2_gram15_run0 : Option (Grid 12) := box27029_2_gram15_run0Rows.map Grid.ofRows
private theorem box27029_2_gram15_run0_eq : (box27029_2_gram14_left.bind (run row27029Orientation.signs 32 0x40a550a4a043a07270b1a3417041a43174baa3b871b574a5ba75a4b3a253a143b781a481b751a451a341b431a4803250b4105410a1b871b5ba7584b381b380b3a05353b1a0b150b1b781b751b451b431b031)) = box27029_2_gram15_run0 := by decide +kernel

private def box27029_2_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram15_run0.bind (run row27029Orientation.signs 9 0x40a550a4a043a07270b1a3417041a43174ba))).map Grid.toRows)
private def box27029_2_gram15_run32 : Option (Grid 12) := box27029_2_gram15_run32Rows.map Grid.ofRows
private theorem box27029_2_gram15_run32_eq : (box27029_2_gram15_run0.bind (run row27029Orientation.signs 9 0x40a550a4a043a07270b1a3417041a43174ba)) = box27029_2_gram15_run32 := by decide +kernel

private theorem box27029_2_gram15_run : box27029_2_gram14_left.bind (run row27029Orientation.signs 41 0x40a550a4a043a07270b1a3417041a43174baa3b871b574a5ba75a4b3a253a143b781a481b751a451a341b431a4803250b4105410a1b871b5ba7584b381b380b3a05353b1a0b150b1b781b751b451b431b031) = box27029_2_gram15_run32 :=
  run_from_eq row27029Orientation.signs 32 9 0x40a550a4a043a07270b1a3417041a43174baa3b871b574a5ba75a4b3a253a143b781a481b751a451a341b431a4803250b4105410a1b871b5ba7584b381b380b3a05353b1a0b150b1b781b751b451b431b031 box27029_2_gram15_run0_eq (box27029_2_gram15_run32_eq)

def box27029_2_gram15 : Tree 12 := .close 41 0x40a550a4a043a07270b1a3417041a43174baa3b871b574a5ba75a4b3a253a143b781a481b751a451a341b431a4803250b4105410a1b871b5ba7584b381b380b3a05353b1a0b150b1b781b751b451b431b031
private theorem box27029_2_gram15_checked : box27029_2_gram15.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box27029_2_gram15_run (by decide +kernel)

private def box27029_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram14_right.bind (run row27029Orientation.signs 12 0xb1a5ba43a143a341a4b884b3b431b410b05350b1b451b051))).map Grid.toRows)
private def box27029_2_gram16_run0 : Option (Grid 12) := box27029_2_gram16_run0Rows.map Grid.ofRows
private theorem box27029_2_gram16_run0_eq : (box27029_2_gram14_right.bind (run row27029Orientation.signs 12 0xb1a5ba43a143a341a4b884b3b431b410b05350b1b451b051)) = box27029_2_gram16_run0 := by decide +kernel

private theorem box27029_2_gram16_run : box27029_2_gram14_right.bind (run row27029Orientation.signs 12 0xb1a5ba43a143a341a4b884b3b431b410b05350b1b451b051) = box27029_2_gram16_run0 :=
  box27029_2_gram16_run0_eq

def box27029_2_gram16 : Tree 12 := .close 12 0xb1a5ba43a143a341a4b884b3b431b410b05350b1b451b051
private theorem box27029_2_gram16_checked : box27029_2_gram16.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box27029_2_gram16_run (by decide +kernel)

def box27029_2_gram14 : Tree 12 := .split 1 0xa3b8 1 11 (105127616089569) box27029_2_gram15 box27029_2_gram16
private theorem box27029_2_gram14_checked : box27029_2_gram14.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram12_right = true :=
  Tree.checkToFrom_split_eq box27029_2_gram14_run box27029_2_gram14_left_eq box27029_2_gram14_right_eq box27029_2_gram15_checked box27029_2_gram16_checked

def box27029_2_gram12 : Tree 12 := .split 4 0xa05150b1b051b031 3 11 (-79911809574079) box27029_2_gram13 box27029_2_gram14
private theorem box27029_2_gram12_checked : box27029_2_gram12.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram10_right = true :=
  Tree.checkToFrom_split_eq box27029_2_gram12_run box27029_2_gram12_left_eq box27029_2_gram12_right_eq box27029_2_gram13_checked box27029_2_gram14_checked

def box27029_2_gram10 : Tree 12 := .split 1 0xa3b5 1 11 (94042218892931) box27029_2_gram11 box27029_2_gram12
private theorem box27029_2_gram10_checked : box27029_2_gram10.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram9_left = true :=
  Tree.checkToFrom_split_eq box27029_2_gram10_run box27029_2_gram10_left_eq box27029_2_gram10_right_eq box27029_2_gram11_checked box27029_2_gram12_checked

private theorem box27029_2_gram17_run : box27029_2_gram9_right.bind (run row27029Orientation.signs 0 0x0) = box27029_2_gram9_right :=
  run_from_zero row27029Orientation.signs 0 box27029_2_gram9_right

private def box27029_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram9_right 0 0 1 11 (94042218892931) false).map Grid.toRows)
private def box27029_2_gram17_left : Option (Grid 12) := box27029_2_gram17_leftRows.map Grid.ofRows
private theorem box27029_2_gram17_left_eq : splitChild? row27029Orientation.signs box27029_2_gram9_right 0 0 1 11 (94042218892931) false = box27029_2_gram17_left := by decide +kernel

private def box27029_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram9_right 0 0 1 11 (94042218892931) true).map Grid.toRows)
private def box27029_2_gram17_right : Option (Grid 12) := box27029_2_gram17_rightRows.map Grid.ofRows
private theorem box27029_2_gram17_right_eq : splitChild? row27029Orientation.signs box27029_2_gram9_right 0 0 1 11 (94042218892931) true = box27029_2_gram17_right := by decide +kernel

private def box27029_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram17_left.bind (run row27029Orientation.signs 32 0x21b661b56542423161b02140321064a942b6a6b34253a4512130632054105310321064a9a3b132b1a451502121805410a3b7b2a7ba75a1754283804373b18271b751502121b0b210b2a771b563b484b380b3605250b1b781b751b051b431b031))).map Grid.toRows)
private def box27029_2_gram18_run0 : Option (Grid 12) := box27029_2_gram18_run0Rows.map Grid.ofRows
private theorem box27029_2_gram18_run0_eq : (box27029_2_gram17_left.bind (run row27029Orientation.signs 32 0x21b661b56542423161b02140321064a942b6a6b34253a4512130632054105310321064a9a3b132b1a451502121805410a3b7b2a7ba75a1754283804373b18271b751502121b0b210b2a771b563b484b380b3605250b1b781b751b051b431b031)) = box27029_2_gram18_run0 := by decide +kernel

private def box27029_2_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram18_run0.bind (run row27029Orientation.signs 16 0x21b661b56542423161b02140321064a942b6a6b34253a4512130632054105310))).map Grid.toRows)
private def box27029_2_gram18_run32 : Option (Grid 12) := box27029_2_gram18_run32Rows.map Grid.ofRows
private theorem box27029_2_gram18_run32_eq : (box27029_2_gram18_run0.bind (run row27029Orientation.signs 16 0x21b661b56542423161b02140321064a942b6a6b34253a4512130632054105310)) = box27029_2_gram18_run32 := by decide +kernel

private theorem box27029_2_gram18_run : box27029_2_gram17_left.bind (run row27029Orientation.signs 48 0x21b661b56542423161b02140321064a942b6a6b34253a4512130632054105310321064a9a3b132b1a451502121805410a3b7b2a7ba75a1754283804373b18271b751502121b0b210b2a771b563b484b380b3605250b1b781b751b051b431b031) = box27029_2_gram18_run32 :=
  run_from_eq row27029Orientation.signs 32 16 0x21b661b56542423161b02140321064a942b6a6b34253a4512130632054105310321064a9a3b132b1a451502121805410a3b7b2a7ba75a1754283804373b18271b751502121b0b210b2a771b563b484b380b3605250b1b781b751b051b431b031 box27029_2_gram18_run0_eq (box27029_2_gram18_run32_eq)

def box27029_2_gram18 : Tree 12 := .close 48 0x21b661b56542423161b02140321064a942b6a6b34253a4512130632054105310321064a9a3b132b1a451502121805410a3b7b2a7ba75a1754283804373b18271b751502121b0b210b2a771b563b484b380b3605250b1b781b751b051b431b031
private theorem box27029_2_gram18_checked : box27029_2_gram18.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram17_left = true :=
  Tree.checkToFrom_close_eq box27029_2_gram18_run (by decide +kernel)

private def box27029_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram17_right.bind (run row27029Orientation.signs 4 0xb430b03161b5b051))).map Grid.toRows)
private def box27029_2_gram19_run0 : Option (Grid 12) := box27029_2_gram19_run0Rows.map Grid.ofRows
private theorem box27029_2_gram19_run0_eq : (box27029_2_gram17_right.bind (run row27029Orientation.signs 4 0xb430b03161b5b051)) = box27029_2_gram19_run0 := by decide +kernel

private theorem box27029_2_gram19_run : box27029_2_gram17_right.bind (run row27029Orientation.signs 4 0xb430b03161b5b051) = box27029_2_gram19_run0 :=
  box27029_2_gram19_run0_eq

private def box27029_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram19_run0 0 0 3 11 (-37139623140617) false).map Grid.toRows)
private def box27029_2_gram19_left : Option (Grid 12) := box27029_2_gram19_leftRows.map Grid.ofRows
private theorem box27029_2_gram19_left_eq : splitChild? row27029Orientation.signs box27029_2_gram19_run0 0 0 3 11 (-37139623140617) false = box27029_2_gram19_left := by decide +kernel

private def box27029_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram19_run0 0 0 3 11 (-37139623140617) true).map Grid.toRows)
private def box27029_2_gram19_right : Option (Grid 12) := box27029_2_gram19_rightRows.map Grid.ofRows
private theorem box27029_2_gram19_right_eq : splitChild? row27029Orientation.signs box27029_2_gram19_run0 0 0 3 11 (-37139623140617) true = box27029_2_gram19_right := by decide +kernel

private def box27029_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram19_left.bind (run row27029Orientation.signs 28 0x827121808271218064a9a175a4b382712180a3b8a3b773b571b5a3944283804373b1b781827121b0a1b8a3b593b484b381b3b253b431b031))).map Grid.toRows)
private def box27029_2_gram20_run0 : Option (Grid 12) := box27029_2_gram20_run0Rows.map Grid.ofRows
private theorem box27029_2_gram20_run0_eq : (box27029_2_gram19_left.bind (run row27029Orientation.signs 28 0x827121808271218064a9a175a4b382712180a3b8a3b773b571b5a3944283804373b1b781827121b0a1b8a3b593b484b381b3b253b431b031)) = box27029_2_gram20_run0 := by decide +kernel

private theorem box27029_2_gram20_run : box27029_2_gram19_left.bind (run row27029Orientation.signs 28 0x827121808271218064a9a175a4b382712180a3b8a3b773b571b5a3944283804373b1b781827121b0a1b8a3b593b484b381b3b253b431b031) = box27029_2_gram20_run0 :=
  box27029_2_gram20_run0_eq

private def box27029_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram20_run0 0 0 1 11 (105127616089569) false).map Grid.toRows)
private def box27029_2_gram20_left : Option (Grid 12) := box27029_2_gram20_leftRows.map Grid.ofRows
private theorem box27029_2_gram20_left_eq : splitChild? row27029Orientation.signs box27029_2_gram20_run0 0 0 1 11 (105127616089569) false = box27029_2_gram20_left := by decide +kernel

private def box27029_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram20_run0 0 0 1 11 (105127616089569) true).map Grid.toRows)
private def box27029_2_gram20_right : Option (Grid 12) := box27029_2_gram20_rightRows.map Grid.ofRows
private theorem box27029_2_gram20_right_eq : splitChild? row27029Orientation.signs box27029_2_gram20_run0 0 0 1 11 (105127616089569) true = box27029_2_gram20_right := by decide +kernel

private def box27029_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram20_left.bind (run row27029Orientation.signs 17 0x93529542541095ba92b642b693b4b9a3ba53b253a3b153b150b1b4314231b0313210))).map Grid.toRows)
private def box27029_2_gram21_run0 : Option (Grid 12) := box27029_2_gram21_run0Rows.map Grid.ofRows
private theorem box27029_2_gram21_run0_eq : (box27029_2_gram20_left.bind (run row27029Orientation.signs 17 0x93529542541095ba92b642b693b4b9a3ba53b253a3b153b150b1b4314231b0313210)) = box27029_2_gram21_run0 := by decide +kernel

private theorem box27029_2_gram21_run : box27029_2_gram20_left.bind (run row27029Orientation.signs 17 0x93529542541095ba92b642b693b4b9a3ba53b253a3b153b150b1b4314231b0313210) = box27029_2_gram21_run0 :=
  box27029_2_gram21_run0_eq

def box27029_2_gram21 : Tree 12 := .close 17 0x93529542541095ba92b642b693b4b9a3ba53b253a3b153b150b1b4314231b0313210
private theorem box27029_2_gram21_checked : box27029_2_gram21.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram20_left = true :=
  Tree.checkToFrom_close_eq box27029_2_gram21_run (by decide +kernel)

private def box27029_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram20_right.bind (run row27029Orientation.signs 28 0x328082403240842042a992b6b9a3ba53b25392538043a3b18271a251a341423121403210a4b842b693b484b3b25353b1b431423121803210))).map Grid.toRows)
private def box27029_2_gram22_run0 : Option (Grid 12) := box27029_2_gram22_run0Rows.map Grid.ofRows
private theorem box27029_2_gram22_run0_eq : (box27029_2_gram20_right.bind (run row27029Orientation.signs 28 0x328082403240842042a992b6b9a3ba53b25392538043a3b18271a251a341423121403210a4b842b693b484b3b25353b1b431423121803210)) = box27029_2_gram22_run0 := by decide +kernel

private theorem box27029_2_gram22_run : box27029_2_gram20_right.bind (run row27029Orientation.signs 28 0x328082403240842042a992b6b9a3ba53b25392538043a3b18271a251a341423121403210a4b842b693b484b3b25353b1b431423121803210) = box27029_2_gram22_run0 :=
  box27029_2_gram22_run0_eq

def box27029_2_gram22 : Tree 12 := .close 28 0x328082403240842042a992b6b9a3ba53b25392538043a3b18271a251a341423121403210a4b842b693b484b3b25353b1b431423121803210
private theorem box27029_2_gram22_checked : box27029_2_gram22.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram20_right = true :=
  Tree.checkToFrom_close_eq box27029_2_gram22_run (by decide +kernel)

def box27029_2_gram20 : Tree 12 := .split 28 0x827121808271218064a9a175a4b382712180a3b8a3b773b571b5a3944283804373b1b781827121b0a1b8a3b593b484b381b3b253b431b031 1 11 (105127616089569) box27029_2_gram21 box27029_2_gram22
private theorem box27029_2_gram20_checked : box27029_2_gram20.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram19_left = true :=
  Tree.checkToFrom_split_eq box27029_2_gram20_run box27029_2_gram20_left_eq box27029_2_gram20_right_eq box27029_2_gram21_checked box27029_2_gram22_checked

private def box27029_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram19_right.bind (run row27029Orientation.signs 32 0x42a992b692b4b294a29492b3b963b9436352a2514231a480a1802140321042a992b6b26593b465b39253b943a082a0728271a251a0514231502121806320321095ba82b332802180321093b482b34283b943804365b1708161b02180b210a4b893b463b484b382b380b3b2537052605253b150b1b431b031))).map Grid.toRows)
private def box27029_2_gram23_run0 : Option (Grid 12) := box27029_2_gram23_run0Rows.map Grid.ofRows
private theorem box27029_2_gram23_run0_eq : (box27029_2_gram19_right.bind (run row27029Orientation.signs 32 0x42a992b692b4b294a29492b3b963b9436352a2514231a480a1802140321042a992b6b26593b465b39253b943a082a0728271a251a0514231502121806320321095ba82b332802180321093b482b34283b943804365b1708161b02180b210a4b893b463b484b382b380b3b2537052605253b150b1b431b031)) = box27029_2_gram23_run0 := by decide +kernel

private def box27029_2_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram23_run0.bind (run row27029Orientation.signs 28 0x42a992b692b4b294a29492b3b963b9436352a2514231a480a1802140321042a992b6b26593b465b39253b943a082a0728271a251a0514231))).map Grid.toRows)
private def box27029_2_gram23_run32 : Option (Grid 12) := box27029_2_gram23_run32Rows.map Grid.ofRows
private theorem box27029_2_gram23_run32_eq : (box27029_2_gram23_run0.bind (run row27029Orientation.signs 28 0x42a992b692b4b294a29492b3b963b9436352a2514231a480a1802140321042a992b6b26593b465b39253b943a082a0728271a251a0514231)) = box27029_2_gram23_run32 := by decide +kernel

private theorem box27029_2_gram23_run : box27029_2_gram19_right.bind (run row27029Orientation.signs 60 0x42a992b692b4b294a29492b3b963b9436352a2514231a480a1802140321042a992b6b26593b465b39253b943a082a0728271a251a0514231502121806320321095ba82b332802180321093b482b34283b943804365b1708161b02180b210a4b893b463b484b382b380b3b2537052605253b150b1b431b031) = box27029_2_gram23_run32 :=
  run_from_eq row27029Orientation.signs 32 28 0x42a992b692b4b294a29492b3b963b9436352a2514231a480a1802140321042a992b6b26593b465b39253b943a082a0728271a251a0514231502121806320321095ba82b332802180321093b482b34283b943804365b1708161b02180b210a4b893b463b484b382b380b3b2537052605253b150b1b431b031 box27029_2_gram23_run0_eq (box27029_2_gram23_run32_eq)

def box27029_2_gram23 : Tree 12 := .close 60 0x42a992b692b4b294a29492b3b963b9436352a2514231a480a1802140321042a992b6b26593b465b39253b943a082a0728271a251a0514231502121806320321095ba82b332802180321093b482b34283b943804365b1708161b02180b210a4b893b463b484b382b380b3b2537052605253b150b1b431b031
private theorem box27029_2_gram23_checked : box27029_2_gram23.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram19_right = true :=
  Tree.checkToFrom_close_eq box27029_2_gram23_run (by decide +kernel)

def box27029_2_gram19 : Tree 12 := .split 4 0xb430b03161b5b051 3 11 (-37139623140617) box27029_2_gram20 box27029_2_gram23
private theorem box27029_2_gram19_checked : box27029_2_gram19.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram17_right = true :=
  Tree.checkToFrom_split_eq box27029_2_gram19_run box27029_2_gram19_left_eq box27029_2_gram19_right_eq box27029_2_gram20_checked box27029_2_gram23_checked

def box27029_2_gram17 : Tree 12 := .split 0 0x0 1 11 (94042218892931) box27029_2_gram18 box27029_2_gram19
private theorem box27029_2_gram17_checked : box27029_2_gram17.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram9_right = true :=
  Tree.checkToFrom_split_eq box27029_2_gram17_run box27029_2_gram17_left_eq box27029_2_gram17_right_eq box27029_2_gram18_checked box27029_2_gram19_checked

def box27029_2_gram9 : Tree 12 := .split 2 0xb451b051 3 11 (-58525716357348) box27029_2_gram10 box27029_2_gram17
private theorem box27029_2_gram9_checked : box27029_2_gram9.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram7_right = true :=
  Tree.checkToFrom_split_eq box27029_2_gram9_run box27029_2_gram9_left_eq box27029_2_gram9_right_eq box27029_2_gram10_checked box27029_2_gram17_checked

def box27029_2_gram7 : Tree 12 := .split 0 0x0 1 11 (71871424499655) box27029_2_gram8 box27029_2_gram9
private theorem box27029_2_gram7_checked : box27029_2_gram7.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box27029_2_gram7_run box27029_2_gram7_left_eq box27029_2_gram7_right_eq box27029_2_gram8_checked box27029_2_gram9_checked

def box27029_2_gram1 : Tree 12 := .split 2 0xa051a1b8 3 11 (-101297902790810) box27029_2_gram2 box27029_2_gram7
theorem box27029_2_gram1_checked : box27029_2_gram1.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27029_2_gram1_run box27029_2_gram1_left_eq box27029_2_gram1_right_eq box27029_2_gram2_checked box27029_2_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
