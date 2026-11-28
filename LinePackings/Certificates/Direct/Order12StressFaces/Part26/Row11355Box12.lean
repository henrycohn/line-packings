module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11355Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11355Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11355 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11355_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11355Pattern row11355Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box11355_12_start : Option (Grid 12) := box11355_12_startRows.map Grid.ofRows
private theorem box11355_12_start_eq : (some (angleStart row11355Pattern row11355Cuts (208221114021707, 208590549928640))) = box11355_12_start := by decide +kernel

private def box11355_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_12_start.bind (run row11355Orientation.signs 3 0xb361a3b763b4))).map Grid.toRows)
private def box11355_12_gram0_run0 : Option (Grid 12) := box11355_12_gram0_run0Rows.map Grid.ofRows
private theorem box11355_12_gram0_run0_eq : (box11355_12_start.bind (run row11355Orientation.signs 3 0xb361a3b763b4)) = box11355_12_gram0_run0 := by decide +kernel

private theorem box11355_12_gram0_run : box11355_12_start.bind (run row11355Orientation.signs 3 0xb361a3b763b4) = box11355_12_gram0_run0 :=
  box11355_12_gram0_run0_eq

private def box11355_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_12_gram0_run0 0 0 3 4 (104622441789191) false).map Grid.toRows)
private def box11355_12_gram0_left : Option (Grid 12) := box11355_12_gram0_leftRows.map Grid.ofRows
private theorem box11355_12_gram0_left_eq : splitChild? row11355Orientation.signs box11355_12_gram0_run0 0 0 3 4 (104622441789191) false = box11355_12_gram0_left := by decide +kernel

private def box11355_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_12_gram0_run0 0 0 3 4 (104622441789191) true).map Grid.toRows)
private def box11355_12_gram0_right : Option (Grid 12) := box11355_12_gram0_rightRows.map Grid.ofRows
private theorem box11355_12_gram0_right_eq : splitChild? row11355Orientation.signs box11355_12_gram0_run0 0 0 3 4 (104622441789191) true = box11355_12_gram0_right := by decide +kernel

private def box11355_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_12_gram0_left.bind (run row11355Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11355_12_gram1_run0 : Option (Grid 12) := box11355_12_gram1_run0Rows.map Grid.ofRows
private theorem box11355_12_gram1_run0_eq : (box11355_12_gram0_left.bind (run row11355Orientation.signs 1 0x3210)) = box11355_12_gram1_run0 := by decide +kernel

private theorem box11355_12_gram1_run : box11355_12_gram0_left.bind (run row11355Orientation.signs 1 0x3210) = box11355_12_gram1_run0 :=
  box11355_12_gram1_run0_eq

private def box11355_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_12_gram1_run0 0 0 3 10 (-102742138031148) false).map Grid.toRows)
private def box11355_12_gram1_left : Option (Grid 12) := box11355_12_gram1_leftRows.map Grid.ofRows
private theorem box11355_12_gram1_left_eq : splitChild? row11355Orientation.signs box11355_12_gram1_run0 0 0 3 10 (-102742138031148) false = box11355_12_gram1_left := by decide +kernel

private def box11355_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_12_gram1_run0 0 0 3 10 (-102742138031148) true).map Grid.toRows)
private def box11355_12_gram1_right : Option (Grid 12) := box11355_12_gram1_rightRows.map Grid.ofRows
private theorem box11355_12_gram1_right_eq : splitChild? row11355Orientation.signs box11355_12_gram1_run0 0 0 3 10 (-102742138031148) true = box11355_12_gram1_right := by decide +kernel

private def box11355_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_12_gram1_left.bind (run row11355Orientation.signs 2 0xb3a763a7))).map Grid.toRows)
private def box11355_12_gram2_run0 : Option (Grid 12) := box11355_12_gram2_run0Rows.map Grid.ofRows
private theorem box11355_12_gram2_run0_eq : (box11355_12_gram1_left.bind (run row11355Orientation.signs 2 0xb3a763a7)) = box11355_12_gram2_run0 := by decide +kernel

private theorem box11355_12_gram2_run : box11355_12_gram1_left.bind (run row11355Orientation.signs 2 0xb3a763a7) = box11355_12_gram2_run0 :=
  box11355_12_gram2_run0_eq

private def box11355_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_12_gram2_run0 0 0 3 4 (65605301636824) false).map Grid.toRows)
private def box11355_12_gram2_left : Option (Grid 12) := box11355_12_gram2_leftRows.map Grid.ofRows
private theorem box11355_12_gram2_left_eq : splitChild? row11355Orientation.signs box11355_12_gram2_run0 0 0 3 4 (65605301636824) false = box11355_12_gram2_left := by decide +kernel

private def box11355_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_12_gram2_run0 0 0 3 4 (65605301636824) true).map Grid.toRows)
private def box11355_12_gram2_right : Option (Grid 12) := box11355_12_gram2_rightRows.map Grid.ofRows
private theorem box11355_12_gram2_right_eq : splitChild? row11355Orientation.signs box11355_12_gram2_run0 0 0 3 4 (65605301636824) true = box11355_12_gram2_right := by decide +kernel

private def box11355_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_12_gram2_left.bind (run row11355Orientation.signs 3 0x97b393b66341))).map Grid.toRows)
private def box11355_12_gram3_run0 : Option (Grid 12) := box11355_12_gram3_run0Rows.map Grid.ofRows
private theorem box11355_12_gram3_run0_eq : (box11355_12_gram2_left.bind (run row11355Orientation.signs 3 0x97b393b66341)) = box11355_12_gram3_run0 := by decide +kernel

private theorem box11355_12_gram3_run : box11355_12_gram2_left.bind (run row11355Orientation.signs 3 0x97b393b66341) = box11355_12_gram3_run0 :=
  box11355_12_gram3_run0_eq

private def box11355_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_12_gram3_run0 0 0 3 10 (-140819126304493) false).map Grid.toRows)
private def box11355_12_gram3_left : Option (Grid 12) := box11355_12_gram3_leftRows.map Grid.ofRows
private theorem box11355_12_gram3_left_eq : splitChild? row11355Orientation.signs box11355_12_gram3_run0 0 0 3 10 (-140819126304493) false = box11355_12_gram3_left := by decide +kernel

private def box11355_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_12_gram3_run0 0 0 3 10 (-140819126304493) true).map Grid.toRows)
private def box11355_12_gram3_right : Option (Grid 12) := box11355_12_gram3_rightRows.map Grid.ofRows
private theorem box11355_12_gram3_right_eq : splitChild? row11355Orientation.signs box11355_12_gram3_run0 0 0 3 10 (-140819126304493) true = box11355_12_gram3_right := by decide +kernel

private def box11355_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_12_gram3_left.bind (run row11355Orientation.signs 18 0xa19771b6b164978397b693b663b4a1b4b9a4b6a491a487b3ba7376a1b3a763a7a1b4ba73))).map Grid.toRows)
private def box11355_12_gram4_run0 : Option (Grid 12) := box11355_12_gram4_run0Rows.map Grid.ofRows
private theorem box11355_12_gram4_run0_eq : (box11355_12_gram3_left.bind (run row11355Orientation.signs 18 0xa19771b6b164978397b693b663b4a1b4b9a4b6a491a487b3ba7376a1b3a763a7a1b4ba73)) = box11355_12_gram4_run0 := by decide +kernel

private theorem box11355_12_gram4_run : box11355_12_gram3_left.bind (run row11355Orientation.signs 18 0xa19771b6b164978397b693b663b4a1b4b9a4b6a491a487b3ba7376a1b3a763a7a1b4ba73) = box11355_12_gram4_run0 :=
  box11355_12_gram4_run0_eq

def box11355_12_gram4 : Tree 12 := .close 18 0xa19771b6b164978397b693b663b4a1b4b9a4b6a491a487b3ba7376a1b3a763a7a1b4ba73
private theorem box11355_12_gram4_checked : box11355_12_gram4.checkToFrom row11355Orientation.signs (fun _ => false) box11355_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box11355_12_gram4_run (by decide +kernel)

private theorem box11355_12_gram5_run : box11355_12_gram3_right.bind (run row11355Orientation.signs 0 0x0) = box11355_12_gram3_right :=
  run_from_zero row11355Orientation.signs 0 box11355_12_gram3_right

private def box11355_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_12_gram3_right 0 0 3 4 (46096731560641) false).map Grid.toRows)
private def box11355_12_gram5_left : Option (Grid 12) := box11355_12_gram5_leftRows.map Grid.ofRows
private theorem box11355_12_gram5_left_eq : splitChild? row11355Orientation.signs box11355_12_gram3_right 0 0 3 4 (46096731560641) false = box11355_12_gram5_left := by decide +kernel

private def box11355_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_12_gram3_right 0 0 3 4 (46096731560641) true).map Grid.toRows)
private def box11355_12_gram5_right : Option (Grid 12) := box11355_12_gram5_rightRows.map Grid.ofRows
private theorem box11355_12_gram5_right_eq : splitChild? row11355Orientation.signs box11355_12_gram3_right 0 0 3 4 (46096731560641) true = box11355_12_gram5_right := by decide +kernel

private def box11355_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_12_gram5_left.bind (run row11355Orientation.signs 4 0xba94b9a3ba439341))).map Grid.toRows)
private def box11355_12_gram6_run0 : Option (Grid 12) := box11355_12_gram6_run0Rows.map Grid.ofRows
private theorem box11355_12_gram6_run0_eq : (box11355_12_gram5_left.bind (run row11355Orientation.signs 4 0xba94b9a3ba439341)) = box11355_12_gram6_run0 := by decide +kernel

private theorem box11355_12_gram6_run : box11355_12_gram5_left.bind (run row11355Orientation.signs 4 0xba94b9a3ba439341) = box11355_12_gram6_run0 :=
  box11355_12_gram6_run0_eq

def box11355_12_gram6 : Tree 12 := .close 4 0xba94b9a3ba439341
private theorem box11355_12_gram6_checked : box11355_12_gram6.checkToFrom row11355Orientation.signs (fun _ => false) box11355_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box11355_12_gram6_run (by decide +kernel)

private def box11355_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_12_gram5_right.bind (run row11355Orientation.signs 20 0x843181a991a4a8738143849080438490a1b4b1439043936487b384b3b3a763b4ba64b64390414031))).map Grid.toRows)
private def box11355_12_gram7_run0 : Option (Grid 12) := box11355_12_gram7_run0Rows.map Grid.ofRows
private theorem box11355_12_gram7_run0_eq : (box11355_12_gram5_right.bind (run row11355Orientation.signs 20 0x843181a991a4a8738143849080438490a1b4b1439043936487b384b3b3a763b4ba64b64390414031)) = box11355_12_gram7_run0 := by decide +kernel

private theorem box11355_12_gram7_run : box11355_12_gram5_right.bind (run row11355Orientation.signs 20 0x843181a991a4a8738143849080438490a1b4b1439043936487b384b3b3a763b4ba64b64390414031) = box11355_12_gram7_run0 :=
  box11355_12_gram7_run0_eq

def box11355_12_gram7 : Tree 12 := .close 20 0x843181a991a4a8738143849080438490a1b4b1439043936487b384b3b3a763b4ba64b64390414031
private theorem box11355_12_gram7_checked : box11355_12_gram7.checkToFrom row11355Orientation.signs (fun _ => false) box11355_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box11355_12_gram7_run (by decide +kernel)

def box11355_12_gram5 : Tree 12 := .split 0 0x0 3 4 (46096731560641) box11355_12_gram6 box11355_12_gram7
private theorem box11355_12_gram5_checked : box11355_12_gram5.checkToFrom row11355Orientation.signs (fun _ => false) box11355_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box11355_12_gram5_run box11355_12_gram5_left_eq box11355_12_gram5_right_eq box11355_12_gram6_checked box11355_12_gram7_checked

def box11355_12_gram3 : Tree 12 := .split 3 0x97b393b66341 3 10 (-140819126304493) box11355_12_gram4 box11355_12_gram5
private theorem box11355_12_gram3_checked : box11355_12_gram3.checkToFrom row11355Orientation.signs (fun _ => false) box11355_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box11355_12_gram3_run box11355_12_gram3_left_eq box11355_12_gram3_right_eq box11355_12_gram4_checked box11355_12_gram5_checked

private def box11355_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_12_gram2_right.bind (run row11355Orientation.signs 15 0x978387b3b3a797b6a364936497b376a193b676b463b474b3b041a0414031))).map Grid.toRows)
private def box11355_12_gram8_run0 : Option (Grid 12) := box11355_12_gram8_run0Rows.map Grid.ofRows
private theorem box11355_12_gram8_run0_eq : (box11355_12_gram2_right.bind (run row11355Orientation.signs 15 0x978387b3b3a797b6a364936497b376a193b676b463b474b3b041a0414031)) = box11355_12_gram8_run0 := by decide +kernel

private theorem box11355_12_gram8_run : box11355_12_gram2_right.bind (run row11355Orientation.signs 15 0x978387b3b3a797b6a364936497b376a193b676b463b474b3b041a0414031) = box11355_12_gram8_run0 :=
  box11355_12_gram8_run0_eq

private def box11355_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_12_gram8_run0 0 0 3 10 (-135185833275646) false).map Grid.toRows)
private def box11355_12_gram8_left : Option (Grid 12) := box11355_12_gram8_leftRows.map Grid.ofRows
private theorem box11355_12_gram8_left_eq : splitChild? row11355Orientation.signs box11355_12_gram8_run0 0 0 3 10 (-135185833275646) false = box11355_12_gram8_left := by decide +kernel

private def box11355_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_12_gram8_run0 0 0 3 10 (-135185833275646) true).map Grid.toRows)
private def box11355_12_gram8_right : Option (Grid 12) := box11355_12_gram8_rightRows.map Grid.ofRows
private theorem box11355_12_gram8_right_eq : splitChild? row11355Orientation.signs box11355_12_gram8_run0 0 0 3 10 (-135185833275646) true = box11355_12_gram8_right := by decide +kernel

private def box11355_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_12_gram8_left.bind (run row11355Orientation.signs 2 0xba73ba43))).map Grid.toRows)
private def box11355_12_gram9_run0 : Option (Grid 12) := box11355_12_gram9_run0Rows.map Grid.ofRows
private theorem box11355_12_gram9_run0_eq : (box11355_12_gram8_left.bind (run row11355Orientation.signs 2 0xba73ba43)) = box11355_12_gram9_run0 := by decide +kernel

private theorem box11355_12_gram9_run : box11355_12_gram8_left.bind (run row11355Orientation.signs 2 0xba73ba43) = box11355_12_gram9_run0 :=
  box11355_12_gram9_run0_eq

def box11355_12_gram9 : Tree 12 := .close 2 0xba73ba43
private theorem box11355_12_gram9_checked : box11355_12_gram9.checkToFrom row11355Orientation.signs (fun _ => false) box11355_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box11355_12_gram9_run (by decide +kernel)

private def box11355_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_12_gram8_right.bind (run row11355Orientation.signs 18 0xa1b474b6b17691a470a376a1a031a1b4b17676a1a1b4b17676a1a1b4b17676a1a1b4b176))).map Grid.toRows)
private def box11355_12_gram10_run0 : Option (Grid 12) := box11355_12_gram10_run0Rows.map Grid.ofRows
private theorem box11355_12_gram10_run0_eq : (box11355_12_gram8_right.bind (run row11355Orientation.signs 18 0xa1b474b6b17691a470a376a1a031a1b4b17676a1a1b4b17676a1a1b4b17676a1a1b4b176)) = box11355_12_gram10_run0 := by decide +kernel

private theorem box11355_12_gram10_run : box11355_12_gram8_right.bind (run row11355Orientation.signs 18 0xa1b474b6b17691a470a376a1a031a1b4b17676a1a1b4b17676a1a1b4b17676a1a1b4b176) = box11355_12_gram10_run0 :=
  box11355_12_gram10_run0_eq

private def box11355_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_12_gram10_run0 0 0 3 4 (85113871713007) false).map Grid.toRows)
private def box11355_12_gram10_left : Option (Grid 12) := box11355_12_gram10_leftRows.map Grid.ofRows
private theorem box11355_12_gram10_left_eq : splitChild? row11355Orientation.signs box11355_12_gram10_run0 0 0 3 4 (85113871713007) false = box11355_12_gram10_left := by decide +kernel

private def box11355_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_12_gram10_run0 0 0 3 4 (85113871713007) true).map Grid.toRows)
private def box11355_12_gram10_right : Option (Grid 12) := box11355_12_gram10_rightRows.map Grid.ofRows
private theorem box11355_12_gram10_right_eq : splitChild? row11355Orientation.signs box11355_12_gram10_run0 0 0 3 4 (85113871713007) true = box11355_12_gram10_right := by decide +kernel

private def box11355_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_12_gram10_left.bind (run row11355Orientation.signs 32 0xb852b8418431824081a991a8849682b5b28586a48694a873b263b843a84382438143804387908490324090b6a1b46394b143b04390437043603297a1904140313240))).map Grid.toRows)
private def box11355_12_gram11_run0 : Option (Grid 12) := box11355_12_gram11_run0Rows.map Grid.ofRows
private theorem box11355_12_gram11_run0_eq : (box11355_12_gram10_left.bind (run row11355Orientation.signs 32 0xb852b8418431824081a991a8849682b5b28586a48694a873b263b843a84382438143804387908490324090b6a1b46394b143b04390437043603297a1904140313240)) = box11355_12_gram11_run0 := by decide +kernel

private def box11355_12_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_12_gram11_run0.bind (run row11355Orientation.signs 1 0xb852))).map Grid.toRows)
private def box11355_12_gram11_run32 : Option (Grid 12) := box11355_12_gram11_run32Rows.map Grid.ofRows
private theorem box11355_12_gram11_run32_eq : (box11355_12_gram11_run0.bind (run row11355Orientation.signs 1 0xb852)) = box11355_12_gram11_run32 := by decide +kernel

private theorem box11355_12_gram11_run : box11355_12_gram10_left.bind (run row11355Orientation.signs 33 0xb852b8418431824081a991a8849682b5b28586a48694a873b263b843a84382438143804387908490324090b6a1b46394b143b04390437043603297a1904140313240) = box11355_12_gram11_run32 :=
  run_from_eq row11355Orientation.signs 32 1 0xb852b8418431824081a991a8849682b5b28586a48694a873b263b843a84382438143804387908490324090b6a1b46394b143b04390437043603297a1904140313240 box11355_12_gram11_run0_eq (box11355_12_gram11_run32_eq)

def box11355_12_gram11 : Tree 12 := .close 33 0xb852b8418431824081a991a8849682b5b28586a48694a873b263b843a84382438143804387908490324090b6a1b46394b143b04390437043603297a1904140313240
private theorem box11355_12_gram11_checked : box11355_12_gram11.checkToFrom row11355Orientation.signs (fun _ => false) box11355_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box11355_12_gram11_run (by decide +kernel)

private def box11355_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_12_gram10_right.bind (run row11355Orientation.signs 16 0x86a4869484a3a8738790849090b6b9a4ba43b0439043603297a1904140313240))).map Grid.toRows)
private def box11355_12_gram12_run0 : Option (Grid 12) := box11355_12_gram12_run0Rows.map Grid.ofRows
private theorem box11355_12_gram12_run0_eq : (box11355_12_gram10_right.bind (run row11355Orientation.signs 16 0x86a4869484a3a8738790849090b6b9a4ba43b0439043603297a1904140313240)) = box11355_12_gram12_run0 := by decide +kernel

private theorem box11355_12_gram12_run : box11355_12_gram10_right.bind (run row11355Orientation.signs 16 0x86a4869484a3a8738790849090b6b9a4ba43b0439043603297a1904140313240) = box11355_12_gram12_run0 :=
  box11355_12_gram12_run0_eq

def box11355_12_gram12 : Tree 12 := .close 16 0x86a4869484a3a8738790849090b6b9a4ba43b0439043603297a1904140313240
private theorem box11355_12_gram12_checked : box11355_12_gram12.checkToFrom row11355Orientation.signs (fun _ => false) box11355_12_gram10_right = true :=
  Tree.checkToFrom_close_eq box11355_12_gram12_run (by decide +kernel)

def box11355_12_gram10 : Tree 12 := .split 18 0xa1b474b6b17691a470a376a1a031a1b4b17676a1a1b4b17676a1a1b4b17676a1a1b4b176 3 4 (85113871713007) box11355_12_gram11 box11355_12_gram12
private theorem box11355_12_gram10_checked : box11355_12_gram10.checkToFrom row11355Orientation.signs (fun _ => false) box11355_12_gram8_right = true :=
  Tree.checkToFrom_split_eq box11355_12_gram10_run box11355_12_gram10_left_eq box11355_12_gram10_right_eq box11355_12_gram11_checked box11355_12_gram12_checked

def box11355_12_gram8 : Tree 12 := .split 15 0x978387b3b3a797b6a364936497b376a193b676b463b474b3b041a0414031 3 10 (-135185833275646) box11355_12_gram9 box11355_12_gram10
private theorem box11355_12_gram8_checked : box11355_12_gram8.checkToFrom row11355Orientation.signs (fun _ => false) box11355_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box11355_12_gram8_run box11355_12_gram8_left_eq box11355_12_gram8_right_eq box11355_12_gram9_checked box11355_12_gram10_checked

def box11355_12_gram2 : Tree 12 := .split 2 0xb3a763a7 3 4 (65605301636824) box11355_12_gram3 box11355_12_gram8
private theorem box11355_12_gram2_checked : box11355_12_gram2.checkToFrom row11355Orientation.signs (fun _ => false) box11355_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box11355_12_gram2_run box11355_12_gram2_left_eq box11355_12_gram2_right_eq box11355_12_gram3_checked box11355_12_gram8_checked

private def box11355_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_12_gram1_right.bind (run row11355Orientation.signs 1 0x93ba))).map Grid.toRows)
private def box11355_12_gram13_run0 : Option (Grid 12) := box11355_12_gram13_run0Rows.map Grid.ofRows
private theorem box11355_12_gram13_run0_eq : (box11355_12_gram1_right.bind (run row11355Orientation.signs 1 0x93ba)) = box11355_12_gram13_run0 := by decide +kernel

private theorem box11355_12_gram13_run : box11355_12_gram1_right.bind (run row11355Orientation.signs 1 0x93ba) = box11355_12_gram13_run0 :=
  box11355_12_gram13_run0_eq

private def box11355_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_12_gram13_run0 0 0 3 4 (65605301636824) false).map Grid.toRows)
private def box11355_12_gram13_left : Option (Grid 12) := box11355_12_gram13_leftRows.map Grid.ofRows
private theorem box11355_12_gram13_left_eq : splitChild? row11355Orientation.signs box11355_12_gram13_run0 0 0 3 4 (65605301636824) false = box11355_12_gram13_left := by decide +kernel

private def box11355_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_12_gram13_run0 0 0 3 4 (65605301636824) true).map Grid.toRows)
private def box11355_12_gram13_right : Option (Grid 12) := box11355_12_gram13_rightRows.map Grid.ofRows
private theorem box11355_12_gram13_right_eq : splitChild? row11355Orientation.signs box11355_12_gram13_run0 0 0 3 4 (65605301636824) true = box11355_12_gram13_right := by decide +kernel

private def box11355_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_12_gram13_left.bind (run row11355Orientation.signs 5 0x309693a463a4a3646341))).map Grid.toRows)
private def box11355_12_gram14_run0 : Option (Grid 12) := box11355_12_gram14_run0Rows.map Grid.ofRows
private theorem box11355_12_gram14_run0_eq : (box11355_12_gram13_left.bind (run row11355Orientation.signs 5 0x309693a463a4a3646341)) = box11355_12_gram14_run0 := by decide +kernel

private theorem box11355_12_gram14_run : box11355_12_gram13_left.bind (run row11355Orientation.signs 5 0x309693a463a4a3646341) = box11355_12_gram14_run0 :=
  box11355_12_gram14_run0_eq

def box11355_12_gram14 : Tree 12 := .close 5 0x309693a463a4a3646341
private theorem box11355_12_gram14_checked : box11355_12_gram14.checkToFrom row11355Orientation.signs (fun _ => false) box11355_12_gram13_left = true :=
  Tree.checkToFrom_close_eq box11355_12_gram14_run (by decide +kernel)

private def box11355_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_12_gram13_right.bind (run row11355Orientation.signs 32 0x869481438043849080438490a8948043849090b68493603276a193a163a1a1b4b17691a476a1a1b46031b17676a1a1b4b17676a176b43240743063b46394a094b0439341b041a04190414031))).map Grid.toRows)
private def box11355_12_gram15_run0 : Option (Grid 12) := box11355_12_gram15_run0Rows.map Grid.ofRows
private theorem box11355_12_gram15_run0_eq : (box11355_12_gram13_right.bind (run row11355Orientation.signs 32 0x869481438043849080438490a8948043849090b68493603276a193a163a1a1b4b17691a476a1a1b46031b17676a1a1b4b17676a176b43240743063b46394a094b0439341b041a04190414031)) = box11355_12_gram15_run0 := by decide +kernel

private def box11355_12_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_12_gram15_run0.bind (run row11355Orientation.signs 6 0x869481438043849080438490))).map Grid.toRows)
private def box11355_12_gram15_run32 : Option (Grid 12) := box11355_12_gram15_run32Rows.map Grid.ofRows
private theorem box11355_12_gram15_run32_eq : (box11355_12_gram15_run0.bind (run row11355Orientation.signs 6 0x869481438043849080438490)) = box11355_12_gram15_run32 := by decide +kernel

private theorem box11355_12_gram15_run : box11355_12_gram13_right.bind (run row11355Orientation.signs 38 0x869481438043849080438490a8948043849090b68493603276a193a163a1a1b4b17691a476a1a1b46031b17676a1a1b4b17676a176b43240743063b46394a094b0439341b041a04190414031) = box11355_12_gram15_run32 :=
  run_from_eq row11355Orientation.signs 32 6 0x869481438043849080438490a8948043849090b68493603276a193a163a1a1b4b17691a476a1a1b46031b17676a1a1b4b17676a176b43240743063b46394a094b0439341b041a04190414031 box11355_12_gram15_run0_eq (box11355_12_gram15_run32_eq)

private def box11355_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_12_gram15_run32 0 0 3 10 (-71167268585002) false).map Grid.toRows)
private def box11355_12_gram15_left : Option (Grid 12) := box11355_12_gram15_leftRows.map Grid.ofRows
private theorem box11355_12_gram15_left_eq : splitChild? row11355Orientation.signs box11355_12_gram15_run32 0 0 3 10 (-71167268585002) false = box11355_12_gram15_left := by decide +kernel

private def box11355_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_12_gram15_run32 0 0 3 10 (-71167268585002) true).map Grid.toRows)
private def box11355_12_gram15_right : Option (Grid 12) := box11355_12_gram15_rightRows.map Grid.ofRows
private theorem box11355_12_gram15_right_eq : splitChild? row11355Orientation.signs box11355_12_gram15_run32 0 0 3 10 (-71167268585002) true = box11355_12_gram15_right := by decide +kernel

private def box11355_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_12_gram15_left.bind (run row11355Orientation.signs 15 0x84a6a89684968694a87386a18731849081a990a8a864a873804387618490))).map Grid.toRows)
private def box11355_12_gram16_run0 : Option (Grid 12) := box11355_12_gram16_run0Rows.map Grid.ofRows
private theorem box11355_12_gram16_run0_eq : (box11355_12_gram15_left.bind (run row11355Orientation.signs 15 0x84a6a89684968694a87386a18731849081a990a8a864a873804387618490)) = box11355_12_gram16_run0 := by decide +kernel

private theorem box11355_12_gram16_run : box11355_12_gram15_left.bind (run row11355Orientation.signs 15 0x84a6a89684968694a87386a18731849081a990a8a864a873804387618490) = box11355_12_gram16_run0 :=
  box11355_12_gram16_run0_eq

def box11355_12_gram16 : Tree 12 := .close 15 0x84a6a89684968694a87386a18731849081a990a8a864a873804387618490
private theorem box11355_12_gram16_checked : box11355_12_gram16.checkToFrom row11355Orientation.signs (fun _ => false) box11355_12_gram15_left = true :=
  Tree.checkToFrom_close_eq box11355_12_gram16_run (by decide +kernel)

private def box11355_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_12_gram15_right.bind (run row11355Orientation.signs 3 0x42a3a263a243))).map Grid.toRows)
private def box11355_12_gram17_run0 : Option (Grid 12) := box11355_12_gram17_run0Rows.map Grid.ofRows
private theorem box11355_12_gram17_run0_eq : (box11355_12_gram15_right.bind (run row11355Orientation.signs 3 0x42a3a263a243)) = box11355_12_gram17_run0 := by decide +kernel

private theorem box11355_12_gram17_run : box11355_12_gram15_right.bind (run row11355Orientation.signs 3 0x42a3a263a243) = box11355_12_gram17_run0 :=
  box11355_12_gram17_run0_eq

def box11355_12_gram17 : Tree 12 := .close 3 0x42a3a263a243
private theorem box11355_12_gram17_checked : box11355_12_gram17.checkToFrom row11355Orientation.signs (fun _ => false) box11355_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box11355_12_gram17_run (by decide +kernel)

def box11355_12_gram15 : Tree 12 := .split 38 0x869481438043849080438490a8948043849090b68493603276a193a163a1a1b4b17691a476a1a1b46031b17676a1a1b4b17676a176b43240743063b46394a094b0439341b041a04190414031 3 10 (-71167268585002) box11355_12_gram16 box11355_12_gram17
private theorem box11355_12_gram15_checked : box11355_12_gram15.checkToFrom row11355Orientation.signs (fun _ => false) box11355_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box11355_12_gram15_run box11355_12_gram15_left_eq box11355_12_gram15_right_eq box11355_12_gram16_checked box11355_12_gram17_checked

def box11355_12_gram13 : Tree 12 := .split 1 0x93ba 3 4 (65605301636824) box11355_12_gram14 box11355_12_gram15
private theorem box11355_12_gram13_checked : box11355_12_gram13.checkToFrom row11355Orientation.signs (fun _ => false) box11355_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box11355_12_gram13_run box11355_12_gram13_left_eq box11355_12_gram13_right_eq box11355_12_gram14_checked box11355_12_gram15_checked

def box11355_12_gram1 : Tree 12 := .split 1 0x3210 3 10 (-102742138031148) box11355_12_gram2 box11355_12_gram13
private theorem box11355_12_gram1_checked : box11355_12_gram1.checkToFrom row11355Orientation.signs (fun _ => false) box11355_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box11355_12_gram1_run box11355_12_gram1_left_eq box11355_12_gram1_right_eq box11355_12_gram2_checked box11355_12_gram13_checked

private def box11355_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_12_gram0_right.bind (run row11355Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11355_12_gram18_run0 : Option (Grid 12) := box11355_12_gram18_run0Rows.map Grid.ofRows
private theorem box11355_12_gram18_run0_eq : (box11355_12_gram0_right.bind (run row11355Orientation.signs 1 0x3041)) = box11355_12_gram18_run0 := by decide +kernel

private theorem box11355_12_gram18_run : box11355_12_gram0_right.bind (run row11355Orientation.signs 1 0x3041) = box11355_12_gram18_run0 :=
  box11355_12_gram18_run0_eq

def box11355_12_gram18 : Tree 12 := .close 1 0x3041
private theorem box11355_12_gram18_checked : box11355_12_gram18.checkToFrom row11355Orientation.signs (fun _ => false) box11355_12_gram0_right = true :=
  Tree.checkToFrom_close_eq box11355_12_gram18_run (by decide +kernel)

def box11355_12_gram0 : Tree 12 := .split 3 0xb361a3b763b4 3 4 (104622441789191) box11355_12_gram1 box11355_12_gram18
private theorem box11355_12_gram0_checked : box11355_12_gram0.checkToFrom row11355Orientation.signs (fun _ => false) box11355_12_start = true :=
  Tree.checkToFrom_split_eq box11355_12_gram0_run box11355_12_gram0_left_eq box11355_12_gram0_right_eq box11355_12_gram1_checked box11355_12_gram18_checked

def box11355_12 : CoherenceTree 12 := .box box11355_12_gram0

theorem box11355_12_checked : box11355_12.withAngles row11355Pattern row11355Orientation.signs row11355Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11355Pattern) (s := row11355Orientation.signs) (cuts := row11355Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box11355_12_gram0)
    box11355_12_start_eq box11355_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
