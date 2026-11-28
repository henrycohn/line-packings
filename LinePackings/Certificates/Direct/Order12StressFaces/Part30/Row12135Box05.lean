module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12135Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12135Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12135 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12135_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12135Pattern row12135Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box12135_5_start : Option (Grid 12) := box12135_5_startRows.map Grid.ofRows
private theorem box12135_5_start_eq : (some (angleStart row12135Pattern row12135Cuts (205635062673177, 206004498580110))) = box12135_5_start := by decide +kernel

private def box12135_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_5_start.bind (run row12135Orientation.signs 22 0x213065b864979586b865b76565b87598b8653210a6b895b865b896b592b5b385b8659174a853658221303210))).map Grid.toRows)
private def box12135_5_gram0_run0 : Option (Grid 12) := box12135_5_gram0_run0Rows.map Grid.ofRows
private theorem box12135_5_gram0_run0_eq : (box12135_5_start.bind (run row12135Orientation.signs 22 0x213065b864979586b865b76565b87598b8653210a6b895b865b896b592b5b385b8659174a853658221303210)) = box12135_5_gram0_run0 := by decide +kernel

private theorem box12135_5_gram0_run : box12135_5_start.bind (run row12135Orientation.signs 22 0x213065b864979586b865b76565b87598b8653210a6b895b865b896b592b5b385b8659174a853658221303210) = box12135_5_gram0_run0 :=
  box12135_5_gram0_run0_eq

private def box12135_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_5_gram0_run0 0 0 7 11 (122472681422139) false).map Grid.toRows)
private def box12135_5_gram0_left : Option (Grid 12) := box12135_5_gram0_leftRows.map Grid.ofRows
private theorem box12135_5_gram0_left_eq : splitChild? row12135Orientation.signs box12135_5_gram0_run0 0 0 7 11 (122472681422139) false = box12135_5_gram0_left := by decide +kernel

private def box12135_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_5_gram0_run0 0 0 7 11 (122472681422139) true).map Grid.toRows)
private def box12135_5_gram0_right : Option (Grid 12) := box12135_5_gram0_rightRows.map Grid.ofRows
private theorem box12135_5_gram0_right_eq : splitChild? row12135Orientation.signs box12135_5_gram0_run0 0 0 7 11 (122472681422139) true = box12135_5_gram0_right := by decide +kernel

private def box12135_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_5_gram0_left.bind (run row12135Orientation.signs 32 0x548384735473754343105486408684656084403164808460431064bab47643a58465608440316480431064ba548643a5b475846560844031648043105486846540316480431064ba84a543a5b495a8654031a6b754b743a5b76575ba54b775b6))).map Grid.toRows)
private def box12135_5_gram1_run0 : Option (Grid 12) := box12135_5_gram1_run0Rows.map Grid.ofRows
private theorem box12135_5_gram1_run0_eq : (box12135_5_gram0_left.bind (run row12135Orientation.signs 32 0x548384735473754343105486408684656084403164808460431064bab47643a58465608440316480431064ba548643a5b475846560844031648043105486846540316480431064ba84a543a5b495a8654031a6b754b743a5b76575ba54b775b6)) = box12135_5_gram1_run0 := by decide +kernel

private def box12135_5_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_5_gram1_run0.bind (run row12135Orientation.signs 16 0x548384735473754343105486408684656084403164808460431064bab47643a5))).map Grid.toRows)
private def box12135_5_gram1_run32 : Option (Grid 12) := box12135_5_gram1_run32Rows.map Grid.ofRows
private theorem box12135_5_gram1_run32_eq : (box12135_5_gram1_run0.bind (run row12135Orientation.signs 16 0x548384735473754343105486408684656084403164808460431064bab47643a5)) = box12135_5_gram1_run32 := by decide +kernel

private theorem box12135_5_gram1_run : box12135_5_gram0_left.bind (run row12135Orientation.signs 48 0x548384735473754343105486408684656084403164808460431064bab47643a58465608440316480431064ba548643a5b475846560844031648043105486846540316480431064ba84a543a5b495a8654031a6b754b743a5b76575ba54b775b6) = box12135_5_gram1_run32 :=
  run_from_eq row12135Orientation.signs 32 16 0x548384735473754343105486408684656084403164808460431064bab47643a58465608440316480431064ba548643a5b475846560844031648043105486846540316480431064ba84a543a5b495a8654031a6b754b743a5b76575ba54b775b6 box12135_5_gram1_run0_eq (box12135_5_gram1_run32_eq)

def box12135_5_gram1 : Tree 12 := .close 48 0x548384735473754343105486408684656084403164808460431064bab47643a58465608440316480431064ba548643a5b475846560844031648043105486846540316480431064ba84a543a5b495a8654031a6b754b743a5b76575ba54b775b6
private theorem box12135_5_gram1_checked : box12135_5_gram1.checkToFrom row12135Orientation.signs (fun _ => false) box12135_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box12135_5_gram1_run (by decide +kernel)

private def box12135_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_5_gram0_right.bind (run row12135Orientation.signs 1 0xb497))).map Grid.toRows)
private def box12135_5_gram2_run0 : Option (Grid 12) := box12135_5_gram2_run0Rows.map Grid.ofRows
private theorem box12135_5_gram2_run0_eq : (box12135_5_gram0_right.bind (run row12135Orientation.signs 1 0xb497)) = box12135_5_gram2_run0 := by decide +kernel

private theorem box12135_5_gram2_run : box12135_5_gram0_right.bind (run row12135Orientation.signs 1 0xb497) = box12135_5_gram2_run0 :=
  box12135_5_gram2_run0_eq

private def box12135_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_5_gram2_run0 0 0 8 11 (-62301855118883) false).map Grid.toRows)
private def box12135_5_gram2_left : Option (Grid 12) := box12135_5_gram2_leftRows.map Grid.ofRows
private theorem box12135_5_gram2_left_eq : splitChild? row12135Orientation.signs box12135_5_gram2_run0 0 0 8 11 (-62301855118883) false = box12135_5_gram2_left := by decide +kernel

private def box12135_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_5_gram2_run0 0 0 8 11 (-62301855118883) true).map Grid.toRows)
private def box12135_5_gram2_right : Option (Grid 12) := box12135_5_gram2_rightRows.map Grid.ofRows
private theorem box12135_5_gram2_right_eq : splitChild? row12135Orientation.signs box12135_5_gram2_run0 0 0 8 11 (-62301855118883) true = box12135_5_gram2_right := by decide +kernel

private def box12135_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_5_gram2_left.bind (run row12135Orientation.signs 17 0x3120219772b6b2868295928582659174927174ba95b865b872b6b786b586b28686b5))).map Grid.toRows)
private def box12135_5_gram3_run0 : Option (Grid 12) := box12135_5_gram3_run0Rows.map Grid.ofRows
private theorem box12135_5_gram3_run0_eq : (box12135_5_gram2_left.bind (run row12135Orientation.signs 17 0x3120219772b6b2868295928582659174927174ba95b865b872b6b786b586b28686b5)) = box12135_5_gram3_run0 := by decide +kernel

private theorem box12135_5_gram3_run : box12135_5_gram2_left.bind (run row12135Orientation.signs 17 0x3120219772b6b2868295928582659174927174ba95b865b872b6b786b586b28686b5) = box12135_5_gram3_run0 :=
  box12135_5_gram3_run0_eq

def box12135_5_gram3 : Tree 12 := .close 17 0x3120219772b6b2868295928582659174927174ba95b865b872b6b786b586b28686b5
private theorem box12135_5_gram3_checked : box12135_5_gram3.checkToFrom row12135Orientation.signs (fun _ => false) box12135_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box12135_5_gram3_run (by decide +kernel)

private theorem box12135_5_gram4_run : box12135_5_gram2_right.bind (run row12135Orientation.signs 0 0x0) = box12135_5_gram2_right :=
  run_from_zero row12135Orientation.signs 0 box12135_5_gram2_right

private def box12135_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_5_gram2_right 0 0 7 11 (164238590001124) false).map Grid.toRows)
private def box12135_5_gram4_left : Option (Grid 12) := box12135_5_gram4_leftRows.map Grid.ofRows
private theorem box12135_5_gram4_left_eq : splitChild? row12135Orientation.signs box12135_5_gram2_right 0 0 7 11 (164238590001124) false = box12135_5_gram4_left := by decide +kernel

private def box12135_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_5_gram2_right 0 0 7 11 (164238590001124) true).map Grid.toRows)
private def box12135_5_gram4_right : Option (Grid 12) := box12135_5_gram4_rightRows.map Grid.ofRows
private theorem box12135_5_gram4_right_eq : splitChild? row12135Orientation.signs box12135_5_gram2_right 0 0 7 11 (164238590001124) true = box12135_5_gram4_right := by decide +kernel

private def box12135_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_5_gram4_left.bind (run row12135Orientation.signs 5 0x63a7b194917474baa6b7))).map Grid.toRows)
private def box12135_5_gram5_run0 : Option (Grid 12) := box12135_5_gram5_run0Rows.map Grid.ofRows
private theorem box12135_5_gram5_run0_eq : (box12135_5_gram4_left.bind (run row12135Orientation.signs 5 0x63a7b194917474baa6b7)) = box12135_5_gram5_run0 := by decide +kernel

private theorem box12135_5_gram5_run : box12135_5_gram4_left.bind (run row12135Orientation.signs 5 0x63a7b194917474baa6b7) = box12135_5_gram5_run0 :=
  box12135_5_gram5_run0_eq

private def box12135_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_5_gram5_run0 0 0 8 11 (-40642704678285) false).map Grid.toRows)
private def box12135_5_gram5_left : Option (Grid 12) := box12135_5_gram5_leftRows.map Grid.ofRows
private theorem box12135_5_gram5_left_eq : splitChild? row12135Orientation.signs box12135_5_gram5_run0 0 0 8 11 (-40642704678285) false = box12135_5_gram5_left := by decide +kernel

private def box12135_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_5_gram5_run0 0 0 8 11 (-40642704678285) true).map Grid.toRows)
private def box12135_5_gram5_right : Option (Grid 12) := box12135_5_gram5_rightRows.map Grid.ofRows
private theorem box12135_5_gram5_right_eq : splitChild? row12135Orientation.signs box12135_5_gram5_run0 0 0 8 11 (-40642704678285) true = box12135_5_gram5_right := by decide +kernel

private def box12135_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_5_gram5_left.bind (run row12135Orientation.signs 16 0x9652927121303210219772b6b29692858265927196b895b865b872b6b28682b5))).map Grid.toRows)
private def box12135_5_gram6_run0 : Option (Grid 12) := box12135_5_gram6_run0Rows.map Grid.ofRows
private theorem box12135_5_gram6_run0_eq : (box12135_5_gram5_left.bind (run row12135Orientation.signs 16 0x9652927121303210219772b6b29692858265927196b895b865b872b6b28682b5)) = box12135_5_gram6_run0 := by decide +kernel

private theorem box12135_5_gram6_run : box12135_5_gram5_left.bind (run row12135Orientation.signs 16 0x9652927121303210219772b6b29692858265927196b895b865b872b6b28682b5) = box12135_5_gram6_run0 :=
  box12135_5_gram6_run0_eq

def box12135_5_gram6 : Tree 12 := .close 16 0x9652927121303210219772b6b29692858265927196b895b865b872b6b28682b5
private theorem box12135_5_gram6_checked : box12135_5_gram6.checkToFrom row12135Orientation.signs (fun _ => false) box12135_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box12135_5_gram6_run (by decide +kernel)

private def box12135_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_5_gram5_right.bind (run row12135Orientation.signs 5 0x649775b696b584b965b8))).map Grid.toRows)
private def box12135_5_gram7_run0 : Option (Grid 12) := box12135_5_gram7_run0Rows.map Grid.ofRows
private theorem box12135_5_gram7_run0_eq : (box12135_5_gram5_right.bind (run row12135Orientation.signs 5 0x649775b696b584b965b8)) = box12135_5_gram7_run0 := by decide +kernel

private theorem box12135_5_gram7_run : box12135_5_gram5_right.bind (run row12135Orientation.signs 5 0x649775b696b584b965b8) = box12135_5_gram7_run0 :=
  box12135_5_gram7_run0_eq

private def box12135_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_5_gram7_run0 0 0 7 11 (143355635711631) false).map Grid.toRows)
private def box12135_5_gram7_left : Option (Grid 12) := box12135_5_gram7_leftRows.map Grid.ofRows
private theorem box12135_5_gram7_left_eq : splitChild? row12135Orientation.signs box12135_5_gram7_run0 0 0 7 11 (143355635711631) false = box12135_5_gram7_left := by decide +kernel

private def box12135_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_5_gram7_run0 0 0 7 11 (143355635711631) true).map Grid.toRows)
private def box12135_5_gram7_right : Option (Grid 12) := box12135_5_gram7_rightRows.map Grid.ofRows
private theorem box12135_5_gram7_right_eq : splitChild? row12135Orientation.signs box12135_5_gram7_run0 0 0 7 11 (143355635711631) true = box12135_5_gram7_right := by decide +kernel

private def box12135_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_5_gram7_left.bind (run row12135Orientation.signs 13 0x8064408184ba64bab4a9a9b8a8b7a8b681b3b173a6b7b387b376))).map Grid.toRows)
private def box12135_5_gram8_run0 : Option (Grid 12) := box12135_5_gram8_run0Rows.map Grid.ofRows
private theorem box12135_5_gram8_run0_eq : (box12135_5_gram7_left.bind (run row12135Orientation.signs 13 0x8064408184ba64bab4a9a9b8a8b7a8b681b3b173a6b7b387b376)) = box12135_5_gram8_run0 := by decide +kernel

private theorem box12135_5_gram8_run : box12135_5_gram7_left.bind (run row12135Orientation.signs 13 0x8064408184ba64bab4a9a9b8a8b7a8b681b3b173a6b7b387b376) = box12135_5_gram8_run0 :=
  box12135_5_gram8_run0_eq

def box12135_5_gram8 : Tree 12 := .close 13 0x8064408184ba64bab4a9a9b8a8b7a8b681b3b173a6b7b387b376
private theorem box12135_5_gram8_checked : box12135_5_gram8.checkToFrom row12135Orientation.signs (fun _ => false) box12135_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box12135_5_gram8_run (by decide +kernel)

private def box12135_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_5_gram7_right.bind (run row12135Orientation.signs 25 0x431043bab3984086b37660848473845393414031431054a763a74086847660849174403174ba64ba43ba75b8a6b7b497b387))).map Grid.toRows)
private def box12135_5_gram9_run0 : Option (Grid 12) := box12135_5_gram9_run0Rows.map Grid.ofRows
private theorem box12135_5_gram9_run0_eq : (box12135_5_gram7_right.bind (run row12135Orientation.signs 25 0x431043bab3984086b37660848473845393414031431054a763a74086847660849174403174ba64ba43ba75b8a6b7b497b387)) = box12135_5_gram9_run0 := by decide +kernel

private theorem box12135_5_gram9_run : box12135_5_gram7_right.bind (run row12135Orientation.signs 25 0x431043bab3984086b37660848473845393414031431054a763a74086847660849174403174ba64ba43ba75b8a6b7b497b387) = box12135_5_gram9_run0 :=
  box12135_5_gram9_run0_eq

def box12135_5_gram9 : Tree 12 := .close 25 0x431043bab3984086b37660848473845393414031431054a763a74086847660849174403174ba64ba43ba75b8a6b7b497b387
private theorem box12135_5_gram9_checked : box12135_5_gram9.checkToFrom row12135Orientation.signs (fun _ => false) box12135_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box12135_5_gram9_run (by decide +kernel)

def box12135_5_gram7 : Tree 12 := .split 5 0x649775b696b584b965b8 7 11 (143355635711631) box12135_5_gram8 box12135_5_gram9
private theorem box12135_5_gram7_checked : box12135_5_gram7.checkToFrom row12135Orientation.signs (fun _ => false) box12135_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box12135_5_gram7_run box12135_5_gram7_left_eq box12135_5_gram7_right_eq box12135_5_gram8_checked box12135_5_gram9_checked

def box12135_5_gram5 : Tree 12 := .split 5 0x63a7b194917474baa6b7 8 11 (-40642704678285) box12135_5_gram6 box12135_5_gram7
private theorem box12135_5_gram5_checked : box12135_5_gram5.checkToFrom row12135Orientation.signs (fun _ => false) box12135_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box12135_5_gram5_run box12135_5_gram5_left_eq box12135_5_gram5_right_eq box12135_5_gram6_checked box12135_5_gram7_checked

private def box12135_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_5_gram4_right.bind (run row12135Orientation.signs 32 0xb086b076b0846084806484734031431064ba84b94086b4766084a674648064ba84b9b097b4766084a674648064ba84b9b4766084a67440316480431064ba84b9b4766084a674648064ba84b9b4766084a67440316480431064ba84b9b4766084a67440316480431064ba6084a674904140316480431040314310608440314310403164ba43ba84b9a6b7b497b387))).map Grid.toRows)
private def box12135_5_gram10_run0 : Option (Grid 12) := box12135_5_gram10_run0Rows.map Grid.ofRows
private theorem box12135_5_gram10_run0_eq : (box12135_5_gram4_right.bind (run row12135Orientation.signs 32 0xb086b076b0846084806484734031431064ba84b94086b4766084a674648064ba84b9b097b4766084a674648064ba84b9b4766084a67440316480431064ba84b9b4766084a674648064ba84b9b4766084a67440316480431064ba84b9b4766084a67440316480431064ba6084a674904140316480431040314310608440314310403164ba43ba84b9a6b7b497b387)) = box12135_5_gram10_run0 := by decide +kernel

private def box12135_5_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_5_gram10_run0.bind (run row12135Orientation.signs 32 0xb086b076b0846084806484734031431064ba84b94086b4766084a674648064ba84b9b097b4766084a674648064ba84b9b4766084a67440316480431064ba84b9b4766084a674648064ba84b9b476))).map Grid.toRows)
private def box12135_5_gram10_run32 : Option (Grid 12) := box12135_5_gram10_run32Rows.map Grid.ofRows
private theorem box12135_5_gram10_run32_eq : (box12135_5_gram10_run0.bind (run row12135Orientation.signs 32 0xb086b076b0846084806484734031431064ba84b94086b4766084a674648064ba84b9b097b4766084a674648064ba84b9b4766084a67440316480431064ba84b9b4766084a674648064ba84b9b476)) = box12135_5_gram10_run32 := by decide +kernel

private def box12135_5_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_5_gram10_run32.bind (run row12135Orientation.signs 7 0xb086b076b0846084806484734031))).map Grid.toRows)
private def box12135_5_gram10_run64 : Option (Grid 12) := box12135_5_gram10_run64Rows.map Grid.ofRows
private theorem box12135_5_gram10_run64_eq : (box12135_5_gram10_run32.bind (run row12135Orientation.signs 7 0xb086b076b0846084806484734031)) = box12135_5_gram10_run64 := by decide +kernel

private theorem box12135_5_gram10_run : box12135_5_gram4_right.bind (run row12135Orientation.signs 71 0xb086b076b0846084806484734031431064ba84b94086b4766084a674648064ba84b9b097b4766084a674648064ba84b9b4766084a67440316480431064ba84b9b4766084a674648064ba84b9b4766084a67440316480431064ba84b9b4766084a67440316480431064ba6084a674904140316480431040314310608440314310403164ba43ba84b9a6b7b497b387) = box12135_5_gram10_run64 :=
  run_from_eq row12135Orientation.signs 32 39 0xb086b076b0846084806484734031431064ba84b94086b4766084a674648064ba84b9b097b4766084a674648064ba84b9b4766084a67440316480431064ba84b9b4766084a674648064ba84b9b4766084a67440316480431064ba84b9b4766084a67440316480431064ba6084a674904140316480431040314310608440314310403164ba43ba84b9a6b7b497b387 box12135_5_gram10_run0_eq (run_from_eq row12135Orientation.signs 32 7 0xb086b076b0846084806484734031431064ba84b94086b4766084a674648064ba84b9b097b4766084a674648064ba84b9b4766084a67440316480431064ba84b9b4766084a674648064ba84b9b476 box12135_5_gram10_run32_eq (box12135_5_gram10_run64_eq))

def box12135_5_gram10 : Tree 12 := .close 71 0xb086b076b0846084806484734031431064ba84b94086b4766084a674648064ba84b9b097b4766084a674648064ba84b9b4766084a67440316480431064ba84b9b4766084a674648064ba84b9b4766084a67440316480431064ba84b9b4766084a67440316480431064ba6084a674904140316480431040314310608440314310403164ba43ba84b9a6b7b497b387
private theorem box12135_5_gram10_checked : box12135_5_gram10.checkToFrom row12135Orientation.signs (fun _ => false) box12135_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box12135_5_gram10_run (by decide +kernel)

def box12135_5_gram4 : Tree 12 := .split 0 0x0 7 11 (164238590001124) box12135_5_gram5 box12135_5_gram10
private theorem box12135_5_gram4_checked : box12135_5_gram4.checkToFrom row12135Orientation.signs (fun _ => false) box12135_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box12135_5_gram4_run box12135_5_gram4_left_eq box12135_5_gram4_right_eq box12135_5_gram5_checked box12135_5_gram10_checked

def box12135_5_gram2 : Tree 12 := .split 1 0xb497 8 11 (-62301855118883) box12135_5_gram3 box12135_5_gram4
private theorem box12135_5_gram2_checked : box12135_5_gram2.checkToFrom row12135Orientation.signs (fun _ => false) box12135_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box12135_5_gram2_run box12135_5_gram2_left_eq box12135_5_gram2_right_eq box12135_5_gram3_checked box12135_5_gram4_checked

def box12135_5_gram0 : Tree 12 := .split 22 0x213065b864979586b865b76565b87598b8653210a6b895b865b896b592b5b385b8659174a853658221303210 7 11 (122472681422139) box12135_5_gram1 box12135_5_gram2
private theorem box12135_5_gram0_checked : box12135_5_gram0.checkToFrom row12135Orientation.signs (fun _ => false) box12135_5_start = true :=
  Tree.checkToFrom_split_eq box12135_5_gram0_run box12135_5_gram0_left_eq box12135_5_gram0_right_eq box12135_5_gram1_checked box12135_5_gram2_checked

def box12135_5 : CoherenceTree 12 := .box box12135_5_gram0

theorem box12135_5_checked : box12135_5.withAngles row12135Pattern row12135Orientation.signs row12135Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12135Pattern) (s := row12135Orientation.signs) (cuts := row12135Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box12135_5_gram0)
    box12135_5_start_eq box12135_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
