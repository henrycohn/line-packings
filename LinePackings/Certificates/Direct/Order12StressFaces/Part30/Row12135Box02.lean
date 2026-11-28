module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12135Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12135Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12135 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12135_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12135Pattern row12135Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box12135_2_start : Option (Grid 12) := box12135_2_startRows.map Grid.ofRows
private theorem box12135_2_start_eq : (some (angleStart row12135Pattern row12135Cuts (204526754952379, 204896190859312))) = box12135_2_start := by decide +kernel

private def box12135_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_2_start.bind (run row12135Orientation.signs 8 0x64972130321092b5b385917421303210))).map Grid.toRows)
private def box12135_2_gram0_run0 : Option (Grid 12) := box12135_2_gram0_run0Rows.map Grid.ofRows
private theorem box12135_2_gram0_run0_eq : (box12135_2_start.bind (run row12135Orientation.signs 8 0x64972130321092b5b385917421303210)) = box12135_2_gram0_run0 := by decide +kernel

private theorem box12135_2_gram0_run : box12135_2_start.bind (run row12135Orientation.signs 8 0x64972130321092b5b385917421303210) = box12135_2_gram0_run0 :=
  box12135_2_gram0_run0_eq

private def box12135_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_2_gram0_run0 0 0 7 11 (117867168780254) false).map Grid.toRows)
private def box12135_2_gram0_left : Option (Grid 12) := box12135_2_gram0_leftRows.map Grid.ofRows
private theorem box12135_2_gram0_left_eq : splitChild? row12135Orientation.signs box12135_2_gram0_run0 0 0 7 11 (117867168780254) false = box12135_2_gram0_left := by decide +kernel

private def box12135_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_2_gram0_run0 0 0 7 11 (117867168780254) true).map Grid.toRows)
private def box12135_2_gram0_right : Option (Grid 12) := box12135_2_gram0_rightRows.map Grid.ofRows
private theorem box12135_2_gram0_right_eq : splitChild? row12135Orientation.signs box12135_2_gram0_run0 0 0 7 11 (117867168780254) true = box12135_2_gram0_right := by decide +kernel

private def box12135_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_2_gram0_left.bind (run row12135Orientation.signs 32 0x4310408643a560848064845340318640431064ba5486b476403164808460431064ba43a5b47560845486845340316480431084534031431043a5403164baa6b754b743a5b495b76575ba54b775b6))).map Grid.toRows)
private def box12135_2_gram1_run0 : Option (Grid 12) := box12135_2_gram1_run0Rows.map Grid.ofRows
private theorem box12135_2_gram1_run0_eq : (box12135_2_gram0_left.bind (run row12135Orientation.signs 32 0x4310408643a560848064845340318640431064ba5486b476403164808460431064ba43a5b47560845486845340316480431084534031431043a5403164baa6b754b743a5b495b76575ba54b775b6)) = box12135_2_gram1_run0 := by decide +kernel

private def box12135_2_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_2_gram1_run0.bind (run row12135Orientation.signs 7 0x4310408643a56084806484534031))).map Grid.toRows)
private def box12135_2_gram1_run32 : Option (Grid 12) := box12135_2_gram1_run32Rows.map Grid.ofRows
private theorem box12135_2_gram1_run32_eq : (box12135_2_gram1_run0.bind (run row12135Orientation.signs 7 0x4310408643a56084806484534031)) = box12135_2_gram1_run32 := by decide +kernel

private theorem box12135_2_gram1_run : box12135_2_gram0_left.bind (run row12135Orientation.signs 39 0x4310408643a560848064845340318640431064ba5486b476403164808460431064ba43a5b47560845486845340316480431084534031431043a5403164baa6b754b743a5b495b76575ba54b775b6) = box12135_2_gram1_run32 :=
  run_from_eq row12135Orientation.signs 32 7 0x4310408643a560848064845340318640431064ba5486b476403164808460431064ba43a5b47560845486845340316480431084534031431043a5403164baa6b754b743a5b495b76575ba54b775b6 box12135_2_gram1_run0_eq (box12135_2_gram1_run32_eq)

def box12135_2_gram1 : Tree 12 := .close 39 0x4310408643a560848064845340318640431064ba5486b476403164808460431064ba43a5b47560845486845340316480431084534031431043a5403164baa6b754b743a5b495b76575ba54b775b6
private theorem box12135_2_gram1_checked : box12135_2_gram1.checkToFrom row12135Orientation.signs (fun _ => false) box12135_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box12135_2_gram1_run (by decide +kernel)

private theorem box12135_2_gram2_run : box12135_2_gram0_right.bind (run row12135Orientation.signs 0 0x0) = box12135_2_gram0_right :=
  run_from_zero row12135Orientation.signs 0 box12135_2_gram0_right

private def box12135_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_2_gram0_right 0 0 8 11 (-70961749887928) false).map Grid.toRows)
private def box12135_2_gram2_left : Option (Grid 12) := box12135_2_gram2_leftRows.map Grid.ofRows
private theorem box12135_2_gram2_left_eq : splitChild? row12135Orientation.signs box12135_2_gram0_right 0 0 8 11 (-70961749887928) false = box12135_2_gram2_left := by decide +kernel

private def box12135_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_2_gram0_right 0 0 8 11 (-70961749887928) true).map Grid.toRows)
private def box12135_2_gram2_right : Option (Grid 12) := box12135_2_gram2_rightRows.map Grid.ofRows
private theorem box12135_2_gram2_right_eq : splitChild? row12135Orientation.signs box12135_2_gram0_right 0 0 8 11 (-70961749887928) true = box12135_2_gram2_right := by decide +kernel

private def box12135_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_2_gram2_left.bind (run row12135Orientation.signs 11 0xb5989562927196b865b872b6b786b286b87686b582b5))).map Grid.toRows)
private def box12135_2_gram3_run0 : Option (Grid 12) := box12135_2_gram3_run0Rows.map Grid.ofRows
private theorem box12135_2_gram3_run0_eq : (box12135_2_gram2_left.bind (run row12135Orientation.signs 11 0xb5989562927196b865b872b6b786b286b87686b582b5)) = box12135_2_gram3_run0 := by decide +kernel

private theorem box12135_2_gram3_run : box12135_2_gram2_left.bind (run row12135Orientation.signs 11 0xb5989562927196b865b872b6b786b286b87686b582b5) = box12135_2_gram3_run0 :=
  box12135_2_gram3_run0_eq

def box12135_2_gram3 : Tree 12 := .close 11 0xb5989562927196b865b872b6b786b286b87686b582b5
private theorem box12135_2_gram3_checked : box12135_2_gram3.checkToFrom row12135Orientation.signs (fun _ => false) box12135_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box12135_2_gram3_run (by decide +kernel)

private theorem box12135_2_gram4_run : box12135_2_gram2_right.bind (run row12135Orientation.signs 0 0x0) = box12135_2_gram2_right :=
  run_from_zero row12135Orientation.signs 0 box12135_2_gram2_right

private def box12135_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_2_gram2_right 0 0 7 11 (161381679819783) false).map Grid.toRows)
private def box12135_2_gram4_left : Option (Grid 12) := box12135_2_gram4_leftRows.map Grid.ofRows
private theorem box12135_2_gram4_left_eq : splitChild? row12135Orientation.signs box12135_2_gram2_right 0 0 7 11 (161381679819783) false = box12135_2_gram4_left := by decide +kernel

private def box12135_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_2_gram2_right 0 0 7 11 (161381679819783) true).map Grid.toRows)
private def box12135_2_gram4_right : Option (Grid 12) := box12135_2_gram4_rightRows.map Grid.ofRows
private theorem box12135_2_gram4_right_eq : splitChild? row12135Orientation.signs box12135_2_gram2_right 0 0 7 11 (161381679819783) true = box12135_2_gram4_right := by decide +kernel

private def box12135_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_2_gram4_left.bind (run row12135Orientation.signs 2 0x63a7a6b7))).map Grid.toRows)
private def box12135_2_gram5_run0 : Option (Grid 12) := box12135_2_gram5_run0Rows.map Grid.ofRows
private theorem box12135_2_gram5_run0_eq : (box12135_2_gram4_left.bind (run row12135Orientation.signs 2 0x63a7a6b7)) = box12135_2_gram5_run0 := by decide +kernel

private theorem box12135_2_gram5_run : box12135_2_gram4_left.bind (run row12135Orientation.signs 2 0x63a7a6b7) = box12135_2_gram5_run0 :=
  box12135_2_gram5_run0_eq

private def box12135_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_2_gram5_run0 0 0 8 11 (-43357639905907) false).map Grid.toRows)
private def box12135_2_gram5_left : Option (Grid 12) := box12135_2_gram5_leftRows.map Grid.ofRows
private theorem box12135_2_gram5_left_eq : splitChild? row12135Orientation.signs box12135_2_gram5_run0 0 0 8 11 (-43357639905907) false = box12135_2_gram5_left := by decide +kernel

private def box12135_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_2_gram5_run0 0 0 8 11 (-43357639905907) true).map Grid.toRows)
private def box12135_2_gram5_right : Option (Grid 12) := box12135_2_gram5_rightRows.map Grid.ofRows
private theorem box12135_2_gram5_right_eq : splitChild? row12135Orientation.signs box12135_2_gram5_run0 0 0 8 11 (-43357639905907) true = box12135_2_gram5_right := by decide +kernel

private def box12135_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_2_gram5_left.bind (run row12135Orientation.signs 21 0x7142729142712130321042b74297219772b6b2969285b2658265927196b895b865b842a772b6b28682b5))).map Grid.toRows)
private def box12135_2_gram6_run0 : Option (Grid 12) := box12135_2_gram6_run0Rows.map Grid.ofRows
private theorem box12135_2_gram6_run0_eq : (box12135_2_gram5_left.bind (run row12135Orientation.signs 21 0x7142729142712130321042b74297219772b6b2969285b2658265927196b895b865b842a772b6b28682b5)) = box12135_2_gram6_run0 := by decide +kernel

private theorem box12135_2_gram6_run : box12135_2_gram5_left.bind (run row12135Orientation.signs 21 0x7142729142712130321042b74297219772b6b2969285b2658265927196b895b865b842a772b6b28682b5) = box12135_2_gram6_run0 :=
  box12135_2_gram6_run0_eq

def box12135_2_gram6 : Tree 12 := .close 21 0x7142729142712130321042b74297219772b6b2969285b2658265927196b895b865b842a772b6b28682b5
private theorem box12135_2_gram6_checked : box12135_2_gram6.checkToFrom row12135Orientation.signs (fun _ => false) box12135_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box12135_2_gram6_run (by decide +kernel)

private def box12135_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_2_gram5_right.bind (run row12135Orientation.signs 3 0x938596b895b8))).map Grid.toRows)
private def box12135_2_gram7_run0 : Option (Grid 12) := box12135_2_gram7_run0Rows.map Grid.ofRows
private theorem box12135_2_gram7_run0_eq : (box12135_2_gram5_right.bind (run row12135Orientation.signs 3 0x938596b895b8)) = box12135_2_gram7_run0 := by decide +kernel

private theorem box12135_2_gram7_run : box12135_2_gram5_right.bind (run row12135Orientation.signs 3 0x938596b895b8) = box12135_2_gram7_run0 :=
  box12135_2_gram7_run0_eq

private def box12135_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_2_gram7_run0 0 0 7 11 (139624424300018) false).map Grid.toRows)
private def box12135_2_gram7_left : Option (Grid 12) := box12135_2_gram7_leftRows.map Grid.ofRows
private theorem box12135_2_gram7_left_eq : splitChild? row12135Orientation.signs box12135_2_gram7_run0 0 0 7 11 (139624424300018) false = box12135_2_gram7_left := by decide +kernel

private def box12135_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_2_gram7_run0 0 0 7 11 (139624424300018) true).map Grid.toRows)
private def box12135_2_gram7_right : Option (Grid 12) := box12135_2_gram7_rightRows.map Grid.ofRows
private theorem box12135_2_gram7_right_eq : splitChild? row12135Orientation.signs box12135_2_gram7_run0 0 0 7 11 (139624424300018) true = box12135_2_gram7_right := by decide +kernel

private def box12135_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_2_gram7_left.bind (run row12135Orientation.signs 16 0x431043b84387408684a5403174ba64bab4a8a8b754b7a8b675b8a6b7b387b376))).map Grid.toRows)
private def box12135_2_gram8_run0 : Option (Grid 12) := box12135_2_gram8_run0Rows.map Grid.ofRows
private theorem box12135_2_gram8_run0_eq : (box12135_2_gram7_left.bind (run row12135Orientation.signs 16 0x431043b84387408684a5403174ba64bab4a8a8b754b7a8b675b8a6b7b387b376)) = box12135_2_gram8_run0 := by decide +kernel

private theorem box12135_2_gram8_run : box12135_2_gram7_left.bind (run row12135Orientation.signs 16 0x431043b84387408684a5403174ba64bab4a8a8b754b7a8b675b8a6b7b387b376) = box12135_2_gram8_run0 :=
  box12135_2_gram8_run0_eq

def box12135_2_gram8 : Tree 12 := .close 16 0x431043b84387408684a5403174ba64bab4a8a8b754b7a8b675b8a6b7b387b376
private theorem box12135_2_gram8_checked : box12135_2_gram8.checkToFrom row12135Orientation.signs (fun _ => false) box12135_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box12135_2_gram8_run (by decide +kernel)

private def box12135_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_2_gram7_right.bind (run row12135Orientation.signs 11 0x4031b3764391619863a7b194917474ba64baa6b7b497))).map Grid.toRows)
private def box12135_2_gram9_run0 : Option (Grid 12) := box12135_2_gram9_run0Rows.map Grid.ofRows
private theorem box12135_2_gram9_run0_eq : (box12135_2_gram7_right.bind (run row12135Orientation.signs 11 0x4031b3764391619863a7b194917474ba64baa6b7b497)) = box12135_2_gram9_run0 := by decide +kernel

private theorem box12135_2_gram9_run : box12135_2_gram7_right.bind (run row12135Orientation.signs 11 0x4031b3764391619863a7b194917474ba64baa6b7b497) = box12135_2_gram9_run0 :=
  box12135_2_gram9_run0_eq

private def box12135_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_2_gram9_run0 0 0 8 11 (-29555584914897) false).map Grid.toRows)
private def box12135_2_gram9_left : Option (Grid 12) := box12135_2_gram9_leftRows.map Grid.ofRows
private theorem box12135_2_gram9_left_eq : splitChild? row12135Orientation.signs box12135_2_gram9_run0 0 0 8 11 (-29555584914897) false = box12135_2_gram9_left := by decide +kernel

private def box12135_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_2_gram9_run0 0 0 8 11 (-29555584914897) true).map Grid.toRows)
private def box12135_2_gram9_right : Option (Grid 12) := box12135_2_gram9_rightRows.map Grid.ofRows
private theorem box12135_2_gram9_right_eq : splitChild? row12135Orientation.signs box12135_2_gram9_run0 0 0 8 11 (-29555584914897) true = box12135_2_gram9_right := by decide +kernel

private def box12135_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_2_gram9_left.bind (run row12135Orientation.signs 14 0x40b88496b086b476b0766084403164808460431084b996b840314310))).map Grid.toRows)
private def box12135_2_gram10_run0 : Option (Grid 12) := box12135_2_gram10_run0Rows.map Grid.ofRows
private theorem box12135_2_gram10_run0_eq : (box12135_2_gram9_left.bind (run row12135Orientation.signs 14 0x40b88496b086b476b0766084403164808460431084b996b840314310)) = box12135_2_gram10_run0 := by decide +kernel

private theorem box12135_2_gram10_run : box12135_2_gram9_left.bind (run row12135Orientation.signs 14 0x40b88496b086b476b0766084403164808460431084b996b840314310) = box12135_2_gram10_run0 :=
  box12135_2_gram10_run0_eq

def box12135_2_gram10 : Tree 12 := .close 14 0x40b88496b086b476b0766084403164808460431084b996b840314310
private theorem box12135_2_gram10_checked : box12135_2_gram10.checkToFrom row12135Orientation.signs (fun _ => false) box12135_2_gram9_left = true :=
  Tree.checkToFrom_close_eq box12135_2_gram10_run (by decide +kernel)

private def box12135_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_2_gram9_right.bind (run row12135Orientation.signs 9 0x861061b8608481b3b173612084a7b387a8b6))).map Grid.toRows)
private def box12135_2_gram11_run0 : Option (Grid 12) := box12135_2_gram11_run0Rows.map Grid.ofRows
private theorem box12135_2_gram11_run0_eq : (box12135_2_gram9_right.bind (run row12135Orientation.signs 9 0x861061b8608481b3b173612084a7b387a8b6)) = box12135_2_gram11_run0 := by decide +kernel

private theorem box12135_2_gram11_run : box12135_2_gram9_right.bind (run row12135Orientation.signs 9 0x861061b8608481b3b173612084a7b387a8b6) = box12135_2_gram11_run0 :=
  box12135_2_gram11_run0_eq

def box12135_2_gram11 : Tree 12 := .close 9 0x861061b8608481b3b173612084a7b387a8b6
private theorem box12135_2_gram11_checked : box12135_2_gram11.checkToFrom row12135Orientation.signs (fun _ => false) box12135_2_gram9_right = true :=
  Tree.checkToFrom_close_eq box12135_2_gram11_run (by decide +kernel)

def box12135_2_gram9 : Tree 12 := .split 11 0x4031b3764391619863a7b194917474ba64baa6b7b497 8 11 (-29555584914897) box12135_2_gram10 box12135_2_gram11
private theorem box12135_2_gram9_checked : box12135_2_gram9.checkToFrom row12135Orientation.signs (fun _ => false) box12135_2_gram7_right = true :=
  Tree.checkToFrom_split_eq box12135_2_gram9_run box12135_2_gram9_left_eq box12135_2_gram9_right_eq box12135_2_gram10_checked box12135_2_gram11_checked

def box12135_2_gram7 : Tree 12 := .split 3 0x938596b895b8 7 11 (139624424300018) box12135_2_gram8 box12135_2_gram9
private theorem box12135_2_gram7_checked : box12135_2_gram7.checkToFrom row12135Orientation.signs (fun _ => false) box12135_2_gram5_right = true :=
  Tree.checkToFrom_split_eq box12135_2_gram7_run box12135_2_gram7_left_eq box12135_2_gram7_right_eq box12135_2_gram8_checked box12135_2_gram9_checked

def box12135_2_gram5 : Tree 12 := .split 2 0x63a7a6b7 8 11 (-43357639905907) box12135_2_gram6 box12135_2_gram7
private theorem box12135_2_gram5_checked : box12135_2_gram5.checkToFrom row12135Orientation.signs (fun _ => false) box12135_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box12135_2_gram5_run box12135_2_gram5_left_eq box12135_2_gram5_right_eq box12135_2_gram6_checked box12135_2_gram7_checked

private def box12135_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_2_gram4_right.bind (run row12135Orientation.signs 6 0x63a743ba84b9a6b7b497b387))).map Grid.toRows)
private def box12135_2_gram12_run0 : Option (Grid 12) := box12135_2_gram12_run0Rows.map Grid.ofRows
private theorem box12135_2_gram12_run0_eq : (box12135_2_gram4_right.bind (run row12135Orientation.signs 6 0x63a743ba84b9a6b7b497b387)) = box12135_2_gram12_run0 := by decide +kernel

private theorem box12135_2_gram12_run : box12135_2_gram4_right.bind (run row12135Orientation.signs 6 0x63a743ba84b9a6b7b497b387) = box12135_2_gram12_run0 :=
  box12135_2_gram12_run0_eq

private def box12135_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_2_gram12_run0 0 0 8 11 (-43357639905907) false).map Grid.toRows)
private def box12135_2_gram12_left : Option (Grid 12) := box12135_2_gram12_leftRows.map Grid.ofRows
private theorem box12135_2_gram12_left_eq : splitChild? row12135Orientation.signs box12135_2_gram12_run0 0 0 8 11 (-43357639905907) false = box12135_2_gram12_left := by decide +kernel

private def box12135_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_2_gram12_run0 0 0 8 11 (-43357639905907) true).map Grid.toRows)
private def box12135_2_gram12_right : Option (Grid 12) := box12135_2_gram12_rightRows.map Grid.ofRows
private theorem box12135_2_gram12_right_eq : splitChild? row12135Orientation.signs box12135_2_gram12_run0 0 0 8 11 (-43357639905907) true = box12135_2_gram12_right := by decide +kernel

private def box12135_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_2_gram12_left.bind (run row12135Orientation.signs 1 0xb087))).map Grid.toRows)
private def box12135_2_gram13_run0 : Option (Grid 12) := box12135_2_gram13_run0Rows.map Grid.ofRows
private theorem box12135_2_gram13_run0_eq : (box12135_2_gram12_left.bind (run row12135Orientation.signs 1 0xb087)) = box12135_2_gram13_run0 := by decide +kernel

private theorem box12135_2_gram13_run : box12135_2_gram12_left.bind (run row12135Orientation.signs 1 0xb087) = box12135_2_gram13_run0 :=
  box12135_2_gram13_run0_eq

def box12135_2_gram13 : Tree 12 := .close 1 0xb087
private theorem box12135_2_gram13_checked : box12135_2_gram13.checkToFrom row12135Orientation.signs (fun _ => false) box12135_2_gram12_left = true :=
  Tree.checkToFrom_close_eq box12135_2_gram13_run (by decide +kernel)

private def box12135_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_2_gram12_right.bind (run row12135Orientation.signs 2 0x43104031))).map Grid.toRows)
private def box12135_2_gram14_run0 : Option (Grid 12) := box12135_2_gram14_run0Rows.map Grid.ofRows
private theorem box12135_2_gram14_run0_eq : (box12135_2_gram12_right.bind (run row12135Orientation.signs 2 0x43104031)) = box12135_2_gram14_run0 := by decide +kernel

private theorem box12135_2_gram14_run : box12135_2_gram12_right.bind (run row12135Orientation.signs 2 0x43104031) = box12135_2_gram14_run0 :=
  box12135_2_gram14_run0_eq

private def box12135_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_2_gram14_run0 0 0 7 11 (183138935339547) false).map Grid.toRows)
private def box12135_2_gram14_left : Option (Grid 12) := box12135_2_gram14_leftRows.map Grid.ofRows
private theorem box12135_2_gram14_left_eq : splitChild? row12135Orientation.signs box12135_2_gram14_run0 0 0 7 11 (183138935339547) false = box12135_2_gram14_left := by decide +kernel

private def box12135_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_2_gram14_run0 0 0 7 11 (183138935339547) true).map Grid.toRows)
private def box12135_2_gram14_right : Option (Grid 12) := box12135_2_gram14_rightRows.map Grid.ofRows
private theorem box12135_2_gram14_right_eq : splitChild? row12135Orientation.signs box12135_2_gram14_run0 0 0 7 11 (183138935339547) true = box12135_2_gram14_right := by decide +kernel

private def box12135_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_2_gram14_left.bind (run row12135Orientation.signs 9 0x4031431040866084403164ba43baa6b7b376))).map Grid.toRows)
private def box12135_2_gram15_run0 : Option (Grid 12) := box12135_2_gram15_run0Rows.map Grid.ofRows
private theorem box12135_2_gram15_run0_eq : (box12135_2_gram14_left.bind (run row12135Orientation.signs 9 0x4031431040866084403164ba43baa6b7b376)) = box12135_2_gram15_run0 := by decide +kernel

private theorem box12135_2_gram15_run : box12135_2_gram14_left.bind (run row12135Orientation.signs 9 0x4031431040866084403164ba43baa6b7b376) = box12135_2_gram15_run0 :=
  box12135_2_gram15_run0_eq

def box12135_2_gram15 : Tree 12 := .close 9 0x4031431040866084403164ba43baa6b7b376
private theorem box12135_2_gram15_checked : box12135_2_gram15.checkToFrom row12135Orientation.signs (fun _ => false) box12135_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box12135_2_gram15_run (by decide +kernel)

private def box12135_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_2_gram14_right.bind (run row12135Orientation.signs 1 0xb087))).map Grid.toRows)
private def box12135_2_gram16_run0 : Option (Grid 12) := box12135_2_gram16_run0Rows.map Grid.ofRows
private theorem box12135_2_gram16_run0_eq : (box12135_2_gram14_right.bind (run row12135Orientation.signs 1 0xb087)) = box12135_2_gram16_run0 := by decide +kernel

private theorem box12135_2_gram16_run : box12135_2_gram14_right.bind (run row12135Orientation.signs 1 0xb087) = box12135_2_gram16_run0 :=
  box12135_2_gram16_run0_eq

def box12135_2_gram16 : Tree 12 := .close 1 0xb087
private theorem box12135_2_gram16_checked : box12135_2_gram16.checkToFrom row12135Orientation.signs (fun _ => false) box12135_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box12135_2_gram16_run (by decide +kernel)

def box12135_2_gram14 : Tree 12 := .split 2 0x43104031 7 11 (183138935339547) box12135_2_gram15 box12135_2_gram16
private theorem box12135_2_gram14_checked : box12135_2_gram14.checkToFrom row12135Orientation.signs (fun _ => false) box12135_2_gram12_right = true :=
  Tree.checkToFrom_split_eq box12135_2_gram14_run box12135_2_gram14_left_eq box12135_2_gram14_right_eq box12135_2_gram15_checked box12135_2_gram16_checked

def box12135_2_gram12 : Tree 12 := .split 6 0x63a743ba84b9a6b7b497b387 8 11 (-43357639905907) box12135_2_gram13 box12135_2_gram14
private theorem box12135_2_gram12_checked : box12135_2_gram12.checkToFrom row12135Orientation.signs (fun _ => false) box12135_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box12135_2_gram12_run box12135_2_gram12_left_eq box12135_2_gram12_right_eq box12135_2_gram13_checked box12135_2_gram14_checked

def box12135_2_gram4 : Tree 12 := .split 0 0x0 7 11 (161381679819783) box12135_2_gram5 box12135_2_gram12
private theorem box12135_2_gram4_checked : box12135_2_gram4.checkToFrom row12135Orientation.signs (fun _ => false) box12135_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box12135_2_gram4_run box12135_2_gram4_left_eq box12135_2_gram4_right_eq box12135_2_gram5_checked box12135_2_gram12_checked

def box12135_2_gram2 : Tree 12 := .split 0 0x0 8 11 (-70961749887928) box12135_2_gram3 box12135_2_gram4
private theorem box12135_2_gram2_checked : box12135_2_gram2.checkToFrom row12135Orientation.signs (fun _ => false) box12135_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box12135_2_gram2_run box12135_2_gram2_left_eq box12135_2_gram2_right_eq box12135_2_gram3_checked box12135_2_gram4_checked

def box12135_2_gram0 : Tree 12 := .split 8 0x64972130321092b5b385917421303210 7 11 (117867168780254) box12135_2_gram1 box12135_2_gram2
private theorem box12135_2_gram0_checked : box12135_2_gram0.checkToFrom row12135Orientation.signs (fun _ => false) box12135_2_start = true :=
  Tree.checkToFrom_split_eq box12135_2_gram0_run box12135_2_gram0_left_eq box12135_2_gram0_right_eq box12135_2_gram1_checked box12135_2_gram2_checked

def box12135_2 : CoherenceTree 12 := .box box12135_2_gram0

theorem box12135_2_checked : box12135_2.withAngles row12135Pattern row12135Orientation.signs row12135Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12135Pattern) (s := row12135Orientation.signs) (cuts := row12135Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box12135_2_gram0)
    box12135_2_start_eq box12135_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
