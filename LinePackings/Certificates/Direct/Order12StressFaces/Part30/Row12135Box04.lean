module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12135Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12135Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12135 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12135_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12135Pattern row12135Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box12135_4_start : Option (Grid 12) := box12135_4_startRows.map Grid.ofRows
private theorem box12135_4_start_eq : (some (angleStart row12135Pattern row12135Cuts (205265626766245, 205635062673177))) = box12135_4_start := by decide +kernel

private def box12135_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_4_start.bind (run row12135Orientation.signs 21 0xb865b7652130321065b87598b86521303210a6b895b865b8649795869286b385b8659174a85365822130))).map Grid.toRows)
private def box12135_4_gram0_run0 : Option (Grid 12) := box12135_4_gram0_run0Rows.map Grid.ofRows
private theorem box12135_4_gram0_run0_eq : (box12135_4_start.bind (run row12135Orientation.signs 21 0xb865b7652130321065b87598b86521303210a6b895b865b8649795869286b385b8659174a85365822130)) = box12135_4_gram0_run0 := by decide +kernel

private theorem box12135_4_gram0_run : box12135_4_start.bind (run row12135Orientation.signs 21 0xb865b7652130321065b87598b86521303210a6b895b865b8649795869286b385b8659174a85365822130) = box12135_4_gram0_run0 :=
  box12135_4_gram0_run0_eq

private def box12135_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_4_gram0_run0 0 0 7 11 (120890482534434) false).map Grid.toRows)
private def box12135_4_gram0_left : Option (Grid 12) := box12135_4_gram0_leftRows.map Grid.ofRows
private theorem box12135_4_gram0_left_eq : splitChild? row12135Orientation.signs box12135_4_gram0_run0 0 0 7 11 (120890482534434) false = box12135_4_gram0_left := by decide +kernel

private def box12135_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_4_gram0_run0 0 0 7 11 (120890482534434) true).map Grid.toRows)
private def box12135_4_gram0_right : Option (Grid 12) := box12135_4_gram0_rightRows.map Grid.ofRows
private theorem box12135_4_gram0_right_eq : splitChild? row12135Orientation.signs box12135_4_gram0_run0 0 0 7 11 (120890482534434) true = box12135_4_gram0_right := by decide +kernel

private def box12135_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_4_gram0_left.bind (run row12135Orientation.signs 32 0x548384735473754343105486408643a584656084403164808460431064ba5486b47643a5b475846560844031648043105486846560848453403164804310608484534031431064ba43a5b4954031a6b754b743a5b76575ba54b775b6))).map Grid.toRows)
private def box12135_4_gram1_run0 : Option (Grid 12) := box12135_4_gram1_run0Rows.map Grid.ofRows
private theorem box12135_4_gram1_run0_eq : (box12135_4_gram0_left.bind (run row12135Orientation.signs 32 0x548384735473754343105486408643a584656084403164808460431064ba5486b47643a5b475846560844031648043105486846560848453403164804310608484534031431064ba43a5b4954031a6b754b743a5b76575ba54b775b6)) = box12135_4_gram1_run0 := by decide +kernel

private def box12135_4_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_4_gram1_run0.bind (run row12135Orientation.signs 14 0x548384735473754343105486408643a5846560844031648084604310))).map Grid.toRows)
private def box12135_4_gram1_run32 : Option (Grid 12) := box12135_4_gram1_run32Rows.map Grid.ofRows
private theorem box12135_4_gram1_run32_eq : (box12135_4_gram1_run0.bind (run row12135Orientation.signs 14 0x548384735473754343105486408643a5846560844031648084604310)) = box12135_4_gram1_run32 := by decide +kernel

private theorem box12135_4_gram1_run : box12135_4_gram0_left.bind (run row12135Orientation.signs 46 0x548384735473754343105486408643a584656084403164808460431064ba5486b47643a5b475846560844031648043105486846560848453403164804310608484534031431064ba43a5b4954031a6b754b743a5b76575ba54b775b6) = box12135_4_gram1_run32 :=
  run_from_eq row12135Orientation.signs 32 14 0x548384735473754343105486408643a584656084403164808460431064ba5486b47643a5b475846560844031648043105486846560848453403164804310608484534031431064ba43a5b4954031a6b754b743a5b76575ba54b775b6 box12135_4_gram1_run0_eq (box12135_4_gram1_run32_eq)

def box12135_4_gram1 : Tree 12 := .close 46 0x548384735473754343105486408643a584656084403164808460431064ba5486b47643a5b475846560844031648043105486846560848453403164804310608484534031431064ba43a5b4954031a6b754b743a5b76575ba54b775b6
private theorem box12135_4_gram1_checked : box12135_4_gram1.checkToFrom row12135Orientation.signs (fun _ => false) box12135_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box12135_4_gram1_run (by decide +kernel)

private theorem box12135_4_gram2_run : box12135_4_gram0_right.bind (run row12135Orientation.signs 0 0x0) = box12135_4_gram0_right :=
  run_from_zero row12135Orientation.signs 0 box12135_4_gram0_right

private def box12135_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_4_gram0_right 0 0 8 11 (-64834260661998) false).map Grid.toRows)
private def box12135_4_gram2_left : Option (Grid 12) := box12135_4_gram2_leftRows.map Grid.ofRows
private theorem box12135_4_gram2_left_eq : splitChild? row12135Orientation.signs box12135_4_gram0_right 0 0 8 11 (-64834260661998) false = box12135_4_gram2_left := by decide +kernel

private def box12135_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_4_gram0_right 0 0 8 11 (-64834260661998) true).map Grid.toRows)
private def box12135_4_gram2_right : Option (Grid 12) := box12135_4_gram2_rightRows.map Grid.ofRows
private theorem box12135_4_gram2_right_eq : splitChild? row12135Orientation.signs box12135_4_gram0_right 0 0 8 11 (-64834260661998) true = box12135_4_gram2_right := by decide +kernel

private def box12135_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_4_gram2_left.bind (run row12135Orientation.signs 10 0x86b99652927195b872b6b786b586b28686b582b5))).map Grid.toRows)
private def box12135_4_gram3_run0 : Option (Grid 12) := box12135_4_gram3_run0Rows.map Grid.ofRows
private theorem box12135_4_gram3_run0_eq : (box12135_4_gram2_left.bind (run row12135Orientation.signs 10 0x86b99652927195b872b6b786b586b28686b582b5)) = box12135_4_gram3_run0 := by decide +kernel

private theorem box12135_4_gram3_run : box12135_4_gram2_left.bind (run row12135Orientation.signs 10 0x86b99652927195b872b6b786b586b28686b582b5) = box12135_4_gram3_run0 :=
  box12135_4_gram3_run0_eq

def box12135_4_gram3 : Tree 12 := .close 10 0x86b99652927195b872b6b786b586b28686b582b5
private theorem box12135_4_gram3_checked : box12135_4_gram3.checkToFrom row12135Orientation.signs (fun _ => false) box12135_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box12135_4_gram3_run (by decide +kernel)

private theorem box12135_4_gram4_run : box12135_4_gram2_right.bind (run row12135Orientation.signs 0 0x0) = box12135_4_gram2_right :=
  run_from_zero row12135Orientation.signs 0 box12135_4_gram2_right

private def box12135_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_4_gram2_right 0 0 7 11 (163262772603805) false).map Grid.toRows)
private def box12135_4_gram4_left : Option (Grid 12) := box12135_4_gram4_leftRows.map Grid.ofRows
private theorem box12135_4_gram4_left_eq : splitChild? row12135Orientation.signs box12135_4_gram2_right 0 0 7 11 (163262772603805) false = box12135_4_gram4_left := by decide +kernel

private def box12135_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_4_gram2_right 0 0 7 11 (163262772603805) true).map Grid.toRows)
private def box12135_4_gram4_right : Option (Grid 12) := box12135_4_gram4_rightRows.map Grid.ofRows
private theorem box12135_4_gram4_right_eq : splitChild? row12135Orientation.signs box12135_4_gram2_right 0 0 7 11 (163262772603805) true = box12135_4_gram4_right := by decide +kernel

private def box12135_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_4_gram4_left.bind (run row12135Orientation.signs 2 0x63a7a6b7))).map Grid.toRows)
private def box12135_4_gram5_run0 : Option (Grid 12) := box12135_4_gram5_run0Rows.map Grid.ofRows
private theorem box12135_4_gram5_run0_eq : (box12135_4_gram4_left.bind (run row12135Orientation.signs 2 0x63a7a6b7)) = box12135_4_gram5_run0 := by decide +kernel

private theorem box12135_4_gram5_run : box12135_4_gram4_left.bind (run row12135Orientation.signs 2 0x63a7a6b7) = box12135_4_gram5_run0 :=
  box12135_4_gram5_run0_eq

private def box12135_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_4_gram5_run0 0 0 8 11 (-41369600294954) false).map Grid.toRows)
private def box12135_4_gram5_left : Option (Grid 12) := box12135_4_gram5_leftRows.map Grid.ofRows
private theorem box12135_4_gram5_left_eq : splitChild? row12135Orientation.signs box12135_4_gram5_run0 0 0 8 11 (-41369600294954) false = box12135_4_gram5_left := by decide +kernel

private def box12135_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_4_gram5_run0 0 0 8 11 (-41369600294954) true).map Grid.toRows)
private def box12135_4_gram5_right : Option (Grid 12) := box12135_4_gram5_rightRows.map Grid.ofRows
private theorem box12135_4_gram5_right_eq : splitChild? row12135Orientation.signs box12135_4_gram5_run0 0 0 8 11 (-41369600294954) true = box12135_4_gram5_right := by decide +kernel

private def box12135_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_4_gram5_left.bind (run row12135Orientation.signs 16 0x9652927121303210219772b6b29692858265927196b895b865b872b6b28682b5))).map Grid.toRows)
private def box12135_4_gram6_run0 : Option (Grid 12) := box12135_4_gram6_run0Rows.map Grid.ofRows
private theorem box12135_4_gram6_run0_eq : (box12135_4_gram5_left.bind (run row12135Orientation.signs 16 0x9652927121303210219772b6b29692858265927196b895b865b872b6b28682b5)) = box12135_4_gram6_run0 := by decide +kernel

private theorem box12135_4_gram6_run : box12135_4_gram5_left.bind (run row12135Orientation.signs 16 0x9652927121303210219772b6b29692858265927196b895b865b872b6b28682b5) = box12135_4_gram6_run0 :=
  box12135_4_gram6_run0_eq

def box12135_4_gram6 : Tree 12 := .close 16 0x9652927121303210219772b6b29692858265927196b895b865b872b6b28682b5
private theorem box12135_4_gram6_checked : box12135_4_gram6.checkToFrom row12135Orientation.signs (fun _ => false) box12135_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box12135_4_gram6_run (by decide +kernel)

private def box12135_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_4_gram5_right.bind (run row12135Orientation.signs 4 0x649796b5938595b8))).map Grid.toRows)
private def box12135_4_gram7_run0 : Option (Grid 12) := box12135_4_gram7_run0Rows.map Grid.ofRows
private theorem box12135_4_gram7_run0_eq : (box12135_4_gram5_right.bind (run row12135Orientation.signs 4 0x649796b5938595b8)) = box12135_4_gram7_run0 := by decide +kernel

private theorem box12135_4_gram7_run : box12135_4_gram5_right.bind (run row12135Orientation.signs 4 0x649796b5938595b8) = box12135_4_gram7_run0 :=
  box12135_4_gram7_run0_eq

private def box12135_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_4_gram7_run0 0 0 7 11 (142076627569119) false).map Grid.toRows)
private def box12135_4_gram7_left : Option (Grid 12) := box12135_4_gram7_leftRows.map Grid.ofRows
private theorem box12135_4_gram7_left_eq : splitChild? row12135Orientation.signs box12135_4_gram7_run0 0 0 7 11 (142076627569119) false = box12135_4_gram7_left := by decide +kernel

private def box12135_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_4_gram7_run0 0 0 7 11 (142076627569119) true).map Grid.toRows)
private def box12135_4_gram7_right : Option (Grid 12) := box12135_4_gram7_rightRows.map Grid.ofRows
private theorem box12135_4_gram7_right_eq : splitChild? row12135Orientation.signs box12135_4_gram7_run0 0 0 7 11 (142076627569119) true = box12135_4_gram7_right := by decide +kernel

private def box12135_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_4_gram7_left.bind (run row12135Orientation.signs 17 0x431043b884a74387408684a5403174ba64bab4a8a8b754b7a8b675b8a6b7b387b376))).map Grid.toRows)
private def box12135_4_gram8_run0 : Option (Grid 12) := box12135_4_gram8_run0Rows.map Grid.ofRows
private theorem box12135_4_gram8_run0_eq : (box12135_4_gram7_left.bind (run row12135Orientation.signs 17 0x431043b884a74387408684a5403174ba64bab4a8a8b754b7a8b675b8a6b7b387b376)) = box12135_4_gram8_run0 := by decide +kernel

private theorem box12135_4_gram8_run : box12135_4_gram7_left.bind (run row12135Orientation.signs 17 0x431043b884a74387408684a5403174ba64bab4a8a8b754b7a8b675b8a6b7b387b376) = box12135_4_gram8_run0 :=
  box12135_4_gram8_run0_eq

def box12135_4_gram8 : Tree 12 := .close 17 0x431043b884a74387408684a5403174ba64bab4a8a8b754b7a8b675b8a6b7b387b376
private theorem box12135_4_gram8_checked : box12135_4_gram8.checkToFrom row12135Orientation.signs (fun _ => false) box12135_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box12135_4_gram8_run (by decide +kernel)

private def box12135_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_4_gram7_right.bind (run row12135Orientation.signs 12 0x43914031431063a79174403174ba64ba43baa6b7b497b387))).map Grid.toRows)
private def box12135_4_gram9_run0 : Option (Grid 12) := box12135_4_gram9_run0Rows.map Grid.ofRows
private theorem box12135_4_gram9_run0_eq : (box12135_4_gram7_right.bind (run row12135Orientation.signs 12 0x43914031431063a79174403174ba64ba43baa6b7b497b387)) = box12135_4_gram9_run0 := by decide +kernel

private theorem box12135_4_gram9_run : box12135_4_gram7_right.bind (run row12135Orientation.signs 12 0x43914031431063a79174403174ba64ba43baa6b7b497b387) = box12135_4_gram9_run0 :=
  box12135_4_gram9_run0_eq

private def box12135_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_4_gram9_run0 0 0 8 11 (-29637270111432) false).map Grid.toRows)
private def box12135_4_gram9_left : Option (Grid 12) := box12135_4_gram9_leftRows.map Grid.ofRows
private theorem box12135_4_gram9_left_eq : splitChild? row12135Orientation.signs box12135_4_gram9_run0 0 0 8 11 (-29637270111432) false = box12135_4_gram9_left := by decide +kernel

private def box12135_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_4_gram9_run0 0 0 8 11 (-29637270111432) true).map Grid.toRows)
private def box12135_4_gram9_right : Option (Grid 12) := box12135_4_gram9_rightRows.map Grid.ofRows
private theorem box12135_4_gram9_right_eq : splitChild? row12135Orientation.signs box12135_4_gram9_run0 0 0 8 11 (-29637270111432) true = box12135_4_gram9_right := by decide +kernel

private def box12135_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_4_gram9_left.bind (run row12135Orientation.signs 14 0x40b88496b086b476b0766084806440316480431043ba84b996b8b387))).map Grid.toRows)
private def box12135_4_gram10_run0 : Option (Grid 12) := box12135_4_gram10_run0Rows.map Grid.ofRows
private theorem box12135_4_gram10_run0_eq : (box12135_4_gram9_left.bind (run row12135Orientation.signs 14 0x40b88496b086b476b0766084806440316480431043ba84b996b8b387)) = box12135_4_gram10_run0 := by decide +kernel

private theorem box12135_4_gram10_run : box12135_4_gram9_left.bind (run row12135Orientation.signs 14 0x40b88496b086b476b0766084806440316480431043ba84b996b8b387) = box12135_4_gram10_run0 :=
  box12135_4_gram10_run0_eq

def box12135_4_gram10 : Tree 12 := .close 14 0x40b88496b086b476b0766084806440316480431043ba84b996b8b387
private theorem box12135_4_gram10_checked : box12135_4_gram10.checkToFrom row12135Orientation.signs (fun _ => false) box12135_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box12135_4_gram10_run (by decide +kernel)

private def box12135_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_4_gram9_right.bind (run row12135Orientation.signs 19 0x431043ba4086b47640316480431043ba60b8b09884a7b387a8b6b376b0766084904140314310))).map Grid.toRows)
private def box12135_4_gram11_run0 : Option (Grid 12) := box12135_4_gram11_run0Rows.map Grid.ofRows
private theorem box12135_4_gram11_run0_eq : (box12135_4_gram9_right.bind (run row12135Orientation.signs 19 0x431043ba4086b47640316480431043ba60b8b09884a7b387a8b6b376b0766084904140314310)) = box12135_4_gram11_run0 := by decide +kernel

private theorem box12135_4_gram11_run : box12135_4_gram9_right.bind (run row12135Orientation.signs 19 0x431043ba4086b47640316480431043ba60b8b09884a7b387a8b6b376b0766084904140314310) = box12135_4_gram11_run0 :=
  box12135_4_gram11_run0_eq

def box12135_4_gram11 : Tree 12 := .close 19 0x431043ba4086b47640316480431043ba60b8b09884a7b387a8b6b376b0766084904140314310
private theorem box12135_4_gram11_checked : box12135_4_gram11.checkToFrom row12135Orientation.signs (fun _ => false) box12135_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box12135_4_gram11_run (by decide +kernel)

def box12135_4_gram9 : Tree 12 := .split 12 0x43914031431063a79174403174ba64ba43baa6b7b497b387 8 11 (-29637270111432) box12135_4_gram10 box12135_4_gram11
private theorem box12135_4_gram9_checked : box12135_4_gram9.checkToFrom row12135Orientation.signs (fun _ => false) box12135_4_gram7_right = true :=
  Tree.checkToFrom_split_eq box12135_4_gram9_run box12135_4_gram9_left_eq box12135_4_gram9_right_eq box12135_4_gram10_checked box12135_4_gram11_checked

def box12135_4_gram7 : Tree 12 := .split 4 0x649796b5938595b8 7 11 (142076627569119) box12135_4_gram8 box12135_4_gram9
private theorem box12135_4_gram7_checked : box12135_4_gram7.checkToFrom row12135Orientation.signs (fun _ => false) box12135_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box12135_4_gram7_run box12135_4_gram7_left_eq box12135_4_gram7_right_eq box12135_4_gram8_checked box12135_4_gram9_checked

def box12135_4_gram5 : Tree 12 := .split 2 0x63a7a6b7 8 11 (-41369600294954) box12135_4_gram6 box12135_4_gram7
private theorem box12135_4_gram5_checked : box12135_4_gram5.checkToFrom row12135Orientation.signs (fun _ => false) box12135_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box12135_4_gram5_run box12135_4_gram5_left_eq box12135_4_gram5_right_eq box12135_4_gram6_checked box12135_4_gram7_checked

private def box12135_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_4_gram4_right.bind (run row12135Orientation.signs 32 0x64ba84b9b0974086b4766084a674648064ba84b9b4766084a674648064ba84b9b4766084a674904140316480431064ba84b9b4766084a67440316480431064ba84b9b4766084a67440316480431064ba84b9b4766084a674648064ba6084a674403164804310403143104031431040314310403164ba43ba84b9a6b7b497b387))).map Grid.toRows)
private def box12135_4_gram12_run0 : Option (Grid 12) := box12135_4_gram12_run0Rows.map Grid.ofRows
private theorem box12135_4_gram12_run0_eq : (box12135_4_gram4_right.bind (run row12135Orientation.signs 32 0x64ba84b9b0974086b4766084a674648064ba84b9b4766084a674648064ba84b9b4766084a674904140316480431064ba84b9b4766084a67440316480431064ba84b9b4766084a67440316480431064ba84b9b4766084a674648064ba6084a674403164804310403143104031431040314310403164ba43ba84b9a6b7b497b387)) = box12135_4_gram12_run0 := by decide +kernel

private def box12135_4_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_4_gram12_run0.bind (run row12135Orientation.signs 32 0x64ba84b9b0974086b4766084a674648064ba84b9b4766084a674648064ba84b9b4766084a674904140316480431064ba84b9b4766084a67440316480431064ba))).map Grid.toRows)
private def box12135_4_gram12_run32 : Option (Grid 12) := box12135_4_gram12_run32Rows.map Grid.ofRows
private theorem box12135_4_gram12_run32_eq : (box12135_4_gram12_run0.bind (run row12135Orientation.signs 32 0x64ba84b9b0974086b4766084a674648064ba84b9b4766084a674648064ba84b9b4766084a674904140316480431064ba84b9b4766084a67440316480431064ba)) = box12135_4_gram12_run32 := by decide +kernel

private theorem box12135_4_gram12_run : box12135_4_gram4_right.bind (run row12135Orientation.signs 64 0x64ba84b9b0974086b4766084a674648064ba84b9b4766084a674648064ba84b9b4766084a674904140316480431064ba84b9b4766084a67440316480431064ba84b9b4766084a67440316480431064ba84b9b4766084a674648064ba6084a674403164804310403143104031431040314310403164ba43ba84b9a6b7b497b387) = box12135_4_gram12_run32 :=
  run_from_eq row12135Orientation.signs 32 32 0x64ba84b9b0974086b4766084a674648064ba84b9b4766084a674648064ba84b9b4766084a674904140316480431064ba84b9b4766084a67440316480431064ba84b9b4766084a67440316480431064ba84b9b4766084a674648064ba6084a674403164804310403143104031431040314310403164ba43ba84b9a6b7b497b387 box12135_4_gram12_run0_eq (box12135_4_gram12_run32_eq)

private def box12135_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_4_gram12_run32 0 0 8 11 (-41369600294954) false).map Grid.toRows)
private def box12135_4_gram12_left : Option (Grid 12) := box12135_4_gram12_leftRows.map Grid.ofRows
private theorem box12135_4_gram12_left_eq : splitChild? row12135Orientation.signs box12135_4_gram12_run32 0 0 8 11 (-41369600294954) false = box12135_4_gram12_left := by decide +kernel

private def box12135_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_4_gram12_run32 0 0 8 11 (-41369600294954) true).map Grid.toRows)
private def box12135_4_gram12_right : Option (Grid 12) := box12135_4_gram12_rightRows.map Grid.ofRows
private theorem box12135_4_gram12_right_eq : splitChild? row12135Orientation.signs box12135_4_gram12_run32 0 0 8 11 (-41369600294954) true = box12135_4_gram12_right := by decide +kernel

private def box12135_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_4_gram12_left.bind (run row12135Orientation.signs 8 0xb086b076b08460848064847340314310))).map Grid.toRows)
private def box12135_4_gram13_run0 : Option (Grid 12) := box12135_4_gram13_run0Rows.map Grid.ofRows
private theorem box12135_4_gram13_run0_eq : (box12135_4_gram12_left.bind (run row12135Orientation.signs 8 0xb086b076b08460848064847340314310)) = box12135_4_gram13_run0 := by decide +kernel

private theorem box12135_4_gram13_run : box12135_4_gram12_left.bind (run row12135Orientation.signs 8 0xb086b076b08460848064847340314310) = box12135_4_gram13_run0 :=
  box12135_4_gram13_run0_eq

def box12135_4_gram13 : Tree 12 := .close 8 0xb086b076b08460848064847340314310
private theorem box12135_4_gram13_checked : box12135_4_gram13.checkToFrom row12135Orientation.signs (fun _ => false) box12135_4_gram12_left = true :=
  Tree.checkToFrom_close_eq box12135_4_gram13_run (by decide +kernel)

private def box12135_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_4_gram12_right.bind (run row12135Orientation.signs 8 0xb086b076b08460848064847340314310))).map Grid.toRows)
private def box12135_4_gram14_run0 : Option (Grid 12) := box12135_4_gram14_run0Rows.map Grid.ofRows
private theorem box12135_4_gram14_run0_eq : (box12135_4_gram12_right.bind (run row12135Orientation.signs 8 0xb086b076b08460848064847340314310)) = box12135_4_gram14_run0 := by decide +kernel

private theorem box12135_4_gram14_run : box12135_4_gram12_right.bind (run row12135Orientation.signs 8 0xb086b076b08460848064847340314310) = box12135_4_gram14_run0 :=
  box12135_4_gram14_run0_eq

def box12135_4_gram14 : Tree 12 := .close 8 0xb086b076b08460848064847340314310
private theorem box12135_4_gram14_checked : box12135_4_gram14.checkToFrom row12135Orientation.signs (fun _ => false) box12135_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box12135_4_gram14_run (by decide +kernel)

def box12135_4_gram12 : Tree 12 := .split 64 0x64ba84b9b0974086b4766084a674648064ba84b9b4766084a674648064ba84b9b4766084a674904140316480431064ba84b9b4766084a67440316480431064ba84b9b4766084a67440316480431064ba84b9b4766084a674648064ba6084a674403164804310403143104031431040314310403164ba43ba84b9a6b7b497b387 8 11 (-41369600294954) box12135_4_gram13 box12135_4_gram14
private theorem box12135_4_gram12_checked : box12135_4_gram12.checkToFrom row12135Orientation.signs (fun _ => false) box12135_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box12135_4_gram12_run box12135_4_gram12_left_eq box12135_4_gram12_right_eq box12135_4_gram13_checked box12135_4_gram14_checked

def box12135_4_gram4 : Tree 12 := .split 0 0x0 7 11 (163262772603805) box12135_4_gram5 box12135_4_gram12
private theorem box12135_4_gram4_checked : box12135_4_gram4.checkToFrom row12135Orientation.signs (fun _ => false) box12135_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box12135_4_gram4_run box12135_4_gram4_left_eq box12135_4_gram4_right_eq box12135_4_gram5_checked box12135_4_gram12_checked

def box12135_4_gram2 : Tree 12 := .split 0 0x0 8 11 (-64834260661998) box12135_4_gram3 box12135_4_gram4
private theorem box12135_4_gram2_checked : box12135_4_gram2.checkToFrom row12135Orientation.signs (fun _ => false) box12135_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box12135_4_gram2_run box12135_4_gram2_left_eq box12135_4_gram2_right_eq box12135_4_gram3_checked box12135_4_gram4_checked

def box12135_4_gram0 : Tree 12 := .split 21 0xb865b7652130321065b87598b86521303210a6b895b865b8649795869286b385b8659174a85365822130 7 11 (120890482534434) box12135_4_gram1 box12135_4_gram2
private theorem box12135_4_gram0_checked : box12135_4_gram0.checkToFrom row12135Orientation.signs (fun _ => false) box12135_4_start = true :=
  Tree.checkToFrom_split_eq box12135_4_gram0_run box12135_4_gram0_left_eq box12135_4_gram0_right_eq box12135_4_gram1_checked box12135_4_gram2_checked

def box12135_4 : CoherenceTree 12 := .box box12135_4_gram0

theorem box12135_4_checked : box12135_4.withAngles row12135Pattern row12135Orientation.signs row12135Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12135Pattern) (s := row12135Orientation.signs) (cuts := row12135Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box12135_4_gram0)
    box12135_4_start_eq box12135_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
