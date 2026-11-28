module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box14.Bounds

/-! # Gram checks for row 27719 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27719_14_gram1_run : box27719_14_gram0_left.bind (run row27719Orientation.signs 0 0x0) = box27719_14_gram0_left :=
  run_from_zero row27719Orientation.signs 0 box27719_14_gram0_left

private def box27719_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram0_left 0 0 1 6 (121023470286590) false).map Grid.toRows)
private def box27719_14_gram1_left : Option (Grid 12) := box27719_14_gram1_leftRows.map Grid.ofRows
private theorem box27719_14_gram1_left_eq : splitChild? row27719Orientation.signs box27719_14_gram0_left 0 0 1 6 (121023470286590) false = box27719_14_gram1_left := by decide +kernel

private def box27719_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram0_left 0 0 1 6 (121023470286590) true).map Grid.toRows)
private def box27719_14_gram1_right : Option (Grid 12) := box27719_14_gram1_rightRows.map Grid.ofRows
private theorem box27719_14_gram1_right_eq : splitChild? row27719Orientation.signs box27719_14_gram0_left 0 0 1 6 (121023470286590) true = box27719_14_gram1_right := by decide +kernel

private def box27719_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram1_left.bind (run row27719Orientation.signs 17 0xb062b265a9835263631052b6a386b26560835263ba81631052b6a165608380616310))).map Grid.toRows)
private def box27719_14_gram2_run0 : Option (Grid 12) := box27719_14_gram2_run0Rows.map Grid.ofRows
private theorem box27719_14_gram2_run0_eq : (box27719_14_gram1_left.bind (run row27719Orientation.signs 17 0xb062b265a9835263631052b6a386b26560835263ba81631052b6a165608380616310)) = box27719_14_gram2_run0 := by decide +kernel

private theorem box27719_14_gram2_run : box27719_14_gram1_left.bind (run row27719Orientation.signs 17 0xb062b265a9835263631052b6a386b26560835263ba81631052b6a165608380616310) = box27719_14_gram2_run0 :=
  box27719_14_gram2_run0_eq

private def box27719_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram2_run0 0 0 1 6 (76870494558632) false).map Grid.toRows)
private def box27719_14_gram2_left : Option (Grid 12) := box27719_14_gram2_leftRows.map Grid.ofRows
private theorem box27719_14_gram2_left_eq : splitChild? row27719Orientation.signs box27719_14_gram2_run0 0 0 1 6 (76870494558632) false = box27719_14_gram2_left := by decide +kernel

private def box27719_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram2_run0 0 0 1 6 (76870494558632) true).map Grid.toRows)
private def box27719_14_gram2_right : Option (Grid 12) := box27719_14_gram2_rightRows.map Grid.ofRows
private theorem box27719_14_gram2_right_eq : splitChild? row27719Orientation.signs box27719_14_gram2_run0 0 0 1 6 (76870494558632) true = box27719_14_gram2_right := by decide +kernel

private def box27719_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram2_left.bind (run row27719Orientation.signs 11 0x6031613063b9b3a8b3a6ba65b36596a36083a6536310))).map Grid.toRows)
private def box27719_14_gram3_run0 : Option (Grid 12) := box27719_14_gram3_run0Rows.map Grid.ofRows
private theorem box27719_14_gram3_run0_eq : (box27719_14_gram2_left.bind (run row27719Orientation.signs 11 0x6031613063b9b3a8b3a6ba65b36596a36083a6536310)) = box27719_14_gram3_run0 := by decide +kernel

private theorem box27719_14_gram3_run : box27719_14_gram2_left.bind (run row27719Orientation.signs 11 0x6031613063b9b3a8b3a6ba65b36596a36083a6536310) = box27719_14_gram3_run0 :=
  box27719_14_gram3_run0_eq

def box27719_14_gram3 : Tree 12 := .close 11 0x6031613063b9b3a8b3a6ba65b36596a36083a6536310
private theorem box27719_14_gram3_checked : box27719_14_gram3.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box27719_14_gram3_run (by decide +kernel)

private def box27719_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram2_right.bind (run row27719Orientation.signs 32 0xb186b16586b1863081306130631063b9b3a8a386ba65b365b16560838063a65386b1863081306130631063b9b3a8a386ba65b36560838063a653631063b9b3a8a386ba65b3656083a653631063b96083b310631063b9b365608386b1b061631063b9b3a8ba65b365b16596a36083a65380616310))).map Grid.toRows)
private def box27719_14_gram4_run0 : Option (Grid 12) := box27719_14_gram4_run0Rows.map Grid.ofRows
private theorem box27719_14_gram4_run0_eq : (box27719_14_gram2_right.bind (run row27719Orientation.signs 32 0xb186b16586b1863081306130631063b9b3a8a386ba65b365b16560838063a65386b1863081306130631063b9b3a8a386ba65b36560838063a653631063b9b3a8a386ba65b3656083a653631063b96083b310631063b9b365608386b1b061631063b9b3a8ba65b365b16596a36083a65380616310)) = box27719_14_gram4_run0 := by decide +kernel

private def box27719_14_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram4_run0.bind (run row27719Orientation.signs 26 0xb186b16586b1863081306130631063b9b3a8a386ba65b365b16560838063a65386b1863081306130631063b9b3a8a386ba65b365))).map Grid.toRows)
private def box27719_14_gram4_run32 : Option (Grid 12) := box27719_14_gram4_run32Rows.map Grid.ofRows
private theorem box27719_14_gram4_run32_eq : (box27719_14_gram4_run0.bind (run row27719Orientation.signs 26 0xb186b16586b1863081306130631063b9b3a8a386ba65b365b16560838063a65386b1863081306130631063b9b3a8a386ba65b365)) = box27719_14_gram4_run32 := by decide +kernel

private theorem box27719_14_gram4_run : box27719_14_gram2_right.bind (run row27719Orientation.signs 58 0xb186b16586b1863081306130631063b9b3a8a386ba65b365b16560838063a65386b1863081306130631063b9b3a8a386ba65b36560838063a653631063b9b3a8a386ba65b3656083a653631063b96083b310631063b9b365608386b1b061631063b9b3a8ba65b365b16596a36083a65380616310) = box27719_14_gram4_run32 :=
  run_from_eq row27719Orientation.signs 32 26 0xb186b16586b1863081306130631063b9b3a8a386ba65b365b16560838063a65386b1863081306130631063b9b3a8a386ba65b36560838063a653631063b9b3a8a386ba65b3656083a653631063b96083b310631063b9b365608386b1b061631063b9b3a8ba65b365b16596a36083a65380616310 box27719_14_gram4_run0_eq (box27719_14_gram4_run32_eq)

def box27719_14_gram4 : Tree 12 := .close 58 0xb186b16586b1863081306130631063b9b3a8a386ba65b365b16560838063a65386b1863081306130631063b9b3a8a386ba65b36560838063a653631063b9b3a8a386ba65b3656083a653631063b96083b310631063b9b365608386b1b061631063b9b3a8ba65b365b16596a36083a65380616310
private theorem box27719_14_gram4_checked : box27719_14_gram4.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram2_right = true :=
  Tree.checkToFrom_close_eq box27719_14_gram4_run (by decide +kernel)

def box27719_14_gram2 : Tree 12 := .split 17 0xb062b265a9835263631052b6a386b26560835263ba81631052b6a165608380616310 1 6 (76870494558632) box27719_14_gram3 box27719_14_gram4
private theorem box27719_14_gram2_checked : box27719_14_gram2.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box27719_14_gram2_run box27719_14_gram2_left_eq box27719_14_gram2_right_eq box27719_14_gram3_checked box27719_14_gram4_checked

private def box27719_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram1_right.bind (run row27719Orientation.signs 32 0xb06554b140b150616021213061203210b165b0652160213061203210506160212160435021306120321054b140b1602121306120321064b9216096502130b210321084b9b165b06550616021b4902160213061203210b06550616021213061203210213032102160))).map Grid.toRows)
private def box27719_14_gram5_run0 : Option (Grid 12) := box27719_14_gram5_run0Rows.map Grid.ofRows
private theorem box27719_14_gram5_run0_eq : (box27719_14_gram1_right.bind (run row27719Orientation.signs 32 0xb06554b140b150616021213061203210b165b0652160213061203210506160212160435021306120321054b140b1602121306120321064b9216096502130b210321084b9b165b06550616021b4902160213061203210b06550616021213061203210213032102160)) = box27719_14_gram5_run0 := by decide +kernel

private def box27719_14_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram5_run0.bind (run row27719Orientation.signs 20 0xb06554b140b150616021213061203210b165b0652160213061203210506160212160435021306120))).map Grid.toRows)
private def box27719_14_gram5_run32 : Option (Grid 12) := box27719_14_gram5_run32Rows.map Grid.ofRows
private theorem box27719_14_gram5_run32_eq : (box27719_14_gram5_run0.bind (run row27719Orientation.signs 20 0xb06554b140b150616021213061203210b165b0652160213061203210506160212160435021306120)) = box27719_14_gram5_run32 := by decide +kernel

private theorem box27719_14_gram5_run : box27719_14_gram1_right.bind (run row27719Orientation.signs 52 0xb06554b140b150616021213061203210b165b0652160213061203210506160212160435021306120321054b140b1602121306120321064b9216096502130b210321084b9b165b06550616021b4902160213061203210b06550616021213061203210213032102160) = box27719_14_gram5_run32 :=
  run_from_eq row27719Orientation.signs 32 20 0xb06554b140b150616021213061203210b165b0652160213061203210506160212160435021306120321054b140b1602121306120321064b9216096502130b210321084b9b165b06550616021b4902160213061203210b06550616021213061203210213032102160 box27719_14_gram5_run0_eq (box27719_14_gram5_run32_eq)

private def box27719_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram5_run32 0 0 0 6 (86682944505557) false).map Grid.toRows)
private def box27719_14_gram5_left : Option (Grid 12) := box27719_14_gram5_leftRows.map Grid.ofRows
private theorem box27719_14_gram5_left_eq : splitChild? row27719Orientation.signs box27719_14_gram5_run32 0 0 0 6 (86682944505557) false = box27719_14_gram5_left := by decide +kernel

private def box27719_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram5_run32 0 0 0 6 (86682944505557) true).map Grid.toRows)
private def box27719_14_gram5_right : Option (Grid 12) := box27719_14_gram5_rightRows.map Grid.ofRows
private theorem box27719_14_gram5_right_eq : splitChild? row27719Orientation.signs box27719_14_gram5_run32 0 0 0 6 (86682944505557) true = box27719_14_gram5_right := by decide +kernel

private def box27719_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram5_left.bind (run row27719Orientation.signs 6 0x654164b0b490546061206410))).map Grid.toRows)
private def box27719_14_gram6_run0 : Option (Grid 12) := box27719_14_gram6_run0Rows.map Grid.ofRows
private theorem box27719_14_gram6_run0_eq : (box27719_14_gram5_left.bind (run row27719Orientation.signs 6 0x654164b0b490546061206410)) = box27719_14_gram6_run0 := by decide +kernel

private theorem box27719_14_gram6_run : box27719_14_gram5_left.bind (run row27719Orientation.signs 6 0x654164b0b490546061206410) = box27719_14_gram6_run0 :=
  box27719_14_gram6_run0_eq

def box27719_14_gram6 : Tree 12 := .close 6 0x654164b0b490546061206410
private theorem box27719_14_gram6_checked : box27719_14_gram6.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box27719_14_gram6_run (by decide +kernel)

private def box27719_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram5_right.bind (run row27719Orientation.signs 32 0x604260414231403164b0b490431043b942a7b065b083a463a263a47264b140b142314031b4906420b31063b943b9a3b8b3a842a750b6ba65b165b06596a3b083a463a263a65364b140b150614031632061206410b3104310321063b943b9a3b8b3a850b6ba65b165b06596a3b083a953a65340b150615041b3215321b4902130632061203210a3b8b3a8ba65b165b065a983b263a65354b140b152615061b321213063206120321063b9a3b8b3a8a386ba65b165b0658064ba53a65384b1b261b321965021306320612064103210b261506150412160))).map Grid.toRows)
private def box27719_14_gram7_run0 : Option (Grid 12) := box27719_14_gram7_run0Rows.map Grid.ofRows
private theorem box27719_14_gram7_run0_eq : (box27719_14_gram5_right.bind (run row27719Orientation.signs 32 0x604260414231403164b0b490431043b942a7b065b083a463a263a47264b140b142314031b4906420b31063b943b9a3b8b3a842a750b6ba65b165b06596a3b083a463a263a65364b140b150614031632061206410b3104310321063b943b9a3b8b3a850b6ba65b165b06596a3b083a953a65340b150615041b3215321b4902130632061203210a3b8b3a8ba65b165b065a983b263a65354b140b152615061b321213063206120321063b9a3b8b3a8a386ba65b165b0658064ba53a65384b1b261b321965021306320612064103210b261506150412160)) = box27719_14_gram7_run0 := by decide +kernel

private def box27719_14_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram7_run0.bind (run row27719Orientation.signs 32 0x604260414231403164b0b490431043b942a7b065b083a463a263a47264b140b142314031b4906420b31063b943b9a3b8b3a842a750b6ba65b165b06596a3b083a463a263a65364b140b150614031632061206410b3104310321063b943b9a3b8b3a850b6ba65b165b06596a3b083a953a65340b150615041b3215321b4902130632061203210a3b8b3a8ba65b165b065a983b263a653))).map Grid.toRows)
private def box27719_14_gram7_run32 : Option (Grid 12) := box27719_14_gram7_run32Rows.map Grid.ofRows
private theorem box27719_14_gram7_run32_eq : (box27719_14_gram7_run0.bind (run row27719Orientation.signs 32 0x604260414231403164b0b490431043b942a7b065b083a463a263a47264b140b142314031b4906420b31063b943b9a3b8b3a842a750b6ba65b165b06596a3b083a463a263a65364b140b150614031632061206410b3104310321063b943b9a3b8b3a850b6ba65b165b06596a3b083a953a65340b150615041b3215321b4902130632061203210a3b8b3a8ba65b165b065a983b263a653)) = box27719_14_gram7_run32 := by decide +kernel

private def box27719_14_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram7_run32.bind (run row27719Orientation.signs 32 0x604260414231403164b0b490431043b942a7b065b083a463a263a47264b140b142314031b4906420b31063b943b9a3b8b3a842a750b6ba65b165b06596a3b083a463a263a65364b140b150614031632061206410b310))).map Grid.toRows)
private def box27719_14_gram7_run64 : Option (Grid 12) := box27719_14_gram7_run64Rows.map Grid.ofRows
private theorem box27719_14_gram7_run64_eq : (box27719_14_gram7_run32.bind (run row27719Orientation.signs 32 0x604260414231403164b0b490431043b942a7b065b083a463a263a47264b140b142314031b4906420b31063b943b9a3b8b3a842a750b6ba65b165b06596a3b083a463a263a65364b140b150614031632061206410b310)) = box27719_14_gram7_run64 := by decide +kernel

private def box27719_14_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram7_run64.bind (run row27719Orientation.signs 11 0x604260414231403164b0b490431043b942a7b065b083))).map Grid.toRows)
private def box27719_14_gram7_run96 : Option (Grid 12) := box27719_14_gram7_run96Rows.map Grid.ofRows
private theorem box27719_14_gram7_run96_eq : (box27719_14_gram7_run64.bind (run row27719Orientation.signs 11 0x604260414231403164b0b490431043b942a7b065b083)) = box27719_14_gram7_run96 := by decide +kernel

private theorem box27719_14_gram7_run : box27719_14_gram5_right.bind (run row27719Orientation.signs 107 0x604260414231403164b0b490431043b942a7b065b083a463a263a47264b140b142314031b4906420b31063b943b9a3b8b3a842a750b6ba65b165b06596a3b083a463a263a65364b140b150614031632061206410b3104310321063b943b9a3b8b3a850b6ba65b165b06596a3b083a953a65340b150615041b3215321b4902130632061203210a3b8b3a8ba65b165b065a983b263a65354b140b152615061b321213063206120321063b9a3b8b3a8a386ba65b165b0658064ba53a65384b1b261b321965021306320612064103210b261506150412160) = box27719_14_gram7_run96 :=
  run_from_eq row27719Orientation.signs 32 75 0x604260414231403164b0b490431043b942a7b065b083a463a263a47264b140b142314031b4906420b31063b943b9a3b8b3a842a750b6ba65b165b06596a3b083a463a263a65364b140b150614031632061206410b3104310321063b943b9a3b8b3a850b6ba65b165b06596a3b083a953a65340b150615041b3215321b4902130632061203210a3b8b3a8ba65b165b065a983b263a65354b140b152615061b321213063206120321063b9a3b8b3a8a386ba65b165b0658064ba53a65384b1b261b321965021306320612064103210b261506150412160 box27719_14_gram7_run0_eq (run_from_eq row27719Orientation.signs 32 43 0x604260414231403164b0b490431043b942a7b065b083a463a263a47264b140b142314031b4906420b31063b943b9a3b8b3a842a750b6ba65b165b06596a3b083a463a263a65364b140b150614031632061206410b3104310321063b943b9a3b8b3a850b6ba65b165b06596a3b083a953a65340b150615041b3215321b4902130632061203210a3b8b3a8ba65b165b065a983b263a653 box27719_14_gram7_run32_eq (run_from_eq row27719Orientation.signs 32 11 0x604260414231403164b0b490431043b942a7b065b083a463a263a47264b140b142314031b4906420b31063b943b9a3b8b3a842a750b6ba65b165b06596a3b083a463a263a65364b140b150614031632061206410b310 box27719_14_gram7_run64_eq (box27719_14_gram7_run96_eq)))

def box27719_14_gram7 : Tree 12 := .close 107 0x604260414231403164b0b490431043b942a7b065b083a463a263a47264b140b142314031b4906420b31063b943b9a3b8b3a842a750b6ba65b165b06596a3b083a463a263a65364b140b150614031632061206410b3104310321063b943b9a3b8b3a850b6ba65b165b06596a3b083a953a65340b150615041b3215321b4902130632061203210a3b8b3a8ba65b165b065a983b263a65354b140b152615061b321213063206120321063b9a3b8b3a8a386ba65b165b0658064ba53a65384b1b261b321965021306320612064103210b261506150412160
private theorem box27719_14_gram7_checked : box27719_14_gram7.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram5_right = true :=
  Tree.checkToFrom_close_eq box27719_14_gram7_run (by decide +kernel)

def box27719_14_gram5 : Tree 12 := .split 52 0xb06554b140b150616021213061203210b165b0652160213061203210506160212160435021306120321054b140b1602121306120321064b9216096502130b210321084b9b165b06550616021b4902160213061203210b06550616021213061203210213032102160 0 6 (86682944505557) box27719_14_gram6 box27719_14_gram7
private theorem box27719_14_gram5_checked : box27719_14_gram5.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box27719_14_gram5_run box27719_14_gram5_left_eq box27719_14_gram5_right_eq box27719_14_gram6_checked box27719_14_gram7_checked

def box27719_14_gram1 : Tree 12 := .split 0 0x0 1 6 (121023470286590) box27719_14_gram2 box27719_14_gram5
theorem box27719_14_gram1_checked : box27719_14_gram1.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box27719_14_gram1_run box27719_14_gram1_left_eq box27719_14_gram1_right_eq box27719_14_gram2_checked box27719_14_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
