module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box13.Bounds

/-! # Gram checks for row 27719 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27719_13_gram1_run : box27719_13_gram0_left.bind (run row27719Orientation.signs 0 0x0) = box27719_13_gram0_left :=
  run_from_zero row27719Orientation.signs 0 box27719_13_gram0_left

private def box27719_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram0_left 0 0 1 6 (120321873988820) false).map Grid.toRows)
private def box27719_13_gram1_left : Option (Grid 12) := box27719_13_gram1_leftRows.map Grid.ofRows
private theorem box27719_13_gram1_left_eq : splitChild? row27719Orientation.signs box27719_13_gram0_left 0 0 1 6 (120321873988820) false = box27719_13_gram1_left := by decide +kernel

private def box27719_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram0_left 0 0 1 6 (120321873988820) true).map Grid.toRows)
private def box27719_13_gram1_right : Option (Grid 12) := box27719_13_gram1_rightRows.map Grid.ofRows
private theorem box27719_13_gram1_right_eq : splitChild? row27719Orientation.signs box27719_13_gram0_left 0 0 1 6 (120321873988820) true = box27719_13_gram1_right := by decide +kernel

private def box27719_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram1_left.bind (run row27719Orientation.signs 15 0xb062b265a9835263631052b6a386b26560835263631052b6608380616310))).map Grid.toRows)
private def box27719_13_gram2_run0 : Option (Grid 12) := box27719_13_gram2_run0Rows.map Grid.ofRows
private theorem box27719_13_gram2_run0_eq : (box27719_13_gram1_left.bind (run row27719Orientation.signs 15 0xb062b265a9835263631052b6a386b26560835263631052b6608380616310)) = box27719_13_gram2_run0 := by decide +kernel

private theorem box27719_13_gram2_run : box27719_13_gram1_left.bind (run row27719Orientation.signs 15 0xb062b265a9835263631052b6a386b26560835263631052b6608380616310) = box27719_13_gram2_run0 :=
  box27719_13_gram2_run0_eq

private def box27719_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram2_run0 0 0 1 6 (76002818065444) false).map Grid.toRows)
private def box27719_13_gram2_left : Option (Grid 12) := box27719_13_gram2_leftRows.map Grid.ofRows
private theorem box27719_13_gram2_left_eq : splitChild? row27719Orientation.signs box27719_13_gram2_run0 0 0 1 6 (76002818065444) false = box27719_13_gram2_left := by decide +kernel

private def box27719_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram2_run0 0 0 1 6 (76002818065444) true).map Grid.toRows)
private def box27719_13_gram2_right : Option (Grid 12) := box27719_13_gram2_rightRows.map Grid.ofRows
private theorem box27719_13_gram2_right_eq : splitChild? row27719Orientation.signs box27719_13_gram2_run0 0 0 1 6 (76002818065444) true = box27719_13_gram2_right := by decide +kernel

private def box27719_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram2_left.bind (run row27719Orientation.signs 11 0x6031613063b9b3a8b3a6ba65b36596a3a653ba616310))).map Grid.toRows)
private def box27719_13_gram3_run0 : Option (Grid 12) := box27719_13_gram3_run0Rows.map Grid.ofRows
private theorem box27719_13_gram3_run0_eq : (box27719_13_gram2_left.bind (run row27719Orientation.signs 11 0x6031613063b9b3a8b3a6ba65b36596a3a653ba616310)) = box27719_13_gram3_run0 := by decide +kernel

private theorem box27719_13_gram3_run : box27719_13_gram2_left.bind (run row27719Orientation.signs 11 0x6031613063b9b3a8b3a6ba65b36596a3a653ba616310) = box27719_13_gram3_run0 :=
  box27719_13_gram3_run0_eq

def box27719_13_gram3 : Tree 12 := .close 11 0x6031613063b9b3a8b3a6ba65b36596a3a653ba616310
private theorem box27719_13_gram3_checked : box27719_13_gram3.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box27719_13_gram3_run (by decide +kernel)

private def box27719_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram2_right.bind (run row27719Orientation.signs 32 0xb186b16586b1863081306130631063b9b3a8a386ba65b36560838063a653631063b9b3a8a386ba65b3656083a6539653631063b9b3a8ba656083a653b31086b1ba61b0616310b165a16596a36083a65380616310))).map Grid.toRows)
private def box27719_13_gram4_run0 : Option (Grid 12) := box27719_13_gram4_run0Rows.map Grid.ofRows
private theorem box27719_13_gram4_run0_eq : (box27719_13_gram2_right.bind (run row27719Orientation.signs 32 0xb186b16586b1863081306130631063b9b3a8a386ba65b36560838063a653631063b9b3a8a386ba65b3656083a6539653631063b9b3a8ba656083a653b31086b1ba61b0616310b165a16596a36083a65380616310)) = box27719_13_gram4_run0 := by decide +kernel

private def box27719_13_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram4_run0.bind (run row27719Orientation.signs 10 0xb186b16586b1863081306130631063b9b3a8a386))).map Grid.toRows)
private def box27719_13_gram4_run32 : Option (Grid 12) := box27719_13_gram4_run32Rows.map Grid.ofRows
private theorem box27719_13_gram4_run32_eq : (box27719_13_gram4_run0.bind (run row27719Orientation.signs 10 0xb186b16586b1863081306130631063b9b3a8a386)) = box27719_13_gram4_run32 := by decide +kernel

private theorem box27719_13_gram4_run : box27719_13_gram2_right.bind (run row27719Orientation.signs 42 0xb186b16586b1863081306130631063b9b3a8a386ba65b36560838063a653631063b9b3a8a386ba65b3656083a6539653631063b9b3a8ba656083a653b31086b1ba61b0616310b165a16596a36083a65380616310) = box27719_13_gram4_run32 :=
  run_from_eq row27719Orientation.signs 32 10 0xb186b16586b1863081306130631063b9b3a8a386ba65b36560838063a653631063b9b3a8a386ba65b3656083a6539653631063b9b3a8ba656083a653b31086b1ba61b0616310b165a16596a36083a65380616310 box27719_13_gram4_run0_eq (box27719_13_gram4_run32_eq)

def box27719_13_gram4 : Tree 12 := .close 42 0xb186b16586b1863081306130631063b9b3a8a386ba65b36560838063a653631063b9b3a8a386ba65b3656083a6539653631063b9b3a8ba656083a653b31086b1ba61b0616310b165a16596a36083a65380616310
private theorem box27719_13_gram4_checked : box27719_13_gram4.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram2_right = true :=
  Tree.checkToFrom_close_eq box27719_13_gram4_run (by decide +kernel)

def box27719_13_gram2 : Tree 12 := .split 15 0xb062b265a9835263631052b6a386b26560835263631052b6608380616310 1 6 (76002818065444) box27719_13_gram3 box27719_13_gram4
private theorem box27719_13_gram2_checked : box27719_13_gram2.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box27719_13_gram2_run box27719_13_gram2_left_eq box27719_13_gram2_right_eq box27719_13_gram3_checked box27719_13_gram4_checked

private def box27719_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram1_right.bind (run row27719Orientation.signs 32 0xb06554b140b150615041602121604350213061203210b165b06554b140b1506160212160213061203210b165b06550616021216021306120321060212160213061203210602121602130612032106021216021306120321064b996502130b210321084b9b06550616021b4902160213061203210b06550616021213061203210213032102160))).map Grid.toRows)
private def box27719_13_gram5_run0 : Option (Grid 12) := box27719_13_gram5_run0Rows.map Grid.ofRows
private theorem box27719_13_gram5_run0_eq : (box27719_13_gram1_right.bind (run row27719Orientation.signs 32 0xb06554b140b150615041602121604350213061203210b165b06554b140b1506160212160213061203210b165b06550616021216021306120321060212160213061203210602121602130612032106021216021306120321064b996502130b210321084b9b06550616021b4902160213061203210b06550616021213061203210213032102160)) = box27719_13_gram5_run0 := by decide +kernel

private def box27719_13_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram5_run0.bind (run row27719Orientation.signs 32 0xb06554b140b150615041602121604350213061203210b165b06554b140b1506160212160213061203210b165b065506160212160213061203210602121602130612032106021))).map Grid.toRows)
private def box27719_13_gram5_run32 : Option (Grid 12) := box27719_13_gram5_run32Rows.map Grid.ofRows
private theorem box27719_13_gram5_run32_eq : (box27719_13_gram5_run0.bind (run row27719Orientation.signs 32 0xb06554b140b150615041602121604350213061203210b165b06554b140b1506160212160213061203210b165b065506160212160213061203210602121602130612032106021)) = box27719_13_gram5_run32 := by decide +kernel

private def box27719_13_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram5_run32.bind (run row27719Orientation.signs 3 0xb06554b140b1))).map Grid.toRows)
private def box27719_13_gram5_run64 : Option (Grid 12) := box27719_13_gram5_run64Rows.map Grid.ofRows
private theorem box27719_13_gram5_run64_eq : (box27719_13_gram5_run32.bind (run row27719Orientation.signs 3 0xb06554b140b1)) = box27719_13_gram5_run64 := by decide +kernel

private theorem box27719_13_gram5_run : box27719_13_gram1_right.bind (run row27719Orientation.signs 67 0xb06554b140b150615041602121604350213061203210b165b06554b140b1506160212160213061203210b165b06550616021216021306120321060212160213061203210602121602130612032106021216021306120321064b996502130b210321084b9b06550616021b4902160213061203210b06550616021213061203210213032102160) = box27719_13_gram5_run64 :=
  run_from_eq row27719Orientation.signs 32 35 0xb06554b140b150615041602121604350213061203210b165b06554b140b1506160212160213061203210b165b06550616021216021306120321060212160213061203210602121602130612032106021216021306120321064b996502130b210321084b9b06550616021b4902160213061203210b06550616021213061203210213032102160 box27719_13_gram5_run0_eq (run_from_eq row27719Orientation.signs 32 3 0xb06554b140b150615041602121604350213061203210b165b06554b140b1506160212160213061203210b165b065506160212160213061203210602121602130612032106021 box27719_13_gram5_run32_eq (box27719_13_gram5_run64_eq))

private def box27719_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram5_run64 0 0 0 6 (85826573307853) false).map Grid.toRows)
private def box27719_13_gram5_left : Option (Grid 12) := box27719_13_gram5_leftRows.map Grid.ofRows
private theorem box27719_13_gram5_left_eq : splitChild? row27719Orientation.signs box27719_13_gram5_run64 0 0 0 6 (85826573307853) false = box27719_13_gram5_left := by decide +kernel

private def box27719_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram5_run64 0 0 0 6 (85826573307853) true).map Grid.toRows)
private def box27719_13_gram5_right : Option (Grid 12) := box27719_13_gram5_rightRows.map Grid.ofRows
private theorem box27719_13_gram5_right_eq : splitChild? row27719Orientation.signs box27719_13_gram5_run64 0 0 0 6 (85826573307853) true = box27719_13_gram5_right := by decide +kernel

private def box27719_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram5_left.bind (run row27719Orientation.signs 6 0x654164b0b490546061206410))).map Grid.toRows)
private def box27719_13_gram6_run0 : Option (Grid 12) := box27719_13_gram6_run0Rows.map Grid.ofRows
private theorem box27719_13_gram6_run0_eq : (box27719_13_gram5_left.bind (run row27719Orientation.signs 6 0x654164b0b490546061206410)) = box27719_13_gram6_run0 := by decide +kernel

private theorem box27719_13_gram6_run : box27719_13_gram5_left.bind (run row27719Orientation.signs 6 0x654164b0b490546061206410) = box27719_13_gram6_run0 :=
  box27719_13_gram6_run0_eq

def box27719_13_gram6 : Tree 12 := .close 6 0x654164b0b490546061206410
private theorem box27719_13_gram6_checked : box27719_13_gram6.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box27719_13_gram6_run (by decide +kernel)

private def box27719_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram5_right.bind (run row27719Orientation.signs 32 0x64b0b490b460642042a7b065b083a463a263a472643240b140316320b3104310321063b943b9a3b842a750b6b165b06596a3b083a463a26364b140b1506150414231b321b49021306320612064104310321063b9a3b8b3a8ba65b16596a3a983b083b263a65354b140b1213063206120321063b9a3b8b3a8a386ba65b165b0658064ba53a953a65384b1b3215321965021306320612064103210b261526150612160))).map Grid.toRows)
private def box27719_13_gram7_run0 : Option (Grid 12) := box27719_13_gram7_run0Rows.map Grid.ofRows
private theorem box27719_13_gram7_run0_eq : (box27719_13_gram5_right.bind (run row27719Orientation.signs 32 0x64b0b490b460642042a7b065b083a463a263a472643240b140316320b3104310321063b943b9a3b842a750b6b165b06596a3b083a463a26364b140b1506150414231b321b49021306320612064104310321063b9a3b8b3a8ba65b16596a3a983b083b263a65354b140b1213063206120321063b9a3b8b3a8a386ba65b165b0658064ba53a953a65384b1b3215321965021306320612064103210b261526150612160)) = box27719_13_gram7_run0 := by decide +kernel

private def box27719_13_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram7_run0.bind (run row27719Orientation.signs 32 0x64b0b490b460642042a7b065b083a463a263a472643240b140316320b3104310321063b943b9a3b842a750b6b165b06596a3b083a463a26364b140b1506150414231b321b49021306320612064104310321063b9a3b8b3a8ba65b16596a3a983b083))).map Grid.toRows)
private def box27719_13_gram7_run32 : Option (Grid 12) := box27719_13_gram7_run32Rows.map Grid.ofRows
private theorem box27719_13_gram7_run32_eq : (box27719_13_gram7_run0.bind (run row27719Orientation.signs 32 0x64b0b490b460642042a7b065b083a463a263a472643240b140316320b3104310321063b943b9a3b842a750b6b165b06596a3b083a463a26364b140b1506150414231b321b49021306320612064104310321063b9a3b8b3a8ba65b16596a3a983b083)) = box27719_13_gram7_run32 := by decide +kernel

private def box27719_13_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram7_run32.bind (run row27719Orientation.signs 17 0x64b0b490b460642042a7b065b083a463a263a472643240b140316320b31043103210))).map Grid.toRows)
private def box27719_13_gram7_run64 : Option (Grid 12) := box27719_13_gram7_run64Rows.map Grid.ofRows
private theorem box27719_13_gram7_run64_eq : (box27719_13_gram7_run32.bind (run row27719Orientation.signs 17 0x64b0b490b460642042a7b065b083a463a263a472643240b140316320b31043103210)) = box27719_13_gram7_run64 := by decide +kernel

private theorem box27719_13_gram7_run : box27719_13_gram5_right.bind (run row27719Orientation.signs 81 0x64b0b490b460642042a7b065b083a463a263a472643240b140316320b3104310321063b943b9a3b842a750b6b165b06596a3b083a463a26364b140b1506150414231b321b49021306320612064104310321063b9a3b8b3a8ba65b16596a3a983b083b263a65354b140b1213063206120321063b9a3b8b3a8a386ba65b165b0658064ba53a953a65384b1b3215321965021306320612064103210b261526150612160) = box27719_13_gram7_run64 :=
  run_from_eq row27719Orientation.signs 32 49 0x64b0b490b460642042a7b065b083a463a263a472643240b140316320b3104310321063b943b9a3b842a750b6b165b06596a3b083a463a26364b140b1506150414231b321b49021306320612064104310321063b9a3b8b3a8ba65b16596a3a983b083b263a65354b140b1213063206120321063b9a3b8b3a8a386ba65b165b0658064ba53a953a65384b1b3215321965021306320612064103210b261526150612160 box27719_13_gram7_run0_eq (run_from_eq row27719Orientation.signs 32 17 0x64b0b490b460642042a7b065b083a463a263a472643240b140316320b3104310321063b943b9a3b842a750b6b165b06596a3b083a463a26364b140b1506150414231b321b49021306320612064104310321063b9a3b8b3a8ba65b16596a3a983b083 box27719_13_gram7_run32_eq (box27719_13_gram7_run64_eq))

def box27719_13_gram7 : Tree 12 := .close 81 0x64b0b490b460642042a7b065b083a463a263a472643240b140316320b3104310321063b943b9a3b842a750b6b165b06596a3b083a463a26364b140b1506150414231b321b49021306320612064104310321063b9a3b8b3a8ba65b16596a3a983b083b263a65354b140b1213063206120321063b9a3b8b3a8a386ba65b165b0658064ba53a953a65384b1b3215321965021306320612064103210b261526150612160
private theorem box27719_13_gram7_checked : box27719_13_gram7.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram5_right = true :=
  Tree.checkToFrom_close_eq box27719_13_gram7_run (by decide +kernel)

def box27719_13_gram5 : Tree 12 := .split 67 0xb06554b140b150615041602121604350213061203210b165b06554b140b1506160212160213061203210b165b06550616021216021306120321060212160213061203210602121602130612032106021216021306120321064b996502130b210321084b9b06550616021b4902160213061203210b06550616021213061203210213032102160 0 6 (85826573307853) box27719_13_gram6 box27719_13_gram7
private theorem box27719_13_gram5_checked : box27719_13_gram5.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box27719_13_gram5_run box27719_13_gram5_left_eq box27719_13_gram5_right_eq box27719_13_gram6_checked box27719_13_gram7_checked

def box27719_13_gram1 : Tree 12 := .split 0 0x0 1 6 (120321873988820) box27719_13_gram2 box27719_13_gram5
theorem box27719_13_gram1_checked : box27719_13_gram1.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27719_13_gram1_run box27719_13_gram1_left_eq box27719_13_gram1_right_eq box27719_13_gram2_checked box27719_13_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
