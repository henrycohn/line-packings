module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box06.Bounds

/-! # Gram checks for row 27719 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27719_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram8_left.bind (run row27719Orientation.signs 1 0x5061))).map Grid.toRows)
private def box27719_6_gram9_run0 : Option (Grid 12) := box27719_6_gram9_run0Rows.map Grid.ofRows
private theorem box27719_6_gram9_run0_eq : (box27719_6_gram8_left.bind (run row27719Orientation.signs 1 0x5061)) = box27719_6_gram9_run0 := by decide +kernel

private theorem box27719_6_gram9_run : box27719_6_gram8_left.bind (run row27719Orientation.signs 1 0x5061) = box27719_6_gram9_run0 :=
  box27719_6_gram9_run0_eq

private def box27719_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram9_run0 0 0 0 6 (159796477886776) false).map Grid.toRows)
private def box27719_6_gram9_left : Option (Grid 12) := box27719_6_gram9_leftRows.map Grid.ofRows
private theorem box27719_6_gram9_left_eq : splitChild? row27719Orientation.signs box27719_6_gram9_run0 0 0 0 6 (159796477886776) false = box27719_6_gram9_left := by decide +kernel

private def box27719_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram9_run0 0 0 0 6 (159796477886776) true).map Grid.toRows)
private def box27719_6_gram9_right : Option (Grid 12) := box27719_6_gram9_rightRows.map Grid.ofRows
private theorem box27719_6_gram9_right_eq : splitChild? row27719Orientation.signs box27719_6_gram9_run0 0 0 0 6 (159796477886776) true = box27719_6_gram9_right := by decide +kernel

private def box27719_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram9_left.bind (run row27719Orientation.signs 1 0xb065))).map Grid.toRows)
private def box27719_6_gram10_run0 : Option (Grid 12) := box27719_6_gram10_run0Rows.map Grid.ofRows
private theorem box27719_6_gram10_run0_eq : (box27719_6_gram9_left.bind (run row27719Orientation.signs 1 0xb065)) = box27719_6_gram10_run0 := by decide +kernel

private theorem box27719_6_gram10_run : box27719_6_gram9_left.bind (run row27719Orientation.signs 1 0xb065) = box27719_6_gram10_run0 :=
  box27719_6_gram10_run0_eq

private def box27719_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram10_run0 0 0 1 6 (69984104083915) false).map Grid.toRows)
private def box27719_6_gram10_left : Option (Grid 12) := box27719_6_gram10_leftRows.map Grid.ofRows
private theorem box27719_6_gram10_left_eq : splitChild? row27719Orientation.signs box27719_6_gram10_run0 0 0 1 6 (69984104083915) false = box27719_6_gram10_left := by decide +kernel

private def box27719_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram10_run0 0 0 1 6 (69984104083915) true).map Grid.toRows)
private def box27719_6_gram10_right : Option (Grid 12) := box27719_6_gram10_rightRows.map Grid.ofRows
private theorem box27719_6_gram10_right_eq : splitChild? row27719Orientation.signs box27719_6_gram10_run0 0 0 1 6 (69984104083915) true = box27719_6_gram10_right := by decide +kernel

private def box27719_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram10_left.bind (run row27719Orientation.signs 18 0x648184b9b1a5a98364b242b0b490a386a186ba65a165a653b062ba61b261b06121606310))).map Grid.toRows)
private def box27719_6_gram11_run0 : Option (Grid 12) := box27719_6_gram11_run0Rows.map Grid.ofRows
private theorem box27719_6_gram11_run0_eq : (box27719_6_gram10_left.bind (run row27719Orientation.signs 18 0x648184b9b1a5a98364b242b0b490a386a186ba65a165a653b062ba61b261b06121606310)) = box27719_6_gram11_run0 := by decide +kernel

private theorem box27719_6_gram11_run : box27719_6_gram10_left.bind (run row27719Orientation.signs 18 0x648184b9b1a5a98364b242b0b490a386a186ba65a165a653b062ba61b261b06121606310) = box27719_6_gram11_run0 :=
  box27719_6_gram11_run0_eq

private def box27719_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram11_run0 0 0 0 6 (136507749586643) false).map Grid.toRows)
private def box27719_6_gram11_left : Option (Grid 12) := box27719_6_gram11_leftRows.map Grid.ofRows
private theorem box27719_6_gram11_left_eq : splitChild? row27719Orientation.signs box27719_6_gram11_run0 0 0 0 6 (136507749586643) false = box27719_6_gram11_left := by decide +kernel

private def box27719_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram11_run0 0 0 0 6 (136507749586643) true).map Grid.toRows)
private def box27719_6_gram11_right : Option (Grid 12) := box27719_6_gram11_rightRows.map Grid.ofRows
private theorem box27719_6_gram11_right_eq : splitChild? row27719Orientation.signs box27719_6_gram11_run0 0 0 0 6 (136507749586643) true = box27719_6_gram11_right := by decide +kernel

private def box27719_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram11_left.bind (run row27719Orientation.signs 9 0x1063613063b9b3a8b3a5ba6596a3a6536310))).map Grid.toRows)
private def box27719_6_gram12_run0 : Option (Grid 12) := box27719_6_gram12_run0Rows.map Grid.ofRows
private theorem box27719_6_gram12_run0_eq : (box27719_6_gram11_left.bind (run row27719Orientation.signs 9 0x1063613063b9b3a8b3a5ba6596a3a6536310)) = box27719_6_gram12_run0 := by decide +kernel

private theorem box27719_6_gram12_run : box27719_6_gram11_left.bind (run row27719Orientation.signs 9 0x1063613063b9b3a8b3a5ba6596a3a6536310) = box27719_6_gram12_run0 :=
  box27719_6_gram12_run0_eq

def box27719_6_gram12 : Tree 12 := .close 9 0x1063613063b9b3a8b3a5ba6596a3a6536310
private theorem box27719_6_gram12_checked : box27719_6_gram12.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box27719_6_gram12_run (by decide +kernel)

private def box27719_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram11_right.bind (run row27719Orientation.signs 32 0x431043b9b36540b2b462b062b261b06142b0b490642063b942a7b1a5b36596a3a193a95343b2a490a94063b9a38691a5b36596a3a95340b2a47264b1a94063b942a7a386b365a274a472a49063b942a7b365a27496a3a953a490a94063b942a7a386b36596a3a95340b2a472a49063b942a7a386b36596a3a95391b2a49063b9a386b36596a3a9539253a9b063b9a2b5927496a3a983a051b32142b0b4903210b3a852b6a386ba65a653b062b2615261b061506121606310))).map Grid.toRows)
private def box27719_6_gram13_run0 : Option (Grid 12) := box27719_6_gram13_run0Rows.map Grid.ofRows
private theorem box27719_6_gram13_run0_eq : (box27719_6_gram11_right.bind (run row27719Orientation.signs 32 0x431043b9b36540b2b462b062b261b06142b0b490642063b942a7b1a5b36596a3a193a95343b2a490a94063b9a38691a5b36596a3a95340b2a47264b1a94063b942a7a386b365a274a472a49063b942a7b365a27496a3a953a490a94063b942a7a386b36596a3a95340b2a472a49063b942a7a386b36596a3a95391b2a49063b9a386b36596a3a9539253a9b063b9a2b5927496a3a983a051b32142b0b4903210b3a852b6a386ba65a653b062b2615261b061506121606310)) = box27719_6_gram13_run0 := by decide +kernel

private def box27719_6_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram13_run0.bind (run row27719Orientation.signs 32 0x431043b9b36540b2b462b062b261b06142b0b490642063b942a7b1a5b36596a3a193a95343b2a490a94063b9a38691a5b36596a3a95340b2a47264b1a94063b942a7a386b365a274a472a49063b942a7b365a27496a3a953a490a94063b942a7a386b36596a3a95340b2a472a49063b942a7a386b36596a3))).map Grid.toRows)
private def box27719_6_gram13_run32 : Option (Grid 12) := box27719_6_gram13_run32Rows.map Grid.ofRows
private theorem box27719_6_gram13_run32_eq : (box27719_6_gram13_run0.bind (run row27719Orientation.signs 32 0x431043b9b36540b2b462b062b261b06142b0b490642063b942a7b1a5b36596a3a193a95343b2a490a94063b9a38691a5b36596a3a95340b2a47264b1a94063b942a7a386b365a274a472a49063b942a7b365a27496a3a953a490a94063b942a7a386b36596a3a95340b2a472a49063b942a7a386b36596a3)) = box27719_6_gram13_run32 := by decide +kernel

private def box27719_6_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram13_run32.bind (run row27719Orientation.signs 28 0x431043b9b36540b2b462b062b261b06142b0b490642063b942a7b1a5b36596a3a193a95343b2a490a94063b9a38691a5b36596a3a95340b2))).map Grid.toRows)
private def box27719_6_gram13_run64 : Option (Grid 12) := box27719_6_gram13_run64Rows.map Grid.ofRows
private theorem box27719_6_gram13_run64_eq : (box27719_6_gram13_run32.bind (run row27719Orientation.signs 28 0x431043b9b36540b2b462b062b261b06142b0b490642063b942a7b1a5b36596a3a193a95343b2a490a94063b9a38691a5b36596a3a95340b2)) = box27719_6_gram13_run64 := by decide +kernel

private theorem box27719_6_gram13_run : box27719_6_gram11_right.bind (run row27719Orientation.signs 92 0x431043b9b36540b2b462b062b261b06142b0b490642063b942a7b1a5b36596a3a193a95343b2a490a94063b9a38691a5b36596a3a95340b2a47264b1a94063b942a7a386b365a274a472a49063b942a7b365a27496a3a953a490a94063b942a7a386b36596a3a95340b2a472a49063b942a7a386b36596a3a95391b2a49063b9a386b36596a3a9539253a9b063b9a2b5927496a3a983a051b32142b0b4903210b3a852b6a386ba65a653b062b2615261b061506121606310) = box27719_6_gram13_run64 :=
  run_from_eq row27719Orientation.signs 32 60 0x431043b9b36540b2b462b062b261b06142b0b490642063b942a7b1a5b36596a3a193a95343b2a490a94063b9a38691a5b36596a3a95340b2a47264b1a94063b942a7a386b365a274a472a49063b942a7b365a27496a3a953a490a94063b942a7a386b36596a3a95340b2a472a49063b942a7a386b36596a3a95391b2a49063b9a386b36596a3a9539253a9b063b9a2b5927496a3a983a051b32142b0b4903210b3a852b6a386ba65a653b062b2615261b061506121606310 box27719_6_gram13_run0_eq (run_from_eq row27719Orientation.signs 32 28 0x431043b9b36540b2b462b062b261b06142b0b490642063b942a7b1a5b36596a3a193a95343b2a490a94063b9a38691a5b36596a3a95340b2a47264b1a94063b942a7a386b365a274a472a49063b942a7b365a27496a3a953a490a94063b942a7a386b36596a3a95340b2a472a49063b942a7a386b36596a3 box27719_6_gram13_run32_eq (box27719_6_gram13_run64_eq))

def box27719_6_gram13 : Tree 12 := .close 92 0x431043b9b36540b2b462b062b261b06142b0b490642063b942a7b1a5b36596a3a193a95343b2a490a94063b9a38691a5b36596a3a95340b2a47264b1a94063b942a7a386b365a274a472a49063b942a7b365a27496a3a953a490a94063b942a7a386b36596a3a95340b2a472a49063b942a7a386b36596a3a95391b2a49063b9a386b36596a3a9539253a9b063b9a2b5927496a3a983a051b32142b0b4903210b3a852b6a386ba65a653b062b2615261b061506121606310
private theorem box27719_6_gram13_checked : box27719_6_gram13.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram11_right = true :=
  Tree.checkToFrom_close_eq box27719_6_gram13_run (by decide +kernel)

def box27719_6_gram11 : Tree 12 := .split 18 0x648184b9b1a5a98364b242b0b490a386a186ba65a165a653b062ba61b261b06121606310 0 6 (136507749586643) box27719_6_gram12 box27719_6_gram13
private theorem box27719_6_gram11_checked : box27719_6_gram11.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram10_left = true :=
  Tree.checkToFrom_split_eq box27719_6_gram11_run box27719_6_gram11_left_eq box27719_6_gram11_right_eq box27719_6_gram12_checked box27719_6_gram13_checked

private def box27719_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram10_right.bind (run row27719Orientation.signs 5 0x84b9b490b165b0616451))).map Grid.toRows)
private def box27719_6_gram14_run0 : Option (Grid 12) := box27719_6_gram14_run0Rows.map Grid.ofRows
private theorem box27719_6_gram14_run0_eq : (box27719_6_gram10_right.bind (run row27719Orientation.signs 5 0x84b9b490b165b0616451)) = box27719_6_gram14_run0 := by decide +kernel

private theorem box27719_6_gram14_run : box27719_6_gram10_right.bind (run row27719Orientation.signs 5 0x84b9b490b165b0616451) = box27719_6_gram14_run0 :=
  box27719_6_gram14_run0_eq

private def box27719_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram14_run0 0 0 0 6 (136507749586643) false).map Grid.toRows)
private def box27719_6_gram14_left : Option (Grid 12) := box27719_6_gram14_leftRows.map Grid.ofRows
private theorem box27719_6_gram14_left_eq : splitChild? row27719Orientation.signs box27719_6_gram14_run0 0 0 0 6 (136507749586643) false = box27719_6_gram14_left := by decide +kernel

private def box27719_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram14_run0 0 0 0 6 (136507749586643) true).map Grid.toRows)
private def box27719_6_gram14_right : Option (Grid 12) := box27719_6_gram14_rightRows.map Grid.ofRows
private theorem box27719_6_gram14_right_eq : splitChild? row27719Orientation.signs box27719_6_gram14_run0 0 0 0 6 (136507749586643) true = box27719_6_gram14_right := by decide +kernel

private def box27719_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram14_left.bind (run row27719Orientation.signs 29 0x6153536163515321326021603250613063b953b6b365965363b9b3a8ba6596a3a983ba61321052b6a386a186b3655263a653b261506121606310))).map Grid.toRows)
private def box27719_6_gram15_run0 : Option (Grid 12) := box27719_6_gram15_run0Rows.map Grid.ofRows
private theorem box27719_6_gram15_run0_eq : (box27719_6_gram14_left.bind (run row27719Orientation.signs 29 0x6153536163515321326021603250613063b953b6b365965363b9b3a8ba6596a3a983ba61321052b6a386a186b3655263a653b261506121606310)) = box27719_6_gram15_run0 := by decide +kernel

private theorem box27719_6_gram15_run : box27719_6_gram14_left.bind (run row27719Orientation.signs 29 0x6153536163515321326021603250613063b953b6b365965363b9b3a8ba6596a3a983ba61321052b6a386a186b3655263a653b261506121606310) = box27719_6_gram15_run0 :=
  box27719_6_gram15_run0_eq

def box27719_6_gram15 : Tree 12 := .close 29 0x6153536163515321326021603250613063b953b6b365965363b9b3a8ba6596a3a983ba61321052b6a386a186b3655263a653b261506121606310
private theorem box27719_6_gram15_checked : box27719_6_gram15.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram14_left = true :=
  Tree.checkToFrom_close_eq box27719_6_gram15_run (by decide +kernel)

private def box27719_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram14_right.bind (run row27719Orientation.signs 1 0x84b1))).map Grid.toRows)
private def box27719_6_gram16_run0 : Option (Grid 12) := box27719_6_gram16_run0Rows.map Grid.ofRows
private theorem box27719_6_gram16_run0_eq : (box27719_6_gram14_right.bind (run row27719Orientation.signs 1 0x84b1)) = box27719_6_gram16_run0 := by decide +kernel

private theorem box27719_6_gram16_run : box27719_6_gram14_right.bind (run row27719Orientation.signs 1 0x84b1) = box27719_6_gram16_run0 :=
  box27719_6_gram16_run0_eq

private def box27719_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram16_run0 0 0 1 6 (92715742484436) false).map Grid.toRows)
private def box27719_6_gram16_left : Option (Grid 12) := box27719_6_gram16_leftRows.map Grid.ofRows
private theorem box27719_6_gram16_left_eq : splitChild? row27719Orientation.signs box27719_6_gram16_run0 0 0 1 6 (92715742484436) false = box27719_6_gram16_left := by decide +kernel

private def box27719_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram16_run0 0 0 1 6 (92715742484436) true).map Grid.toRows)
private def box27719_6_gram16_right : Option (Grid 12) := box27719_6_gram16_rightRows.map Grid.ofRows
private theorem box27719_6_gram16_right_eq : splitChild? row27719Orientation.signs box27719_6_gram16_run0 0 0 1 6 (92715742484436) true = box27719_6_gram16_right := by decide +kernel

private def box27719_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram16_left.bind (run row27719Orientation.signs 20 0x42a7a486a2b586b184b164b142b16481b261b490ba65b1655263a65386b1ba615261b06121606310))).map Grid.toRows)
private def box27719_6_gram17_run0 : Option (Grid 12) := box27719_6_gram17_run0Rows.map Grid.ofRows
private theorem box27719_6_gram17_run0_eq : (box27719_6_gram16_left.bind (run row27719Orientation.signs 20 0x42a7a486a2b586b184b164b142b16481b261b490ba65b1655263a65386b1ba615261b06121606310)) = box27719_6_gram17_run0 := by decide +kernel

private theorem box27719_6_gram17_run : box27719_6_gram16_left.bind (run row27719Orientation.signs 20 0x42a7a486a2b586b184b164b142b16481b261b490ba65b1655263a65386b1ba615261b06121606310) = box27719_6_gram17_run0 :=
  box27719_6_gram17_run0_eq

def box27719_6_gram17 : Tree 12 := .close 20 0x42a7a486a2b586b184b164b142b16481b261b490ba65b1655263a65386b1ba615261b06121606310
private theorem box27719_6_gram17_checked : box27719_6_gram17.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram16_left = true :=
  Tree.checkToFrom_close_eq box27719_6_gram17_run (by decide +kernel)

private def box27719_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram16_right.bind (run row27719Orientation.signs 17 0x42a7a48686b184b164b142b16481b261a261b490a186b165a165a653b06121606310))).map Grid.toRows)
private def box27719_6_gram18_run0 : Option (Grid 12) := box27719_6_gram18_run0Rows.map Grid.ofRows
private theorem box27719_6_gram18_run0_eq : (box27719_6_gram16_right.bind (run row27719Orientation.signs 17 0x42a7a48686b184b164b142b16481b261a261b490a186b165a165a653b06121606310)) = box27719_6_gram18_run0 := by decide +kernel

private theorem box27719_6_gram18_run : box27719_6_gram16_right.bind (run row27719Orientation.signs 17 0x42a7a48686b184b164b142b16481b261a261b490a186b165a165a653b06121606310) = box27719_6_gram18_run0 :=
  box27719_6_gram18_run0_eq

def box27719_6_gram18 : Tree 12 := .close 17 0x42a7a48686b184b164b142b16481b261a261b490a186b165a165a653b06121606310
private theorem box27719_6_gram18_checked : box27719_6_gram18.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box27719_6_gram18_run (by decide +kernel)

def box27719_6_gram16 : Tree 12 := .split 1 0x84b1 1 6 (92715742484436) box27719_6_gram17 box27719_6_gram18
private theorem box27719_6_gram16_checked : box27719_6_gram16.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram14_right = true :=
  Tree.checkToFrom_split_eq box27719_6_gram16_run box27719_6_gram16_left_eq box27719_6_gram16_right_eq box27719_6_gram17_checked box27719_6_gram18_checked

def box27719_6_gram14 : Tree 12 := .split 5 0x84b9b490b165b0616451 0 6 (136507749586643) box27719_6_gram15 box27719_6_gram16
private theorem box27719_6_gram14_checked : box27719_6_gram14.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram10_right = true :=
  Tree.checkToFrom_split_eq box27719_6_gram14_run box27719_6_gram14_left_eq box27719_6_gram14_right_eq box27719_6_gram15_checked box27719_6_gram16_checked

def box27719_6_gram10 : Tree 12 := .split 1 0xb065 1 6 (69984104083915) box27719_6_gram11 box27719_6_gram14
private theorem box27719_6_gram10_checked : box27719_6_gram10.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box27719_6_gram10_run box27719_6_gram10_left_eq box27719_6_gram10_right_eq box27719_6_gram11_checked box27719_6_gram14_checked

private theorem box27719_6_gram19_run : box27719_6_gram9_right.bind (run row27719Orientation.signs 0 0x0) = box27719_6_gram9_right :=
  run_from_zero row27719Orientation.signs 0 box27719_6_gram9_right

private def box27719_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram9_right 0 0 1 6 (71115933598324) false).map Grid.toRows)
private def box27719_6_gram19_left : Option (Grid 12) := box27719_6_gram19_leftRows.map Grid.ofRows
private theorem box27719_6_gram19_left_eq : splitChild? row27719Orientation.signs box27719_6_gram9_right 0 0 1 6 (71115933598324) false = box27719_6_gram19_left := by decide +kernel

private def box27719_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram9_right 0 0 1 6 (71115933598324) true).map Grid.toRows)
private def box27719_6_gram19_right : Option (Grid 12) := box27719_6_gram19_rightRows.map Grid.ofRows
private theorem box27719_6_gram19_right_eq : splitChild? row27719Orientation.signs box27719_6_gram9_right 0 0 1 6 (71115933598324) true = box27719_6_gram19_right := by decide +kernel

private def box27719_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram19_left.bind (run row27719Orientation.signs 22 0x602121b0b26121b0b26121b0b26121b0b1a5ba61b261a05121b082b6a186a165b065b261b061506163512160))).map Grid.toRows)
private def box27719_6_gram20_run0 : Option (Grid 12) := box27719_6_gram20_run0Rows.map Grid.ofRows
private theorem box27719_6_gram20_run0_eq : (box27719_6_gram19_left.bind (run row27719Orientation.signs 22 0x602121b0b26121b0b26121b0b26121b0b1a5ba61b261a05121b082b6a186a165b065b261b061506163512160)) = box27719_6_gram20_run0 := by decide +kernel

private theorem box27719_6_gram20_run : box27719_6_gram19_left.bind (run row27719Orientation.signs 22 0x602121b0b26121b0b26121b0b26121b0b1a5ba61b261a05121b082b6a186a165b065b261b061506163512160) = box27719_6_gram20_run0 :=
  box27719_6_gram20_run0_eq

private def box27719_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram20_run0 0 0 0 6 (182516782777020) false).map Grid.toRows)
private def box27719_6_gram20_left : Option (Grid 12) := box27719_6_gram20_leftRows.map Grid.ofRows
private theorem box27719_6_gram20_left_eq : splitChild? row27719Orientation.signs box27719_6_gram20_run0 0 0 0 6 (182516782777020) false = box27719_6_gram20_left := by decide +kernel

private def box27719_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram20_run0 0 0 0 6 (182516782777020) true).map Grid.toRows)
private def box27719_6_gram20_right : Option (Grid 12) := box27719_6_gram20_rightRows.map Grid.ofRows
private theorem box27719_6_gram20_right_eq : splitChild? row27719Orientation.signs box27719_6_gram20_run0 0 0 0 6 (182516782777020) true = box27719_6_gram20_right := by decide +kernel

private theorem box27719_6_gram21_run : box27719_6_gram20_left.bind (run row27719Orientation.signs 0 0x0) = box27719_6_gram20_left :=
  run_from_zero row27719Orientation.signs 0 box27719_6_gram20_left

private def box27719_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram20_left 0 0 1 6 (48950209955007) false).map Grid.toRows)
private def box27719_6_gram21_left : Option (Grid 12) := box27719_6_gram21_leftRows.map Grid.ofRows
private theorem box27719_6_gram21_left_eq : splitChild? row27719Orientation.signs box27719_6_gram20_left 0 0 1 6 (48950209955007) false = box27719_6_gram21_left := by decide +kernel

private def box27719_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram20_left 0 0 1 6 (48950209955007) true).map Grid.toRows)
private def box27719_6_gram21_right : Option (Grid 12) := box27719_6_gram21_rightRows.map Grid.ofRows
private theorem box27719_6_gram21_right_eq : splitChild? row27719Orientation.signs box27719_6_gram20_left 0 0 1 6 (48950209955007) true = box27719_6_gram21_right := by decide +kernel

private def box27719_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram21_left.bind (run row27719Orientation.signs 26 0xb42142b021b0b490b24042a7a2b5ba65b065a653b162b26152616021a4b021b0b490531052b6b065a065a653b261506163512160))).map Grid.toRows)
private def box27719_6_gram22_run0 : Option (Grid 12) := box27719_6_gram22_run0Rows.map Grid.ofRows
private theorem box27719_6_gram22_run0_eq : (box27719_6_gram21_left.bind (run row27719Orientation.signs 26 0xb42142b021b0b490b24042a7a2b5ba65b065a653b162b26152616021a4b021b0b490531052b6b065a065a653b261506163512160)) = box27719_6_gram22_run0 := by decide +kernel

private theorem box27719_6_gram22_run : box27719_6_gram21_left.bind (run row27719Orientation.signs 26 0xb42142b021b0b490b24042a7a2b5ba65b065a653b162b26152616021a4b021b0b490531052b6b065a065a653b261506163512160) = box27719_6_gram22_run0 :=
  box27719_6_gram22_run0_eq

def box27719_6_gram22 : Tree 12 := .close 26 0xb42142b021b0b490b24042a7a2b5ba65b065a653b162b26152616021a4b021b0b490531052b6b065a065a653b261506163512160
private theorem box27719_6_gram22_checked : box27719_6_gram22.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram21_left = true :=
  Tree.checkToFrom_close_eq box27719_6_gram22_run (by decide +kernel)

private def box27719_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram21_right.bind (run row27719Orientation.signs 23 0x42a7a28382b142b1b261a4903210a953a9b021b0b490a386a98386b1ba61b261b061a051a386a186b16521606310))).map Grid.toRows)
private def box27719_6_gram23_run0 : Option (Grid 12) := box27719_6_gram23_run0Rows.map Grid.ofRows
private theorem box27719_6_gram23_run0_eq : (box27719_6_gram21_right.bind (run row27719Orientation.signs 23 0x42a7a28382b142b1b261a4903210a953a9b021b0b490a386a98386b1ba61b261b061a051a386a186b16521606310)) = box27719_6_gram23_run0 := by decide +kernel

private theorem box27719_6_gram23_run : box27719_6_gram21_right.bind (run row27719Orientation.signs 23 0x42a7a28382b142b1b261a4903210a953a9b021b0b490a386a98386b1ba61b261b061a051a386a186b16521606310) = box27719_6_gram23_run0 :=
  box27719_6_gram23_run0_eq

def box27719_6_gram23 : Tree 12 := .close 23 0x42a7a28382b142b1b261a4903210a953a9b021b0b490a386a98386b1ba61b261b061a051a386a186b16521606310
private theorem box27719_6_gram23_checked : box27719_6_gram23.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram21_right = true :=
  Tree.checkToFrom_close_eq box27719_6_gram23_run (by decide +kernel)

def box27719_6_gram21 : Tree 12 := .split 0 0x0 1 6 (48950209955007) box27719_6_gram22 box27719_6_gram23
private theorem box27719_6_gram21_checked : box27719_6_gram21.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram20_left = true :=
  Tree.checkToFrom_split_eq box27719_6_gram21_run box27719_6_gram21_left_eq box27719_6_gram21_right_eq box27719_6_gram22_checked box27719_6_gram23_checked

private def box27719_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram20_right.bind (run row27719Orientation.signs 32 0xa76373b273828762b742764264b182b142b1b26182613261b321632121b0b4906310321042a7a386a2638163b75286b140b1b26152613261b06163216021a4b021b0b490b41063103210a386b165b0658163b261b061506160212160612064106310))).map Grid.toRows)
private def box27719_6_gram24_run0 : Option (Grid 12) := box27719_6_gram24_run0Rows.map Grid.ofRows
private theorem box27719_6_gram24_run0_eq : (box27719_6_gram20_right.bind (run row27719Orientation.signs 32 0xa76373b273828762b742764264b182b142b1b26182613261b321632121b0b4906310321042a7a386a2638163b75286b140b1b26152613261b06163216021a4b021b0b490b41063103210a386b165b0658163b261b061506160212160612064106310)) = box27719_6_gram24_run0 := by decide +kernel

private def box27719_6_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram24_run0.bind (run row27719Orientation.signs 17 0xa76373b273828762b742764264b182b142b1b26182613261b321632121b0b4906310))).map Grid.toRows)
private def box27719_6_gram24_run32 : Option (Grid 12) := box27719_6_gram24_run32Rows.map Grid.ofRows
private theorem box27719_6_gram24_run32_eq : (box27719_6_gram24_run0.bind (run row27719Orientation.signs 17 0xa76373b273828762b742764264b182b142b1b26182613261b321632121b0b4906310)) = box27719_6_gram24_run32 := by decide +kernel

private theorem box27719_6_gram24_run : box27719_6_gram20_right.bind (run row27719Orientation.signs 49 0xa76373b273828762b742764264b182b142b1b26182613261b321632121b0b4906310321042a7a386a2638163b75286b140b1b26152613261b06163216021a4b021b0b490b41063103210a386b165b0658163b261b061506160212160612064106310) = box27719_6_gram24_run32 :=
  run_from_eq row27719Orientation.signs 32 17 0xa76373b273828762b742764264b182b142b1b26182613261b321632121b0b4906310321042a7a386a2638163b75286b140b1b26152613261b06163216021a4b021b0b490b41063103210a386b165b0658163b261b061506160212160612064106310 box27719_6_gram24_run0_eq (box27719_6_gram24_run32_eq)

def box27719_6_gram24 : Tree 12 := .close 49 0xa76373b273828762b742764264b182b142b1b26182613261b321632121b0b4906310321042a7a386a2638163b75286b140b1b26152613261b06163216021a4b021b0b490b41063103210a386b165b0658163b261b061506160212160612064106310
private theorem box27719_6_gram24_checked : box27719_6_gram24.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram20_right = true :=
  Tree.checkToFrom_close_eq box27719_6_gram24_run (by decide +kernel)

def box27719_6_gram20 : Tree 12 := .split 22 0x602121b0b26121b0b26121b0b26121b0b1a5ba61b261a05121b082b6a186a165b065b261b061506163512160 0 6 (182516782777020) box27719_6_gram21 box27719_6_gram24
private theorem box27719_6_gram20_checked : box27719_6_gram20.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram19_left = true :=
  Tree.checkToFrom_split_eq box27719_6_gram20_run box27719_6_gram20_left_eq box27719_6_gram20_right_eq box27719_6_gram21_checked box27719_6_gram24_checked

private def box27719_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram19_right.bind (run row27719Orientation.signs 4 0xb165b06550616451))).map Grid.toRows)
private def box27719_6_gram25_run0 : Option (Grid 12) := box27719_6_gram25_run0Rows.map Grid.ofRows
private theorem box27719_6_gram25_run0_eq : (box27719_6_gram19_right.bind (run row27719Orientation.signs 4 0xb165b06550616451)) = box27719_6_gram25_run0 := by decide +kernel

private theorem box27719_6_gram25_run : box27719_6_gram19_right.bind (run row27719Orientation.signs 4 0xb165b06550616451) = box27719_6_gram25_run0 :=
  box27719_6_gram25_run0_eq

private def box27719_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram25_run0 0 0 0 6 (183085206186909) false).map Grid.toRows)
private def box27719_6_gram25_left : Option (Grid 12) := box27719_6_gram25_leftRows.map Grid.ofRows
private theorem box27719_6_gram25_left_eq : splitChild? row27719Orientation.signs box27719_6_gram25_run0 0 0 0 6 (183085206186909) false = box27719_6_gram25_left := by decide +kernel

private def box27719_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram25_run0 0 0 0 6 (183085206186909) true).map Grid.toRows)
private def box27719_6_gram25_right : Option (Grid 12) := box27719_6_gram25_rightRows.map Grid.ofRows
private theorem box27719_6_gram25_right_eq : splitChild? row27719Orientation.signs box27719_6_gram25_run0 0 0 0 6 (183085206186909) true = box27719_6_gram25_right := by decide +kernel

private def box27719_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram25_left.bind (run row27719Orientation.signs 8 0x648184b964b242b0b490b261b0612160))).map Grid.toRows)
private def box27719_6_gram26_run0 : Option (Grid 12) := box27719_6_gram26_run0Rows.map Grid.ofRows
private theorem box27719_6_gram26_run0_eq : (box27719_6_gram25_left.bind (run row27719Orientation.signs 8 0x648184b964b242b0b490b261b0612160)) = box27719_6_gram26_run0 := by decide +kernel

private theorem box27719_6_gram26_run : box27719_6_gram25_left.bind (run row27719Orientation.signs 8 0x648184b964b242b0b490b261b0612160) = box27719_6_gram26_run0 :=
  box27719_6_gram26_run0_eq

private def box27719_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram26_run0 0 0 1 6 (93281657241641) false).map Grid.toRows)
private def box27719_6_gram26_left : Option (Grid 12) := box27719_6_gram26_leftRows.map Grid.ofRows
private theorem box27719_6_gram26_left_eq : splitChild? row27719Orientation.signs box27719_6_gram26_run0 0 0 1 6 (93281657241641) false = box27719_6_gram26_left := by decide +kernel

private def box27719_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram26_run0 0 0 1 6 (93281657241641) true).map Grid.toRows)
private def box27719_6_gram26_right : Option (Grid 12) := box27719_6_gram26_rightRows.map Grid.ofRows
private theorem box27719_6_gram26_right_eq : splitChild? row27719Orientation.signs box27719_6_gram26_run0 0 0 1 6 (93281657241641) true = box27719_6_gram26_right := by decide +kernel

private def box27719_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram26_left.bind (run row27719Orientation.signs 21 0xb09440b2b42121b042a7a486a2b586b184b164b142b1ba61b261526121b0b490a186b16586b1b261b061))).map Grid.toRows)
private def box27719_6_gram27_run0 : Option (Grid 12) := box27719_6_gram27_run0Rows.map Grid.ofRows
private theorem box27719_6_gram27_run0_eq : (box27719_6_gram26_left.bind (run row27719Orientation.signs 21 0xb09440b2b42121b042a7a486a2b586b184b164b142b1ba61b261526121b0b490a186b16586b1b261b061)) = box27719_6_gram27_run0 := by decide +kernel

private theorem box27719_6_gram27_run : box27719_6_gram26_left.bind (run row27719Orientation.signs 21 0xb09440b2b42121b042a7a486a2b586b184b164b142b1ba61b261526121b0b490a186b16586b1b261b061) = box27719_6_gram27_run0 :=
  box27719_6_gram27_run0_eq

def box27719_6_gram27 : Tree 12 := .close 21 0xb09440b2b42121b042a7a486a2b586b184b164b142b1ba61b261526121b0b490a186b16586b1b261b061
private theorem box27719_6_gram27_checked : box27719_6_gram27.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram26_left = true :=
  Tree.checkToFrom_close_eq box27719_6_gram27_run (by decide +kernel)

private def box27719_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram26_right.bind (run row27719Orientation.signs 14 0x42a7a486a26386b184b164b142b1b4903210a386b165b06121606310))).map Grid.toRows)
private def box27719_6_gram28_run0 : Option (Grid 12) := box27719_6_gram28_run0Rows.map Grid.ofRows
private theorem box27719_6_gram28_run0_eq : (box27719_6_gram26_right.bind (run row27719Orientation.signs 14 0x42a7a486a26386b184b164b142b1b4903210a386b165b06121606310)) = box27719_6_gram28_run0 := by decide +kernel

private theorem box27719_6_gram28_run : box27719_6_gram26_right.bind (run row27719Orientation.signs 14 0x42a7a486a26386b184b164b142b1b4903210a386b165b06121606310) = box27719_6_gram28_run0 :=
  box27719_6_gram28_run0_eq

def box27719_6_gram28 : Tree 12 := .close 14 0x42a7a486a26386b184b164b142b1b4903210a386b165b06121606310
private theorem box27719_6_gram28_checked : box27719_6_gram28.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram26_right = true :=
  Tree.checkToFrom_close_eq box27719_6_gram28_run (by decide +kernel)

def box27719_6_gram26 : Tree 12 := .split 8 0x648184b964b242b0b490b261b0612160 1 6 (93281657241641) box27719_6_gram27 box27719_6_gram28
private theorem box27719_6_gram26_checked : box27719_6_gram26.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram25_left = true :=
  Tree.checkToFrom_split_eq box27719_6_gram26_run box27719_6_gram26_left_eq box27719_6_gram26_right_eq box27719_6_gram27_checked box27719_6_gram28_checked

private theorem box27719_6_gram29_run : box27719_6_gram25_right.bind (run row27719Orientation.signs 0 0x0) = box27719_6_gram25_right :=
  run_from_zero row27719Orientation.signs 0 box27719_6_gram25_right

private def box27719_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram25_right 0 0 1 6 (93281657241641) false).map Grid.toRows)
private def box27719_6_gram29_left : Option (Grid 12) := box27719_6_gram29_leftRows.map Grid.ofRows
private theorem box27719_6_gram29_left_eq : splitChild? row27719Orientation.signs box27719_6_gram25_right 0 0 1 6 (93281657241641) false = box27719_6_gram29_left := by decide +kernel

private def box27719_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram25_right 0 0 1 6 (93281657241641) true).map Grid.toRows)
private def box27719_6_gram29_right : Option (Grid 12) := box27719_6_gram29_rightRows.map Grid.ofRows
private theorem box27719_6_gram29_right_eq : splitChild? row27719Orientation.signs box27719_6_gram25_right 0 0 1 6 (93281657241641) true = box27719_6_gram29_right := by decide +kernel

private def box27719_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram29_left.bind (run row27719Orientation.signs 32 0xb42142a7a486a26386b184b142b16321321084b9816386b164b16431632121b0b490321043b9a386b493816386b143b1b261b061b32121b03210b165b2613261b06121606310))).map Grid.toRows)
private def box27719_6_gram30_run0 : Option (Grid 12) := box27719_6_gram30_run0Rows.map Grid.ofRows
private theorem box27719_6_gram30_run0_eq : (box27719_6_gram29_left.bind (run row27719Orientation.signs 32 0xb42142a7a486a26386b184b142b16321321084b9816386b164b16431632121b0b490321043b9a386b493816386b143b1b261b061b32121b03210b165b2613261b06121606310)) = box27719_6_gram30_run0 := by decide +kernel

private def box27719_6_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram30_run0.bind (run row27719Orientation.signs 3 0xb42142a7a486))).map Grid.toRows)
private def box27719_6_gram30_run32 : Option (Grid 12) := box27719_6_gram30_run32Rows.map Grid.ofRows
private theorem box27719_6_gram30_run32_eq : (box27719_6_gram30_run0.bind (run row27719Orientation.signs 3 0xb42142a7a486)) = box27719_6_gram30_run32 := by decide +kernel

private theorem box27719_6_gram30_run : box27719_6_gram29_left.bind (run row27719Orientation.signs 35 0xb42142a7a486a26386b184b142b16321321084b9816386b164b16431632121b0b490321043b9a386b493816386b143b1b261b061b32121b03210b165b2613261b06121606310) = box27719_6_gram30_run32 :=
  run_from_eq row27719Orientation.signs 32 3 0xb42142a7a486a26386b184b142b16321321084b9816386b164b16431632121b0b490321043b9a386b493816386b143b1b261b061b32121b03210b165b2613261b06121606310 box27719_6_gram30_run0_eq (box27719_6_gram30_run32_eq)

def box27719_6_gram30 : Tree 12 := .close 35 0xb42142a7a486a26386b184b142b16321321084b9816386b164b16431632121b0b490321043b9a386b493816386b143b1b261b061b32121b03210b165b2613261b06121606310
private theorem box27719_6_gram30_checked : box27719_6_gram30.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram29_left = true :=
  Tree.checkToFrom_close_eq box27719_6_gram30_run (by decide +kernel)

private def box27719_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram29_right.bind (run row27719Orientation.signs 20 0x42a7a486a26386b184b164b142b1321084b9645121b0b490b261b0615490a386b165506121606310))).map Grid.toRows)
private def box27719_6_gram31_run0 : Option (Grid 12) := box27719_6_gram31_run0Rows.map Grid.ofRows
private theorem box27719_6_gram31_run0_eq : (box27719_6_gram29_right.bind (run row27719Orientation.signs 20 0x42a7a486a26386b184b164b142b1321084b9645121b0b490b261b0615490a386b165506121606310)) = box27719_6_gram31_run0 := by decide +kernel

private theorem box27719_6_gram31_run : box27719_6_gram29_right.bind (run row27719Orientation.signs 20 0x42a7a486a26386b184b164b142b1321084b9645121b0b490b261b0615490a386b165506121606310) = box27719_6_gram31_run0 :=
  box27719_6_gram31_run0_eq

def box27719_6_gram31 : Tree 12 := .close 20 0x42a7a486a26386b184b164b142b1321084b9645121b0b490b261b0615490a386b165506121606310
private theorem box27719_6_gram31_checked : box27719_6_gram31.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram29_right = true :=
  Tree.checkToFrom_close_eq box27719_6_gram31_run (by decide +kernel)

def box27719_6_gram29 : Tree 12 := .split 0 0x0 1 6 (93281657241641) box27719_6_gram30 box27719_6_gram31
private theorem box27719_6_gram29_checked : box27719_6_gram29.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram25_right = true :=
  Tree.checkToFrom_split_eq box27719_6_gram29_run box27719_6_gram29_left_eq box27719_6_gram29_right_eq box27719_6_gram30_checked box27719_6_gram31_checked

def box27719_6_gram25 : Tree 12 := .split 4 0xb165b06550616451 0 6 (183085206186909) box27719_6_gram26 box27719_6_gram29
private theorem box27719_6_gram25_checked : box27719_6_gram25.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram19_right = true :=
  Tree.checkToFrom_split_eq box27719_6_gram25_run box27719_6_gram25_left_eq box27719_6_gram25_right_eq box27719_6_gram26_checked box27719_6_gram29_checked

def box27719_6_gram19 : Tree 12 := .split 0 0x0 1 6 (71115933598324) box27719_6_gram20 box27719_6_gram25
private theorem box27719_6_gram19_checked : box27719_6_gram19.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box27719_6_gram19_run box27719_6_gram19_left_eq box27719_6_gram19_right_eq box27719_6_gram20_checked box27719_6_gram25_checked

def box27719_6_gram9 : Tree 12 := .split 1 0x5061 0 6 (159796477886776) box27719_6_gram10 box27719_6_gram19
theorem box27719_6_gram9_checked : box27719_6_gram9.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box27719_6_gram9_run box27719_6_gram9_left_eq box27719_6_gram9_right_eq box27719_6_gram10_checked box27719_6_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
