module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box07.Bounds

/-! # Gram checks for row 27719 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27719_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram8_left.bind (run row27719Orientation.signs 1 0x5061))).map Grid.toRows)
private def box27719_7_gram9_run0 : Option (Grid 12) := box27719_7_gram9_run0Rows.map Grid.ofRows
private theorem box27719_7_gram9_run0_eq : (box27719_7_gram8_left.bind (run row27719Orientation.signs 1 0x5061)) = box27719_7_gram9_run0 := by decide +kernel

private theorem box27719_7_gram9_run : box27719_7_gram8_left.bind (run row27719Orientation.signs 1 0x5061) = box27719_7_gram9_run0 :=
  box27719_7_gram9_run0_eq

private def box27719_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram9_run0 0 0 0 6 (160344178163677) false).map Grid.toRows)
private def box27719_7_gram9_left : Option (Grid 12) := box27719_7_gram9_leftRows.map Grid.ofRows
private theorem box27719_7_gram9_left_eq : splitChild? row27719Orientation.signs box27719_7_gram9_run0 0 0 0 6 (160344178163677) false = box27719_7_gram9_left := by decide +kernel

private def box27719_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram9_run0 0 0 0 6 (160344178163677) true).map Grid.toRows)
private def box27719_7_gram9_right : Option (Grid 12) := box27719_7_gram9_rightRows.map Grid.ofRows
private theorem box27719_7_gram9_right_eq : splitChild? row27719Orientation.signs box27719_7_gram9_run0 0 0 0 6 (160344178163677) true = box27719_7_gram9_right := by decide +kernel

private def box27719_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram9_left.bind (run row27719Orientation.signs 1 0xb065))).map Grid.toRows)
private def box27719_7_gram10_run0 : Option (Grid 12) := box27719_7_gram10_run0Rows.map Grid.ofRows
private theorem box27719_7_gram10_run0_eq : (box27719_7_gram9_left.bind (run row27719Orientation.signs 1 0xb065)) = box27719_7_gram10_run0 := by decide +kernel

private theorem box27719_7_gram10_run : box27719_7_gram9_left.bind (run row27719Orientation.signs 1 0xb065) = box27719_7_gram10_run0 :=
  box27719_7_gram10_run0_eq

private def box27719_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram10_run0 0 0 1 6 (70838004121503) false).map Grid.toRows)
private def box27719_7_gram10_left : Option (Grid 12) := box27719_7_gram10_leftRows.map Grid.ofRows
private theorem box27719_7_gram10_left_eq : splitChild? row27719Orientation.signs box27719_7_gram10_run0 0 0 1 6 (70838004121503) false = box27719_7_gram10_left := by decide +kernel

private def box27719_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram10_run0 0 0 1 6 (70838004121503) true).map Grid.toRows)
private def box27719_7_gram10_right : Option (Grid 12) := box27719_7_gram10_rightRows.map Grid.ofRows
private theorem box27719_7_gram10_right_eq : splitChild? row27719Orientation.signs box27719_7_gram10_run0 0 0 1 6 (70838004121503) true = box27719_7_gram10_right := by decide +kernel

private def box27719_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram10_left.bind (run row27719Orientation.signs 9 0xb1a5a983a386a186ba65a165a653ba616310))).map Grid.toRows)
private def box27719_7_gram11_run0 : Option (Grid 12) := box27719_7_gram11_run0Rows.map Grid.ofRows
private theorem box27719_7_gram11_run0_eq : (box27719_7_gram10_left.bind (run row27719Orientation.signs 9 0xb1a5a983a386a186ba65a165a653ba616310)) = box27719_7_gram11_run0 := by decide +kernel

private theorem box27719_7_gram11_run : box27719_7_gram10_left.bind (run row27719Orientation.signs 9 0xb1a5a983a386a186ba65a165a653ba616310) = box27719_7_gram11_run0 :=
  box27719_7_gram11_run0_eq

private def box27719_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram11_run0 0 0 0 6 (137144582048527) false).map Grid.toRows)
private def box27719_7_gram11_left : Option (Grid 12) := box27719_7_gram11_leftRows.map Grid.ofRows
private theorem box27719_7_gram11_left_eq : splitChild? row27719Orientation.signs box27719_7_gram11_run0 0 0 0 6 (137144582048527) false = box27719_7_gram11_left := by decide +kernel

private def box27719_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram11_run0 0 0 0 6 (137144582048527) true).map Grid.toRows)
private def box27719_7_gram11_right : Option (Grid 12) := box27719_7_gram11_rightRows.map Grid.ofRows
private theorem box27719_7_gram11_right_eq : splitChild? row27719Orientation.signs box27719_7_gram11_run0 0 0 0 6 (137144582048527) true = box27719_7_gram11_right := by decide +kernel

private def box27719_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram11_left.bind (run row27719Orientation.signs 13 0x631063b9b3a8a386b365613063b9b3a8b3a5ba6596a3a6536310))).map Grid.toRows)
private def box27719_7_gram12_run0 : Option (Grid 12) := box27719_7_gram12_run0Rows.map Grid.ofRows
private theorem box27719_7_gram12_run0_eq : (box27719_7_gram11_left.bind (run row27719Orientation.signs 13 0x631063b9b3a8a386b365613063b9b3a8b3a5ba6596a3a6536310)) = box27719_7_gram12_run0 := by decide +kernel

private theorem box27719_7_gram12_run : box27719_7_gram11_left.bind (run row27719Orientation.signs 13 0x631063b9b3a8a386b365613063b9b3a8b3a5ba6596a3a6536310) = box27719_7_gram12_run0 :=
  box27719_7_gram12_run0_eq

def box27719_7_gram12 : Tree 12 := .close 13 0x631063b9b3a8a386b365613063b9b3a8b3a5ba6596a3a6536310
private theorem box27719_7_gram12_checked : box27719_7_gram12.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box27719_7_gram12_run (by decide +kernel)

private def box27719_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram11_right.bind (run row27719Orientation.signs 32 0xa953a472a386a274a472a49063b942a7b365a274a953a490a94063b9a386b365a9539653a47263b942a7a386b36563b996a3a490a940a953a47242a7a386a49063b996a3a953a386a9b063b9a2b596a3a983a051b32142b0b4903210b3a852b6a386ba65a653b062b2615261b061506121606310))).map Grid.toRows)
private def box27719_7_gram13_run0 : Option (Grid 12) := box27719_7_gram13_run0Rows.map Grid.ofRows
private theorem box27719_7_gram13_run0_eq : (box27719_7_gram11_right.bind (run row27719Orientation.signs 32 0xa953a472a386a274a472a49063b942a7b365a274a953a490a94063b9a386b365a9539653a47263b942a7a386b36563b996a3a490a940a953a47242a7a386a49063b996a3a953a386a9b063b9a2b596a3a983a051b32142b0b4903210b3a852b6a386ba65a653b062b2615261b061506121606310)) = box27719_7_gram13_run0 := by decide +kernel

private def box27719_7_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram13_run0.bind (run row27719Orientation.signs 26 0xa953a472a386a274a472a49063b942a7b365a274a953a490a94063b9a386b365a9539653a47263b942a7a386b36563b996a3a490))).map Grid.toRows)
private def box27719_7_gram13_run32 : Option (Grid 12) := box27719_7_gram13_run32Rows.map Grid.ofRows
private theorem box27719_7_gram13_run32_eq : (box27719_7_gram13_run0.bind (run row27719Orientation.signs 26 0xa953a472a386a274a472a49063b942a7b365a274a953a490a94063b9a386b365a9539653a47263b942a7a386b36563b996a3a490)) = box27719_7_gram13_run32 := by decide +kernel

private theorem box27719_7_gram13_run : box27719_7_gram11_right.bind (run row27719Orientation.signs 58 0xa953a472a386a274a472a49063b942a7b365a274a953a490a94063b9a386b365a9539653a47263b942a7a386b36563b996a3a490a940a953a47242a7a386a49063b996a3a953a386a9b063b9a2b596a3a983a051b32142b0b4903210b3a852b6a386ba65a653b062b2615261b061506121606310) = box27719_7_gram13_run32 :=
  run_from_eq row27719Orientation.signs 32 26 0xa953a472a386a274a472a49063b942a7b365a274a953a490a94063b9a386b365a9539653a47263b942a7a386b36563b996a3a490a940a953a47242a7a386a49063b996a3a953a386a9b063b9a2b596a3a983a051b32142b0b4903210b3a852b6a386ba65a653b062b2615261b061506121606310 box27719_7_gram13_run0_eq (box27719_7_gram13_run32_eq)

private def box27719_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram13_run32 0 0 1 6 (48187109742757) false).map Grid.toRows)
private def box27719_7_gram13_left : Option (Grid 12) := box27719_7_gram13_leftRows.map Grid.ofRows
private theorem box27719_7_gram13_left_eq : splitChild? row27719Orientation.signs box27719_7_gram13_run32 0 0 1 6 (48187109742757) false = box27719_7_gram13_left := by decide +kernel

private def box27719_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram13_run32 0 0 1 6 (48187109742757) true).map Grid.toRows)
private def box27719_7_gram13_right : Option (Grid 12) := box27719_7_gram13_rightRows.map Grid.ofRows
private theorem box27719_7_gram13_right_eq : splitChild? row27719Orientation.signs box27719_7_gram13_run32 0 0 1 6 (48187109742757) true = box27719_7_gram13_right := by decide +kernel

private def box27719_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram13_left.bind (run row27719Orientation.signs 21 0x42a7a2b5ba65a653526142b0b490a490a940531052b6a065a08340b2b062b261b0618061506121606310))).map Grid.toRows)
private def box27719_7_gram14_run0 : Option (Grid 12) := box27719_7_gram14_run0Rows.map Grid.ofRows
private theorem box27719_7_gram14_run0_eq : (box27719_7_gram13_left.bind (run row27719Orientation.signs 21 0x42a7a2b5ba65a653526142b0b490a490a940531052b6a065a08340b2b062b261b0618061506121606310)) = box27719_7_gram14_run0 := by decide +kernel

private theorem box27719_7_gram14_run : box27719_7_gram13_left.bind (run row27719Orientation.signs 21 0x42a7a2b5ba65a653526142b0b490a490a940531052b6a065a08340b2b062b261b0618061506121606310) = box27719_7_gram14_run0 :=
  box27719_7_gram14_run0_eq

def box27719_7_gram14 : Tree 12 := .close 21 0x42a7a2b5ba65a653526142b0b490a490a940531052b6a065a08340b2b062b261b0618061506121606310
private theorem box27719_7_gram14_checked : box27719_7_gram14.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box27719_7_gram14_run (by decide +kernel)

private def box27719_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram13_right.bind (run row27719Orientation.signs 27 0x431043b943b240b2b361b261b061b42142b0b49063b9b3a842a7a2b5ba65b365b16596a3a653b062b2615261b061a4902160a9406310))).map Grid.toRows)
private def box27719_7_gram15_run0 : Option (Grid 12) := box27719_7_gram15_run0Rows.map Grid.ofRows
private theorem box27719_7_gram15_run0_eq : (box27719_7_gram13_right.bind (run row27719Orientation.signs 27 0x431043b943b240b2b361b261b061b42142b0b49063b9b3a842a7a2b5ba65b365b16596a3a653b062b2615261b061a4902160a9406310)) = box27719_7_gram15_run0 := by decide +kernel

private theorem box27719_7_gram15_run : box27719_7_gram13_right.bind (run row27719Orientation.signs 27 0x431043b943b240b2b361b261b061b42142b0b49063b9b3a842a7a2b5ba65b365b16596a3a653b062b2615261b061a4902160a9406310) = box27719_7_gram15_run0 :=
  box27719_7_gram15_run0_eq

def box27719_7_gram15 : Tree 12 := .close 27 0x431043b943b240b2b361b261b061b42142b0b49063b9b3a842a7a2b5ba65b365b16596a3a653b062b2615261b061a4902160a9406310
private theorem box27719_7_gram15_checked : box27719_7_gram15.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box27719_7_gram15_run (by decide +kernel)

def box27719_7_gram13 : Tree 12 := .split 58 0xa953a472a386a274a472a49063b942a7b365a274a953a490a94063b9a386b365a9539653a47263b942a7a386b36563b996a3a490a940a953a47242a7a386a49063b996a3a953a386a9b063b9a2b596a3a983a051b32142b0b4903210b3a852b6a386ba65a653b062b2615261b061506121606310 1 6 (48187109742757) box27719_7_gram14 box27719_7_gram15
private theorem box27719_7_gram13_checked : box27719_7_gram13.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram11_right = true :=
  Tree.checkToFrom_split_eq box27719_7_gram13_run box27719_7_gram13_left_eq box27719_7_gram13_right_eq box27719_7_gram14_checked box27719_7_gram15_checked

def box27719_7_gram11 : Tree 12 := .split 9 0xb1a5a983a386a186ba65a165a653ba616310 0 6 (137144582048527) box27719_7_gram12 box27719_7_gram13
private theorem box27719_7_gram11_checked : box27719_7_gram11.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box27719_7_gram11_run box27719_7_gram11_left_eq box27719_7_gram11_right_eq box27719_7_gram12_checked box27719_7_gram13_checked

private def box27719_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram10_right.bind (run row27719Orientation.signs 5 0x84b96451b490b165b061))).map Grid.toRows)
private def box27719_7_gram16_run0 : Option (Grid 12) := box27719_7_gram16_run0Rows.map Grid.ofRows
private theorem box27719_7_gram16_run0_eq : (box27719_7_gram10_right.bind (run row27719Orientation.signs 5 0x84b96451b490b165b061)) = box27719_7_gram16_run0 := by decide +kernel

private theorem box27719_7_gram16_run : box27719_7_gram10_right.bind (run row27719Orientation.signs 5 0x84b96451b490b165b061) = box27719_7_gram16_run0 :=
  box27719_7_gram16_run0_eq

private def box27719_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram16_run0 0 0 0 6 (137144582048527) false).map Grid.toRows)
private def box27719_7_gram16_left : Option (Grid 12) := box27719_7_gram16_leftRows.map Grid.ofRows
private theorem box27719_7_gram16_left_eq : splitChild? row27719Orientation.signs box27719_7_gram16_run0 0 0 0 6 (137144582048527) false = box27719_7_gram16_left := by decide +kernel

private def box27719_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram16_run0 0 0 0 6 (137144582048527) true).map Grid.toRows)
private def box27719_7_gram16_right : Option (Grid 12) := box27719_7_gram16_rightRows.map Grid.ofRows
private theorem box27719_7_gram16_right_eq : splitChild? row27719Orientation.signs box27719_7_gram16_run0 0 0 0 6 (137144582048527) true = box27719_7_gram16_right := by decide +kernel

private def box27719_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram16_left.bind (run row27719Orientation.signs 28 0x631063b9b3a8b3656083ba63a65386b1b36153618061613063b9a3b853b6b365965363b9b3a8ba6596a3a983ba61a386a186b365a6536310))).map Grid.toRows)
private def box27719_7_gram17_run0 : Option (Grid 12) := box27719_7_gram17_run0Rows.map Grid.ofRows
private theorem box27719_7_gram17_run0_eq : (box27719_7_gram16_left.bind (run row27719Orientation.signs 28 0x631063b9b3a8b3656083ba63a65386b1b36153618061613063b9a3b853b6b365965363b9b3a8ba6596a3a983ba61a386a186b365a6536310)) = box27719_7_gram17_run0 := by decide +kernel

private theorem box27719_7_gram17_run : box27719_7_gram16_left.bind (run row27719Orientation.signs 28 0x631063b9b3a8b3656083ba63a65386b1b36153618061613063b9a3b853b6b365965363b9b3a8ba6596a3a983ba61a386a186b365a6536310) = box27719_7_gram17_run0 :=
  box27719_7_gram17_run0_eq

def box27719_7_gram17 : Tree 12 := .close 28 0x631063b9b3a8b3656083ba63a65386b1b36153618061613063b9a3b853b6b365965363b9b3a8ba6596a3a983ba61a386a186b365a6536310
private theorem box27719_7_gram17_checked : box27719_7_gram17.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram16_left = true :=
  Tree.checkToFrom_close_eq box27719_7_gram17_run (by decide +kernel)

private def box27719_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram16_right.bind (run row27719Orientation.signs 1 0x84b1))).map Grid.toRows)
private def box27719_7_gram18_run0 : Option (Grid 12) := box27719_7_gram18_run0Rows.map Grid.ofRows
private theorem box27719_7_gram18_run0_eq : (box27719_7_gram16_right.bind (run row27719Orientation.signs 1 0x84b1)) = box27719_7_gram18_run0 := by decide +kernel

private theorem box27719_7_gram18_run : box27719_7_gram16_right.bind (run row27719Orientation.signs 1 0x84b1) = box27719_7_gram18_run0 :=
  box27719_7_gram18_run0_eq

private def box27719_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram18_run0 0 0 1 6 (93488898500248) false).map Grid.toRows)
private def box27719_7_gram18_left : Option (Grid 12) := box27719_7_gram18_leftRows.map Grid.ofRows
private theorem box27719_7_gram18_left_eq : splitChild? row27719Orientation.signs box27719_7_gram18_run0 0 0 1 6 (93488898500248) false = box27719_7_gram18_left := by decide +kernel

private def box27719_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram18_run0 0 0 1 6 (93488898500248) true).map Grid.toRows)
private def box27719_7_gram18_right : Option (Grid 12) := box27719_7_gram18_rightRows.map Grid.ofRows
private theorem box27719_7_gram18_right_eq : splitChild? row27719Orientation.signs box27719_7_gram18_run0 0 0 1 6 (93488898500248) true = box27719_7_gram18_right := by decide +kernel

private def box27719_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram18_left.bind (run row27719Orientation.signs 24 0x604264b1b42042a7a486a2b586b184b164b142b16481b261b061b490ba65b1655263a65386b1ba615261b06121606310))).map Grid.toRows)
private def box27719_7_gram19_run0 : Option (Grid 12) := box27719_7_gram19_run0Rows.map Grid.ofRows
private theorem box27719_7_gram19_run0_eq : (box27719_7_gram18_left.bind (run row27719Orientation.signs 24 0x604264b1b42042a7a486a2b586b184b164b142b16481b261b061b490ba65b1655263a65386b1ba615261b06121606310)) = box27719_7_gram19_run0 := by decide +kernel

private theorem box27719_7_gram19_run : box27719_7_gram18_left.bind (run row27719Orientation.signs 24 0x604264b1b42042a7a486a2b586b184b164b142b16481b261b061b490ba65b1655263a65386b1ba615261b06121606310) = box27719_7_gram19_run0 :=
  box27719_7_gram19_run0_eq

def box27719_7_gram19 : Tree 12 := .close 24 0x604264b1b42042a7a486a2b586b184b164b142b16481b261b061b490ba65b1655263a65386b1ba615261b06121606310
private theorem box27719_7_gram19_checked : box27719_7_gram19.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram18_left = true :=
  Tree.checkToFrom_close_eq box27719_7_gram19_run (by decide +kernel)

private def box27719_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram18_right.bind (run row27719Orientation.signs 18 0x42a7a486a26384b164b142b16481b261b4903250a386b16552635261b061506121606310))).map Grid.toRows)
private def box27719_7_gram20_run0 : Option (Grid 12) := box27719_7_gram20_run0Rows.map Grid.ofRows
private theorem box27719_7_gram20_run0_eq : (box27719_7_gram18_right.bind (run row27719Orientation.signs 18 0x42a7a486a26384b164b142b16481b261b4903250a386b16552635261b061506121606310)) = box27719_7_gram20_run0 := by decide +kernel

private theorem box27719_7_gram20_run : box27719_7_gram18_right.bind (run row27719Orientation.signs 18 0x42a7a486a26384b164b142b16481b261b4903250a386b16552635261b061506121606310) = box27719_7_gram20_run0 :=
  box27719_7_gram20_run0_eq

def box27719_7_gram20 : Tree 12 := .close 18 0x42a7a486a26384b164b142b16481b261b4903250a386b16552635261b061506121606310
private theorem box27719_7_gram20_checked : box27719_7_gram20.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram18_right = true :=
  Tree.checkToFrom_close_eq box27719_7_gram20_run (by decide +kernel)

def box27719_7_gram18 : Tree 12 := .split 1 0x84b1 1 6 (93488898500248) box27719_7_gram19 box27719_7_gram20
private theorem box27719_7_gram18_checked : box27719_7_gram18.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram16_right = true :=
  Tree.checkToFrom_split_eq box27719_7_gram18_run box27719_7_gram18_left_eq box27719_7_gram18_right_eq box27719_7_gram19_checked box27719_7_gram20_checked

def box27719_7_gram16 : Tree 12 := .split 5 0x84b96451b490b165b061 0 6 (137144582048527) box27719_7_gram17 box27719_7_gram18
private theorem box27719_7_gram16_checked : box27719_7_gram16.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box27719_7_gram16_run box27719_7_gram16_left_eq box27719_7_gram16_right_eq box27719_7_gram17_checked box27719_7_gram18_checked

def box27719_7_gram10 : Tree 12 := .split 1 0xb065 1 6 (70838004121503) box27719_7_gram11 box27719_7_gram16
private theorem box27719_7_gram10_checked : box27719_7_gram10.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram9_left = true :=
  Tree.checkToFrom_split_eq box27719_7_gram10_run box27719_7_gram10_left_eq box27719_7_gram10_right_eq box27719_7_gram11_checked box27719_7_gram16_checked

private def box27719_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram9_right.bind (run row27719Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27719_7_gram21_run0 : Option (Grid 12) := box27719_7_gram21_run0Rows.map Grid.ofRows
private theorem box27719_7_gram21_run0_eq : (box27719_7_gram9_right.bind (run row27719Orientation.signs 1 0x6120)) = box27719_7_gram21_run0 := by decide +kernel

private theorem box27719_7_gram21_run : box27719_7_gram9_right.bind (run row27719Orientation.signs 1 0x6120) = box27719_7_gram21_run0 :=
  box27719_7_gram21_run0_eq

private def box27719_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram21_run0 0 0 1 6 (71887508812468) false).map Grid.toRows)
private def box27719_7_gram21_left : Option (Grid 12) := box27719_7_gram21_leftRows.map Grid.ofRows
private theorem box27719_7_gram21_left_eq : splitChild? row27719Orientation.signs box27719_7_gram21_run0 0 0 1 6 (71887508812468) false = box27719_7_gram21_left := by decide +kernel

private def box27719_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram21_run0 0 0 1 6 (71887508812468) true).map Grid.toRows)
private def box27719_7_gram21_right : Option (Grid 12) := box27719_7_gram21_rightRows.map Grid.ofRows
private theorem box27719_7_gram21_right_eq : splitChild? row27719Orientation.signs box27719_7_gram21_run0 0 0 1 6 (71887508812468) true = box27719_7_gram21_right := by decide +kernel

private def box27719_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram21_left.bind (run row27719Orientation.signs 32 0x602121b0b065b261602121b0b065b261602121b0b065b261602121b0b065b261602121b0b26121b0b26121b0b261b06121b0b1a5ba61b261a051a186a165b065b061506163512160))).map Grid.toRows)
private def box27719_7_gram22_run0 : Option (Grid 12) := box27719_7_gram22_run0Rows.map Grid.ofRows
private theorem box27719_7_gram22_run0_eq : (box27719_7_gram21_left.bind (run row27719Orientation.signs 32 0x602121b0b065b261602121b0b065b261602121b0b065b261602121b0b065b261602121b0b26121b0b26121b0b261b06121b0b1a5ba61b261a051a186a165b065b061506163512160)) = box27719_7_gram22_run0 := by decide +kernel

private def box27719_7_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram22_run0.bind (run row27719Orientation.signs 4 0x602121b0b065b261))).map Grid.toRows)
private def box27719_7_gram22_run32 : Option (Grid 12) := box27719_7_gram22_run32Rows.map Grid.ofRows
private theorem box27719_7_gram22_run32_eq : (box27719_7_gram22_run0.bind (run row27719Orientation.signs 4 0x602121b0b065b261)) = box27719_7_gram22_run32 := by decide +kernel

private theorem box27719_7_gram22_run : box27719_7_gram21_left.bind (run row27719Orientation.signs 36 0x602121b0b065b261602121b0b065b261602121b0b065b261602121b0b065b261602121b0b26121b0b26121b0b261b06121b0b1a5ba61b261a051a186a165b065b061506163512160) = box27719_7_gram22_run32 :=
  run_from_eq row27719Orientation.signs 32 4 0x602121b0b065b261602121b0b065b261602121b0b065b261602121b0b065b261602121b0b26121b0b26121b0b261b06121b0b1a5ba61b261a051a186a165b065b061506163512160 box27719_7_gram22_run0_eq (box27719_7_gram22_run32_eq)

private def box27719_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram22_run32 0 0 0 6 (183270835533013) false).map Grid.toRows)
private def box27719_7_gram22_left : Option (Grid 12) := box27719_7_gram22_leftRows.map Grid.ofRows
private theorem box27719_7_gram22_left_eq : splitChild? row27719Orientation.signs box27719_7_gram22_run32 0 0 0 6 (183270835533013) false = box27719_7_gram22_left := by decide +kernel

private def box27719_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram22_run32 0 0 0 6 (183270835533013) true).map Grid.toRows)
private def box27719_7_gram22_right : Option (Grid 12) := box27719_7_gram22_rightRows.map Grid.ofRows
private theorem box27719_7_gram22_right_eq : splitChild? row27719Orientation.signs box27719_7_gram22_run32 0 0 0 6 (183270835533013) true = box27719_7_gram22_right := by decide +kernel

private def box27719_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram22_left.bind (run row27719Orientation.signs 2 0xa983a386))).map Grid.toRows)
private def box27719_7_gram23_run0 : Option (Grid 12) := box27719_7_gram23_run0Rows.map Grid.ofRows
private theorem box27719_7_gram23_run0_eq : (box27719_7_gram22_left.bind (run row27719Orientation.signs 2 0xa983a386)) = box27719_7_gram23_run0 := by decide +kernel

private theorem box27719_7_gram23_run : box27719_7_gram22_left.bind (run row27719Orientation.signs 2 0xa983a386) = box27719_7_gram23_run0 :=
  box27719_7_gram23_run0_eq

private def box27719_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram23_run0 0 0 1 6 (49761366779205) false).map Grid.toRows)
private def box27719_7_gram23_left : Option (Grid 12) := box27719_7_gram23_leftRows.map Grid.ofRows
private theorem box27719_7_gram23_left_eq : splitChild? row27719Orientation.signs box27719_7_gram23_run0 0 0 1 6 (49761366779205) false = box27719_7_gram23_left := by decide +kernel

private def box27719_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram23_run0 0 0 1 6 (49761366779205) true).map Grid.toRows)
private def box27719_7_gram23_right : Option (Grid 12) := box27719_7_gram23_rightRows.map Grid.ofRows
private theorem box27719_7_gram23_right_eq : splitChild? row27719Orientation.signs box27719_7_gram23_run0 0 0 1 6 (49761366779205) true = box27719_7_gram23_right := by decide +kernel

private def box27719_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram23_left.bind (run row27719Orientation.signs 32 0xa154549343b2a47242b13261a251b241b4215421b32142b021b0b490a490321043b9b3a842a7a186a2b5ba65b365b065a953a653b16254a1b2615261b061a0516021a9b0a4b021b0b4905310a3b8b3a852b6ba65b365b165a165b065a065a653b1625361b2615061635121606310))).map Grid.toRows)
private def box27719_7_gram24_run0 : Option (Grid 12) := box27719_7_gram24_run0Rows.map Grid.ofRows
private theorem box27719_7_gram24_run0_eq : (box27719_7_gram23_left.bind (run row27719Orientation.signs 32 0xa154549343b2a47242b13261a251b241b4215421b32142b021b0b490a490321043b9b3a842a7a186a2b5ba65b365b065a953a653b16254a1b2615261b061a0516021a9b0a4b021b0b4905310a3b8b3a852b6ba65b365b165a165b065a065a653b1625361b2615061635121606310)) = box27719_7_gram24_run0 := by decide +kernel

private def box27719_7_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram24_run0.bind (run row27719Orientation.signs 23 0xa154549343b2a47242b13261a251b241b4215421b32142b021b0b490a490321043b9b3a842a7a186a2b5ba65b365))).map Grid.toRows)
private def box27719_7_gram24_run32 : Option (Grid 12) := box27719_7_gram24_run32Rows.map Grid.ofRows
private theorem box27719_7_gram24_run32_eq : (box27719_7_gram24_run0.bind (run row27719Orientation.signs 23 0xa154549343b2a47242b13261a251b241b4215421b32142b021b0b490a490321043b9b3a842a7a186a2b5ba65b365)) = box27719_7_gram24_run32 := by decide +kernel

private theorem box27719_7_gram24_run : box27719_7_gram23_left.bind (run row27719Orientation.signs 55 0xa154549343b2a47242b13261a251b241b4215421b32142b021b0b490a490321043b9b3a842a7a186a2b5ba65b365b065a953a653b16254a1b2615261b061a0516021a9b0a4b021b0b4905310a3b8b3a852b6ba65b365b165a165b065a065a653b1625361b2615061635121606310) = box27719_7_gram24_run32 :=
  run_from_eq row27719Orientation.signs 32 23 0xa154549343b2a47242b13261a251b241b4215421b32142b021b0b490a490321043b9b3a842a7a186a2b5ba65b365b065a953a653b16254a1b2615261b061a0516021a9b0a4b021b0b4905310a3b8b3a852b6ba65b365b165a165b065a065a653b1625361b2615061635121606310 box27719_7_gram24_run0_eq (box27719_7_gram24_run32_eq)

def box27719_7_gram24 : Tree 12 := .close 55 0xa154549343b2a47242b13261a251b241b4215421b32142b021b0b490a490321043b9b3a842a7a186a2b5ba65b365b065a953a653b16254a1b2615261b061a0516021a9b0a4b021b0b4905310a3b8b3a852b6ba65b365b165a165b065a065a653b1625361b2615061635121606310
private theorem box27719_7_gram24_checked : box27719_7_gram24.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram23_left = true :=
  Tree.checkToFrom_close_eq box27719_7_gram24_run (by decide +kernel)

private def box27719_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram23_right.bind (run row27719Orientation.signs 32 0xb42121b0b24042a7a490a940a953a47242a7a386a2b5a98386b142b1ba61a051a4b021b0b49052b6a386a1868163a65386b1b261b06121b0a386b165b065b2615261b061506121606310))).map Grid.toRows)
private def box27719_7_gram25_run0 : Option (Grid 12) := box27719_7_gram25_run0Rows.map Grid.ofRows
private theorem box27719_7_gram25_run0_eq : (box27719_7_gram23_right.bind (run row27719Orientation.signs 32 0xb42121b0b24042a7a490a940a953a47242a7a386a2b5a98386b142b1ba61a051a4b021b0b49052b6a386a1868163a65386b1b261b06121b0a386b165b065b2615261b061506121606310)) = box27719_7_gram25_run0 := by decide +kernel

private def box27719_7_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram25_run0.bind (run row27719Orientation.signs 5 0xb42121b0b24042a7a490))).map Grid.toRows)
private def box27719_7_gram25_run32 : Option (Grid 12) := box27719_7_gram25_run32Rows.map Grid.ofRows
private theorem box27719_7_gram25_run32_eq : (box27719_7_gram25_run0.bind (run row27719Orientation.signs 5 0xb42121b0b24042a7a490)) = box27719_7_gram25_run32 := by decide +kernel

private theorem box27719_7_gram25_run : box27719_7_gram23_right.bind (run row27719Orientation.signs 37 0xb42121b0b24042a7a490a940a953a47242a7a386a2b5a98386b142b1ba61a051a4b021b0b49052b6a386a1868163a65386b1b261b06121b0a386b165b065b2615261b061506121606310) = box27719_7_gram25_run32 :=
  run_from_eq row27719Orientation.signs 32 5 0xb42121b0b24042a7a490a940a953a47242a7a386a2b5a98386b142b1ba61a051a4b021b0b49052b6a386a1868163a65386b1b261b06121b0a386b165b065b2615261b061506121606310 box27719_7_gram25_run0_eq (box27719_7_gram25_run32_eq)

def box27719_7_gram25 : Tree 12 := .close 37 0xb42121b0b24042a7a490a940a953a47242a7a386a2b5a98386b142b1ba61a051a4b021b0b49052b6a386a1868163a65386b1b261b06121b0a386b165b065b2615261b061506121606310
private theorem box27719_7_gram25_checked : box27719_7_gram25.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram23_right = true :=
  Tree.checkToFrom_close_eq box27719_7_gram25_run (by decide +kernel)

def box27719_7_gram23 : Tree 12 := .split 2 0xa983a386 1 6 (49761366779205) box27719_7_gram24 box27719_7_gram25
private theorem box27719_7_gram23_checked : box27719_7_gram23.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram22_left = true :=
  Tree.checkToFrom_split_eq box27719_7_gram23_run box27719_7_gram23_left_eq box27719_7_gram23_right_eq box27719_7_gram24_checked box27719_7_gram25_checked

private def box27719_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram22_right.bind (run row27719Orientation.signs 32 0xa95495a354a3a493a953a47254b143b142b154a1b261a261a251a9b021b0b490a94043b942a7a386a186a983a083a2638163a47286b142b180b140b1b261a26152613261b061a251a051b32163216021a4b021b0b490b41063103210a386a186b165b065816386b1b2615261b06150616021216061206310))).map Grid.toRows)
private def box27719_7_gram26_run0 : Option (Grid 12) := box27719_7_gram26_run0Rows.map Grid.ofRows
private theorem box27719_7_gram26_run0_eq : (box27719_7_gram22_right.bind (run row27719Orientation.signs 32 0xa95495a354a3a493a953a47254b143b142b154a1b261a261a251a9b021b0b490a94043b942a7a386a186a983a083a2638163a47286b142b180b140b1b261a26152613261b061a251a051b32163216021a4b021b0b490b41063103210a386a186b165b065816386b1b2615261b06150616021216061206310)) = box27719_7_gram26_run0 := by decide +kernel

private def box27719_7_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram26_run0.bind (run row27719Orientation.signs 28 0xa95495a354a3a493a953a47254b143b142b154a1b261a261a251a9b021b0b490a94043b942a7a386a186a983a083a2638163a47286b142b1))).map Grid.toRows)
private def box27719_7_gram26_run32 : Option (Grid 12) := box27719_7_gram26_run32Rows.map Grid.ofRows
private theorem box27719_7_gram26_run32_eq : (box27719_7_gram26_run0.bind (run row27719Orientation.signs 28 0xa95495a354a3a493a953a47254b143b142b154a1b261a261a251a9b021b0b490a94043b942a7a386a186a983a083a2638163a47286b142b1)) = box27719_7_gram26_run32 := by decide +kernel

private theorem box27719_7_gram26_run : box27719_7_gram22_right.bind (run row27719Orientation.signs 60 0xa95495a354a3a493a953a47254b143b142b154a1b261a261a251a9b021b0b490a94043b942a7a386a186a983a083a2638163a47286b142b180b140b1b261a26152613261b061a251a051b32163216021a4b021b0b490b41063103210a386a186b165b065816386b1b2615261b06150616021216061206310) = box27719_7_gram26_run32 :=
  run_from_eq row27719Orientation.signs 32 28 0xa95495a354a3a493a953a47254b143b142b154a1b261a261a251a9b021b0b490a94043b942a7a386a186a983a083a2638163a47286b142b180b140b1b261a26152613261b061a251a051b32163216021a4b021b0b490b41063103210a386a186b165b065816386b1b2615261b06150616021216061206310 box27719_7_gram26_run0_eq (box27719_7_gram26_run32_eq)

def box27719_7_gram26 : Tree 12 := .close 60 0xa95495a354a3a493a953a47254b143b142b154a1b261a261a251a9b021b0b490a94043b942a7a386a186a983a083a2638163a47286b142b180b140b1b261a26152613261b061a251a051b32163216021a4b021b0b490b41063103210a386a186b165b065816386b1b2615261b06150616021216061206310
private theorem box27719_7_gram26_checked : box27719_7_gram26.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram22_right = true :=
  Tree.checkToFrom_close_eq box27719_7_gram26_run (by decide +kernel)

def box27719_7_gram22 : Tree 12 := .split 36 0x602121b0b065b261602121b0b065b261602121b0b065b261602121b0b065b261602121b0b26121b0b26121b0b261b06121b0b1a5ba61b261a051a186a165b065b061506163512160 0 6 (183270835533013) box27719_7_gram23 box27719_7_gram26
private theorem box27719_7_gram22_checked : box27719_7_gram22.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram21_left = true :=
  Tree.checkToFrom_split_eq box27719_7_gram22_run box27719_7_gram22_left_eq box27719_7_gram22_right_eq box27719_7_gram23_checked box27719_7_gram26_checked

private def box27719_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram21_right.bind (run row27719Orientation.signs 8 0x84b182b6b165b065b261506164512160))).map Grid.toRows)
private def box27719_7_gram27_run0 : Option (Grid 12) := box27719_7_gram27_run0Rows.map Grid.ofRows
private theorem box27719_7_gram27_run0_eq : (box27719_7_gram21_right.bind (run row27719Orientation.signs 8 0x84b182b6b165b065b261506164512160)) = box27719_7_gram27_run0 := by decide +kernel

private theorem box27719_7_gram27_run : box27719_7_gram21_right.bind (run row27719Orientation.signs 8 0x84b182b6b165b065b261506164512160) = box27719_7_gram27_run0 :=
  box27719_7_gram27_run0_eq

private def box27719_7_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram27_run0 0 0 0 6 (183543774278826) false).map Grid.toRows)
private def box27719_7_gram27_left : Option (Grid 12) := box27719_7_gram27_leftRows.map Grid.ofRows
private theorem box27719_7_gram27_left_eq : splitChild? row27719Orientation.signs box27719_7_gram27_run0 0 0 0 6 (183543774278826) false = box27719_7_gram27_left := by decide +kernel

private def box27719_7_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram27_run0 0 0 0 6 (183543774278826) true).map Grid.toRows)
private def box27719_7_gram27_right : Option (Grid 12) := box27719_7_gram27_rightRows.map Grid.ofRows
private theorem box27719_7_gram27_right_eq : splitChild? row27719Orientation.signs box27719_7_gram27_run0 0 0 0 6 (183543774278826) true = box27719_7_gram27_right := by decide +kernel

private def box27719_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram27_left.bind (run row27719Orientation.signs 10 0x648184b964b242b1b490b410a386b06121606310))).map Grid.toRows)
private def box27719_7_gram28_run0 : Option (Grid 12) := box27719_7_gram28_run0Rows.map Grid.ofRows
private theorem box27719_7_gram28_run0_eq : (box27719_7_gram27_left.bind (run row27719Orientation.signs 10 0x648184b964b242b1b490b410a386b06121606310)) = box27719_7_gram28_run0 := by decide +kernel

private theorem box27719_7_gram28_run : box27719_7_gram27_left.bind (run row27719Orientation.signs 10 0x648184b964b242b1b490b410a386b06121606310) = box27719_7_gram28_run0 :=
  box27719_7_gram28_run0_eq

private def box27719_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram28_run0 0 0 1 6 (94013650845731) false).map Grid.toRows)
private def box27719_7_gram28_left : Option (Grid 12) := box27719_7_gram28_leftRows.map Grid.ofRows
private theorem box27719_7_gram28_left_eq : splitChild? row27719Orientation.signs box27719_7_gram28_run0 0 0 1 6 (94013650845731) false = box27719_7_gram28_left := by decide +kernel

private def box27719_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram28_run0 0 0 1 6 (94013650845731) true).map Grid.toRows)
private def box27719_7_gram28_right : Option (Grid 12) := box27719_7_gram28_rightRows.map Grid.ofRows
private theorem box27719_7_gram28_right_eq : splitChild? row27719Orientation.signs box27719_7_gram28_run0 0 0 1 6 (94013650845731) true = box27719_7_gram28_right := by decide +kernel

private def box27719_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram28_left.bind (run row27719Orientation.signs 32 0xb421b4902130321032a842a7a486a2b521b4a27440b2a47284b164b182b142b1b261526121b0b49042a7a486a2b586b184b164b1ba61b2615261b06121b0b490a186b165a65386b1b261b06121606310))).map Grid.toRows)
private def box27719_7_gram29_run0 : Option (Grid 12) := box27719_7_gram29_run0Rows.map Grid.ofRows
private theorem box27719_7_gram29_run0_eq : (box27719_7_gram28_left.bind (run row27719Orientation.signs 32 0xb421b4902130321032a842a7a486a2b521b4a27440b2a47284b164b182b142b1b261526121b0b49042a7a486a2b586b184b164b1ba61b2615261b06121b0b490a186b165a65386b1b261b06121606310)) = box27719_7_gram29_run0 := by decide +kernel

private def box27719_7_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram29_run0.bind (run row27719Orientation.signs 8 0xb421b4902130321032a842a7a486a2b5))).map Grid.toRows)
private def box27719_7_gram29_run32 : Option (Grid 12) := box27719_7_gram29_run32Rows.map Grid.ofRows
private theorem box27719_7_gram29_run32_eq : (box27719_7_gram29_run0.bind (run row27719Orientation.signs 8 0xb421b4902130321032a842a7a486a2b5)) = box27719_7_gram29_run32 := by decide +kernel

private theorem box27719_7_gram29_run : box27719_7_gram28_left.bind (run row27719Orientation.signs 40 0xb421b4902130321032a842a7a486a2b521b4a27440b2a47284b164b182b142b1b261526121b0b49042a7a486a2b586b184b164b1ba61b2615261b06121b0b490a186b165a65386b1b261b06121606310) = box27719_7_gram29_run32 :=
  run_from_eq row27719Orientation.signs 32 8 0xb421b4902130321032a842a7a486a2b521b4a27440b2a47284b164b182b142b1b261526121b0b49042a7a486a2b586b184b164b1ba61b2615261b06121b0b490a186b165a65386b1b261b06121606310 box27719_7_gram29_run0_eq (box27719_7_gram29_run32_eq)

def box27719_7_gram29 : Tree 12 := .close 40 0xb421b4902130321032a842a7a486a2b521b4a27440b2a47284b164b182b142b1b261526121b0b49042a7a486a2b586b184b164b1ba61b2615261b06121b0b490a186b165a65386b1b261b06121606310
private theorem box27719_7_gram29_checked : box27719_7_gram29.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram28_left = true :=
  Tree.checkToFrom_close_eq box27719_7_gram29_run (by decide +kernel)

private def box27719_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram28_right.bind (run row27719Orientation.signs 18 0x6240642042a7a486a25386b184b164b142b1b4903210a386b16586b15261b06121606310))).map Grid.toRows)
private def box27719_7_gram30_run0 : Option (Grid 12) := box27719_7_gram30_run0Rows.map Grid.ofRows
private theorem box27719_7_gram30_run0_eq : (box27719_7_gram28_right.bind (run row27719Orientation.signs 18 0x6240642042a7a486a25386b184b164b142b1b4903210a386b16586b15261b06121606310)) = box27719_7_gram30_run0 := by decide +kernel

private theorem box27719_7_gram30_run : box27719_7_gram28_right.bind (run row27719Orientation.signs 18 0x6240642042a7a486a25386b184b164b142b1b4903210a386b16586b15261b06121606310) = box27719_7_gram30_run0 :=
  box27719_7_gram30_run0_eq

def box27719_7_gram30 : Tree 12 := .close 18 0x6240642042a7a486a25386b184b164b142b1b4903210a386b16586b15261b06121606310
private theorem box27719_7_gram30_checked : box27719_7_gram30.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram28_right = true :=
  Tree.checkToFrom_close_eq box27719_7_gram30_run (by decide +kernel)

def box27719_7_gram28 : Tree 12 := .split 10 0x648184b964b242b1b490b410a386b06121606310 1 6 (94013650845731) box27719_7_gram29 box27719_7_gram30
private theorem box27719_7_gram28_checked : box27719_7_gram28.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram27_left = true :=
  Tree.checkToFrom_split_eq box27719_7_gram28_run box27719_7_gram28_left_eq box27719_7_gram28_right_eq box27719_7_gram29_checked box27719_7_gram30_checked

private theorem box27719_7_gram31_run : box27719_7_gram27_right.bind (run row27719Orientation.signs 0 0x0) = box27719_7_gram27_right :=
  run_from_zero row27719Orientation.signs 0 box27719_7_gram27_right

private def box27719_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram27_right 0 0 1 6 (94013650845731) false).map Grid.toRows)
private def box27719_7_gram31_left : Option (Grid 12) := box27719_7_gram31_leftRows.map Grid.ofRows
private theorem box27719_7_gram31_left_eq : splitChild? row27719Orientation.signs box27719_7_gram27_right 0 0 1 6 (94013650845731) false = box27719_7_gram31_left := by decide +kernel

private def box27719_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram27_right 0 0 1 6 (94013650845731) true).map Grid.toRows)
private def box27719_7_gram31_right : Option (Grid 12) := box27719_7_gram31_rightRows.map Grid.ofRows
private theorem box27719_7_gram31_right_eq : splitChild? row27719Orientation.signs box27719_7_gram27_right 0 0 1 6 (94013650845731) true = box27719_7_gram31_right := by decide +kernel

private def box27719_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram31_left.bind (run row27719Orientation.signs 32 0xb294925342b15261b42192b021b042a7a486a26386b184b142b1b2616321321084b9a386816386b164b16431632121b0b490321043b9b49343b1b061b32121b0321092b6b16581639653b2613261b06121606310))).map Grid.toRows)
private def box27719_7_gram32_run0 : Option (Grid 12) := box27719_7_gram32_run0Rows.map Grid.ofRows
private theorem box27719_7_gram32_run0_eq : (box27719_7_gram31_left.bind (run row27719Orientation.signs 32 0xb294925342b15261b42192b021b042a7a486a26386b184b142b1b2616321321084b9a386816386b164b16431632121b0b490321043b9b49343b1b061b32121b0321092b6b16581639653b2613261b06121606310)) = box27719_7_gram32_run0 := by decide +kernel

private def box27719_7_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram32_run0.bind (run row27719Orientation.signs 10 0xb294925342b15261b42192b021b042a7a486a263))).map Grid.toRows)
private def box27719_7_gram32_run32 : Option (Grid 12) := box27719_7_gram32_run32Rows.map Grid.ofRows
private theorem box27719_7_gram32_run32_eq : (box27719_7_gram32_run0.bind (run row27719Orientation.signs 10 0xb294925342b15261b42192b021b042a7a486a263)) = box27719_7_gram32_run32 := by decide +kernel

private theorem box27719_7_gram32_run : box27719_7_gram31_left.bind (run row27719Orientation.signs 42 0xb294925342b15261b42192b021b042a7a486a26386b184b142b1b2616321321084b9a386816386b164b16431632121b0b490321043b9b49343b1b061b32121b0321092b6b16581639653b2613261b06121606310) = box27719_7_gram32_run32 :=
  run_from_eq row27719Orientation.signs 32 10 0xb294925342b15261b42192b021b042a7a486a26386b184b142b1b2616321321084b9a386816386b164b16431632121b0b490321043b9b49343b1b061b32121b0321092b6b16581639653b2613261b06121606310 box27719_7_gram32_run0_eq (box27719_7_gram32_run32_eq)

def box27719_7_gram32 : Tree 12 := .close 42 0xb294925342b15261b42192b021b042a7a486a26386b184b142b1b2616321321084b9a386816386b164b16431632121b0b490321043b9b49343b1b061b32121b0321092b6b16581639653b2613261b06121606310
private theorem box27719_7_gram32_checked : box27719_7_gram32.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram31_left = true :=
  Tree.checkToFrom_close_eq box27719_7_gram32_run (by decide +kernel)

private def box27719_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram31_right.bind (run row27719Orientation.signs 22 0x42a7a486a26384b184b9a38664b142b1645121b0b490321086b154b1b261b06121b0b165b261b06121606310))).map Grid.toRows)
private def box27719_7_gram33_run0 : Option (Grid 12) := box27719_7_gram33_run0Rows.map Grid.ofRows
private theorem box27719_7_gram33_run0_eq : (box27719_7_gram31_right.bind (run row27719Orientation.signs 22 0x42a7a486a26384b184b9a38664b142b1645121b0b490321086b154b1b261b06121b0b165b261b06121606310)) = box27719_7_gram33_run0 := by decide +kernel

private theorem box27719_7_gram33_run : box27719_7_gram31_right.bind (run row27719Orientation.signs 22 0x42a7a486a26384b184b9a38664b142b1645121b0b490321086b154b1b261b06121b0b165b261b06121606310) = box27719_7_gram33_run0 :=
  box27719_7_gram33_run0_eq

def box27719_7_gram33 : Tree 12 := .close 22 0x42a7a486a26384b184b9a38664b142b1645121b0b490321086b154b1b261b06121b0b165b261b06121606310
private theorem box27719_7_gram33_checked : box27719_7_gram33.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram31_right = true :=
  Tree.checkToFrom_close_eq box27719_7_gram33_run (by decide +kernel)

def box27719_7_gram31 : Tree 12 := .split 0 0x0 1 6 (94013650845731) box27719_7_gram32 box27719_7_gram33
private theorem box27719_7_gram31_checked : box27719_7_gram31.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram27_right = true :=
  Tree.checkToFrom_split_eq box27719_7_gram31_run box27719_7_gram31_left_eq box27719_7_gram31_right_eq box27719_7_gram32_checked box27719_7_gram33_checked

def box27719_7_gram27 : Tree 12 := .split 8 0x84b182b6b165b065b261506164512160 0 6 (183543774278826) box27719_7_gram28 box27719_7_gram31
private theorem box27719_7_gram27_checked : box27719_7_gram27.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram21_right = true :=
  Tree.checkToFrom_split_eq box27719_7_gram27_run box27719_7_gram27_left_eq box27719_7_gram27_right_eq box27719_7_gram28_checked box27719_7_gram31_checked

def box27719_7_gram21 : Tree 12 := .split 1 0x6120 1 6 (71887508812468) box27719_7_gram22 box27719_7_gram27
private theorem box27719_7_gram21_checked : box27719_7_gram21.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram9_right = true :=
  Tree.checkToFrom_split_eq box27719_7_gram21_run box27719_7_gram21_left_eq box27719_7_gram21_right_eq box27719_7_gram22_checked box27719_7_gram27_checked

def box27719_7_gram9 : Tree 12 := .split 1 0x5061 0 6 (160344178163677) box27719_7_gram10 box27719_7_gram21
theorem box27719_7_gram9_checked : box27719_7_gram9.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram8_left = true :=
  Tree.checkToFrom_split_eq box27719_7_gram9_run box27719_7_gram9_left_eq box27719_7_gram9_right_eq box27719_7_gram10_checked box27719_7_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
