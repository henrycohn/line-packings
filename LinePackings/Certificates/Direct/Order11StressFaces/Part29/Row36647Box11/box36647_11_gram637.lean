module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

/-! # Gram checks for row 36647 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_11_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram636_left.bind (run row36647Orientation.signs 4 0xa26565a261a5a265))).map Grid.toRows)
private def box36647_11_gram637_run0 : Option (Grid 11) := box36647_11_gram637_run0Rows.map Grid.ofRows
private theorem box36647_11_gram637_run0_eq : (box36647_11_gram636_left.bind (run row36647Orientation.signs 4 0xa26565a261a5a265)) = box36647_11_gram637_run0 := by decide +kernel

private theorem box36647_11_gram637_run : box36647_11_gram636_left.bind (run row36647Orientation.signs 4 0xa26565a261a5a265) = box36647_11_gram637_run0 :=
  box36647_11_gram637_run0_eq

private def box36647_11_gram637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram637_run0 0 0 4 5 (124518222493661) false).map Grid.toRows)
private def box36647_11_gram637_left : Option (Grid 11) := box36647_11_gram637_leftRows.map Grid.ofRows
private theorem box36647_11_gram637_left_eq : splitChild? row36647Orientation.signs box36647_11_gram637_run0 0 0 4 5 (124518222493661) false = box36647_11_gram637_left := by decide +kernel

private def box36647_11_gram637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram637_run0 0 0 4 5 (124518222493661) true).map Grid.toRows)
private def box36647_11_gram637_right : Option (Grid 11) := box36647_11_gram637_rightRows.map Grid.ofRows
private theorem box36647_11_gram637_right_eq : splitChild? row36647Orientation.signs box36647_11_gram637_run0 0 0 4 5 (124518222493661) true = box36647_11_gram637_right := by decide +kernel

private def box36647_11_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram637_left.bind (run row36647Orientation.signs 3 0x65a2a26565a2))).map Grid.toRows)
private def box36647_11_gram638_run0 : Option (Grid 11) := box36647_11_gram638_run0Rows.map Grid.ofRows
private theorem box36647_11_gram638_run0_eq : (box36647_11_gram637_left.bind (run row36647Orientation.signs 3 0x65a2a26565a2)) = box36647_11_gram638_run0 := by decide +kernel

private theorem box36647_11_gram638_run : box36647_11_gram637_left.bind (run row36647Orientation.signs 3 0x65a2a26565a2) = box36647_11_gram638_run0 :=
  box36647_11_gram638_run0_eq

private def box36647_11_gram638_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram638_run0 0 0 4 6 (-174423483979418) false).map Grid.toRows)
private def box36647_11_gram638_left : Option (Grid 11) := box36647_11_gram638_leftRows.map Grid.ofRows
private theorem box36647_11_gram638_left_eq : splitChild? row36647Orientation.signs box36647_11_gram638_run0 0 0 4 6 (-174423483979418) false = box36647_11_gram638_left := by decide +kernel

private def box36647_11_gram638_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram638_run0 0 0 4 6 (-174423483979418) true).map Grid.toRows)
private def box36647_11_gram638_right : Option (Grid 11) := box36647_11_gram638_rightRows.map Grid.ofRows
private theorem box36647_11_gram638_right_eq : splitChild? row36647Orientation.signs box36647_11_gram638_run0 0 0 4 6 (-174423483979418) true = box36647_11_gram638_right := by decide +kernel

private def box36647_11_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram638_left.bind (run row36647Orientation.signs 8 0x92a6a961a1652165a964615421a6a46561949864915482a686949564))).map Grid.toRows)
private def box36647_11_gram639_run0 : Option (Grid 11) := box36647_11_gram639_run0Rows.map Grid.ofRows
private theorem box36647_11_gram639_run0_eq : (box36647_11_gram638_left.bind (run row36647Orientation.signs 8 0x92a6a961a1652165a964615421a6a46561949864915482a686949564)) = box36647_11_gram639_run0 := by decide +kernel

private def box36647_11_gram639_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram639_run0.bind (run row36647Orientation.signs 6 0x92a6a961a1652165a9646154))).map Grid.toRows)
private def box36647_11_gram639_run8 : Option (Grid 11) := box36647_11_gram639_run8Rows.map Grid.ofRows
private theorem box36647_11_gram639_run8_eq : (box36647_11_gram639_run0.bind (run row36647Orientation.signs 6 0x92a6a961a1652165a9646154)) = box36647_11_gram639_run8 := by decide +kernel

private theorem box36647_11_gram639_run : box36647_11_gram638_left.bind (run row36647Orientation.signs 14 0x92a6a961a1652165a964615421a6a46561949864915482a686949564) = box36647_11_gram639_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x92a6a961a1652165a964615421a6a46561949864915482a686949564 box36647_11_gram639_run0_eq (box36647_11_gram639_run8_eq)

private def box36647_11_gram639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram639_run8 0 0 4 5 (112041907122222) false).map Grid.toRows)
private def box36647_11_gram639_left : Option (Grid 11) := box36647_11_gram639_leftRows.map Grid.ofRows
private theorem box36647_11_gram639_left_eq : splitChild? row36647Orientation.signs box36647_11_gram639_run8 0 0 4 5 (112041907122222) false = box36647_11_gram639_left := by decide +kernel

private def box36647_11_gram639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram639_run8 0 0 4 5 (112041907122222) true).map Grid.toRows)
private def box36647_11_gram639_right : Option (Grid 11) := box36647_11_gram639_rightRows.map Grid.ofRows
private theorem box36647_11_gram639_right_eq : splitChild? row36647Orientation.signs box36647_11_gram639_run8 0 0 4 5 (112041907122222) true = box36647_11_gram639_right := by decide +kernel

private def box36647_11_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram639_left.bind (run row36647Orientation.signs 8 0x40a8a0848073a062605287427042405182a992a6a465749298425042a96164514051502182a974954265a1652165956491546154a4524251))).map Grid.toRows)
private def box36647_11_gram640_run0 : Option (Grid 11) := box36647_11_gram640_run0Rows.map Grid.ofRows
private theorem box36647_11_gram640_run0_eq : (box36647_11_gram639_left.bind (run row36647Orientation.signs 8 0x40a8a0848073a062605287427042405182a992a6a465749298425042a96164514051502182a974954265a1652165956491546154a4524251)) = box36647_11_gram640_run0 := by decide +kernel

private def box36647_11_gram640_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram640_run0.bind (run row36647Orientation.signs 8 0x40a8a0848073a062605287427042405182a992a6a465749298425042a96164514051502182a97495))).map Grid.toRows)
private def box36647_11_gram640_run8 : Option (Grid 11) := box36647_11_gram640_run8Rows.map Grid.ofRows
private theorem box36647_11_gram640_run8_eq : (box36647_11_gram640_run0.bind (run row36647Orientation.signs 8 0x40a8a0848073a062605287427042405182a992a6a465749298425042a96164514051502182a97495)) = box36647_11_gram640_run8 := by decide +kernel

private def box36647_11_gram640_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram640_run8.bind (run row36647Orientation.signs 8 0x40a8a0848073a062605287427042405182a992a6a4657492))).map Grid.toRows)
private def box36647_11_gram640_run16 : Option (Grid 11) := box36647_11_gram640_run16Rows.map Grid.ofRows
private theorem box36647_11_gram640_run16_eq : (box36647_11_gram640_run8.bind (run row36647Orientation.signs 8 0x40a8a0848073a062605287427042405182a992a6a4657492)) = box36647_11_gram640_run16 := by decide +kernel

private def box36647_11_gram640_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram640_run16.bind (run row36647Orientation.signs 4 0x40a8a0848073a062))).map Grid.toRows)
private def box36647_11_gram640_run24 : Option (Grid 11) := box36647_11_gram640_run24Rows.map Grid.ofRows
private theorem box36647_11_gram640_run24_eq : (box36647_11_gram640_run16.bind (run row36647Orientation.signs 4 0x40a8a0848073a062)) = box36647_11_gram640_run24 := by decide +kernel

private theorem box36647_11_gram640_run : box36647_11_gram639_left.bind (run row36647Orientation.signs 28 0x40a8a0848073a062605287427042405182a992a6a465749298425042a96164514051502182a974954265a1652165956491546154a4524251) = box36647_11_gram640_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x40a8a0848073a062605287427042405182a992a6a465749298425042a96164514051502182a974954265a1652165956491546154a4524251 box36647_11_gram640_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x40a8a0848073a062605287427042405182a992a6a465749298425042a96164514051502182a97495 box36647_11_gram640_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x40a8a0848073a062605287427042405182a992a6a4657492 box36647_11_gram640_run16_eq (box36647_11_gram640_run24_eq)))

def box36647_11_gram640 : Tree 11 := .close 28 0x40a8a0848073a062605287427042405182a992a6a465749298425042a96164514051502182a974954265a1652165956491546154a4524251
private theorem box36647_11_gram640_checked : box36647_11_gram640.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram639_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram640_run (by decide +kernel)

private def box36647_11_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram639_right.bind (run row36647Orientation.signs 8 0x40a8a4658073a0626052874270424051502182a992a6216574925042a96140515021426591546154a4514251))).map Grid.toRows)
private def box36647_11_gram641_run0 : Option (Grid 11) := box36647_11_gram641_run0Rows.map Grid.ofRows
private theorem box36647_11_gram641_run0_eq : (box36647_11_gram639_right.bind (run row36647Orientation.signs 8 0x40a8a4658073a0626052874270424051502182a992a6216574925042a96140515021426591546154a4514251)) = box36647_11_gram641_run0 := by decide +kernel

private def box36647_11_gram641_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram641_run0.bind (run row36647Orientation.signs 8 0x40a8a4658073a0626052874270424051502182a992a6216574925042))).map Grid.toRows)
private def box36647_11_gram641_run8 : Option (Grid 11) := box36647_11_gram641_run8Rows.map Grid.ofRows
private theorem box36647_11_gram641_run8_eq : (box36647_11_gram641_run0.bind (run row36647Orientation.signs 8 0x40a8a4658073a0626052874270424051502182a992a6216574925042)) = box36647_11_gram641_run8 := by decide +kernel

private def box36647_11_gram641_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram641_run8.bind (run row36647Orientation.signs 6 0x40a8a4658073a06260528742))).map Grid.toRows)
private def box36647_11_gram641_run16 : Option (Grid 11) := box36647_11_gram641_run16Rows.map Grid.ofRows
private theorem box36647_11_gram641_run16_eq : (box36647_11_gram641_run8.bind (run row36647Orientation.signs 6 0x40a8a4658073a06260528742)) = box36647_11_gram641_run16 := by decide +kernel

private theorem box36647_11_gram641_run : box36647_11_gram639_right.bind (run row36647Orientation.signs 22 0x40a8a4658073a0626052874270424051502182a992a6216574925042a96140515021426591546154a4514251) = box36647_11_gram641_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x40a8a4658073a0626052874270424051502182a992a6216574925042a96140515021426591546154a4514251 box36647_11_gram641_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x40a8a4658073a0626052874270424051502182a992a6216574925042 box36647_11_gram641_run8_eq (box36647_11_gram641_run16_eq))

def box36647_11_gram641 : Tree 11 := .close 22 0x40a8a4658073a0626052874270424051502182a992a6216574925042a96140515021426591546154a4514251
private theorem box36647_11_gram641_checked : box36647_11_gram641.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram639_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram641_run (by decide +kernel)

def box36647_11_gram639 : Tree 11 := .split 14 0x92a6a961a1652165a964615421a6a46561949864915482a686949564 4 5 (112041907122222) box36647_11_gram640 box36647_11_gram641
private theorem box36647_11_gram639_checked : box36647_11_gram639.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram638_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram639_run box36647_11_gram639_left_eq box36647_11_gram639_right_eq box36647_11_gram640_checked box36647_11_gram641_checked

private def box36647_11_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram638_right.bind (run row36647Orientation.signs 4 0x6541619491549564))).map Grid.toRows)
private def box36647_11_gram642_run0 : Option (Grid 11) := box36647_11_gram642_run0Rows.map Grid.ofRows
private theorem box36647_11_gram642_run0_eq : (box36647_11_gram638_right.bind (run row36647Orientation.signs 4 0x6541619491549564)) = box36647_11_gram642_run0 := by decide +kernel

private theorem box36647_11_gram642_run : box36647_11_gram638_right.bind (run row36647Orientation.signs 4 0x6541619491549564) = box36647_11_gram642_run0 :=
  box36647_11_gram642_run0_eq

def box36647_11_gram642 : Tree 11 := .close 4 0x6541619491549564
private theorem box36647_11_gram642_checked : box36647_11_gram642.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram638_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram642_run (by decide +kernel)

def box36647_11_gram638 : Tree 11 := .split 3 0x65a2a26565a2 4 6 (-174423483979418) box36647_11_gram639 box36647_11_gram642
private theorem box36647_11_gram638_checked : box36647_11_gram638.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram637_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram638_run box36647_11_gram638_left_eq box36647_11_gram638_right_eq box36647_11_gram639_checked box36647_11_gram642_checked

private def box36647_11_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram637_right.bind (run row36647Orientation.signs 3 0x65a2a26565a2))).map Grid.toRows)
private def box36647_11_gram643_run0 : Option (Grid 11) := box36647_11_gram643_run0Rows.map Grid.ofRows
private theorem box36647_11_gram643_run0_eq : (box36647_11_gram637_right.bind (run row36647Orientation.signs 3 0x65a2a26565a2)) = box36647_11_gram643_run0 := by decide +kernel

private theorem box36647_11_gram643_run : box36647_11_gram637_right.bind (run row36647Orientation.signs 3 0x65a2a26565a2) = box36647_11_gram643_run0 :=
  box36647_11_gram643_run0_eq

private def box36647_11_gram643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram643_run0 0 0 4 6 (-174423483979418) false).map Grid.toRows)
private def box36647_11_gram643_left : Option (Grid 11) := box36647_11_gram643_leftRows.map Grid.ofRows
private theorem box36647_11_gram643_left_eq : splitChild? row36647Orientation.signs box36647_11_gram643_run0 0 0 4 6 (-174423483979418) false = box36647_11_gram643_left := by decide +kernel

private def box36647_11_gram643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram643_run0 0 0 4 6 (-174423483979418) true).map Grid.toRows)
private def box36647_11_gram643_right : Option (Grid 11) := box36647_11_gram643_rightRows.map Grid.ofRows
private theorem box36647_11_gram643_right_eq : splitChild? row36647Orientation.signs box36647_11_gram643_run0 0 0 4 6 (-174423483979418) true = box36647_11_gram643_right := by decide +kernel

private def box36647_11_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram643_left.bind (run row36647Orientation.signs 8 0x92a6a96121656154618481a9a96121a66184986481a986a491a4a96442a6a496a46598648654))).map Grid.toRows)
private def box36647_11_gram644_run0 : Option (Grid 11) := box36647_11_gram644_run0Rows.map Grid.ofRows
private theorem box36647_11_gram644_run0_eq : (box36647_11_gram643_left.bind (run row36647Orientation.signs 8 0x92a6a96121656154618481a9a96121a66184986481a986a491a4a96442a6a496a46598648654)) = box36647_11_gram644_run0 := by decide +kernel

private def box36647_11_gram644_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram644_run0.bind (run row36647Orientation.signs 8 0x92a6a96121656154618481a9a96121a66184986481a9))).map Grid.toRows)
private def box36647_11_gram644_run8 : Option (Grid 11) := box36647_11_gram644_run8Rows.map Grid.ofRows
private theorem box36647_11_gram644_run8_eq : (box36647_11_gram644_run0.bind (run row36647Orientation.signs 8 0x92a6a96121656154618481a9a96121a66184986481a9)) = box36647_11_gram644_run8 := by decide +kernel

private def box36647_11_gram644_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram644_run8.bind (run row36647Orientation.signs 3 0x92a6a9612165))).map Grid.toRows)
private def box36647_11_gram644_run16 : Option (Grid 11) := box36647_11_gram644_run16Rows.map Grid.ofRows
private theorem box36647_11_gram644_run16_eq : (box36647_11_gram644_run8.bind (run row36647Orientation.signs 3 0x92a6a9612165)) = box36647_11_gram644_run16 := by decide +kernel

private theorem box36647_11_gram644_run : box36647_11_gram643_left.bind (run row36647Orientation.signs 19 0x92a6a96121656154618481a9a96121a66184986481a986a491a4a96442a6a496a46598648654) = box36647_11_gram644_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x92a6a96121656154618481a9a96121a66184986481a986a491a4a96442a6a496a46598648654 box36647_11_gram644_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x92a6a96121656154618481a9a96121a66184986481a9 box36647_11_gram644_run8_eq (box36647_11_gram644_run16_eq))

private def box36647_11_gram644_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram644_run16 0 0 4 5 (136994537865100) false).map Grid.toRows)
private def box36647_11_gram644_left : Option (Grid 11) := box36647_11_gram644_leftRows.map Grid.ofRows
private theorem box36647_11_gram644_left_eq : splitChild? row36647Orientation.signs box36647_11_gram644_run16 0 0 4 5 (136994537865100) false = box36647_11_gram644_left := by decide +kernel

private def box36647_11_gram644_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram644_run16 0 0 4 5 (136994537865100) true).map Grid.toRows)
private def box36647_11_gram644_right : Option (Grid 11) := box36647_11_gram644_rightRows.map Grid.ofRows
private theorem box36647_11_gram644_right_eq : splitChild? row36647Orientation.signs box36647_11_gram644_run16 0 0 4 5 (136994537865100) true = box36647_11_gram644_right := by decide +kernel

private def box36647_11_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram644_left.bind (run row36647Orientation.signs 8 0x8073874280427042405182a992a6749298425042a9614051502182a94265216561544251))).map Grid.toRows)
private def box36647_11_gram645_run0 : Option (Grid 11) := box36647_11_gram645_run0Rows.map Grid.ofRows
private theorem box36647_11_gram645_run0_eq : (box36647_11_gram644_left.bind (run row36647Orientation.signs 8 0x8073874280427042405182a992a6749298425042a9614051502182a94265216561544251)) = box36647_11_gram645_run0 := by decide +kernel

private def box36647_11_gram645_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram645_run0.bind (run row36647Orientation.signs 8 0x8073874280427042405182a992a6749298425042))).map Grid.toRows)
private def box36647_11_gram645_run8 : Option (Grid 11) := box36647_11_gram645_run8Rows.map Grid.ofRows
private theorem box36647_11_gram645_run8_eq : (box36647_11_gram645_run0.bind (run row36647Orientation.signs 8 0x8073874280427042405182a992a6749298425042)) = box36647_11_gram645_run8 := by decide +kernel

private def box36647_11_gram645_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram645_run8.bind (run row36647Orientation.signs 2 0x80738742))).map Grid.toRows)
private def box36647_11_gram645_run16 : Option (Grid 11) := box36647_11_gram645_run16Rows.map Grid.ofRows
private theorem box36647_11_gram645_run16_eq : (box36647_11_gram645_run8.bind (run row36647Orientation.signs 2 0x80738742)) = box36647_11_gram645_run16 := by decide +kernel

private theorem box36647_11_gram645_run : box36647_11_gram644_left.bind (run row36647Orientation.signs 18 0x8073874280427042405182a992a6749298425042a9614051502182a94265216561544251) = box36647_11_gram645_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x8073874280427042405182a992a6749298425042a9614051502182a94265216561544251 box36647_11_gram645_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x8073874280427042405182a992a6749298425042 box36647_11_gram645_run8_eq (box36647_11_gram645_run16_eq))

def box36647_11_gram645 : Tree 11 := .close 18 0x8073874280427042405182a992a6749298425042a9614051502182a94265216561544251
private theorem box36647_11_gram645_checked : box36647_11_gram645.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram644_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram645_run (by decide +kernel)

private def box36647_11_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram644_right.bind (run row36647Orientation.signs 8 0x40a880738742704282a974929842a042a961405182a992a692a491a4a0625042a9614251a465216591a46154a451))).map Grid.toRows)
private def box36647_11_gram646_run0 : Option (Grid 11) := box36647_11_gram646_run0Rows.map Grid.ofRows
private theorem box36647_11_gram646_run0_eq : (box36647_11_gram644_right.bind (run row36647Orientation.signs 8 0x40a880738742704282a974929842a042a961405182a992a692a491a4a0625042a9614251a465216591a46154a451)) = box36647_11_gram646_run0 := by decide +kernel

private def box36647_11_gram646_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram646_run0.bind (run row36647Orientation.signs 8 0x40a880738742704282a974929842a042a961405182a992a692a491a4a062))).map Grid.toRows)
private def box36647_11_gram646_run8 : Option (Grid 11) := box36647_11_gram646_run8Rows.map Grid.ofRows
private theorem box36647_11_gram646_run8_eq : (box36647_11_gram646_run0.bind (run row36647Orientation.signs 8 0x40a880738742704282a974929842a042a961405182a992a692a491a4a062)) = box36647_11_gram646_run8 := by decide +kernel

private def box36647_11_gram646_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram646_run8.bind (run row36647Orientation.signs 7 0x40a880738742704282a974929842))).map Grid.toRows)
private def box36647_11_gram646_run16 : Option (Grid 11) := box36647_11_gram646_run16Rows.map Grid.ofRows
private theorem box36647_11_gram646_run16_eq : (box36647_11_gram646_run8.bind (run row36647Orientation.signs 7 0x40a880738742704282a974929842)) = box36647_11_gram646_run16 := by decide +kernel

private theorem box36647_11_gram646_run : box36647_11_gram644_right.bind (run row36647Orientation.signs 23 0x40a880738742704282a974929842a042a961405182a992a692a491a4a0625042a9614251a465216591a46154a451) = box36647_11_gram646_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x40a880738742704282a974929842a042a961405182a992a692a491a4a0625042a9614251a465216591a46154a451 box36647_11_gram646_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x40a880738742704282a974929842a042a961405182a992a692a491a4a062 box36647_11_gram646_run8_eq (box36647_11_gram646_run16_eq))

def box36647_11_gram646 : Tree 11 := .close 23 0x40a880738742704282a974929842a042a961405182a992a692a491a4a0625042a9614251a465216591a46154a451
private theorem box36647_11_gram646_checked : box36647_11_gram646.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram644_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram646_run (by decide +kernel)

def box36647_11_gram644 : Tree 11 := .split 19 0x92a6a96121656154618481a9a96121a66184986481a986a491a4a96442a6a496a46598648654 4 5 (136994537865100) box36647_11_gram645 box36647_11_gram646
private theorem box36647_11_gram644_checked : box36647_11_gram644.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram643_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram644_run box36647_11_gram644_left_eq box36647_11_gram644_right_eq box36647_11_gram645_checked box36647_11_gram646_checked

private def box36647_11_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram643_right.bind (run row36647Orientation.signs 8 0x54a2a462546242512154425121a992a6426591a4a96442a6a465))).map Grid.toRows)
private def box36647_11_gram647_run0 : Option (Grid 11) := box36647_11_gram647_run0Rows.map Grid.ofRows
private theorem box36647_11_gram647_run0_eq : (box36647_11_gram643_right.bind (run row36647Orientation.signs 8 0x54a2a462546242512154425121a992a6426591a4a96442a6a465)) = box36647_11_gram647_run0 := by decide +kernel

private def box36647_11_gram647_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram647_run0.bind (run row36647Orientation.signs 5 0x54a2a462546242512154))).map Grid.toRows)
private def box36647_11_gram647_run8 : Option (Grid 11) := box36647_11_gram647_run8Rows.map Grid.ofRows
private theorem box36647_11_gram647_run8_eq : (box36647_11_gram647_run0.bind (run row36647Orientation.signs 5 0x54a2a462546242512154)) = box36647_11_gram647_run8 := by decide +kernel

private theorem box36647_11_gram647_run : box36647_11_gram643_right.bind (run row36647Orientation.signs 13 0x54a2a462546242512154425121a992a6426591a4a96442a6a465) = box36647_11_gram647_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x54a2a462546242512154425121a992a6426591a4a96442a6a465 box36647_11_gram647_run0_eq (box36647_11_gram647_run8_eq)

def box36647_11_gram647 : Tree 11 := .close 13 0x54a2a462546242512154425121a992a6426591a4a96442a6a465
private theorem box36647_11_gram647_checked : box36647_11_gram647.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram643_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram647_run (by decide +kernel)

def box36647_11_gram643 : Tree 11 := .split 3 0x65a2a26565a2 4 6 (-174423483979418) box36647_11_gram644 box36647_11_gram647
private theorem box36647_11_gram643_checked : box36647_11_gram643.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram637_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram643_run box36647_11_gram643_left_eq box36647_11_gram643_right_eq box36647_11_gram644_checked box36647_11_gram647_checked

def box36647_11_gram637 : Tree 11 := .split 4 0xa26565a261a5a265 4 5 (124518222493661) box36647_11_gram638 box36647_11_gram643
theorem box36647_11_gram637_checked : box36647_11_gram637.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram636_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram637_run box36647_11_gram637_left_eq box36647_11_gram637_right_eq box36647_11_gram638_checked box36647_11_gram643_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
