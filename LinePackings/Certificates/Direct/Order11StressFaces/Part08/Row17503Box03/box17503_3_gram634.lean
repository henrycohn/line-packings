module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

/-! # Gram checks for row 17503 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_3_gram634_run : box17503_3_gram594_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram594_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram594_right

private def box17503_3_gram634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram594_right 0 0 8 10 (-118754469714583) false).map Grid.toRows)
private def box17503_3_gram634_left : Option (Grid 11) := box17503_3_gram634_leftRows.map Grid.ofRows
private theorem box17503_3_gram634_left_eq : splitChild? row17503Orientation.signs box17503_3_gram594_right 0 0 8 10 (-118754469714583) false = box17503_3_gram634_left := by decide +kernel

private def box17503_3_gram634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram594_right 0 0 8 10 (-118754469714583) true).map Grid.toRows)
private def box17503_3_gram634_right : Option (Grid 11) := box17503_3_gram634_rightRows.map Grid.ofRows
private theorem box17503_3_gram634_right_eq : splitChild? row17503Orientation.signs box17503_3_gram594_right 0 0 8 10 (-118754469714583) true = box17503_3_gram634_right := by decide +kernel

private def box17503_3_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram634_left.bind (run row17503Orientation.signs 8 0xa94191a4a941619454a353a891a454a14381a371a94191a851a8a28591a451a4718387a184a1a981))).map Grid.toRows)
private def box17503_3_gram635_run0 : Option (Grid 11) := box17503_3_gram635_run0Rows.map Grid.ofRows
private theorem box17503_3_gram635_run0_eq : (box17503_3_gram634_left.bind (run row17503Orientation.signs 8 0xa94191a4a941619454a353a891a454a14381a371a94191a851a8a28591a451a4718387a184a1a981)) = box17503_3_gram635_run0 := by decide +kernel

private def box17503_3_gram635_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram635_run0.bind (run row17503Orientation.signs 8 0xa94191a4a941619454a353a891a454a14381a371a94191a8))).map Grid.toRows)
private def box17503_3_gram635_run8 : Option (Grid 11) := box17503_3_gram635_run8Rows.map Grid.ofRows
private theorem box17503_3_gram635_run8_eq : (box17503_3_gram635_run0.bind (run row17503Orientation.signs 8 0xa94191a4a941619454a353a891a454a14381a371a94191a8)) = box17503_3_gram635_run8 := by decide +kernel

private def box17503_3_gram635_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram635_run8.bind (run row17503Orientation.signs 4 0xa94191a4a9416194))).map Grid.toRows)
private def box17503_3_gram635_run16 : Option (Grid 11) := box17503_3_gram635_run16Rows.map Grid.ofRows
private theorem box17503_3_gram635_run16_eq : (box17503_3_gram635_run8.bind (run row17503Orientation.signs 4 0xa94191a4a9416194)) = box17503_3_gram635_run16 := by decide +kernel

private theorem box17503_3_gram635_run : box17503_3_gram634_left.bind (run row17503Orientation.signs 20 0xa94191a4a941619454a353a891a454a14381a371a94191a851a8a28591a451a4718387a184a1a981) = box17503_3_gram635_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa94191a4a941619454a353a891a454a14381a371a94191a851a8a28591a451a4718387a184a1a981 box17503_3_gram635_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa94191a4a941619454a353a891a454a14381a371a94191a8 box17503_3_gram635_run8_eq (box17503_3_gram635_run16_eq))

private def box17503_3_gram635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram635_run16 0 0 1 8 (121256414159129) false).map Grid.toRows)
private def box17503_3_gram635_left : Option (Grid 11) := box17503_3_gram635_leftRows.map Grid.ofRows
private theorem box17503_3_gram635_left_eq : splitChild? row17503Orientation.signs box17503_3_gram635_run16 0 0 1 8 (121256414159129) false = box17503_3_gram635_left := by decide +kernel

private def box17503_3_gram635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram635_run16 0 0 1 8 (121256414159129) true).map Grid.toRows)
private def box17503_3_gram635_right : Option (Grid 11) := box17503_3_gram635_rightRows.map Grid.ofRows
private theorem box17503_3_gram635_right_eq : splitChild? row17503Orientation.signs box17503_3_gram635_run16 0 0 1 8 (121256414159129) true = box17503_3_gram635_right := by decide +kernel

private def box17503_3_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram635_left.bind (run row17503Orientation.signs 8 0x312032a9a28521a482a3a25342533240429654a39271648053a860529781438140818671a371425150a8519895a392a37183504387a184a184919381a08140818031))).map Grid.toRows)
private def box17503_3_gram636_run0 : Option (Grid 11) := box17503_3_gram636_run0Rows.map Grid.ofRows
private theorem box17503_3_gram636_run0_eq : (box17503_3_gram635_left.bind (run row17503Orientation.signs 8 0x312032a9a28521a482a3a25342533240429654a39271648053a860529781438140818671a371425150a8519895a392a37183504387a184a184919381a08140818031)) = box17503_3_gram636_run0 := by decide +kernel

private def box17503_3_gram636_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram636_run0.bind (run row17503Orientation.signs 8 0x312032a9a28521a482a3a25342533240429654a39271648053a860529781438140818671a371425150a8519895a392a37183))).map Grid.toRows)
private def box17503_3_gram636_run8 : Option (Grid 11) := box17503_3_gram636_run8Rows.map Grid.ofRows
private theorem box17503_3_gram636_run8_eq : (box17503_3_gram636_run0.bind (run row17503Orientation.signs 8 0x312032a9a28521a482a3a25342533240429654a39271648053a860529781438140818671a371425150a8519895a392a37183)) = box17503_3_gram636_run8 := by decide +kernel

private def box17503_3_gram636_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram636_run8.bind (run row17503Orientation.signs 8 0x312032a9a28521a482a3a25342533240429654a39271648053a86052978143814081))).map Grid.toRows)
private def box17503_3_gram636_run16 : Option (Grid 11) := box17503_3_gram636_run16Rows.map Grid.ofRows
private theorem box17503_3_gram636_run16_eq : (box17503_3_gram636_run8.bind (run row17503Orientation.signs 8 0x312032a9a28521a482a3a25342533240429654a39271648053a86052978143814081)) = box17503_3_gram636_run16 := by decide +kernel

private def box17503_3_gram636_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram636_run16.bind (run row17503Orientation.signs 8 0x312032a9a28521a482a3a253425332404296))).map Grid.toRows)
private def box17503_3_gram636_run24 : Option (Grid 11) := box17503_3_gram636_run24Rows.map Grid.ofRows
private theorem box17503_3_gram636_run24_eq : (box17503_3_gram636_run16.bind (run row17503Orientation.signs 8 0x312032a9a28521a482a3a253425332404296)) = box17503_3_gram636_run24 := by decide +kernel

private def box17503_3_gram636_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram636_run24.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_3_gram636_run32 : Option (Grid 11) := box17503_3_gram636_run32Rows.map Grid.ofRows
private theorem box17503_3_gram636_run32_eq : (box17503_3_gram636_run24.bind (run row17503Orientation.signs 1 0x3120)) = box17503_3_gram636_run32 := by decide +kernel

private theorem box17503_3_gram636_run : box17503_3_gram635_left.bind (run row17503Orientation.signs 33 0x312032a9a28521a482a3a25342533240429654a39271648053a860529781438140818671a371425150a8519895a392a37183504387a184a184919381a08140818031) = box17503_3_gram636_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x312032a9a28521a482a3a25342533240429654a39271648053a860529781438140818671a371425150a8519895a392a37183504387a184a184919381a08140818031 box17503_3_gram636_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x312032a9a28521a482a3a25342533240429654a39271648053a860529781438140818671a371425150a8519895a392a37183 box17503_3_gram636_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x312032a9a28521a482a3a25342533240429654a39271648053a86052978143814081 box17503_3_gram636_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x312032a9a28521a482a3a253425332404296 box17503_3_gram636_run24_eq (box17503_3_gram636_run32_eq))))

def box17503_3_gram636 : Tree 11 := .close 33 0x312032a9a28521a482a3a25342533240429654a39271648053a860529781438140818671a371425150a8519895a392a37183504387a184a184919381a08140818031
private theorem box17503_3_gram636_checked : box17503_3_gram636.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram635_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram636_run (by decide +kernel)

private def box17503_3_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram635_right.bind (run row17503Orientation.signs 8 0x729197817261213061a8619886a7329591a495a392a387a1a9819381))).map Grid.toRows)
private def box17503_3_gram637_run0 : Option (Grid 11) := box17503_3_gram637_run0Rows.map Grid.ofRows
private theorem box17503_3_gram637_run0_eq : (box17503_3_gram635_right.bind (run row17503Orientation.signs 8 0x729197817261213061a8619886a7329591a495a392a387a1a9819381)) = box17503_3_gram637_run0 := by decide +kernel

private def box17503_3_gram637_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram637_run0.bind (run row17503Orientation.signs 6 0x729197817261213061a86198))).map Grid.toRows)
private def box17503_3_gram637_run8 : Option (Grid 11) := box17503_3_gram637_run8Rows.map Grid.ofRows
private theorem box17503_3_gram637_run8_eq : (box17503_3_gram637_run0.bind (run row17503Orientation.signs 6 0x729197817261213061a86198)) = box17503_3_gram637_run8 := by decide +kernel

private theorem box17503_3_gram637_run : box17503_3_gram635_right.bind (run row17503Orientation.signs 14 0x729197817261213061a8619886a7329591a495a392a387a1a9819381) = box17503_3_gram637_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x729197817261213061a8619886a7329591a495a392a387a1a9819381 box17503_3_gram637_run0_eq (box17503_3_gram637_run8_eq)

def box17503_3_gram637 : Tree 11 := .close 14 0x729197817261213061a8619886a7329591a495a392a387a1a9819381
private theorem box17503_3_gram637_checked : box17503_3_gram637.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram635_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram637_run (by decide +kernel)

def box17503_3_gram635 : Tree 11 := .split 20 0xa94191a4a941619454a353a891a454a14381a371a94191a851a8a28591a451a4718387a184a1a981 1 8 (121256414159129) box17503_3_gram636 box17503_3_gram637
private theorem box17503_3_gram635_checked : box17503_3_gram635.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram634_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram635_run box17503_3_gram635_left_eq box17503_3_gram635_right_eq box17503_3_gram636_checked box17503_3_gram637_checked

private def box17503_3_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram634_right.bind (run row17503Orientation.signs 5 0x91a4a98191a4a98191a4))).map Grid.toRows)
private def box17503_3_gram638_run0 : Option (Grid 11) := box17503_3_gram638_run0Rows.map Grid.ofRows
private theorem box17503_3_gram638_run0_eq : (box17503_3_gram634_right.bind (run row17503Orientation.signs 5 0x91a4a98191a4a98191a4)) = box17503_3_gram638_run0 := by decide +kernel

private theorem box17503_3_gram638_run : box17503_3_gram634_right.bind (run row17503Orientation.signs 5 0x91a4a98191a4a98191a4) = box17503_3_gram638_run0 :=
  box17503_3_gram638_run0_eq

private def box17503_3_gram638_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram638_run0 0 0 1 8 (121256414159129) false).map Grid.toRows)
private def box17503_3_gram638_left : Option (Grid 11) := box17503_3_gram638_leftRows.map Grid.ofRows
private theorem box17503_3_gram638_left_eq : splitChild? row17503Orientation.signs box17503_3_gram638_run0 0 0 1 8 (121256414159129) false = box17503_3_gram638_left := by decide +kernel

private def box17503_3_gram638_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram638_run0 0 0 1 8 (121256414159129) true).map Grid.toRows)
private def box17503_3_gram638_right : Option (Grid 11) := box17503_3_gram638_rightRows.map Grid.ofRows
private theorem box17503_3_gram638_right_eq : splitChild? row17503Orientation.signs box17503_3_gram638_run0 0 0 1 8 (121256414159129) true = box17503_3_gram638_right := by decide +kernel

private def box17503_3_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram638_left.bind (run row17503Orientation.signs 8 0x91a451a4438153a851a884a1a981a3818031))).map Grid.toRows)
private def box17503_3_gram639_run0 : Option (Grid 11) := box17503_3_gram639_run0Rows.map Grid.ofRows
private theorem box17503_3_gram639_run0_eq : (box17503_3_gram638_left.bind (run row17503Orientation.signs 8 0x91a451a4438153a851a884a1a981a3818031)) = box17503_3_gram639_run0 := by decide +kernel

private def box17503_3_gram639_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram639_run0.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_3_gram639_run8 : Option (Grid 11) := box17503_3_gram639_run8Rows.map Grid.ofRows
private theorem box17503_3_gram639_run8_eq : (box17503_3_gram639_run0.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_3_gram639_run8 := by decide +kernel

private theorem box17503_3_gram639_run : box17503_3_gram638_left.bind (run row17503Orientation.signs 9 0x91a451a4438153a851a884a1a981a3818031) = box17503_3_gram639_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x91a451a4438153a851a884a1a981a3818031 box17503_3_gram639_run0_eq (box17503_3_gram639_run8_eq)

private def box17503_3_gram639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram639_run8 0 0 1 10 (183073406781041) false).map Grid.toRows)
private def box17503_3_gram639_left : Option (Grid 11) := box17503_3_gram639_leftRows.map Grid.ofRows
private theorem box17503_3_gram639_left_eq : splitChild? row17503Orientation.signs box17503_3_gram639_run8 0 0 1 10 (183073406781041) false = box17503_3_gram639_left := by decide +kernel

private def box17503_3_gram639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram639_run8 0 0 1 10 (183073406781041) true).map Grid.toRows)
private def box17503_3_gram639_right : Option (Grid 11) := box17503_3_gram639_rightRows.map Grid.ofRows
private theorem box17503_3_gram639_right_eq : splitChild? row17503Orientation.signs box17503_3_gram639_run8 0 0 1 10 (183073406781041) true = box17503_3_gram639_right := by decide +kernel

private def box17503_3_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram639_left.bind (run row17503Orientation.signs 5 0x50434381408184a154a1))).map Grid.toRows)
private def box17503_3_gram640_run0 : Option (Grid 11) := box17503_3_gram640_run0Rows.map Grid.ofRows
private theorem box17503_3_gram640_run0_eq : (box17503_3_gram639_left.bind (run row17503Orientation.signs 5 0x50434381408184a154a1)) = box17503_3_gram640_run0 := by decide +kernel

private theorem box17503_3_gram640_run : box17503_3_gram639_left.bind (run row17503Orientation.signs 5 0x50434381408184a154a1) = box17503_3_gram640_run0 :=
  box17503_3_gram640_run0_eq

private def box17503_3_gram640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram640_run0 0 0 8 10 (-105890682301291) false).map Grid.toRows)
private def box17503_3_gram640_left : Option (Grid 11) := box17503_3_gram640_leftRows.map Grid.ofRows
private theorem box17503_3_gram640_left_eq : splitChild? row17503Orientation.signs box17503_3_gram640_run0 0 0 8 10 (-105890682301291) false = box17503_3_gram640_left := by decide +kernel

private def box17503_3_gram640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram640_run0 0 0 8 10 (-105890682301291) true).map Grid.toRows)
private def box17503_3_gram640_right : Option (Grid 11) := box17503_3_gram640_rightRows.map Grid.ofRows
private theorem box17503_3_gram640_right_eq : splitChild? row17503Orientation.signs box17503_3_gram640_run0 0 0 8 10 (-105890682301291) true = box17503_3_gram640_right := by decide +kernel

private def box17503_3_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram640_left.bind (run row17503Orientation.signs 8 0x9130931091a49052938190819271a94192319031215095a891a85198a98591a495a3a98197819381a98591a495439381a94191a8a98591a49543a981938153a891a454a34381a371a94153a891a851a850a891a4718387a184a1a981a381a081))).map Grid.toRows)
private def box17503_3_gram641_run0 : Option (Grid 11) := box17503_3_gram641_run0Rows.map Grid.ofRows
private theorem box17503_3_gram641_run0_eq : (box17503_3_gram640_left.bind (run row17503Orientation.signs 8 0x9130931091a49052938190819271a94192319031215095a891a85198a98591a495a3a98197819381a98591a495439381a94191a8a98591a49543a981938153a891a454a34381a371a94153a891a851a850a891a4718387a184a1a981a381a081)) = box17503_3_gram641_run0 := by decide +kernel

private def box17503_3_gram641_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram641_run0.bind (run row17503Orientation.signs 8 0x9130931091a49052938190819271a94192319031215095a891a85198a98591a495a3a98197819381a98591a495439381a94191a8a98591a49543a981938153a891a454a34381a371a94153a891a851a8))).map Grid.toRows)
private def box17503_3_gram641_run8 : Option (Grid 11) := box17503_3_gram641_run8Rows.map Grid.ofRows
private theorem box17503_3_gram641_run8_eq : (box17503_3_gram641_run0.bind (run row17503Orientation.signs 8 0x9130931091a49052938190819271a94192319031215095a891a85198a98591a495a3a98197819381a98591a495439381a94191a8a98591a49543a981938153a891a454a34381a371a94153a891a851a8)) = box17503_3_gram641_run8 := by decide +kernel

private def box17503_3_gram641_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram641_run8.bind (run row17503Orientation.signs 8 0x9130931091a49052938190819271a94192319031215095a891a85198a98591a495a3a98197819381a98591a495439381a94191a8a98591a49543a981938153a8))).map Grid.toRows)
private def box17503_3_gram641_run16 : Option (Grid 11) := box17503_3_gram641_run16Rows.map Grid.ofRows
private theorem box17503_3_gram641_run16_eq : (box17503_3_gram641_run8.bind (run row17503Orientation.signs 8 0x9130931091a49052938190819271a94192319031215095a891a85198a98591a495a3a98197819381a98591a495439381a94191a8a98591a49543a981938153a8)) = box17503_3_gram641_run16 := by decide +kernel

private def box17503_3_gram641_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram641_run16.bind (run row17503Orientation.signs 8 0x9130931091a49052938190819271a94192319031215095a891a85198a98591a495a3a98197819381a98591a495439381))).map Grid.toRows)
private def box17503_3_gram641_run24 : Option (Grid 11) := box17503_3_gram641_run24Rows.map Grid.ofRows
private theorem box17503_3_gram641_run24_eq : (box17503_3_gram641_run16.bind (run row17503Orientation.signs 8 0x9130931091a49052938190819271a94192319031215095a891a85198a98591a495a3a98197819381a98591a495439381)) = box17503_3_gram641_run24 := by decide +kernel

private def box17503_3_gram641_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram641_run24.bind (run row17503Orientation.signs 8 0x9130931091a49052938190819271a94192319031215095a891a85198a98591a4))).map Grid.toRows)
private def box17503_3_gram641_run32 : Option (Grid 11) := box17503_3_gram641_run32Rows.map Grid.ofRows
private theorem box17503_3_gram641_run32_eq : (box17503_3_gram641_run24.bind (run row17503Orientation.signs 8 0x9130931091a49052938190819271a94192319031215095a891a85198a98591a4)) = box17503_3_gram641_run32 := by decide +kernel

private def box17503_3_gram641_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram641_run32.bind (run row17503Orientation.signs 8 0x9130931091a49052938190819271a941))).map Grid.toRows)
private def box17503_3_gram641_run40 : Option (Grid 11) := box17503_3_gram641_run40Rows.map Grid.ofRows
private theorem box17503_3_gram641_run40_eq : (box17503_3_gram641_run32.bind (run row17503Orientation.signs 8 0x9130931091a49052938190819271a941)) = box17503_3_gram641_run40 := by decide +kernel

private theorem box17503_3_gram641_run : box17503_3_gram640_left.bind (run row17503Orientation.signs 48 0x9130931091a49052938190819271a94192319031215095a891a85198a98591a495a3a98197819381a98591a495439381a94191a8a98591a49543a981938153a891a454a34381a371a94153a891a851a850a891a4718387a184a1a981a381a081) = box17503_3_gram641_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x9130931091a49052938190819271a94192319031215095a891a85198a98591a495a3a98197819381a98591a495439381a94191a8a98591a49543a981938153a891a454a34381a371a94153a891a851a850a891a4718387a184a1a981a381a081 box17503_3_gram641_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x9130931091a49052938190819271a94192319031215095a891a85198a98591a495a3a98197819381a98591a495439381a94191a8a98591a49543a981938153a891a454a34381a371a94153a891a851a8 box17503_3_gram641_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x9130931091a49052938190819271a94192319031215095a891a85198a98591a495a3a98197819381a98591a495439381a94191a8a98591a49543a981938153a8 box17503_3_gram641_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x9130931091a49052938190819271a94192319031215095a891a85198a98591a495a3a98197819381a98591a495439381 box17503_3_gram641_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x9130931091a49052938190819271a94192319031215095a891a85198a98591a4 box17503_3_gram641_run32_eq (box17503_3_gram641_run40_eq)))))

def box17503_3_gram641 : Tree 11 := .close 48 0x9130931091a49052938190819271a94192319031215095a891a85198a98591a495a3a98197819381a98591a495439381a94191a8a98591a49543a981938153a891a454a34381a371a94153a891a851a850a891a4718387a184a1a981a381a081
private theorem box17503_3_gram641_checked : box17503_3_gram641.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram640_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram641_run (by decide +kernel)

private def box17503_3_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram640_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_3_gram642_run0 : Option (Grid 11) := box17503_3_gram642_run0Rows.map Grid.ofRows
private theorem box17503_3_gram642_run0_eq : (box17503_3_gram640_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_3_gram642_run0 := by decide +kernel

private theorem box17503_3_gram642_run : box17503_3_gram640_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_3_gram642_run0 :=
  box17503_3_gram642_run0_eq

private def box17503_3_gram642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram642_run0 0 0 1 8 (108809617486595) false).map Grid.toRows)
private def box17503_3_gram642_left : Option (Grid 11) := box17503_3_gram642_leftRows.map Grid.ofRows
private theorem box17503_3_gram642_left_eq : splitChild? row17503Orientation.signs box17503_3_gram642_run0 0 0 1 8 (108809617486595) false = box17503_3_gram642_left := by decide +kernel

private def box17503_3_gram642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram642_run0 0 0 1 8 (108809617486595) true).map Grid.toRows)
private def box17503_3_gram642_right : Option (Grid 11) := box17503_3_gram642_rightRows.map Grid.ofRows
private theorem box17503_3_gram642_right_eq : splitChild? row17503Orientation.signs box17503_3_gram642_run0 0 0 1 8 (108809617486595) true = box17503_3_gram642_right := by decide +kernel

private def box17503_3_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram642_left.bind (run row17503Orientation.signs 8 0x321032a92198a285928591a482a0a250215095a850a85198a98595a3a943a38193814381a0818031))).map Grid.toRows)
private def box17503_3_gram643_run0 : Option (Grid 11) := box17503_3_gram643_run0Rows.map Grid.ofRows
private theorem box17503_3_gram643_run0_eq : (box17503_3_gram642_left.bind (run row17503Orientation.signs 8 0x321032a92198a285928591a482a0a250215095a850a85198a98595a3a943a38193814381a0818031)) = box17503_3_gram643_run0 := by decide +kernel

private def box17503_3_gram643_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram643_run0.bind (run row17503Orientation.signs 8 0x321032a92198a285928591a482a0a250215095a850a85198))).map Grid.toRows)
private def box17503_3_gram643_run8 : Option (Grid 11) := box17503_3_gram643_run8Rows.map Grid.ofRows
private theorem box17503_3_gram643_run8_eq : (box17503_3_gram643_run0.bind (run row17503Orientation.signs 8 0x321032a92198a285928591a482a0a250215095a850a85198)) = box17503_3_gram643_run8 := by decide +kernel

private def box17503_3_gram643_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram643_run8.bind (run row17503Orientation.signs 4 0x321032a92198a285))).map Grid.toRows)
private def box17503_3_gram643_run16 : Option (Grid 11) := box17503_3_gram643_run16Rows.map Grid.ofRows
private theorem box17503_3_gram643_run16_eq : (box17503_3_gram643_run8.bind (run row17503Orientation.signs 4 0x321032a92198a285)) = box17503_3_gram643_run16 := by decide +kernel

private theorem box17503_3_gram643_run : box17503_3_gram642_left.bind (run row17503Orientation.signs 20 0x321032a92198a285928591a482a0a250215095a850a85198a98595a3a943a38193814381a0818031) = box17503_3_gram643_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x321032a92198a285928591a482a0a250215095a850a85198a98595a3a943a38193814381a0818031 box17503_3_gram643_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a92198a285928591a482a0a250215095a850a85198 box17503_3_gram643_run8_eq (box17503_3_gram643_run16_eq))

def box17503_3_gram643 : Tree 11 := .close 20 0x321032a92198a285928591a482a0a250215095a850a85198a98595a3a943a38193814381a0818031
private theorem box17503_3_gram643_checked : box17503_3_gram643.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram642_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram643_run (by decide +kernel)

private def box17503_3_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram642_right.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a492a3a943938182a0a250215091a851a850a85198a98591a495a3a943a38193814381a0818031))).map Grid.toRows)
private def box17503_3_gram644_run0 : Option (Grid 11) := box17503_3_gram644_run0Rows.map Grid.ofRows
private theorem box17503_3_gram644_run0_eq : (box17503_3_gram642_right.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a492a3a943938182a0a250215091a851a850a85198a98591a495a3a943a38193814381a0818031)) = box17503_3_gram644_run0 := by decide +kernel

private def box17503_3_gram644_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram644_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a492a3a943938182a0a250215091a851a850a85198a985))).map Grid.toRows)
private def box17503_3_gram644_run8 : Option (Grid 11) := box17503_3_gram644_run8Rows.map Grid.ofRows
private theorem box17503_3_gram644_run8_eq : (box17503_3_gram644_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a492a3a943938182a0a250215091a851a850a85198a985)) = box17503_3_gram644_run8 := by decide +kernel

private def box17503_3_gram644_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram644_run8.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a492a3a9439381))).map Grid.toRows)
private def box17503_3_gram644_run16 : Option (Grid 11) := box17503_3_gram644_run16Rows.map Grid.ofRows
private theorem box17503_3_gram644_run16_eq : (box17503_3_gram644_run8.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a492a3a9439381)) = box17503_3_gram644_run16 := by decide +kernel

private theorem box17503_3_gram644_run : box17503_3_gram642_right.bind (run row17503Orientation.signs 24 0x321032a921a9a28591a492a3a943938182a0a250215091a851a850a85198a98591a495a3a943a38193814381a0818031) = box17503_3_gram644_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x321032a921a9a28591a492a3a943938182a0a250215091a851a850a85198a98591a495a3a943a38193814381a0818031 box17503_3_gram644_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x321032a921a9a28591a492a3a943938182a0a250215091a851a850a85198a985 box17503_3_gram644_run8_eq (box17503_3_gram644_run16_eq))

def box17503_3_gram644 : Tree 11 := .close 24 0x321032a921a9a28591a492a3a943938182a0a250215091a851a850a85198a98591a495a3a943a38193814381a0818031
private theorem box17503_3_gram644_checked : box17503_3_gram644.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram642_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram644_run (by decide +kernel)

def box17503_3_gram642 : Tree 11 := .split 1 0x91a8 1 8 (108809617486595) box17503_3_gram643 box17503_3_gram644
private theorem box17503_3_gram642_checked : box17503_3_gram642.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram640_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram642_run box17503_3_gram642_left_eq box17503_3_gram642_right_eq box17503_3_gram643_checked box17503_3_gram644_checked

def box17503_3_gram640 : Tree 11 := .split 5 0x50434381408184a154a1 8 10 (-105890682301291) box17503_3_gram641 box17503_3_gram642
private theorem box17503_3_gram640_checked : box17503_3_gram640.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram639_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram640_run box17503_3_gram640_left_eq box17503_3_gram640_right_eq box17503_3_gram641_checked box17503_3_gram642_checked

private def box17503_3_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram639_right.bind (run row17503Orientation.signs 8 0x9321218082403240213042968295329591a495a3a391a981938192719761923142502150519891a4619495a34253a9439781938142516480612053a891a85198a98591a495a354a3a943605293814381a37153a891a850a886a791a450a454a3718387a184a154a140a1a981a381a081a031))).map Grid.toRows)
private def box17503_3_gram645_run0 : Option (Grid 11) := box17503_3_gram645_run0Rows.map Grid.ofRows
private theorem box17503_3_gram645_run0_eq : (box17503_3_gram639_right.bind (run row17503Orientation.signs 8 0x9321218082403240213042968295329591a495a3a391a981938192719761923142502150519891a4619495a34253a9439781938142516480612053a891a85198a98591a495a354a3a943605293814381a37153a891a850a886a791a450a454a3718387a184a154a140a1a981a381a081a031)) = box17503_3_gram645_run0 := by decide +kernel

private def box17503_3_gram645_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram645_run0.bind (run row17503Orientation.signs 8 0x9321218082403240213042968295329591a495a3a391a981938192719761923142502150519891a4619495a34253a9439781938142516480612053a891a85198a98591a495a354a3a943605293814381a37153a891a850a886a791a450a454a37183))).map Grid.toRows)
private def box17503_3_gram645_run8 : Option (Grid 11) := box17503_3_gram645_run8Rows.map Grid.ofRows
private theorem box17503_3_gram645_run8_eq : (box17503_3_gram645_run0.bind (run row17503Orientation.signs 8 0x9321218082403240213042968295329591a495a3a391a981938192719761923142502150519891a4619495a34253a9439781938142516480612053a891a85198a98591a495a354a3a943605293814381a37153a891a850a886a791a450a454a37183)) = box17503_3_gram645_run8 := by decide +kernel

private def box17503_3_gram645_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram645_run8.bind (run row17503Orientation.signs 8 0x9321218082403240213042968295329591a495a3a391a981938192719761923142502150519891a4619495a34253a9439781938142516480612053a891a85198a98591a495a354a3a943605293814381a371))).map Grid.toRows)
private def box17503_3_gram645_run16 : Option (Grid 11) := box17503_3_gram645_run16Rows.map Grid.ofRows
private theorem box17503_3_gram645_run16_eq : (box17503_3_gram645_run8.bind (run row17503Orientation.signs 8 0x9321218082403240213042968295329591a495a3a391a981938192719761923142502150519891a4619495a34253a9439781938142516480612053a891a85198a98591a495a354a3a943605293814381a371)) = box17503_3_gram645_run16 := by decide +kernel

private def box17503_3_gram645_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram645_run16.bind (run row17503Orientation.signs 8 0x9321218082403240213042968295329591a495a3a391a981938192719761923142502150519891a4619495a34253a9439781938142516480612053a891a85198a985))).map Grid.toRows)
private def box17503_3_gram645_run24 : Option (Grid 11) := box17503_3_gram645_run24Rows.map Grid.ofRows
private theorem box17503_3_gram645_run24_eq : (box17503_3_gram645_run16.bind (run row17503Orientation.signs 8 0x9321218082403240213042968295329591a495a3a391a981938192719761923142502150519891a4619495a34253a9439781938142516480612053a891a85198a985)) = box17503_3_gram645_run24 := by decide +kernel

private def box17503_3_gram645_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram645_run24.bind (run row17503Orientation.signs 8 0x9321218082403240213042968295329591a495a3a391a981938192719761923142502150519891a4619495a34253a9439781))).map Grid.toRows)
private def box17503_3_gram645_run32 : Option (Grid 11) := box17503_3_gram645_run32Rows.map Grid.ofRows
private theorem box17503_3_gram645_run32_eq : (box17503_3_gram645_run24.bind (run row17503Orientation.signs 8 0x9321218082403240213042968295329591a495a3a391a981938192719761923142502150519891a4619495a34253a9439781)) = box17503_3_gram645_run32 := by decide +kernel

private def box17503_3_gram645_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram645_run32.bind (run row17503Orientation.signs 8 0x9321218082403240213042968295329591a495a3a391a98193819271976192314250))).map Grid.toRows)
private def box17503_3_gram645_run40 : Option (Grid 11) := box17503_3_gram645_run40Rows.map Grid.ofRows
private theorem box17503_3_gram645_run40_eq : (box17503_3_gram645_run32.bind (run row17503Orientation.signs 8 0x9321218082403240213042968295329591a495a3a391a98193819271976192314250)) = box17503_3_gram645_run40 := by decide +kernel

private def box17503_3_gram645_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram645_run40.bind (run row17503Orientation.signs 8 0x9321218082403240213042968295329591a4))).map Grid.toRows)
private def box17503_3_gram645_run48 : Option (Grid 11) := box17503_3_gram645_run48Rows.map Grid.ofRows
private theorem box17503_3_gram645_run48_eq : (box17503_3_gram645_run40.bind (run row17503Orientation.signs 8 0x9321218082403240213042968295329591a4)) = box17503_3_gram645_run48 := by decide +kernel

private def box17503_3_gram645_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram645_run48.bind (run row17503Orientation.signs 1 0x9321))).map Grid.toRows)
private def box17503_3_gram645_run56 : Option (Grid 11) := box17503_3_gram645_run56Rows.map Grid.ofRows
private theorem box17503_3_gram645_run56_eq : (box17503_3_gram645_run48.bind (run row17503Orientation.signs 1 0x9321)) = box17503_3_gram645_run56 := by decide +kernel

private theorem box17503_3_gram645_run : box17503_3_gram639_right.bind (run row17503Orientation.signs 57 0x9321218082403240213042968295329591a495a3a391a981938192719761923142502150519891a4619495a34253a9439781938142516480612053a891a85198a98591a495a354a3a943605293814381a37153a891a850a886a791a450a454a3718387a184a154a140a1a981a381a081a031) = box17503_3_gram645_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0x9321218082403240213042968295329591a495a3a391a981938192719761923142502150519891a4619495a34253a9439781938142516480612053a891a85198a98591a495a354a3a943605293814381a37153a891a850a886a791a450a454a3718387a184a154a140a1a981a381a081a031 box17503_3_gram645_run0_eq (run_from_eq row17503Orientation.signs 8 41 0x9321218082403240213042968295329591a495a3a391a981938192719761923142502150519891a4619495a34253a9439781938142516480612053a891a85198a98591a495a354a3a943605293814381a37153a891a850a886a791a450a454a37183 box17503_3_gram645_run8_eq (run_from_eq row17503Orientation.signs 8 33 0x9321218082403240213042968295329591a495a3a391a981938192719761923142502150519891a4619495a34253a9439781938142516480612053a891a85198a98591a495a354a3a943605293814381a371 box17503_3_gram645_run16_eq (run_from_eq row17503Orientation.signs 8 25 0x9321218082403240213042968295329591a495a3a391a981938192719761923142502150519891a4619495a34253a9439781938142516480612053a891a85198a985 box17503_3_gram645_run24_eq (run_from_eq row17503Orientation.signs 8 17 0x9321218082403240213042968295329591a495a3a391a981938192719761923142502150519891a4619495a34253a9439781 box17503_3_gram645_run32_eq (run_from_eq row17503Orientation.signs 8 9 0x9321218082403240213042968295329591a495a3a391a98193819271976192314250 box17503_3_gram645_run40_eq (run_from_eq row17503Orientation.signs 8 1 0x9321218082403240213042968295329591a4 box17503_3_gram645_run48_eq (box17503_3_gram645_run56_eq)))))))

def box17503_3_gram645 : Tree 11 := .close 57 0x9321218082403240213042968295329591a495a3a391a981938192719761923142502150519891a4619495a34253a9439781938142516480612053a891a85198a98591a495a354a3a943605293814381a37153a891a850a886a791a450a454a3718387a184a154a140a1a981a381a081a031
private theorem box17503_3_gram645_checked : box17503_3_gram645.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram639_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram645_run (by decide +kernel)

def box17503_3_gram639 : Tree 11 := .split 9 0x91a451a4438153a851a884a1a981a3818031 1 10 (183073406781041) box17503_3_gram640 box17503_3_gram645
private theorem box17503_3_gram639_checked : box17503_3_gram639.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram638_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram639_run box17503_3_gram639_left_eq box17503_3_gram639_right_eq box17503_3_gram640_checked box17503_3_gram645_checked

private def box17503_3_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram638_right.bind (run row17503Orientation.signs 8 0x82717261829092802130612032a8619882a5a29390526052a39193819271a94192319031215095a850a8a198519891a4a19495a397819381a941503153a891a85198a98591a495a39381a371a94153a891a891a4718387a1a981a381a0818031))).map Grid.toRows)
private def box17503_3_gram646_run0 : Option (Grid 11) := box17503_3_gram646_run0Rows.map Grid.ofRows
private theorem box17503_3_gram646_run0_eq : (box17503_3_gram638_right.bind (run row17503Orientation.signs 8 0x82717261829092802130612032a8619882a5a29390526052a39193819271a94192319031215095a850a8a198519891a4a19495a397819381a941503153a891a85198a98591a495a39381a371a94153a891a891a4718387a1a981a381a0818031)) = box17503_3_gram646_run0 := by decide +kernel

private def box17503_3_gram646_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram646_run0.bind (run row17503Orientation.signs 8 0x82717261829092802130612032a8619882a5a29390526052a39193819271a94192319031215095a850a8a198519891a4a19495a397819381a941503153a891a85198a98591a495a39381a371a94153a8))).map Grid.toRows)
private def box17503_3_gram646_run8 : Option (Grid 11) := box17503_3_gram646_run8Rows.map Grid.ofRows
private theorem box17503_3_gram646_run8_eq : (box17503_3_gram646_run0.bind (run row17503Orientation.signs 8 0x82717261829092802130612032a8619882a5a29390526052a39193819271a94192319031215095a850a8a198519891a4a19495a397819381a941503153a891a85198a98591a495a39381a371a94153a8)) = box17503_3_gram646_run8 := by decide +kernel

private def box17503_3_gram646_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram646_run8.bind (run row17503Orientation.signs 8 0x82717261829092802130612032a8619882a5a29390526052a39193819271a94192319031215095a850a8a198519891a4a19495a397819381a941503153a891a8))).map Grid.toRows)
private def box17503_3_gram646_run16 : Option (Grid 11) := box17503_3_gram646_run16Rows.map Grid.ofRows
private theorem box17503_3_gram646_run16_eq : (box17503_3_gram646_run8.bind (run row17503Orientation.signs 8 0x82717261829092802130612032a8619882a5a29390526052a39193819271a94192319031215095a850a8a198519891a4a19495a397819381a941503153a891a8)) = box17503_3_gram646_run16 := by decide +kernel

private def box17503_3_gram646_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram646_run16.bind (run row17503Orientation.signs 8 0x82717261829092802130612032a8619882a5a29390526052a39193819271a94192319031215095a850a8a198519891a4))).map Grid.toRows)
private def box17503_3_gram646_run24 : Option (Grid 11) := box17503_3_gram646_run24Rows.map Grid.ofRows
private theorem box17503_3_gram646_run24_eq : (box17503_3_gram646_run16.bind (run row17503Orientation.signs 8 0x82717261829092802130612032a8619882a5a29390526052a39193819271a94192319031215095a850a8a198519891a4)) = box17503_3_gram646_run24 := by decide +kernel

private def box17503_3_gram646_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram646_run24.bind (run row17503Orientation.signs 8 0x82717261829092802130612032a8619882a5a29390526052a39193819271a941))).map Grid.toRows)
private def box17503_3_gram646_run32 : Option (Grid 11) := box17503_3_gram646_run32Rows.map Grid.ofRows
private theorem box17503_3_gram646_run32_eq : (box17503_3_gram646_run24.bind (run row17503Orientation.signs 8 0x82717261829092802130612032a8619882a5a29390526052a39193819271a941)) = box17503_3_gram646_run32 := by decide +kernel

private def box17503_3_gram646_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram646_run32.bind (run row17503Orientation.signs 8 0x82717261829092802130612032a86198))).map Grid.toRows)
private def box17503_3_gram646_run40 : Option (Grid 11) := box17503_3_gram646_run40Rows.map Grid.ofRows
private theorem box17503_3_gram646_run40_eq : (box17503_3_gram646_run32.bind (run row17503Orientation.signs 8 0x82717261829092802130612032a86198)) = box17503_3_gram646_run40 := by decide +kernel

private theorem box17503_3_gram646_run : box17503_3_gram638_right.bind (run row17503Orientation.signs 48 0x82717261829092802130612032a8619882a5a29390526052a39193819271a94192319031215095a850a8a198519891a4a19495a397819381a941503153a891a85198a98591a495a39381a371a94153a891a891a4718387a1a981a381a0818031) = box17503_3_gram646_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x82717261829092802130612032a8619882a5a29390526052a39193819271a94192319031215095a850a8a198519891a4a19495a397819381a941503153a891a85198a98591a495a39381a371a94153a891a891a4718387a1a981a381a0818031 box17503_3_gram646_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x82717261829092802130612032a8619882a5a29390526052a39193819271a94192319031215095a850a8a198519891a4a19495a397819381a941503153a891a85198a98591a495a39381a371a94153a8 box17503_3_gram646_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x82717261829092802130612032a8619882a5a29390526052a39193819271a94192319031215095a850a8a198519891a4a19495a397819381a941503153a891a8 box17503_3_gram646_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x82717261829092802130612032a8619882a5a29390526052a39193819271a94192319031215095a850a8a198519891a4 box17503_3_gram646_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x82717261829092802130612032a8619882a5a29390526052a39193819271a941 box17503_3_gram646_run32_eq (box17503_3_gram646_run40_eq)))))

def box17503_3_gram646 : Tree 11 := .close 48 0x82717261829092802130612032a8619882a5a29390526052a39193819271a94192319031215095a850a8a198519891a4a19495a397819381a941503153a891a85198a98591a495a39381a371a94153a891a891a4718387a1a981a381a0818031
private theorem box17503_3_gram646_checked : box17503_3_gram646.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram638_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram646_run (by decide +kernel)

def box17503_3_gram638 : Tree 11 := .split 5 0x91a4a98191a4a98191a4 1 8 (121256414159129) box17503_3_gram639 box17503_3_gram646
private theorem box17503_3_gram638_checked : box17503_3_gram638.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram634_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram638_run box17503_3_gram638_left_eq box17503_3_gram638_right_eq box17503_3_gram639_checked box17503_3_gram646_checked

def box17503_3_gram634 : Tree 11 := .split 0 0x0 8 10 (-118754469714583) box17503_3_gram635 box17503_3_gram638
theorem box17503_3_gram634_checked : box17503_3_gram634.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram594_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram634_run box17503_3_gram634_left_eq box17503_3_gram634_right_eq box17503_3_gram635_checked box17503_3_gram638_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
