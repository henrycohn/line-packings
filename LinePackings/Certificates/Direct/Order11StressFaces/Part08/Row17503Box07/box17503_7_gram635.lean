module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

/-! # Gram checks for row 17503 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_7_gram635_run : box17503_7_gram605_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram605_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram605_right

private def box17503_7_gram635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram605_right 0 0 1 8 (123978338667382) false).map Grid.toRows)
private def box17503_7_gram635_left : Option (Grid 11) := box17503_7_gram635_leftRows.map Grid.ofRows
private theorem box17503_7_gram635_left_eq : splitChild? row17503Orientation.signs box17503_7_gram605_right 0 0 1 8 (123978338667382) false = box17503_7_gram635_left := by decide +kernel

private def box17503_7_gram635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram605_right 0 0 1 8 (123978338667382) true).map Grid.toRows)
private def box17503_7_gram635_right : Option (Grid 11) := box17503_7_gram635_rightRows.map Grid.ofRows
private theorem box17503_7_gram635_right_eq : splitChild? row17503Orientation.signs box17503_7_gram605_right 0 0 1 8 (123978338667382) true = box17503_7_gram635_right := by decide +kernel

private def box17503_7_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram635_left.bind (run row17503Orientation.signs 4 0xa041408184a18031))).map Grid.toRows)
private def box17503_7_gram636_run0 : Option (Grid 11) := box17503_7_gram636_run0Rows.map Grid.ofRows
private theorem box17503_7_gram636_run0_eq : (box17503_7_gram635_left.bind (run row17503Orientation.signs 4 0xa041408184a18031)) = box17503_7_gram636_run0 := by decide +kernel

private theorem box17503_7_gram636_run : box17503_7_gram635_left.bind (run row17503Orientation.signs 4 0xa041408184a18031) = box17503_7_gram636_run0 :=
  box17503_7_gram636_run0_eq

private def box17503_7_gram636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram636_run0 0 0 1 10 (134299832650932) false).map Grid.toRows)
private def box17503_7_gram636_left : Option (Grid 11) := box17503_7_gram636_leftRows.map Grid.ofRows
private theorem box17503_7_gram636_left_eq : splitChild? row17503Orientation.signs box17503_7_gram636_run0 0 0 1 10 (134299832650932) false = box17503_7_gram636_left := by decide +kernel

private def box17503_7_gram636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram636_run0 0 0 1 10 (134299832650932) true).map Grid.toRows)
private def box17503_7_gram636_right : Option (Grid 11) := box17503_7_gram636_rightRows.map Grid.ofRows
private theorem box17503_7_gram636_right_eq : splitChild? row17503Orientation.signs box17503_7_gram636_run0 0 0 1 10 (134299832650932) true = box17503_7_gram636_right := by decide +kernel

private def box17503_7_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram636_left.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_7_gram637_run0 : Option (Grid 11) := box17503_7_gram637_run0Rows.map Grid.ofRows
private theorem box17503_7_gram637_run0_eq : (box17503_7_gram636_left.bind (run row17503Orientation.signs 1 0xa081)) = box17503_7_gram637_run0 := by decide +kernel

private theorem box17503_7_gram637_run : box17503_7_gram636_left.bind (run row17503Orientation.signs 1 0xa081) = box17503_7_gram637_run0 :=
  box17503_7_gram637_run0_eq

private def box17503_7_gram637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram637_run0 0 0 8 10 (-108957103927982) false).map Grid.toRows)
private def box17503_7_gram637_left : Option (Grid 11) := box17503_7_gram637_leftRows.map Grid.ofRows
private theorem box17503_7_gram637_left_eq : splitChild? row17503Orientation.signs box17503_7_gram637_run0 0 0 8 10 (-108957103927982) false = box17503_7_gram637_left := by decide +kernel

private def box17503_7_gram637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram637_run0 0 0 8 10 (-108957103927982) true).map Grid.toRows)
private def box17503_7_gram637_right : Option (Grid 11) := box17503_7_gram637_rightRows.map Grid.ofRows
private theorem box17503_7_gram637_right_eq : splitChild? row17503Orientation.signs box17503_7_gram637_run0 0 0 8 10 (-108957103927982) true = box17503_7_gram637_right := by decide +kernel

private def box17503_7_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram637_left.bind (run row17503Orientation.signs 8 0x219821a772969276a28591a292a172a1a981978182a021a0a285918484a082a087a14081a25184a051a882a587a3a381a081408184a0))).map Grid.toRows)
private def box17503_7_gram638_run0 : Option (Grid 11) := box17503_7_gram638_run0Rows.map Grid.ofRows
private theorem box17503_7_gram638_run0_eq : (box17503_7_gram637_left.bind (run row17503Orientation.signs 8 0x219821a772969276a28591a292a172a1a981978182a021a0a285918484a082a087a14081a25184a051a882a587a3a381a081408184a0)) = box17503_7_gram638_run0 := by decide +kernel

private def box17503_7_gram638_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram638_run0.bind (run row17503Orientation.signs 8 0x219821a772969276a28591a292a172a1a981978182a021a0a285918484a082a087a14081a251))).map Grid.toRows)
private def box17503_7_gram638_run8 : Option (Grid 11) := box17503_7_gram638_run8Rows.map Grid.ofRows
private theorem box17503_7_gram638_run8_eq : (box17503_7_gram638_run0.bind (run row17503Orientation.signs 8 0x219821a772969276a28591a292a172a1a981978182a021a0a285918484a082a087a14081a251)) = box17503_7_gram638_run8 := by decide +kernel

private def box17503_7_gram638_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram638_run8.bind (run row17503Orientation.signs 8 0x219821a772969276a28591a292a172a1a981978182a0))).map Grid.toRows)
private def box17503_7_gram638_run16 : Option (Grid 11) := box17503_7_gram638_run16Rows.map Grid.ofRows
private theorem box17503_7_gram638_run16_eq : (box17503_7_gram638_run8.bind (run row17503Orientation.signs 8 0x219821a772969276a28591a292a172a1a981978182a0)) = box17503_7_gram638_run16 := by decide +kernel

private def box17503_7_gram638_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram638_run16.bind (run row17503Orientation.signs 3 0x219821a77296))).map Grid.toRows)
private def box17503_7_gram638_run24 : Option (Grid 11) := box17503_7_gram638_run24Rows.map Grid.ofRows
private theorem box17503_7_gram638_run24_eq : (box17503_7_gram638_run16.bind (run row17503Orientation.signs 3 0x219821a77296)) = box17503_7_gram638_run24 := by decide +kernel

private theorem box17503_7_gram638_run : box17503_7_gram637_left.bind (run row17503Orientation.signs 27 0x219821a772969276a28591a292a172a1a981978182a021a0a285918484a082a087a14081a25184a051a882a587a3a381a081408184a0) = box17503_7_gram638_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x219821a772969276a28591a292a172a1a981978182a021a0a285918484a082a087a14081a25184a051a882a587a3a381a081408184a0 box17503_7_gram638_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x219821a772969276a28591a292a172a1a981978182a021a0a285918484a082a087a14081a251 box17503_7_gram638_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x219821a772969276a28591a292a172a1a981978182a0 box17503_7_gram638_run16_eq (box17503_7_gram638_run24_eq)))

def box17503_7_gram638 : Tree 11 := .close 27 0x219821a772969276a28591a292a172a1a981978182a021a0a285918484a082a087a14081a25184a051a882a587a3a381a081408184a0
private theorem box17503_7_gram638_checked : box17503_7_gram638.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram637_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram638_run (by decide +kernel)

private def box17503_7_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram637_right.bind (run row17503Orientation.signs 8 0x5420429882a772969276a28592857285954375a197819381873182a042a075a89184718387a154a143814081a25184a053a851a850a887a3a381a081408184a0))).map Grid.toRows)
private def box17503_7_gram639_run0 : Option (Grid 11) := box17503_7_gram639_run0Rows.map Grid.ofRows
private theorem box17503_7_gram639_run0_eq : (box17503_7_gram637_right.bind (run row17503Orientation.signs 8 0x5420429882a772969276a28592857285954375a197819381873182a042a075a89184718387a154a143814081a25184a053a851a850a887a3a381a081408184a0)) = box17503_7_gram639_run0 := by decide +kernel

private def box17503_7_gram639_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram639_run0.bind (run row17503Orientation.signs 8 0x5420429882a772969276a28592857285954375a197819381873182a042a075a89184718387a154a143814081a25184a0))).map Grid.toRows)
private def box17503_7_gram639_run8 : Option (Grid 11) := box17503_7_gram639_run8Rows.map Grid.ofRows
private theorem box17503_7_gram639_run8_eq : (box17503_7_gram639_run0.bind (run row17503Orientation.signs 8 0x5420429882a772969276a28592857285954375a197819381873182a042a075a89184718387a154a143814081a25184a0)) = box17503_7_gram639_run8 := by decide +kernel

private def box17503_7_gram639_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram639_run8.bind (run row17503Orientation.signs 8 0x5420429882a772969276a28592857285954375a197819381873182a042a075a8))).map Grid.toRows)
private def box17503_7_gram639_run16 : Option (Grid 11) := box17503_7_gram639_run16Rows.map Grid.ofRows
private theorem box17503_7_gram639_run16_eq : (box17503_7_gram639_run8.bind (run row17503Orientation.signs 8 0x5420429882a772969276a28592857285954375a197819381873182a042a075a8)) = box17503_7_gram639_run16 := by decide +kernel

private def box17503_7_gram639_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram639_run16.bind (run row17503Orientation.signs 8 0x5420429882a772969276a28592857285))).map Grid.toRows)
private def box17503_7_gram639_run24 : Option (Grid 11) := box17503_7_gram639_run24Rows.map Grid.ofRows
private theorem box17503_7_gram639_run24_eq : (box17503_7_gram639_run16.bind (run row17503Orientation.signs 8 0x5420429882a772969276a28592857285)) = box17503_7_gram639_run24 := by decide +kernel

private theorem box17503_7_gram639_run : box17503_7_gram637_right.bind (run row17503Orientation.signs 32 0x5420429882a772969276a28592857285954375a197819381873182a042a075a89184718387a154a143814081a25184a053a851a850a887a3a381a081408184a0) = box17503_7_gram639_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x5420429882a772969276a28592857285954375a197819381873182a042a075a89184718387a154a143814081a25184a053a851a850a887a3a381a081408184a0 box17503_7_gram639_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x5420429882a772969276a28592857285954375a197819381873182a042a075a89184718387a154a143814081a25184a0 box17503_7_gram639_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x5420429882a772969276a28592857285954375a197819381873182a042a075a8 box17503_7_gram639_run16_eq (box17503_7_gram639_run24_eq)))

def box17503_7_gram639 : Tree 11 := .close 32 0x5420429882a772969276a28592857285954375a197819381873182a042a075a89184718387a154a143814081a25184a053a851a850a887a3a381a081408184a0
private theorem box17503_7_gram639_checked : box17503_7_gram639.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram637_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram639_run (by decide +kernel)

def box17503_7_gram637 : Tree 11 := .split 1 0xa081 8 10 (-108957103927982) box17503_7_gram638 box17503_7_gram639
private theorem box17503_7_gram637_checked : box17503_7_gram637.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram636_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram637_run box17503_7_gram637_left_eq box17503_7_gram637_right_eq box17503_7_gram638_checked box17503_7_gram639_checked

private def box17503_7_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram636_right.bind (run row17503Orientation.signs 2 0x51a4a041))).map Grid.toRows)
private def box17503_7_gram640_run0 : Option (Grid 11) := box17503_7_gram640_run0Rows.map Grid.ofRows
private theorem box17503_7_gram640_run0_eq : (box17503_7_gram636_right.bind (run row17503Orientation.signs 2 0x51a4a041)) = box17503_7_gram640_run0 := by decide +kernel

private theorem box17503_7_gram640_run : box17503_7_gram636_right.bind (run row17503Orientation.signs 2 0x51a4a041) = box17503_7_gram640_run0 :=
  box17503_7_gram640_run0_eq

private def box17503_7_gram640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram640_run0 0 0 8 10 (-108957103927982) false).map Grid.toRows)
private def box17503_7_gram640_left : Option (Grid 11) := box17503_7_gram640_leftRows.map Grid.ofRows
private theorem box17503_7_gram640_left_eq : splitChild? row17503Orientation.signs box17503_7_gram640_run0 0 0 8 10 (-108957103927982) false = box17503_7_gram640_left := by decide +kernel

private def box17503_7_gram640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram640_run0 0 0 8 10 (-108957103927982) true).map Grid.toRows)
private def box17503_7_gram640_right : Option (Grid 11) := box17503_7_gram640_rightRows.map Grid.ofRows
private theorem box17503_7_gram640_right_eq : splitChild? row17503Orientation.signs box17503_7_gram640_run0 0 0 8 10 (-108957103927982) true = box17503_7_gram640_right := by decide +kernel

private def box17503_7_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram640_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94191a2904121a0a285954382a0a28584a082a054a19381a251215053a851a850a8a981a3814381a081))).map Grid.toRows)
private def box17503_7_gram641_run0 : Option (Grid 11) := box17503_7_gram641_run0Rows.map Grid.ofRows
private theorem box17503_7_gram641_run0_eq : (box17503_7_gram640_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94191a2904121a0a285954382a0a28584a082a054a19381a251215053a851a850a8a981a3814381a081)) = box17503_7_gram641_run0 := by decide +kernel

private def box17503_7_gram641_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram641_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94191a2904121a0a285954382a0a28584a082a054a19381a251))).map Grid.toRows)
private def box17503_7_gram641_run8 : Option (Grid 11) := box17503_7_gram641_run8Rows.map Grid.ofRows
private theorem box17503_7_gram641_run8_eq : (box17503_7_gram641_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94191a2904121a0a285954382a0a28584a082a054a19381a251)) = box17503_7_gram641_run8 := by decide +kernel

private def box17503_7_gram641_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram641_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94191a2904121a0a285))).map Grid.toRows)
private def box17503_7_gram641_run16 : Option (Grid 11) := box17503_7_gram641_run16Rows.map Grid.ofRows
private theorem box17503_7_gram641_run16_eq : (box17503_7_gram641_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94191a2904121a0a285)) = box17503_7_gram641_run16 := by decide +kernel

private def box17503_7_gram641_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram641_run16.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_7_gram641_run24 : Option (Grid 11) := box17503_7_gram641_run24Rows.map Grid.ofRows
private theorem box17503_7_gram641_run24_eq : (box17503_7_gram641_run16.bind (run row17503Orientation.signs 1 0x8094)) = box17503_7_gram641_run24 := by decide +kernel

private theorem box17503_7_gram641_run : box17503_7_gram640_left.bind (run row17503Orientation.signs 25 0x809490a2905292a1a94191a2904121a0a285954382a0a28584a082a054a19381a251215053a851a850a8a981a3814381a081) = box17503_7_gram641_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x809490a2905292a1a94191a2904121a0a285954382a0a28584a082a054a19381a251215053a851a850a8a981a3814381a081 box17503_7_gram641_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x809490a2905292a1a94191a2904121a0a285954382a0a28584a082a054a19381a251 box17503_7_gram641_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a2905292a1a94191a2904121a0a285 box17503_7_gram641_run16_eq (box17503_7_gram641_run24_eq)))

def box17503_7_gram641 : Tree 11 := .close 25 0x809490a2905292a1a94191a2904121a0a285954382a0a28584a082a054a19381a251215053a851a850a8a981a3814381a081
private theorem box17503_7_gram641_checked : box17503_7_gram641.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram640_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram641_run (by decide +kernel)

private def box17503_7_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram640_right.bind (run row17503Orientation.signs 8 0xa092a942a04292a142a021a0a940a9204298a285905292a1408182a021a0a980a2859184908495439381438184a082a054a14081a2519041215053a851a850a8918484a1a081))).map Grid.toRows)
private def box17503_7_gram642_run0 : Option (Grid 11) := box17503_7_gram642_run0Rows.map Grid.ofRows
private theorem box17503_7_gram642_run0_eq : (box17503_7_gram640_right.bind (run row17503Orientation.signs 8 0xa092a942a04292a142a021a0a940a9204298a285905292a1408182a021a0a980a2859184908495439381438184a082a054a14081a2519041215053a851a850a8918484a1a081)) = box17503_7_gram642_run0 := by decide +kernel

private def box17503_7_gram642_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram642_run0.bind (run row17503Orientation.signs 8 0xa092a942a04292a142a021a0a940a9204298a285905292a1408182a021a0a980a2859184908495439381438184a082a054a14081a251))).map Grid.toRows)
private def box17503_7_gram642_run8 : Option (Grid 11) := box17503_7_gram642_run8Rows.map Grid.ofRows
private theorem box17503_7_gram642_run8_eq : (box17503_7_gram642_run0.bind (run row17503Orientation.signs 8 0xa092a942a04292a142a021a0a940a9204298a285905292a1408182a021a0a980a2859184908495439381438184a082a054a14081a251)) = box17503_7_gram642_run8 := by decide +kernel

private def box17503_7_gram642_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram642_run8.bind (run row17503Orientation.signs 8 0xa092a942a04292a142a021a0a940a9204298a285905292a1408182a021a0a980a28591849084))).map Grid.toRows)
private def box17503_7_gram642_run16 : Option (Grid 11) := box17503_7_gram642_run16Rows.map Grid.ofRows
private theorem box17503_7_gram642_run16_eq : (box17503_7_gram642_run8.bind (run row17503Orientation.signs 8 0xa092a942a04292a142a021a0a940a9204298a285905292a1408182a021a0a980a28591849084)) = box17503_7_gram642_run16 := by decide +kernel

private def box17503_7_gram642_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram642_run16.bind (run row17503Orientation.signs 8 0xa092a942a04292a142a021a0a940a9204298a2859052))).map Grid.toRows)
private def box17503_7_gram642_run24 : Option (Grid 11) := box17503_7_gram642_run24Rows.map Grid.ofRows
private theorem box17503_7_gram642_run24_eq : (box17503_7_gram642_run16.bind (run row17503Orientation.signs 8 0xa092a942a04292a142a021a0a940a9204298a2859052)) = box17503_7_gram642_run24 := by decide +kernel

private def box17503_7_gram642_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram642_run24.bind (run row17503Orientation.signs 3 0xa092a942a042))).map Grid.toRows)
private def box17503_7_gram642_run32 : Option (Grid 11) := box17503_7_gram642_run32Rows.map Grid.ofRows
private theorem box17503_7_gram642_run32_eq : (box17503_7_gram642_run24.bind (run row17503Orientation.signs 3 0xa092a942a042)) = box17503_7_gram642_run32 := by decide +kernel

private theorem box17503_7_gram642_run : box17503_7_gram640_right.bind (run row17503Orientation.signs 35 0xa092a942a04292a142a021a0a940a9204298a285905292a1408182a021a0a980a2859184908495439381438184a082a054a14081a2519041215053a851a850a8918484a1a081) = box17503_7_gram642_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa092a942a04292a142a021a0a940a9204298a285905292a1408182a021a0a980a2859184908495439381438184a082a054a14081a2519041215053a851a850a8918484a1a081 box17503_7_gram642_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa092a942a04292a142a021a0a940a9204298a285905292a1408182a021a0a980a2859184908495439381438184a082a054a14081a251 box17503_7_gram642_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa092a942a04292a142a021a0a940a9204298a285905292a1408182a021a0a980a28591849084 box17503_7_gram642_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa092a942a04292a142a021a0a940a9204298a2859052 box17503_7_gram642_run24_eq (box17503_7_gram642_run32_eq))))

def box17503_7_gram642 : Tree 11 := .close 35 0xa092a942a04292a142a021a0a940a9204298a285905292a1408182a021a0a980a2859184908495439381438184a082a054a14081a2519041215053a851a850a8918484a1a081
private theorem box17503_7_gram642_checked : box17503_7_gram642.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram640_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram642_run (by decide +kernel)

def box17503_7_gram640 : Tree 11 := .split 2 0x51a4a041 8 10 (-108957103927982) box17503_7_gram641 box17503_7_gram642
private theorem box17503_7_gram640_checked : box17503_7_gram640.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram636_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram640_run box17503_7_gram640_left_eq box17503_7_gram640_right_eq box17503_7_gram641_checked box17503_7_gram642_checked

def box17503_7_gram636 : Tree 11 := .split 4 0xa041408184a18031 1 10 (134299832650932) box17503_7_gram637 box17503_7_gram640
private theorem box17503_7_gram636_checked : box17503_7_gram636.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram635_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram636_run box17503_7_gram636_left_eq box17503_7_gram636_right_eq box17503_7_gram637_checked box17503_7_gram640_checked

private def box17503_7_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram635_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_7_gram643_run0 : Option (Grid 11) := box17503_7_gram643_run0Rows.map Grid.ofRows
private theorem box17503_7_gram643_run0_eq : (box17503_7_gram635_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_7_gram643_run0 := by decide +kernel

private theorem box17503_7_gram643_run : box17503_7_gram635_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_7_gram643_run0 :=
  box17503_7_gram643_run0_eq

private def box17503_7_gram643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram643_run0 0 0 1 10 (134299832650932) false).map Grid.toRows)
private def box17503_7_gram643_left : Option (Grid 11) := box17503_7_gram643_leftRows.map Grid.ofRows
private theorem box17503_7_gram643_left_eq : splitChild? row17503Orientation.signs box17503_7_gram643_run0 0 0 1 10 (134299832650932) false = box17503_7_gram643_left := by decide +kernel

private def box17503_7_gram643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram643_run0 0 0 1 10 (134299832650932) true).map Grid.toRows)
private def box17503_7_gram643_right : Option (Grid 11) := box17503_7_gram643_rightRows.map Grid.ofRows
private theorem box17503_7_gram643_right_eq : splitChild? row17503Orientation.signs box17503_7_gram643_run0 0 0 1 10 (134299832650932) true = box17503_7_gram643_right := by decide +kernel

private def box17503_7_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram643_left.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_7_gram644_run0 : Option (Grid 11) := box17503_7_gram644_run0Rows.map Grid.ofRows
private theorem box17503_7_gram644_run0_eq : (box17503_7_gram643_left.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_7_gram644_run0 := by decide +kernel

private theorem box17503_7_gram644_run : box17503_7_gram643_left.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_7_gram644_run0 :=
  box17503_7_gram644_run0_eq

private def box17503_7_gram644_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram644_run0 0 0 8 10 (-108957103927982) false).map Grid.toRows)
private def box17503_7_gram644_left : Option (Grid 11) := box17503_7_gram644_leftRows.map Grid.ofRows
private theorem box17503_7_gram644_left_eq : splitChild? row17503Orientation.signs box17503_7_gram644_run0 0 0 8 10 (-108957103927982) false = box17503_7_gram644_left := by decide +kernel

private def box17503_7_gram644_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram644_run0 0 0 8 10 (-108957103927982) true).map Grid.toRows)
private def box17503_7_gram644_right : Option (Grid 11) := box17503_7_gram644_rightRows.map Grid.ofRows
private theorem box17503_7_gram644_right_eq : splitChild? row17503Orientation.signs box17503_7_gram644_run0 0 0 8 10 (-108957103927982) true = box17503_7_gram644_right := by decide +kernel

private def box17503_7_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram644_left.bind (run row17503Orientation.signs 4 0x90319381a25151a8))).map Grid.toRows)
private def box17503_7_gram645_run0 : Option (Grid 11) := box17503_7_gram645_run0Rows.map Grid.ofRows
private theorem box17503_7_gram645_run0_eq : (box17503_7_gram644_left.bind (run row17503Orientation.signs 4 0x90319381a25151a8)) = box17503_7_gram645_run0 := by decide +kernel

private theorem box17503_7_gram645_run : box17503_7_gram644_left.bind (run row17503Orientation.signs 4 0x90319381a25151a8) = box17503_7_gram645_run0 :=
  box17503_7_gram645_run0_eq

private def box17503_7_gram645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram645_run0 0 0 1 8 (136258057965871) false).map Grid.toRows)
private def box17503_7_gram645_left : Option (Grid 11) := box17503_7_gram645_leftRows.map Grid.ofRows
private theorem box17503_7_gram645_left_eq : splitChild? row17503Orientation.signs box17503_7_gram645_run0 0 0 1 8 (136258057965871) false = box17503_7_gram645_left := by decide +kernel

private def box17503_7_gram645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram645_run0 0 0 1 8 (136258057965871) true).map Grid.toRows)
private def box17503_7_gram645_right : Option (Grid 11) := box17503_7_gram645_rightRows.map Grid.ofRows
private theorem box17503_7_gram645_right_eq : splitChild? row17503Orientation.signs box17503_7_gram645_run0 0 0 1 8 (136258057965871) true = box17503_7_gram645_right := by decide +kernel

private def box17503_7_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram645_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a285954354a14381408182a053a850a8918484a1a981a0818031))).map Grid.toRows)
private def box17503_7_gram646_run0 : Option (Grid 11) := box17503_7_gram646_run0Rows.map Grid.ofRows
private theorem box17503_7_gram646_run0_eq : (box17503_7_gram645_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a285954354a14381408182a053a850a8918484a1a981a0818031)) = box17503_7_gram646_run0 := by decide +kernel

private def box17503_7_gram646_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram646_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a285954354a143814081))).map Grid.toRows)
private def box17503_7_gram646_run8 : Option (Grid 11) := box17503_7_gram646_run8Rows.map Grid.ofRows
private theorem box17503_7_gram646_run8_eq : (box17503_7_gram646_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a285954354a143814081)) = box17503_7_gram646_run8 := by decide +kernel

private def box17503_7_gram646_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram646_run8.bind (run row17503Orientation.signs 2 0x809490a2))).map Grid.toRows)
private def box17503_7_gram646_run16 : Option (Grid 11) := box17503_7_gram646_run16Rows.map Grid.ofRows
private theorem box17503_7_gram646_run16_eq : (box17503_7_gram646_run8.bind (run row17503Orientation.signs 2 0x809490a2)) = box17503_7_gram646_run16 := by decide +kernel

private theorem box17503_7_gram646_run : box17503_7_gram645_left.bind (run row17503Orientation.signs 18 0x809490a2905292a121a0a285954354a14381408182a053a850a8918484a1a981a0818031) = box17503_7_gram646_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x809490a2905292a121a0a285954354a14381408182a053a850a8918484a1a981a0818031 box17503_7_gram646_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x809490a2905292a121a0a285954354a143814081 box17503_7_gram646_run8_eq (box17503_7_gram646_run16_eq))

def box17503_7_gram646 : Tree 11 := .close 18 0x809490a2905292a121a0a285954354a14381408182a053a850a8918484a1a981a0818031
private theorem box17503_7_gram646_checked : box17503_7_gram646.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram645_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram646_run (by decide +kernel)

private def box17503_7_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram645_right.bind (run row17503Orientation.signs 8 0x8094409390a2a9419180a285905292a182a021a0a285a943954354a193814381408182a053a891a884a190a150a1a981a381a0818031))).map Grid.toRows)
private def box17503_7_gram647_run0 : Option (Grid 11) := box17503_7_gram647_run0Rows.map Grid.ofRows
private theorem box17503_7_gram647_run0_eq : (box17503_7_gram645_right.bind (run row17503Orientation.signs 8 0x8094409390a2a9419180a285905292a182a021a0a285a943954354a193814381408182a053a891a884a190a150a1a981a381a0818031)) = box17503_7_gram647_run0 := by decide +kernel

private def box17503_7_gram647_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram647_run0.bind (run row17503Orientation.signs 8 0x8094409390a2a9419180a285905292a182a021a0a285a943954354a193814381408182a053a8))).map Grid.toRows)
private def box17503_7_gram647_run8 : Option (Grid 11) := box17503_7_gram647_run8Rows.map Grid.ofRows
private theorem box17503_7_gram647_run8_eq : (box17503_7_gram647_run0.bind (run row17503Orientation.signs 8 0x8094409390a2a9419180a285905292a182a021a0a285a943954354a193814381408182a053a8)) = box17503_7_gram647_run8 := by decide +kernel

private def box17503_7_gram647_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram647_run8.bind (run row17503Orientation.signs 8 0x8094409390a2a9419180a285905292a182a021a0a285))).map Grid.toRows)
private def box17503_7_gram647_run16 : Option (Grid 11) := box17503_7_gram647_run16Rows.map Grid.ofRows
private theorem box17503_7_gram647_run16_eq : (box17503_7_gram647_run8.bind (run row17503Orientation.signs 8 0x8094409390a2a9419180a285905292a182a021a0a285)) = box17503_7_gram647_run16 := by decide +kernel

private def box17503_7_gram647_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram647_run16.bind (run row17503Orientation.signs 3 0x8094409390a2))).map Grid.toRows)
private def box17503_7_gram647_run24 : Option (Grid 11) := box17503_7_gram647_run24Rows.map Grid.ofRows
private theorem box17503_7_gram647_run24_eq : (box17503_7_gram647_run16.bind (run row17503Orientation.signs 3 0x8094409390a2)) = box17503_7_gram647_run24 := by decide +kernel

private theorem box17503_7_gram647_run : box17503_7_gram645_right.bind (run row17503Orientation.signs 27 0x8094409390a2a9419180a285905292a182a021a0a285a943954354a193814381408182a053a891a884a190a150a1a981a381a0818031) = box17503_7_gram647_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x8094409390a2a9419180a285905292a182a021a0a285a943954354a193814381408182a053a891a884a190a150a1a981a381a0818031 box17503_7_gram647_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x8094409390a2a9419180a285905292a182a021a0a285a943954354a193814381408182a053a8 box17503_7_gram647_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x8094409390a2a9419180a285905292a182a021a0a285 box17503_7_gram647_run16_eq (box17503_7_gram647_run24_eq)))

def box17503_7_gram647 : Tree 11 := .close 27 0x8094409390a2a9419180a285905292a182a021a0a285a943954354a193814381408182a053a891a884a190a150a1a981a381a0818031
private theorem box17503_7_gram647_checked : box17503_7_gram647.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram645_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram647_run (by decide +kernel)

def box17503_7_gram645 : Tree 11 := .split 4 0x90319381a25151a8 1 8 (136258057965871) box17503_7_gram646 box17503_7_gram647
private theorem box17503_7_gram645_checked : box17503_7_gram645.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram644_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram645_run box17503_7_gram645_left_eq box17503_7_gram645_right_eq box17503_7_gram646_checked box17503_7_gram647_checked

private def box17503_7_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram644_right.bind (run row17503Orientation.signs 8 0x21a0a28582a0a28582a054a1a251904153a851a8a081))).map Grid.toRows)
private def box17503_7_gram648_run0 : Option (Grid 11) := box17503_7_gram648_run0Rows.map Grid.ofRows
private theorem box17503_7_gram648_run0_eq : (box17503_7_gram644_right.bind (run row17503Orientation.signs 8 0x21a0a28582a0a28582a054a1a251904153a851a8a081)) = box17503_7_gram648_run0 := by decide +kernel

private def box17503_7_gram648_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram648_run0.bind (run row17503Orientation.signs 3 0x21a0a28582a0))).map Grid.toRows)
private def box17503_7_gram648_run8 : Option (Grid 11) := box17503_7_gram648_run8Rows.map Grid.ofRows
private theorem box17503_7_gram648_run8_eq : (box17503_7_gram648_run0.bind (run row17503Orientation.signs 3 0x21a0a28582a0)) = box17503_7_gram648_run8 := by decide +kernel

private theorem box17503_7_gram648_run : box17503_7_gram644_right.bind (run row17503Orientation.signs 11 0x21a0a28582a0a28582a054a1a251904153a851a8a081) = box17503_7_gram648_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x21a0a28582a0a28582a054a1a251904153a851a8a081 box17503_7_gram648_run0_eq (box17503_7_gram648_run8_eq)

private def box17503_7_gram648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram648_run8 0 0 1 8 (136258057965871) false).map Grid.toRows)
private def box17503_7_gram648_left : Option (Grid 11) := box17503_7_gram648_leftRows.map Grid.ofRows
private theorem box17503_7_gram648_left_eq : splitChild? row17503Orientation.signs box17503_7_gram648_run8 0 0 1 8 (136258057965871) false = box17503_7_gram648_left := by decide +kernel

private def box17503_7_gram648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram648_run8 0 0 1 8 (136258057965871) true).map Grid.toRows)
private def box17503_7_gram648_right : Option (Grid 11) := box17503_7_gram648_rightRows.map Grid.ofRows
private theorem box17503_7_gram648_right_eq : splitChild? row17503Orientation.signs box17503_7_gram648_run8 0 0 1 8 (136258057965871) true = box17503_7_gram648_right := by decide +kernel

private def box17503_7_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram648_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a981908121a050a8918490849083954391a284a1a98193814381a08140818031))).map Grid.toRows)
private def box17503_7_gram649_run0 : Option (Grid 11) := box17503_7_gram649_run0Rows.map Grid.ofRows
private theorem box17503_7_gram649_run0_eq : (box17503_7_gram648_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a981908121a050a8918490849083954391a284a1a98193814381a08140818031)) = box17503_7_gram649_run0 := by decide +kernel

private def box17503_7_gram649_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram649_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a981908121a050a89184908490839543))).map Grid.toRows)
private def box17503_7_gram649_run8 : Option (Grid 11) := box17503_7_gram649_run8Rows.map Grid.ofRows
private theorem box17503_7_gram649_run8_eq : (box17503_7_gram649_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a981908121a050a89184908490839543)) = box17503_7_gram649_run8 := by decide +kernel

private def box17503_7_gram649_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram649_run8.bind (run row17503Orientation.signs 4 0x90a2a092905292a1))).map Grid.toRows)
private def box17503_7_gram649_run16 : Option (Grid 11) := box17503_7_gram649_run16Rows.map Grid.ofRows
private theorem box17503_7_gram649_run16_eq : (box17503_7_gram649_run8.bind (run row17503Orientation.signs 4 0x90a2a092905292a1)) = box17503_7_gram649_run16 := by decide +kernel

private theorem box17503_7_gram649_run : box17503_7_gram648_left.bind (run row17503Orientation.signs 20 0x90a2a092905292a1a981908121a050a8918490849083954391a284a1a98193814381a08140818031) = box17503_7_gram649_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x90a2a092905292a1a981908121a050a8918490849083954391a284a1a98193814381a08140818031 box17503_7_gram649_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x90a2a092905292a1a981908121a050a89184908490839543 box17503_7_gram649_run8_eq (box17503_7_gram649_run16_eq))

def box17503_7_gram649 : Tree 11 := .close 20 0x90a2a092905292a1a981908121a050a8918490849083954391a284a1a98193814381a08140818031
private theorem box17503_7_gram649_checked : box17503_7_gram649.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram648_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram649_run (by decide +kernel)

private def box17503_7_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram648_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1408121a050a89184954391a284a1a98193814381a0818031))).map Grid.toRows)
private def box17503_7_gram650_run0 : Option (Grid 11) := box17503_7_gram650_run0Rows.map Grid.ofRows
private theorem box17503_7_gram650_run0_eq : (box17503_7_gram648_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1408121a050a89184954391a284a1a98193814381a0818031)) = box17503_7_gram650_run0 := by decide +kernel

private def box17503_7_gram650_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram650_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1408121a050a89184))).map Grid.toRows)
private def box17503_7_gram650_run8 : Option (Grid 11) := box17503_7_gram650_run8Rows.map Grid.ofRows
private theorem box17503_7_gram650_run8_eq : (box17503_7_gram650_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1408121a050a89184)) = box17503_7_gram650_run8 := by decide +kernel

private theorem box17503_7_gram650_run : box17503_7_gram648_right.bind (run row17503Orientation.signs 16 0x809490a2905292a1408121a050a89184954391a284a1a98193814381a0818031) = box17503_7_gram650_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x809490a2905292a1408121a050a89184954391a284a1a98193814381a0818031 box17503_7_gram650_run0_eq (box17503_7_gram650_run8_eq)

def box17503_7_gram650 : Tree 11 := .close 16 0x809490a2905292a1408121a050a89184954391a284a1a98193814381a0818031
private theorem box17503_7_gram650_checked : box17503_7_gram650.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram648_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram650_run (by decide +kernel)

def box17503_7_gram648 : Tree 11 := .split 11 0x21a0a28582a0a28582a054a1a251904153a851a8a081 1 8 (136258057965871) box17503_7_gram649 box17503_7_gram650
private theorem box17503_7_gram648_checked : box17503_7_gram648.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram644_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram648_run box17503_7_gram648_left_eq box17503_7_gram648_right_eq box17503_7_gram649_checked box17503_7_gram650_checked

def box17503_7_gram644 : Tree 11 := .split 3 0xa041408184a1 8 10 (-108957103927982) box17503_7_gram645 box17503_7_gram648
private theorem box17503_7_gram644_checked : box17503_7_gram644.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram643_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram644_run box17503_7_gram644_left_eq box17503_7_gram644_right_eq box17503_7_gram645_checked box17503_7_gram648_checked

private def box17503_7_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram643_right.bind (run row17503Orientation.signs 5 0x938191a451a440a1a081))).map Grid.toRows)
private def box17503_7_gram651_run0 : Option (Grid 11) := box17503_7_gram651_run0Rows.map Grid.ofRows
private theorem box17503_7_gram651_run0_eq : (box17503_7_gram643_right.bind (run row17503Orientation.signs 5 0x938191a451a440a1a081)) = box17503_7_gram651_run0 := by decide +kernel

private theorem box17503_7_gram651_run : box17503_7_gram643_right.bind (run row17503Orientation.signs 5 0x938191a451a440a1a081) = box17503_7_gram651_run0 :=
  box17503_7_gram651_run0_eq

private def box17503_7_gram651_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram651_run0 0 0 8 10 (-108957103927982) false).map Grid.toRows)
private def box17503_7_gram651_left : Option (Grid 11) := box17503_7_gram651_leftRows.map Grid.ofRows
private theorem box17503_7_gram651_left_eq : splitChild? row17503Orientation.signs box17503_7_gram651_run0 0 0 8 10 (-108957103927982) false = box17503_7_gram651_left := by decide +kernel

private def box17503_7_gram651_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram651_run0 0 0 8 10 (-108957103927982) true).map Grid.toRows)
private def box17503_7_gram651_right : Option (Grid 11) := box17503_7_gram651_rightRows.map Grid.ofRows
private theorem box17503_7_gram651_right_eq : splitChild? row17503Orientation.signs box17503_7_gram651_run0 0 0 8 10 (-108957103927982) true = box17503_7_gram651_right := by decide +kernel

private def box17503_7_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram651_left.bind (run row17503Orientation.signs 8 0x504354a14381903153a891a851a884a1a381))).map Grid.toRows)
private def box17503_7_gram652_run0 : Option (Grid 11) := box17503_7_gram652_run0Rows.map Grid.ofRows
private theorem box17503_7_gram652_run0_eq : (box17503_7_gram651_left.bind (run row17503Orientation.signs 8 0x504354a14381903153a891a851a884a1a381)) = box17503_7_gram652_run0 := by decide +kernel

private def box17503_7_gram652_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram652_run0.bind (run row17503Orientation.signs 1 0x5043))).map Grid.toRows)
private def box17503_7_gram652_run8 : Option (Grid 11) := box17503_7_gram652_run8Rows.map Grid.ofRows
private theorem box17503_7_gram652_run8_eq : (box17503_7_gram652_run0.bind (run row17503Orientation.signs 1 0x5043)) = box17503_7_gram652_run8 := by decide +kernel

private theorem box17503_7_gram652_run : box17503_7_gram651_left.bind (run row17503Orientation.signs 9 0x504354a14381903153a891a851a884a1a381) = box17503_7_gram652_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x504354a14381903153a891a851a884a1a381 box17503_7_gram652_run0_eq (box17503_7_gram652_run8_eq)

private def box17503_7_gram652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram652_run8 0 0 1 8 (136258057965871) false).map Grid.toRows)
private def box17503_7_gram652_left : Option (Grid 11) := box17503_7_gram652_leftRows.map Grid.ofRows
private theorem box17503_7_gram652_left_eq : splitChild? row17503Orientation.signs box17503_7_gram652_run8 0 0 1 8 (136258057965871) false = box17503_7_gram652_left := by decide +kernel

private def box17503_7_gram652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram652_run8 0 0 1 8 (136258057965871) true).map Grid.toRows)
private def box17503_7_gram652_right : Option (Grid 11) := box17503_7_gram652_rightRows.map Grid.ofRows
private theorem box17503_7_gram652_right_eq : splitChild? row17503Orientation.signs box17503_7_gram652_run8 0 0 1 8 (136258057965871) true = box17503_7_gram652_right := by decide +kernel

private def box17503_7_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram652_left.bind (run row17503Orientation.signs 8 0x90a2a93293819081a9419180321021a9a285905292a182a021a0a285a9439543438182a0a25050a884a1a981a3819381a0818031))).map Grid.toRows)
private def box17503_7_gram653_run0 : Option (Grid 11) := box17503_7_gram653_run0Rows.map Grid.ofRows
private theorem box17503_7_gram653_run0_eq : (box17503_7_gram652_left.bind (run row17503Orientation.signs 8 0x90a2a93293819081a9419180321021a9a285905292a182a021a0a285a9439543438182a0a25050a884a1a981a3819381a0818031)) = box17503_7_gram653_run0 := by decide +kernel

private def box17503_7_gram653_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram653_run0.bind (run row17503Orientation.signs 8 0x90a2a93293819081a9419180321021a9a285905292a182a021a0a285a9439543438182a0))).map Grid.toRows)
private def box17503_7_gram653_run8 : Option (Grid 11) := box17503_7_gram653_run8Rows.map Grid.ofRows
private theorem box17503_7_gram653_run8_eq : (box17503_7_gram653_run0.bind (run row17503Orientation.signs 8 0x90a2a93293819081a9419180321021a9a285905292a182a021a0a285a9439543438182a0)) = box17503_7_gram653_run8 := by decide +kernel

private def box17503_7_gram653_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram653_run8.bind (run row17503Orientation.signs 8 0x90a2a93293819081a9419180321021a9a2859052))).map Grid.toRows)
private def box17503_7_gram653_run16 : Option (Grid 11) := box17503_7_gram653_run16Rows.map Grid.ofRows
private theorem box17503_7_gram653_run16_eq : (box17503_7_gram653_run8.bind (run row17503Orientation.signs 8 0x90a2a93293819081a9419180321021a9a2859052)) = box17503_7_gram653_run16 := by decide +kernel

private def box17503_7_gram653_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram653_run16.bind (run row17503Orientation.signs 2 0x90a2a932))).map Grid.toRows)
private def box17503_7_gram653_run24 : Option (Grid 11) := box17503_7_gram653_run24Rows.map Grid.ofRows
private theorem box17503_7_gram653_run24_eq : (box17503_7_gram653_run16.bind (run row17503Orientation.signs 2 0x90a2a932)) = box17503_7_gram653_run24 := by decide +kernel

private theorem box17503_7_gram653_run : box17503_7_gram652_left.bind (run row17503Orientation.signs 26 0x90a2a93293819081a9419180321021a9a285905292a182a021a0a285a9439543438182a0a25050a884a1a981a3819381a0818031) = box17503_7_gram653_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x90a2a93293819081a9419180321021a9a285905292a182a021a0a285a9439543438182a0a25050a884a1a981a3819381a0818031 box17503_7_gram653_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x90a2a93293819081a9419180321021a9a285905292a182a021a0a285a9439543438182a0 box17503_7_gram653_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x90a2a93293819081a9419180321021a9a2859052 box17503_7_gram653_run16_eq (box17503_7_gram653_run24_eq)))

def box17503_7_gram653 : Tree 11 := .close 26 0x90a2a93293819081a9419180321021a9a285905292a182a021a0a285a9439543438182a0a25050a884a1a981a3819381a0818031
private theorem box17503_7_gram653_checked : box17503_7_gram653.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram652_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram653_run (by decide +kernel)

private def box17503_7_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram652_right.bind (run row17503Orientation.signs 8 0x321032a921a99276a2517251213032a951989276a2517251a94191802150509890529276725175a192a1a251215095a85198954397a154a193814381a94153a891a851a850a8718387a184a1a381a0818031))).map Grid.toRows)
private def box17503_7_gram654_run0 : Option (Grid 11) := box17503_7_gram654_run0Rows.map Grid.ofRows
private theorem box17503_7_gram654_run0_eq : (box17503_7_gram652_right.bind (run row17503Orientation.signs 8 0x321032a921a99276a2517251213032a951989276a2517251a94191802150509890529276725175a192a1a251215095a85198954397a154a193814381a94153a891a851a850a8718387a184a1a381a0818031)) = box17503_7_gram654_run0 := by decide +kernel

private def box17503_7_gram654_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram654_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a2517251213032a951989276a2517251a94191802150509890529276725175a192a1a251215095a85198954397a154a193814381a94153a891a8))).map Grid.toRows)
private def box17503_7_gram654_run8 : Option (Grid 11) := box17503_7_gram654_run8Rows.map Grid.ofRows
private theorem box17503_7_gram654_run8_eq : (box17503_7_gram654_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a2517251213032a951989276a2517251a94191802150509890529276725175a192a1a251215095a85198954397a154a193814381a94153a891a8)) = box17503_7_gram654_run8 := by decide +kernel

private def box17503_7_gram654_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram654_run8.bind (run row17503Orientation.signs 8 0x321032a921a99276a2517251213032a951989276a2517251a94191802150509890529276725175a192a1a251215095a85198))).map Grid.toRows)
private def box17503_7_gram654_run16 : Option (Grid 11) := box17503_7_gram654_run16Rows.map Grid.ofRows
private theorem box17503_7_gram654_run16_eq : (box17503_7_gram654_run8.bind (run row17503Orientation.signs 8 0x321032a921a99276a2517251213032a951989276a2517251a94191802150509890529276725175a192a1a251215095a85198)) = box17503_7_gram654_run16 := by decide +kernel

private def box17503_7_gram654_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram654_run16.bind (run row17503Orientation.signs 8 0x321032a921a99276a2517251213032a951989276a2517251a9419180215050989052))).map Grid.toRows)
private def box17503_7_gram654_run24 : Option (Grid 11) := box17503_7_gram654_run24Rows.map Grid.ofRows
private theorem box17503_7_gram654_run24_eq : (box17503_7_gram654_run16.bind (run row17503Orientation.signs 8 0x321032a921a99276a2517251213032a951989276a2517251a9419180215050989052)) = box17503_7_gram654_run24 := by decide +kernel

private def box17503_7_gram654_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram654_run24.bind (run row17503Orientation.signs 8 0x321032a921a99276a2517251213032a95198))).map Grid.toRows)
private def box17503_7_gram654_run32 : Option (Grid 11) := box17503_7_gram654_run32Rows.map Grid.ofRows
private theorem box17503_7_gram654_run32_eq : (box17503_7_gram654_run24.bind (run row17503Orientation.signs 8 0x321032a921a99276a2517251213032a95198)) = box17503_7_gram654_run32 := by decide +kernel

private def box17503_7_gram654_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram654_run32.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_7_gram654_run40 : Option (Grid 11) := box17503_7_gram654_run40Rows.map Grid.ofRows
private theorem box17503_7_gram654_run40_eq : (box17503_7_gram654_run32.bind (run row17503Orientation.signs 1 0x3210)) = box17503_7_gram654_run40 := by decide +kernel

private theorem box17503_7_gram654_run : box17503_7_gram652_right.bind (run row17503Orientation.signs 41 0x321032a921a99276a2517251213032a951989276a2517251a94191802150509890529276725175a192a1a251215095a85198954397a154a193814381a94153a891a851a850a8718387a184a1a381a0818031) = box17503_7_gram654_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x321032a921a99276a2517251213032a951989276a2517251a94191802150509890529276725175a192a1a251215095a85198954397a154a193814381a94153a891a851a850a8718387a184a1a381a0818031 box17503_7_gram654_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x321032a921a99276a2517251213032a951989276a2517251a94191802150509890529276725175a192a1a251215095a85198954397a154a193814381a94153a891a8 box17503_7_gram654_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x321032a921a99276a2517251213032a951989276a2517251a94191802150509890529276725175a192a1a251215095a85198 box17503_7_gram654_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a921a99276a2517251213032a951989276a2517251a9419180215050989052 box17503_7_gram654_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a921a99276a2517251213032a95198 box17503_7_gram654_run32_eq (box17503_7_gram654_run40_eq)))))

def box17503_7_gram654 : Tree 11 := .close 41 0x321032a921a99276a2517251213032a951989276a2517251a94191802150509890529276725175a192a1a251215095a85198954397a154a193814381a94153a891a851a850a8718387a184a1a381a0818031
private theorem box17503_7_gram654_checked : box17503_7_gram654.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram652_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram654_run (by decide +kernel)

def box17503_7_gram652 : Tree 11 := .split 9 0x504354a14381903153a891a851a884a1a381 1 8 (136258057965871) box17503_7_gram653 box17503_7_gram654
private theorem box17503_7_gram652_checked : box17503_7_gram652.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram651_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram652_run box17503_7_gram652_left_eq box17503_7_gram652_right_eq box17503_7_gram653_checked box17503_7_gram654_checked

private def box17503_7_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram651_right.bind (run row17503Orientation.signs 3 0xa251903151a8))).map Grid.toRows)
private def box17503_7_gram655_run0 : Option (Grid 11) := box17503_7_gram655_run0Rows.map Grid.ofRows
private theorem box17503_7_gram655_run0_eq : (box17503_7_gram651_right.bind (run row17503Orientation.signs 3 0xa251903151a8)) = box17503_7_gram655_run0 := by decide +kernel

private theorem box17503_7_gram655_run : box17503_7_gram651_right.bind (run row17503Orientation.signs 3 0xa251903151a8) = box17503_7_gram655_run0 :=
  box17503_7_gram655_run0_eq

private def box17503_7_gram655_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram655_run0 0 0 1 8 (136258057965871) false).map Grid.toRows)
private def box17503_7_gram655_left : Option (Grid 11) := box17503_7_gram655_leftRows.map Grid.ofRows
private theorem box17503_7_gram655_left_eq : splitChild? row17503Orientation.signs box17503_7_gram655_run0 0 0 1 8 (136258057965871) false = box17503_7_gram655_left := by decide +kernel

private def box17503_7_gram655_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram655_run0 0 0 1 8 (136258057965871) true).map Grid.toRows)
private def box17503_7_gram655_right : Option (Grid 11) := box17503_7_gram655_rightRows.map Grid.ofRows
private theorem box17503_7_gram655_right_eq : splitChild? row17503Orientation.signs box17503_7_gram655_run0 0 0 1 8 (136258057965871) true = box17503_7_gram655_right := by decide +kernel

private def box17503_7_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram655_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a091a8a285a943954354a19381438182a053a850a884a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_7_gram656_run0 : Option (Grid 11) := box17503_7_gram656_run0Rows.map Grid.ofRows
private theorem box17503_7_gram656_run0_eq : (box17503_7_gram655_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a091a8a285a943954354a19381438182a053a850a884a140a1a981a381a0818031)) = box17503_7_gram656_run0 := by decide +kernel

private def box17503_7_gram656_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram656_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a091a8a285a943954354a19381438182a0))).map Grid.toRows)
private def box17503_7_gram656_run8 : Option (Grid 11) := box17503_7_gram656_run8Rows.map Grid.ofRows
private theorem box17503_7_gram656_run8_eq : (box17503_7_gram656_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a091a8a285a943954354a19381438182a0)) = box17503_7_gram656_run8 := by decide +kernel

private def box17503_7_gram656_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram656_run8.bind (run row17503Orientation.signs 5 0x809490a2905292a121a0))).map Grid.toRows)
private def box17503_7_gram656_run16 : Option (Grid 11) := box17503_7_gram656_run16Rows.map Grid.ofRows
private theorem box17503_7_gram656_run16_eq : (box17503_7_gram656_run8.bind (run row17503Orientation.signs 5 0x809490a2905292a121a0)) = box17503_7_gram656_run16 := by decide +kernel

private theorem box17503_7_gram656_run : box17503_7_gram655_left.bind (run row17503Orientation.signs 21 0x809490a2905292a121a091a8a285a943954354a19381438182a053a850a884a140a1a981a381a0818031) = box17503_7_gram656_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x809490a2905292a121a091a8a285a943954354a19381438182a053a850a884a140a1a981a381a0818031 box17503_7_gram656_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x809490a2905292a121a091a8a285a943954354a19381438182a0 box17503_7_gram656_run8_eq (box17503_7_gram656_run16_eq))

def box17503_7_gram656 : Tree 11 := .close 21 0x809490a2905292a121a091a8a285a943954354a19381438182a053a850a884a140a1a981a381a0818031
private theorem box17503_7_gram656_checked : box17503_7_gram656.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram655_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram656_run (by decide +kernel)

private def box17503_7_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram655_right.bind (run row17503Orientation.signs 8 0x953292a1938191802130321032a921a995a8a28591a4a943905292a1938182a021a091a8a985a285a943954354a19381438182a053a891a884a190a150a1a981a381a0818031))).map Grid.toRows)
private def box17503_7_gram657_run0 : Option (Grid 11) := box17503_7_gram657_run0Rows.map Grid.ofRows
private theorem box17503_7_gram657_run0_eq : (box17503_7_gram655_right.bind (run row17503Orientation.signs 8 0x953292a1938191802130321032a921a995a8a28591a4a943905292a1938182a021a091a8a985a285a943954354a19381438182a053a891a884a190a150a1a981a381a0818031)) = box17503_7_gram657_run0 := by decide +kernel

private def box17503_7_gram657_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram657_run0.bind (run row17503Orientation.signs 8 0x953292a1938191802130321032a921a995a8a28591a4a943905292a1938182a021a091a8a985a285a943954354a19381438182a053a8))).map Grid.toRows)
private def box17503_7_gram657_run8 : Option (Grid 11) := box17503_7_gram657_run8Rows.map Grid.ofRows
private theorem box17503_7_gram657_run8_eq : (box17503_7_gram657_run0.bind (run row17503Orientation.signs 8 0x953292a1938191802130321032a921a995a8a28591a4a943905292a1938182a021a091a8a985a285a943954354a19381438182a053a8)) = box17503_7_gram657_run8 := by decide +kernel

private def box17503_7_gram657_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram657_run8.bind (run row17503Orientation.signs 8 0x953292a1938191802130321032a921a995a8a28591a4a943905292a1938182a021a091a8a985))).map Grid.toRows)
private def box17503_7_gram657_run16 : Option (Grid 11) := box17503_7_gram657_run16Rows.map Grid.ofRows
private theorem box17503_7_gram657_run16_eq : (box17503_7_gram657_run8.bind (run row17503Orientation.signs 8 0x953292a1938191802130321032a921a995a8a28591a4a943905292a1938182a021a091a8a985)) = box17503_7_gram657_run16 := by decide +kernel

private def box17503_7_gram657_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram657_run16.bind (run row17503Orientation.signs 8 0x953292a1938191802130321032a921a995a8a28591a4))).map Grid.toRows)
private def box17503_7_gram657_run24 : Option (Grid 11) := box17503_7_gram657_run24Rows.map Grid.ofRows
private theorem box17503_7_gram657_run24_eq : (box17503_7_gram657_run16.bind (run row17503Orientation.signs 8 0x953292a1938191802130321032a921a995a8a28591a4)) = box17503_7_gram657_run24 := by decide +kernel

private def box17503_7_gram657_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram657_run24.bind (run row17503Orientation.signs 3 0x953292a19381))).map Grid.toRows)
private def box17503_7_gram657_run32 : Option (Grid 11) := box17503_7_gram657_run32Rows.map Grid.ofRows
private theorem box17503_7_gram657_run32_eq : (box17503_7_gram657_run24.bind (run row17503Orientation.signs 3 0x953292a19381)) = box17503_7_gram657_run32 := by decide +kernel

private theorem box17503_7_gram657_run : box17503_7_gram655_right.bind (run row17503Orientation.signs 35 0x953292a1938191802130321032a921a995a8a28591a4a943905292a1938182a021a091a8a985a285a943954354a19381438182a053a891a884a190a150a1a981a381a0818031) = box17503_7_gram657_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x953292a1938191802130321032a921a995a8a28591a4a943905292a1938182a021a091a8a985a285a943954354a19381438182a053a891a884a190a150a1a981a381a0818031 box17503_7_gram657_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x953292a1938191802130321032a921a995a8a28591a4a943905292a1938182a021a091a8a985a285a943954354a19381438182a053a8 box17503_7_gram657_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x953292a1938191802130321032a921a995a8a28591a4a943905292a1938182a021a091a8a985 box17503_7_gram657_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x953292a1938191802130321032a921a995a8a28591a4 box17503_7_gram657_run24_eq (box17503_7_gram657_run32_eq))))

def box17503_7_gram657 : Tree 11 := .close 35 0x953292a1938191802130321032a921a995a8a28591a4a943905292a1938182a021a091a8a985a285a943954354a19381438182a053a891a884a190a150a1a981a381a0818031
private theorem box17503_7_gram657_checked : box17503_7_gram657.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram655_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram657_run (by decide +kernel)

def box17503_7_gram655 : Tree 11 := .split 3 0xa251903151a8 1 8 (136258057965871) box17503_7_gram656 box17503_7_gram657
private theorem box17503_7_gram655_checked : box17503_7_gram655.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram651_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram655_run box17503_7_gram655_left_eq box17503_7_gram655_right_eq box17503_7_gram656_checked box17503_7_gram657_checked

def box17503_7_gram651 : Tree 11 := .split 5 0x938191a451a440a1a081 8 10 (-108957103927982) box17503_7_gram652 box17503_7_gram655
private theorem box17503_7_gram651_checked : box17503_7_gram651.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram643_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram651_run box17503_7_gram651_left_eq box17503_7_gram651_right_eq box17503_7_gram652_checked box17503_7_gram655_checked

def box17503_7_gram643 : Tree 11 := .split 1 0x8031 1 10 (134299832650932) box17503_7_gram644 box17503_7_gram651
private theorem box17503_7_gram643_checked : box17503_7_gram643.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram635_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram643_run box17503_7_gram643_left_eq box17503_7_gram643_right_eq box17503_7_gram644_checked box17503_7_gram651_checked

def box17503_7_gram635 : Tree 11 := .split 0 0x0 1 8 (123978338667382) box17503_7_gram636 box17503_7_gram643
theorem box17503_7_gram635_checked : box17503_7_gram635.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram605_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram635_run box17503_7_gram635_left_eq box17503_7_gram635_right_eq box17503_7_gram636_checked box17503_7_gram643_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
