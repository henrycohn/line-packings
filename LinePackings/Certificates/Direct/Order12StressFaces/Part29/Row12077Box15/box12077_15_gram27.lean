module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box15.Bounds

/-! # Gram checks for row 12077 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12077_15_gram27_run : box12077_15_gram26_left.bind (run row12077Orientation.signs 0 0x0) = box12077_15_gram26_left :=
  run_from_zero row12077Orientation.signs 0 box12077_15_gram26_left

private def box12077_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram26_left 0 0 10 11 (-187221046937460) false).map Grid.toRows)
private def box12077_15_gram27_left : Option (Grid 12) := box12077_15_gram27_leftRows.map Grid.ofRows
private theorem box12077_15_gram27_left_eq : splitChild? row12077Orientation.signs box12077_15_gram26_left 0 0 10 11 (-187221046937460) false = box12077_15_gram27_left := by decide +kernel

private def box12077_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram26_left 0 0 10 11 (-187221046937460) true).map Grid.toRows)
private def box12077_15_gram27_right : Option (Grid 12) := box12077_15_gram27_rightRows.map Grid.ofRows
private theorem box12077_15_gram27_right_eq : splitChild? row12077Orientation.signs box12077_15_gram26_left 0 0 10 11 (-187221046937460) true = box12077_15_gram27_right := by decide +kernel

private def box12077_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram27_left.bind (run row12077Orientation.signs 2 0x84a6a6b8))).map Grid.toRows)
private def box12077_15_gram28_run0 : Option (Grid 12) := box12077_15_gram28_run0Rows.map Grid.ofRows
private theorem box12077_15_gram28_run0_eq : (box12077_15_gram27_left.bind (run row12077Orientation.signs 2 0x84a6a6b8)) = box12077_15_gram28_run0 := by decide +kernel

private theorem box12077_15_gram28_run : box12077_15_gram27_left.bind (run row12077Orientation.signs 2 0x84a6a6b8) = box12077_15_gram28_run0 :=
  box12077_15_gram28_run0_eq

private def box12077_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram28_run0 0 0 8 10 (-93977199178330) false).map Grid.toRows)
private def box12077_15_gram28_left : Option (Grid 12) := box12077_15_gram28_leftRows.map Grid.ofRows
private theorem box12077_15_gram28_left_eq : splitChild? row12077Orientation.signs box12077_15_gram28_run0 0 0 8 10 (-93977199178330) false = box12077_15_gram28_left := by decide +kernel

private def box12077_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram28_run0 0 0 8 10 (-93977199178330) true).map Grid.toRows)
private def box12077_15_gram28_right : Option (Grid 12) := box12077_15_gram28_rightRows.map Grid.ofRows
private theorem box12077_15_gram28_right_eq : splitChild? row12077Orientation.signs box12077_15_gram28_run0 0 0 8 10 (-93977199178330) true = box12077_15_gram28_right := by decide +kernel

private def box12077_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram28_left.bind (run row12077Orientation.signs 6 0x93b663b8b3a7a3b7b3a7a3b8))).map Grid.toRows)
private def box12077_15_gram29_run0 : Option (Grid 12) := box12077_15_gram29_run0Rows.map Grid.ofRows
private theorem box12077_15_gram29_run0_eq : (box12077_15_gram28_left.bind (run row12077Orientation.signs 6 0x93b663b8b3a7a3b7b3a7a3b8)) = box12077_15_gram29_run0 := by decide +kernel

private theorem box12077_15_gram29_run : box12077_15_gram28_left.bind (run row12077Orientation.signs 6 0x93b663b8b3a7a3b7b3a7a3b8) = box12077_15_gram29_run0 :=
  box12077_15_gram29_run0_eq

private def box12077_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram29_run0 0 0 10 11 (-198459952293450) false).map Grid.toRows)
private def box12077_15_gram29_left : Option (Grid 12) := box12077_15_gram29_leftRows.map Grid.ofRows
private theorem box12077_15_gram29_left_eq : splitChild? row12077Orientation.signs box12077_15_gram29_run0 0 0 10 11 (-198459952293450) false = box12077_15_gram29_left := by decide +kernel

private def box12077_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram29_run0 0 0 10 11 (-198459952293450) true).map Grid.toRows)
private def box12077_15_gram29_right : Option (Grid 12) := box12077_15_gram29_rightRows.map Grid.ofRows
private theorem box12077_15_gram29_right_eq : splitChild? row12077Orientation.signs box12077_15_gram29_run0 0 0 10 11 (-198459952293450) true = box12077_15_gram29_right := by decide +kernel

private def box12077_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram29_left.bind (run row12077Orientation.signs 32 0xb1a7b1a47194a1647461613061a991b86398a9b7a1b7b1a791a7b1947194a16476b381939183613097baa6b993b863986198a9b7b3a781939183b17397ba93b8a9b7a3b7b3a7817397ba87ba74ba64b9a9b8a6b8a3b8b4a8a9b7a3b7b3a7))).map Grid.toRows)
private def box12077_15_gram30_run0 : Option (Grid 12) := box12077_15_gram30_run0Rows.map Grid.ofRows
private theorem box12077_15_gram30_run0_eq : (box12077_15_gram29_left.bind (run row12077Orientation.signs 32 0xb1a7b1a47194a1647461613061a991b86398a9b7a1b7b1a791a7b1947194a16476b381939183613097baa6b993b863986198a9b7b3a781939183b17397ba93b8a9b7a3b7b3a7817397ba87ba74ba64b9a9b8a6b8a3b8b4a8a9b7a3b7b3a7)) = box12077_15_gram30_run0 := by decide +kernel

private def box12077_15_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram30_run0.bind (run row12077Orientation.signs 15 0xb1a7b1a47194a1647461613061a991b86398a9b7a1b7b1a791a7b1947194))).map Grid.toRows)
private def box12077_15_gram30_run32 : Option (Grid 12) := box12077_15_gram30_run32Rows.map Grid.ofRows
private theorem box12077_15_gram30_run32_eq : (box12077_15_gram30_run0.bind (run row12077Orientation.signs 15 0xb1a7b1a47194a1647461613061a991b86398a9b7a1b7b1a791a7b1947194)) = box12077_15_gram30_run32 := by decide +kernel

private theorem box12077_15_gram30_run : box12077_15_gram29_left.bind (run row12077Orientation.signs 47 0xb1a7b1a47194a1647461613061a991b86398a9b7a1b7b1a791a7b1947194a16476b381939183613097baa6b993b863986198a9b7b3a781939183b17397ba93b8a9b7a3b7b3a7817397ba87ba74ba64b9a9b8a6b8a3b8b4a8a9b7a3b7b3a7) = box12077_15_gram30_run32 :=
  run_from_eq row12077Orientation.signs 32 15 0xb1a7b1a47194a1647461613061a991b86398a9b7a1b7b1a791a7b1947194a16476b381939183613097baa6b993b863986198a9b7b3a781939183b17397ba93b8a9b7a3b7b3a7817397ba87ba74ba64b9a9b8a6b8a3b8b4a8a9b7a3b7b3a7 box12077_15_gram30_run0_eq (box12077_15_gram30_run32_eq)

def box12077_15_gram30 : Tree 12 := .close 47 0xb1a7b1a47194a1647461613061a991b86398a9b7a1b7b1a791a7b1947194a16476b381939183613097baa6b993b863986198a9b7b3a781939183b17397ba93b8a9b7a3b7b3a7817397ba87ba74ba64b9a9b8a6b8a3b8b4a8a9b7a3b7b3a7
private theorem box12077_15_gram30_checked : box12077_15_gram30.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram29_left = true :=
  Tree.checkToFrom_close_eq box12077_15_gram30_run (by decide +kernel)

private def box12077_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram29_right.bind (run row12077Orientation.signs 14 0x65834031a6b853a8639843a674baa6b9b4a9a9b893b8a9b7a3b7b3a7))).map Grid.toRows)
private def box12077_15_gram31_run0 : Option (Grid 12) := box12077_15_gram31_run0Rows.map Grid.ofRows
private theorem box12077_15_gram31_run0_eq : (box12077_15_gram29_right.bind (run row12077Orientation.signs 14 0x65834031a6b853a8639843a674baa6b9b4a9a9b893b8a9b7a3b7b3a7)) = box12077_15_gram31_run0 := by decide +kernel

private theorem box12077_15_gram31_run : box12077_15_gram29_right.bind (run row12077Orientation.signs 14 0x65834031a6b853a8639843a674baa6b9b4a9a9b893b8a9b7a3b7b3a7) = box12077_15_gram31_run0 :=
  box12077_15_gram31_run0_eq

private def box12077_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram31_run0 0 0 8 10 (-104660670382451) false).map Grid.toRows)
private def box12077_15_gram31_left : Option (Grid 12) := box12077_15_gram31_leftRows.map Grid.ofRows
private theorem box12077_15_gram31_left_eq : splitChild? row12077Orientation.signs box12077_15_gram31_run0 0 0 8 10 (-104660670382451) false = box12077_15_gram31_left := by decide +kernel

private def box12077_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram31_run0 0 0 8 10 (-104660670382451) true).map Grid.toRows)
private def box12077_15_gram31_right : Option (Grid 12) := box12077_15_gram31_rightRows.map Grid.ofRows
private theorem box12077_15_gram31_right_eq : splitChild? row12077Orientation.signs box12077_15_gram31_run0 0 0 8 10 (-104660670382451) true = box12077_15_gram31_right := by decide +kernel

private def box12077_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram31_left.bind (run row12077Orientation.signs 31 0x81b991b8b1a781a791a4a164613061a963986198a1b7b1a7b194a1947194608481939183b173403193b8b3a743a6817397ba87ba84b9b4a9a9b8a6b8a3b8))).map Grid.toRows)
private def box12077_15_gram32_run0 : Option (Grid 12) := box12077_15_gram32_run0Rows.map Grid.ofRows
private theorem box12077_15_gram32_run0_eq : (box12077_15_gram31_left.bind (run row12077Orientation.signs 31 0x81b991b8b1a781a791a4a164613061a963986198a1b7b1a7b194a1947194608481939183b173403193b8b3a743a6817397ba87ba84b9b4a9a9b8a6b8a3b8)) = box12077_15_gram32_run0 := by decide +kernel

private theorem box12077_15_gram32_run : box12077_15_gram31_left.bind (run row12077Orientation.signs 31 0x81b991b8b1a781a791a4a164613061a963986198a1b7b1a7b194a1947194608481939183b173403193b8b3a743a6817397ba87ba84b9b4a9a9b8a6b8a3b8) = box12077_15_gram32_run0 :=
  box12077_15_gram32_run0_eq

def box12077_15_gram32 : Tree 12 := .close 31 0x81b991b8b1a781a791a4a164613061a963986198a1b7b1a7b194a1947194608481939183b173403193b8b3a743a6817397ba87ba84b9b4a9a9b8a6b8a3b8
private theorem box12077_15_gram32_checked : box12077_15_gram32.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram31_left = true :=
  Tree.checkToFrom_close_eq box12077_15_gram32_run (by decide +kernel)

private def box12077_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram31_right.bind (run row12077Orientation.signs 32 0xa1b7b1a7b194a19491749183816393b8b3a76174a3646130431060a840a6a06460324031432032102197a087928642868295729582657064403176b895b865b8a0b8b5a875a843a6b586b08497ba87ba74ba84b964b9b4a9a9b8a6b865a8a085))).map Grid.toRows)
private def box12077_15_gram33_run0 : Option (Grid 12) := box12077_15_gram33_run0Rows.map Grid.ofRows
private theorem box12077_15_gram33_run0_eq : (box12077_15_gram31_right.bind (run row12077Orientation.signs 32 0xa1b7b1a7b194a19491749183816393b8b3a76174a3646130431060a840a6a06460324031432032102197a087928642868295729582657064403176b895b865b8a0b8b5a875a843a6b586b08497ba87ba74ba84b964b9b4a9a9b8a6b865a8a085)) = box12077_15_gram33_run0 := by decide +kernel

private def box12077_15_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram33_run0.bind (run row12077Orientation.signs 16 0xa1b7b1a7b194a19491749183816393b8b3a76174a3646130431060a840a6a064))).map Grid.toRows)
private def box12077_15_gram33_run32 : Option (Grid 12) := box12077_15_gram33_run32Rows.map Grid.ofRows
private theorem box12077_15_gram33_run32_eq : (box12077_15_gram33_run0.bind (run row12077Orientation.signs 16 0xa1b7b1a7b194a19491749183816393b8b3a76174a3646130431060a840a6a064)) = box12077_15_gram33_run32 := by decide +kernel

private theorem box12077_15_gram33_run : box12077_15_gram31_right.bind (run row12077Orientation.signs 48 0xa1b7b1a7b194a19491749183816393b8b3a76174a3646130431060a840a6a06460324031432032102197a087928642868295729582657064403176b895b865b8a0b8b5a875a843a6b586b08497ba87ba74ba84b964b9b4a9a9b8a6b865a8a085) = box12077_15_gram33_run32 :=
  run_from_eq row12077Orientation.signs 32 16 0xa1b7b1a7b194a19491749183816393b8b3a76174a3646130431060a840a6a06460324031432032102197a087928642868295729582657064403176b895b865b8a0b8b5a875a843a6b586b08497ba87ba74ba84b964b9b4a9a9b8a6b865a8a085 box12077_15_gram33_run0_eq (box12077_15_gram33_run32_eq)

def box12077_15_gram33 : Tree 12 := .close 48 0xa1b7b1a7b194a19491749183816393b8b3a76174a3646130431060a840a6a06460324031432032102197a087928642868295729582657064403176b895b865b8a0b8b5a875a843a6b586b08497ba87ba74ba84b964b9b4a9a9b8a6b865a8a085
private theorem box12077_15_gram33_checked : box12077_15_gram33.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram31_right = true :=
  Tree.checkToFrom_close_eq box12077_15_gram33_run (by decide +kernel)

def box12077_15_gram31 : Tree 12 := .split 14 0x65834031a6b853a8639843a674baa6b9b4a9a9b893b8a9b7a3b7b3a7 8 10 (-104660670382451) box12077_15_gram32 box12077_15_gram33
private theorem box12077_15_gram31_checked : box12077_15_gram31.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram29_right = true :=
  Tree.checkToFrom_split_eq box12077_15_gram31_run box12077_15_gram31_left_eq box12077_15_gram31_right_eq box12077_15_gram32_checked box12077_15_gram33_checked

def box12077_15_gram29 : Tree 12 := .split 6 0x93b663b8b3a7a3b7b3a7a3b8 10 11 (-198459952293450) box12077_15_gram30 box12077_15_gram31
private theorem box12077_15_gram29_checked : box12077_15_gram29.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram28_left = true :=
  Tree.checkToFrom_split_eq box12077_15_gram29_run box12077_15_gram29_left_eq box12077_15_gram29_right_eq box12077_15_gram30_checked box12077_15_gram31_checked

private def box12077_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram28_right.bind (run row12077Orientation.signs 6 0x97baa9b797baa9b8a9b7a085))).map Grid.toRows)
private def box12077_15_gram34_run0 : Option (Grid 12) := box12077_15_gram34_run0Rows.map Grid.ofRows
private theorem box12077_15_gram34_run0_eq : (box12077_15_gram28_right.bind (run row12077Orientation.signs 6 0x97baa9b797baa9b8a9b7a085)) = box12077_15_gram34_run0 := by decide +kernel

private theorem box12077_15_gram34_run : box12077_15_gram28_right.bind (run row12077Orientation.signs 6 0x97baa9b797baa9b8a9b7a085) = box12077_15_gram34_run0 :=
  box12077_15_gram34_run0_eq

private def box12077_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram34_run0 0 0 10 11 (-198459952293450) false).map Grid.toRows)
private def box12077_15_gram34_left : Option (Grid 12) := box12077_15_gram34_leftRows.map Grid.ofRows
private theorem box12077_15_gram34_left_eq : splitChild? row12077Orientation.signs box12077_15_gram34_run0 0 0 10 11 (-198459952293450) false = box12077_15_gram34_left := by decide +kernel

private def box12077_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram34_run0 0 0 10 11 (-198459952293450) true).map Grid.toRows)
private def box12077_15_gram34_right : Option (Grid 12) := box12077_15_gram34_rightRows.map Grid.ofRows
private theorem box12077_15_gram34_right_eq : splitChild? row12077Orientation.signs box12077_15_gram34_run0 0 0 10 11 (-198459952293450) true = box12077_15_gram34_right := by decide +kernel

private def box12077_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram34_left.bind (run row12077Orientation.signs 9 0xa3b7b3a7a3b7b3a797baa6b9a9b8a3b8a9b7))).map Grid.toRows)
private def box12077_15_gram35_run0 : Option (Grid 12) := box12077_15_gram35_run0Rows.map Grid.ofRows
private theorem box12077_15_gram35_run0_eq : (box12077_15_gram34_left.bind (run row12077Orientation.signs 9 0xa3b7b3a7a3b7b3a797baa6b9a9b8a3b8a9b7)) = box12077_15_gram35_run0 := by decide +kernel

private theorem box12077_15_gram35_run : box12077_15_gram34_left.bind (run row12077Orientation.signs 9 0xa3b7b3a7a3b7b3a797baa6b9a9b8a3b8a9b7) = box12077_15_gram35_run0 :=
  box12077_15_gram35_run0_eq

private def box12077_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram35_run0 0 0 8 10 (-83293727974209) false).map Grid.toRows)
private def box12077_15_gram35_left : Option (Grid 12) := box12077_15_gram35_leftRows.map Grid.ofRows
private theorem box12077_15_gram35_left_eq : splitChild? row12077Orientation.signs box12077_15_gram35_run0 0 0 8 10 (-83293727974209) false = box12077_15_gram35_left := by decide +kernel

private def box12077_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram35_run0 0 0 8 10 (-83293727974209) true).map Grid.toRows)
private def box12077_15_gram35_right : Option (Grid 12) := box12077_15_gram35_rightRows.map Grid.ofRows
private theorem box12077_15_gram35_right_eq : splitChild? row12077Orientation.signs box12077_15_gram35_run0 0 0 8 10 (-83293727974209) true = box12077_15_gram35_right := by decide +kernel

private def box12077_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram35_left.bind (run row12077Orientation.signs 32 0x7641643176407430432061a970a8619891a681a640a66174a164a0648143804360439172603240313260723061302130431070a860a86398a08743a640a6428682957295a0647064603240313260432095b893b8a0b8b5a86398a3b7b3a7a08743a6b58642868265b0846084706460324031326093b863b865a8a3b7b3a793a643a665a376b963b875a853a8a3b7b3a7a18397ba87ba74ba84b964b976a9b4a9a9b8a6b8a3b8))).map Grid.toRows)
private def box12077_15_gram36_run0 : Option (Grid 12) := box12077_15_gram36_run0Rows.map Grid.ofRows
private theorem box12077_15_gram36_run0_eq : (box12077_15_gram35_left.bind (run row12077Orientation.signs 32 0x7641643176407430432061a970a8619891a681a640a66174a164a0648143804360439172603240313260723061302130431070a860a86398a08743a640a6428682957295a0647064603240313260432095b893b8a0b8b5a86398a3b7b3a7a08743a6b58642868265b0846084706460324031326093b863b865a8a3b7b3a793a643a665a376b963b875a853a8a3b7b3a7a18397ba87ba74ba84b964b976a9b4a9a9b8a6b8a3b8)) = box12077_15_gram36_run0 := by decide +kernel

private def box12077_15_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram36_run0.bind (run row12077Orientation.signs 32 0x7641643176407430432061a970a8619891a681a640a66174a164a0648143804360439172603240313260723061302130431070a860a86398a08743a640a6428682957295a0647064603240313260432095b893b8a0b8b5a86398a3b7b3a7a08743a6b5864286))).map Grid.toRows)
private def box12077_15_gram36_run32 : Option (Grid 12) := box12077_15_gram36_run32Rows.map Grid.ofRows
private theorem box12077_15_gram36_run32_eq : (box12077_15_gram36_run0.bind (run row12077Orientation.signs 32 0x7641643176407430432061a970a8619891a681a640a66174a164a0648143804360439172603240313260723061302130431070a860a86398a08743a640a6428682957295a0647064603240313260432095b893b8a0b8b5a86398a3b7b3a7a08743a6b5864286)) = box12077_15_gram36_run32 := by decide +kernel

private def box12077_15_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram36_run32.bind (run row12077Orientation.signs 19 0x7641643176407430432061a970a8619891a681a640a66174a164a06481438043604391726032))).map Grid.toRows)
private def box12077_15_gram36_run64 : Option (Grid 12) := box12077_15_gram36_run64Rows.map Grid.ofRows
private theorem box12077_15_gram36_run64_eq : (box12077_15_gram36_run32.bind (run row12077Orientation.signs 19 0x7641643176407430432061a970a8619891a681a640a66174a164a06481438043604391726032)) = box12077_15_gram36_run64 := by decide +kernel

private theorem box12077_15_gram36_run : box12077_15_gram35_left.bind (run row12077Orientation.signs 83 0x7641643176407430432061a970a8619891a681a640a66174a164a0648143804360439172603240313260723061302130431070a860a86398a08743a640a6428682957295a0647064603240313260432095b893b8a0b8b5a86398a3b7b3a7a08743a6b58642868265b0846084706460324031326093b863b865a8a3b7b3a793a643a665a376b963b875a853a8a3b7b3a7a18397ba87ba74ba84b964b976a9b4a9a9b8a6b8a3b8) = box12077_15_gram36_run64 :=
  run_from_eq row12077Orientation.signs 32 51 0x7641643176407430432061a970a8619891a681a640a66174a164a0648143804360439172603240313260723061302130431070a860a86398a08743a640a6428682957295a0647064603240313260432095b893b8a0b8b5a86398a3b7b3a7a08743a6b58642868265b0846084706460324031326093b863b865a8a3b7b3a793a643a665a376b963b875a853a8a3b7b3a7a18397ba87ba74ba84b964b976a9b4a9a9b8a6b8a3b8 box12077_15_gram36_run0_eq (run_from_eq row12077Orientation.signs 32 19 0x7641643176407430432061a970a8619891a681a640a66174a164a0648143804360439172603240313260723061302130431070a860a86398a08743a640a6428682957295a0647064603240313260432095b893b8a0b8b5a86398a3b7b3a7a08743a6b5864286 box12077_15_gram36_run32_eq (box12077_15_gram36_run64_eq))

def box12077_15_gram36 : Tree 12 := .close 83 0x7641643176407430432061a970a8619891a681a640a66174a164a0648143804360439172603240313260723061302130431070a860a86398a08743a640a6428682957295a0647064603240313260432095b893b8a0b8b5a86398a3b7b3a7a08743a6b58642868265b0846084706460324031326093b863b865a8a3b7b3a793a643a665a376b963b875a853a8a3b7b3a7a18397ba87ba74ba84b964b976a9b4a9a9b8a6b8a3b8
private theorem box12077_15_gram36_checked : box12077_15_gram36.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram35_left = true :=
  Tree.checkToFrom_close_eq box12077_15_gram36_run (by decide +kernel)

private theorem box12077_15_gram37_run : box12077_15_gram35_right.bind (run row12077Orientation.signs 0 0x0) = box12077_15_gram35_right :=
  run_from_zero row12077Orientation.signs 0 box12077_15_gram35_right

private def box12077_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram35_right 0 0 10 11 (-204079404971445) false).map Grid.toRows)
private def box12077_15_gram37_left : Option (Grid 12) := box12077_15_gram37_leftRows.map Grid.ofRows
private theorem box12077_15_gram37_left_eq : splitChild? row12077Orientation.signs box12077_15_gram35_right 0 0 10 11 (-204079404971445) false = box12077_15_gram37_left := by decide +kernel

private def box12077_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram35_right 0 0 10 11 (-204079404971445) true).map Grid.toRows)
private def box12077_15_gram37_right : Option (Grid 12) := box12077_15_gram37_rightRows.map Grid.ofRows
private theorem box12077_15_gram37_right_eq : splitChild? row12077Orientation.signs box12077_15_gram35_right 0 0 10 11 (-204079404971445) true = box12077_15_gram37_right := by decide +kernel

private def box12077_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram37_left.bind (run row12077Orientation.signs 10 0x918491748174817397ba87ba74ba84b9b4a9a9b8))).map Grid.toRows)
private def box12077_15_gram38_run0 : Option (Grid 12) := box12077_15_gram38_run0Rows.map Grid.ofRows
private theorem box12077_15_gram38_run0_eq : (box12077_15_gram37_left.bind (run row12077Orientation.signs 10 0x918491748174817397ba87ba74ba84b9b4a9a9b8)) = box12077_15_gram38_run0 := by decide +kernel

private theorem box12077_15_gram38_run : box12077_15_gram37_left.bind (run row12077Orientation.signs 10 0x918491748174817397ba87ba74ba84b9b4a9a9b8) = box12077_15_gram38_run0 :=
  box12077_15_gram38_run0_eq

def box12077_15_gram38 : Tree 12 := .close 10 0x918491748174817397ba87ba74ba84b9b4a9a9b8
private theorem box12077_15_gram38_checked : box12077_15_gram38.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram37_left = true :=
  Tree.checkToFrom_close_eq box12077_15_gram38_run (by decide +kernel)

private def box12077_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram37_right.bind (run row12077Orientation.signs 10 0x918491748174817397ba87ba74ba84b9b4a9a9b8))).map Grid.toRows)
private def box12077_15_gram39_run0 : Option (Grid 12) := box12077_15_gram39_run0Rows.map Grid.ofRows
private theorem box12077_15_gram39_run0_eq : (box12077_15_gram37_right.bind (run row12077Orientation.signs 10 0x918491748174817397ba87ba74ba84b9b4a9a9b8)) = box12077_15_gram39_run0 := by decide +kernel

private theorem box12077_15_gram39_run : box12077_15_gram37_right.bind (run row12077Orientation.signs 10 0x918491748174817397ba87ba74ba84b9b4a9a9b8) = box12077_15_gram39_run0 :=
  box12077_15_gram39_run0_eq

def box12077_15_gram39 : Tree 12 := .close 10 0x918491748174817397ba87ba74ba84b9b4a9a9b8
private theorem box12077_15_gram39_checked : box12077_15_gram39.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram37_right = true :=
  Tree.checkToFrom_close_eq box12077_15_gram39_run (by decide +kernel)

def box12077_15_gram37 : Tree 12 := .split 0 0x0 10 11 (-204079404971445) box12077_15_gram38 box12077_15_gram39
private theorem box12077_15_gram37_checked : box12077_15_gram37.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram35_right = true :=
  Tree.checkToFrom_split_eq box12077_15_gram37_run box12077_15_gram37_left_eq box12077_15_gram37_right_eq box12077_15_gram38_checked box12077_15_gram39_checked

def box12077_15_gram35 : Tree 12 := .split 9 0xa3b7b3a7a3b7b3a797baa6b9a9b8a3b8a9b7 8 10 (-83293727974209) box12077_15_gram36 box12077_15_gram37
private theorem box12077_15_gram35_checked : box12077_15_gram35.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram34_left = true :=
  Tree.checkToFrom_split_eq box12077_15_gram35_run box12077_15_gram35_left_eq box12077_15_gram35_right_eq box12077_15_gram36_checked box12077_15_gram37_checked

private def box12077_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram34_right.bind (run row12077Orientation.signs 3 0x87baa6b9a9b8))).map Grid.toRows)
private def box12077_15_gram40_run0 : Option (Grid 12) := box12077_15_gram40_run0Rows.map Grid.ofRows
private theorem box12077_15_gram40_run0_eq : (box12077_15_gram34_right.bind (run row12077Orientation.signs 3 0x87baa6b9a9b8)) = box12077_15_gram40_run0 := by decide +kernel

private theorem box12077_15_gram40_run : box12077_15_gram34_right.bind (run row12077Orientation.signs 3 0x87baa6b9a9b8) = box12077_15_gram40_run0 :=
  box12077_15_gram40_run0_eq

private def box12077_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram40_run0 0 0 8 10 (-83293727974209) false).map Grid.toRows)
private def box12077_15_gram40_left : Option (Grid 12) := box12077_15_gram40_leftRows.map Grid.ofRows
private theorem box12077_15_gram40_left_eq : splitChild? row12077Orientation.signs box12077_15_gram40_run0 0 0 8 10 (-83293727974209) false = box12077_15_gram40_left := by decide +kernel

private def box12077_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram40_run0 0 0 8 10 (-83293727974209) true).map Grid.toRows)
private def box12077_15_gram40_right : Option (Grid 12) := box12077_15_gram40_rightRows.map Grid.ofRows
private theorem box12077_15_gram40_right_eq : splitChild? row12077Orientation.signs box12077_15_gram40_run0 0 0 8 10 (-83293727974209) true = box12077_15_gram40_right := by decide +kernel

private def box12077_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram40_left.bind (run row12077Orientation.signs 32 0x70434031432043b870a8b3a74286a3644031431082b640a6b286b2958295a064403195b8a0b8b5a8b5a743a6b084403175a863a8a387a08743a6708387ba74ba84b964b9b4a9a9b8a6b8a3b8))).map Grid.toRows)
private def box12077_15_gram41_run0 : Option (Grid 12) := box12077_15_gram41_run0Rows.map Grid.ofRows
private theorem box12077_15_gram41_run0_eq : (box12077_15_gram40_left.bind (run row12077Orientation.signs 32 0x70434031432043b870a8b3a74286a3644031431082b640a6b286b2958295a064403195b8a0b8b5a8b5a743a6b084403175a863a8a387a08743a6708387ba74ba84b964b9b4a9a9b8a6b8a3b8)) = box12077_15_gram41_run0 := by decide +kernel

private def box12077_15_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram41_run0.bind (run row12077Orientation.signs 6 0x70434031432043b870a8b3a7))).map Grid.toRows)
private def box12077_15_gram41_run32 : Option (Grid 12) := box12077_15_gram41_run32Rows.map Grid.ofRows
private theorem box12077_15_gram41_run32_eq : (box12077_15_gram41_run0.bind (run row12077Orientation.signs 6 0x70434031432043b870a8b3a7)) = box12077_15_gram41_run32 := by decide +kernel

private theorem box12077_15_gram41_run : box12077_15_gram40_left.bind (run row12077Orientation.signs 38 0x70434031432043b870a8b3a74286a3644031431082b640a6b286b2958295a064403195b8a0b8b5a8b5a743a6b084403175a863a8a387a08743a6708387ba74ba84b964b9b4a9a9b8a6b8a3b8) = box12077_15_gram41_run32 :=
  run_from_eq row12077Orientation.signs 32 6 0x70434031432043b870a8b3a74286a3644031431082b640a6b286b2958295a064403195b8a0b8b5a8b5a743a6b084403175a863a8a387a08743a6708387ba74ba84b964b9b4a9a9b8a6b8a3b8 box12077_15_gram41_run0_eq (box12077_15_gram41_run32_eq)

def box12077_15_gram41 : Tree 12 := .close 38 0x70434031432043b870a8b3a74286a3644031431082b640a6b286b2958295a064403195b8a0b8b5a8b5a743a6b084403175a863a8a387a08743a6708387ba74ba84b964b9b4a9a9b8a6b8a3b8
private theorem box12077_15_gram41_checked : box12077_15_gram41.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram40_left = true :=
  Tree.checkToFrom_close_eq box12077_15_gram41_run (by decide +kernel)

private def box12077_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram40_right.bind (run row12077Orientation.signs 16 0x974191a7a19471949172729595b8b5a875a8b5a797ba87ba74bab4a9a9b875a8))).map Grid.toRows)
private def box12077_15_gram42_run0 : Option (Grid 12) := box12077_15_gram42_run0Rows.map Grid.ofRows
private theorem box12077_15_gram42_run0_eq : (box12077_15_gram40_right.bind (run row12077Orientation.signs 16 0x974191a7a19471949172729595b8b5a875a8b5a797ba87ba74bab4a9a9b875a8)) = box12077_15_gram42_run0 := by decide +kernel

private theorem box12077_15_gram42_run : box12077_15_gram40_right.bind (run row12077Orientation.signs 16 0x974191a7a19471949172729595b8b5a875a8b5a797ba87ba74bab4a9a9b875a8) = box12077_15_gram42_run0 :=
  box12077_15_gram42_run0_eq

def box12077_15_gram42 : Tree 12 := .close 16 0x974191a7a19471949172729595b8b5a875a8b5a797ba87ba74bab4a9a9b875a8
private theorem box12077_15_gram42_checked : box12077_15_gram42.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram40_right = true :=
  Tree.checkToFrom_close_eq box12077_15_gram42_run (by decide +kernel)

def box12077_15_gram40 : Tree 12 := .split 3 0x87baa6b9a9b8 8 10 (-83293727974209) box12077_15_gram41 box12077_15_gram42
private theorem box12077_15_gram40_checked : box12077_15_gram40.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram34_right = true :=
  Tree.checkToFrom_split_eq box12077_15_gram40_run box12077_15_gram40_left_eq box12077_15_gram40_right_eq box12077_15_gram41_checked box12077_15_gram42_checked

def box12077_15_gram34 : Tree 12 := .split 6 0x97baa9b797baa9b8a9b7a085 10 11 (-198459952293450) box12077_15_gram35 box12077_15_gram40
private theorem box12077_15_gram34_checked : box12077_15_gram34.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram28_right = true :=
  Tree.checkToFrom_split_eq box12077_15_gram34_run box12077_15_gram34_left_eq box12077_15_gram34_right_eq box12077_15_gram35_checked box12077_15_gram40_checked

def box12077_15_gram28 : Tree 12 := .split 2 0x84a6a6b8 8 10 (-93977199178330) box12077_15_gram29 box12077_15_gram34
private theorem box12077_15_gram28_checked : box12077_15_gram28.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram27_left = true :=
  Tree.checkToFrom_split_eq box12077_15_gram28_run box12077_15_gram28_left_eq box12077_15_gram28_right_eq box12077_15_gram29_checked box12077_15_gram34_checked

private theorem box12077_15_gram43_run : box12077_15_gram27_right.bind (run row12077Orientation.signs 0 0x0) = box12077_15_gram27_right :=
  run_from_zero row12077Orientation.signs 0 box12077_15_gram27_right

private def box12077_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram27_right 0 0 8 10 (-93977199178330) false).map Grid.toRows)
private def box12077_15_gram43_left : Option (Grid 12) := box12077_15_gram43_leftRows.map Grid.ofRows
private theorem box12077_15_gram43_left_eq : splitChild? row12077Orientation.signs box12077_15_gram27_right 0 0 8 10 (-93977199178330) false = box12077_15_gram43_left := by decide +kernel

private def box12077_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram27_right 0 0 8 10 (-93977199178330) true).map Grid.toRows)
private def box12077_15_gram43_right : Option (Grid 12) := box12077_15_gram43_rightRows.map Grid.ofRows
private theorem box12077_15_gram43_right_eq : splitChild? row12077Orientation.signs box12077_15_gram27_right 0 0 8 10 (-93977199178330) true = box12077_15_gram43_right := by decide +kernel

private def box12077_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram43_left.bind (run row12077Orientation.signs 2 0xa6b9a9b8))).map Grid.toRows)
private def box12077_15_gram44_run0 : Option (Grid 12) := box12077_15_gram44_run0Rows.map Grid.ofRows
private theorem box12077_15_gram44_run0_eq : (box12077_15_gram43_left.bind (run row12077Orientation.signs 2 0xa6b9a9b8)) = box12077_15_gram44_run0 := by decide +kernel

private theorem box12077_15_gram44_run : box12077_15_gram43_left.bind (run row12077Orientation.signs 2 0xa6b9a9b8) = box12077_15_gram44_run0 :=
  box12077_15_gram44_run0_eq

private def box12077_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram44_run0 0 0 10 11 (-175982141581470) false).map Grid.toRows)
private def box12077_15_gram44_left : Option (Grid 12) := box12077_15_gram44_leftRows.map Grid.ofRows
private theorem box12077_15_gram44_left_eq : splitChild? row12077Orientation.signs box12077_15_gram44_run0 0 0 10 11 (-175982141581470) false = box12077_15_gram44_left := by decide +kernel

private def box12077_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram44_run0 0 0 10 11 (-175982141581470) true).map Grid.toRows)
private def box12077_15_gram44_right : Option (Grid 12) := box12077_15_gram44_rightRows.map Grid.ofRows
private theorem box12077_15_gram44_right_eq : splitChild? row12077Orientation.signs box12077_15_gram44_run0 0 0 10 11 (-175982141581470) true = box12077_15_gram44_right := by decide +kernel

private def box12077_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram44_left.bind (run row12077Orientation.signs 4 0xa3b7b3a787baa3b8))).map Grid.toRows)
private def box12077_15_gram45_run0 : Option (Grid 12) := box12077_15_gram45_run0Rows.map Grid.ofRows
private theorem box12077_15_gram45_run0_eq : (box12077_15_gram44_left.bind (run row12077Orientation.signs 4 0xa3b7b3a787baa3b8)) = box12077_15_gram45_run0 := by decide +kernel

private theorem box12077_15_gram45_run : box12077_15_gram44_left.bind (run row12077Orientation.signs 4 0xa3b7b3a787baa3b8) = box12077_15_gram45_run0 :=
  box12077_15_gram45_run0_eq

private def box12077_15_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram45_run0 0 0 8 10 (-104660670382451) false).map Grid.toRows)
private def box12077_15_gram45_left : Option (Grid 12) := box12077_15_gram45_leftRows.map Grid.ofRows
private theorem box12077_15_gram45_left_eq : splitChild? row12077Orientation.signs box12077_15_gram45_run0 0 0 8 10 (-104660670382451) false = box12077_15_gram45_left := by decide +kernel

private def box12077_15_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram45_run0 0 0 8 10 (-104660670382451) true).map Grid.toRows)
private def box12077_15_gram45_right : Option (Grid 12) := box12077_15_gram45_rightRows.map Grid.ofRows
private theorem box12077_15_gram45_right_eq : splitChild? row12077Orientation.signs box12077_15_gram45_run0 0 0 8 10 (-104660670382451) true = box12077_15_gram45_right := by decide +kernel

private def box12077_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram45_left.bind (run row12077Orientation.signs 32 0x91a7a197a19691a49174618381739132613261302130321021a96398a1b7b1a791a792b6b295a285b194a1947194913221303210219792b6b286b29582957295826595b893b8b5a8b56275a865a8b3a7a38793a6918465a3817397ba87ba74ba84b9b4a9a9b8a6b8a3b853a8))).map Grid.toRows)
private def box12077_15_gram46_run0 : Option (Grid 12) := box12077_15_gram46_run0Rows.map Grid.ofRows
private theorem box12077_15_gram46_run0_eq : (box12077_15_gram45_left.bind (run row12077Orientation.signs 32 0x91a7a197a19691a49174618381739132613261302130321021a96398a1b7b1a791a792b6b295a285b194a1947194913221303210219792b6b286b29582957295826595b893b8b5a8b56275a865a8b3a7a38793a6918465a3817397ba87ba74ba84b9b4a9a9b8a6b8a3b853a8)) = box12077_15_gram46_run0 := by decide +kernel

private def box12077_15_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram46_run0.bind (run row12077Orientation.signs 22 0x91a7a197a19691a49174618381739132613261302130321021a96398a1b7b1a791a792b6b295a285b194a194))).map Grid.toRows)
private def box12077_15_gram46_run32 : Option (Grid 12) := box12077_15_gram46_run32Rows.map Grid.ofRows
private theorem box12077_15_gram46_run32_eq : (box12077_15_gram46_run0.bind (run row12077Orientation.signs 22 0x91a7a197a19691a49174618381739132613261302130321021a96398a1b7b1a791a792b6b295a285b194a194)) = box12077_15_gram46_run32 := by decide +kernel

private theorem box12077_15_gram46_run : box12077_15_gram45_left.bind (run row12077Orientation.signs 54 0x91a7a197a19691a49174618381739132613261302130321021a96398a1b7b1a791a792b6b295a285b194a1947194913221303210219792b6b286b29582957295826595b893b8b5a8b56275a865a8b3a7a38793a6918465a3817397ba87ba74ba84b9b4a9a9b8a6b8a3b853a8) = box12077_15_gram46_run32 :=
  run_from_eq row12077Orientation.signs 32 22 0x91a7a197a19691a49174618381739132613261302130321021a96398a1b7b1a791a792b6b295a285b194a1947194913221303210219792b6b286b29582957295826595b893b8b5a8b56275a865a8b3a7a38793a6918465a3817397ba87ba74ba84b9b4a9a9b8a6b8a3b853a8 box12077_15_gram46_run0_eq (box12077_15_gram46_run32_eq)

def box12077_15_gram46 : Tree 12 := .close 54 0x91a7a197a19691a49174618381739132613261302130321021a96398a1b7b1a791a792b6b295a285b194a1947194913221303210219792b6b286b29582957295826595b893b8b5a8b56275a865a8b3a7a38793a6918465a3817397ba87ba74ba84b9b4a9a9b8a6b8a3b853a8
private theorem box12077_15_gram46_checked : box12077_15_gram46.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram45_left = true :=
  Tree.checkToFrom_close_eq box12077_15_gram46_run (by decide +kernel)

private def box12077_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram45_right.bind (run row12077Orientation.signs 32 0x643161a861746183817361a2a285a19471949172613021303210219792b643a6b286b2958295729576b895b8b5a875a863a8b5a7a38782a697ba87ba74ba64b9b4a9a9b8a6b875a8a285))).map Grid.toRows)
private def box12077_15_gram47_run0 : Option (Grid 12) := box12077_15_gram47_run0Rows.map Grid.ofRows
private theorem box12077_15_gram47_run0_eq : (box12077_15_gram45_right.bind (run row12077Orientation.signs 32 0x643161a861746183817361a2a285a19471949172613021303210219792b643a6b286b2958295729576b895b8b5a875a863a8b5a7a38782a697ba87ba74ba64b9b4a9a9b8a6b875a8a285)) = box12077_15_gram47_run0 := by decide +kernel

private def box12077_15_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram47_run0.bind (run row12077Orientation.signs 5 0x643161a8617461838173))).map Grid.toRows)
private def box12077_15_gram47_run32 : Option (Grid 12) := box12077_15_gram47_run32Rows.map Grid.ofRows
private theorem box12077_15_gram47_run32_eq : (box12077_15_gram47_run0.bind (run row12077Orientation.signs 5 0x643161a8617461838173)) = box12077_15_gram47_run32 := by decide +kernel

private theorem box12077_15_gram47_run : box12077_15_gram45_right.bind (run row12077Orientation.signs 37 0x643161a861746183817361a2a285a19471949172613021303210219792b643a6b286b2958295729576b895b8b5a875a863a8b5a7a38782a697ba87ba74ba64b9b4a9a9b8a6b875a8a285) = box12077_15_gram47_run32 :=
  run_from_eq row12077Orientation.signs 32 5 0x643161a861746183817361a2a285a19471949172613021303210219792b643a6b286b2958295729576b895b8b5a875a863a8b5a7a38782a697ba87ba74ba64b9b4a9a9b8a6b875a8a285 box12077_15_gram47_run0_eq (box12077_15_gram47_run32_eq)

def box12077_15_gram47 : Tree 12 := .close 37 0x643161a861746183817361a2a285a19471949172613021303210219792b643a6b286b2958295729576b895b8b5a875a863a8b5a7a38782a697ba87ba74ba64b9b4a9a9b8a6b875a8a285
private theorem box12077_15_gram47_checked : box12077_15_gram47.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram45_right = true :=
  Tree.checkToFrom_close_eq box12077_15_gram47_run (by decide +kernel)

def box12077_15_gram45 : Tree 12 := .split 4 0xa3b7b3a787baa3b8 8 10 (-104660670382451) box12077_15_gram46 box12077_15_gram47
private theorem box12077_15_gram45_checked : box12077_15_gram45.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram44_left = true :=
  Tree.checkToFrom_split_eq box12077_15_gram45_run box12077_15_gram45_left_eq box12077_15_gram45_right_eq box12077_15_gram46_checked box12077_15_gram47_checked

private def box12077_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram44_right.bind (run row12077Orientation.signs 4 0xb5a775a887baa6b8))).map Grid.toRows)
private def box12077_15_gram48_run0 : Option (Grid 12) := box12077_15_gram48_run0Rows.map Grid.ofRows
private theorem box12077_15_gram48_run0_eq : (box12077_15_gram44_right.bind (run row12077Orientation.signs 4 0xb5a775a887baa6b8)) = box12077_15_gram48_run0 := by decide +kernel

private theorem box12077_15_gram48_run : box12077_15_gram44_right.bind (run row12077Orientation.signs 4 0xb5a775a887baa6b8) = box12077_15_gram48_run0 :=
  box12077_15_gram48_run0_eq

private def box12077_15_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram48_run0 0 0 8 10 (-104660670382451) false).map Grid.toRows)
private def box12077_15_gram48_left : Option (Grid 12) := box12077_15_gram48_leftRows.map Grid.ofRows
private theorem box12077_15_gram48_left_eq : splitChild? row12077Orientation.signs box12077_15_gram48_run0 0 0 8 10 (-104660670382451) false = box12077_15_gram48_left := by decide +kernel

private def box12077_15_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram48_run0 0 0 8 10 (-104660670382451) true).map Grid.toRows)
private def box12077_15_gram48_right : Option (Grid 12) := box12077_15_gram48_rightRows.map Grid.ofRows
private theorem box12077_15_gram48_right_eq : splitChild? row12077Orientation.signs box12077_15_gram48_run0 0 0 8 10 (-104660670382451) true = box12077_15_gram48_right := by decide +kernel

private def box12077_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram48_left.bind (run row12077Orientation.signs 29 0x312021a9a1b7b1a7a285b194a19491322130321032a82197a38792b682b6b286b295a2958295729597ba87bab4a9a9b895b8b5a875a882a6a285))).map Grid.toRows)
private def box12077_15_gram49_run0 : Option (Grid 12) := box12077_15_gram49_run0Rows.map Grid.ofRows
private theorem box12077_15_gram49_run0_eq : (box12077_15_gram48_left.bind (run row12077Orientation.signs 29 0x312021a9a1b7b1a7a285b194a19491322130321032a82197a38792b682b6b286b295a2958295729597ba87bab4a9a9b895b8b5a875a882a6a285)) = box12077_15_gram49_run0 := by decide +kernel

private theorem box12077_15_gram49_run : box12077_15_gram48_left.bind (run row12077Orientation.signs 29 0x312021a9a1b7b1a7a285b194a19491322130321032a82197a38792b682b6b286b295a2958295729597ba87bab4a9a9b895b8b5a875a882a6a285) = box12077_15_gram49_run0 :=
  box12077_15_gram49_run0_eq

def box12077_15_gram49 : Tree 12 := .close 29 0x312021a9a1b7b1a7a285b194a19491322130321032a82197a38792b682b6b286b295a2958295729597ba87bab4a9a9b895b8b5a875a882a6a285
private theorem box12077_15_gram49_checked : box12077_15_gram49.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram48_left = true :=
  Tree.checkToFrom_close_eq box12077_15_gram49_run (by decide +kernel)

private def box12077_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram48_right.bind (run row12077Orientation.signs 32 0x20414231403143212130321021a932a8a1b7b1a791a782b643a642a6b295a285b194a194719491722130321042b92197a38792b6b286b2958295729597ba87ba74ba64b9b4a9a9b8a6b895b8b5a875a882a6a285))).map Grid.toRows)
private def box12077_15_gram50_run0 : Option (Grid 12) := box12077_15_gram50_run0Rows.map Grid.ofRows
private theorem box12077_15_gram50_run0_eq : (box12077_15_gram48_right.bind (run row12077Orientation.signs 32 0x20414231403143212130321021a932a8a1b7b1a791a782b643a642a6b295a285b194a194719491722130321042b92197a38792b6b286b2958295729597ba87ba74ba64b9b4a9a9b8a6b895b8b5a875a882a6a285)) = box12077_15_gram50_run0 := by decide +kernel

private def box12077_15_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram50_run0.bind (run row12077Orientation.signs 10 0x20414231403143212130321021a932a8a1b7b1a7))).map Grid.toRows)
private def box12077_15_gram50_run32 : Option (Grid 12) := box12077_15_gram50_run32Rows.map Grid.ofRows
private theorem box12077_15_gram50_run32_eq : (box12077_15_gram50_run0.bind (run row12077Orientation.signs 10 0x20414231403143212130321021a932a8a1b7b1a7)) = box12077_15_gram50_run32 := by decide +kernel

private theorem box12077_15_gram50_run : box12077_15_gram48_right.bind (run row12077Orientation.signs 42 0x20414231403143212130321021a932a8a1b7b1a791a782b643a642a6b295a285b194a194719491722130321042b92197a38792b6b286b2958295729597ba87ba74ba64b9b4a9a9b8a6b895b8b5a875a882a6a285) = box12077_15_gram50_run32 :=
  run_from_eq row12077Orientation.signs 32 10 0x20414231403143212130321021a932a8a1b7b1a791a782b643a642a6b295a285b194a194719491722130321042b92197a38792b6b286b2958295729597ba87ba74ba64b9b4a9a9b8a6b895b8b5a875a882a6a285 box12077_15_gram50_run0_eq (box12077_15_gram50_run32_eq)

def box12077_15_gram50 : Tree 12 := .close 42 0x20414231403143212130321021a932a8a1b7b1a791a782b643a642a6b295a285b194a194719491722130321042b92197a38792b6b286b2958295729597ba87ba74ba64b9b4a9a9b8a6b895b8b5a875a882a6a285
private theorem box12077_15_gram50_checked : box12077_15_gram50.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram48_right = true :=
  Tree.checkToFrom_close_eq box12077_15_gram50_run (by decide +kernel)

def box12077_15_gram48 : Tree 12 := .split 4 0xb5a775a887baa6b8 8 10 (-104660670382451) box12077_15_gram49 box12077_15_gram50
private theorem box12077_15_gram48_checked : box12077_15_gram48.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram44_right = true :=
  Tree.checkToFrom_split_eq box12077_15_gram48_run box12077_15_gram48_left_eq box12077_15_gram48_right_eq box12077_15_gram49_checked box12077_15_gram50_checked

def box12077_15_gram44 : Tree 12 := .split 2 0xa6b9a9b8 10 11 (-175982141581470) box12077_15_gram45 box12077_15_gram48
private theorem box12077_15_gram44_checked : box12077_15_gram44.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram43_left = true :=
  Tree.checkToFrom_split_eq box12077_15_gram44_run box12077_15_gram44_left_eq box12077_15_gram44_right_eq box12077_15_gram45_checked box12077_15_gram48_checked

private def box12077_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram43_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8))).map Grid.toRows)
private def box12077_15_gram51_run0 : Option (Grid 12) := box12077_15_gram51_run0Rows.map Grid.ofRows
private theorem box12077_15_gram51_run0_eq : (box12077_15_gram43_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8)) = box12077_15_gram51_run0 := by decide +kernel

private theorem box12077_15_gram51_run : box12077_15_gram43_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8) = box12077_15_gram51_run0 :=
  box12077_15_gram51_run0_eq

private def box12077_15_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram51_run0 0 0 10 11 (-175982141581470) false).map Grid.toRows)
private def box12077_15_gram51_left : Option (Grid 12) := box12077_15_gram51_leftRows.map Grid.ofRows
private theorem box12077_15_gram51_left_eq : splitChild? row12077Orientation.signs box12077_15_gram51_run0 0 0 10 11 (-175982141581470) false = box12077_15_gram51_left := by decide +kernel

private def box12077_15_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram51_run0 0 0 10 11 (-175982141581470) true).map Grid.toRows)
private def box12077_15_gram51_right : Option (Grid 12) := box12077_15_gram51_rightRows.map Grid.ofRows
private theorem box12077_15_gram51_right_eq : splitChild? row12077Orientation.signs box12077_15_gram51_run0 0 0 10 11 (-175982141581470) true = box12077_15_gram51_right := by decide +kernel

private def box12077_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram51_left.bind (run row12077Orientation.signs 3 0xb5a775a887ba))).map Grid.toRows)
private def box12077_15_gram52_run0 : Option (Grid 12) := box12077_15_gram52_run0Rows.map Grid.ofRows
private theorem box12077_15_gram52_run0_eq : (box12077_15_gram51_left.bind (run row12077Orientation.signs 3 0xb5a775a887ba)) = box12077_15_gram52_run0 := by decide +kernel

private theorem box12077_15_gram52_run : box12077_15_gram51_left.bind (run row12077Orientation.signs 3 0xb5a775a887ba) = box12077_15_gram52_run0 :=
  box12077_15_gram52_run0_eq

private def box12077_15_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram52_run0 0 0 8 10 (-83293727974209) false).map Grid.toRows)
private def box12077_15_gram52_left : Option (Grid 12) := box12077_15_gram52_leftRows.map Grid.ofRows
private theorem box12077_15_gram52_left_eq : splitChild? row12077Orientation.signs box12077_15_gram52_run0 0 0 8 10 (-83293727974209) false = box12077_15_gram52_left := by decide +kernel

private def box12077_15_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram52_run0 0 0 8 10 (-83293727974209) true).map Grid.toRows)
private def box12077_15_gram52_right : Option (Grid 12) := box12077_15_gram52_rightRows.map Grid.ofRows
private theorem box12077_15_gram52_right_eq : splitChild? row12077Orientation.signs box12077_15_gram52_run0 0 0 8 10 (-83293727974209) true = box12077_15_gram52_right := by decide +kernel

private def box12077_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram52_left.bind (run row12077Orientation.signs 32 0x643161b991b861b863a86198b1a791a781a7b194a1947194917221303210219792b643a6a376b295729576a875a863a8a38792b6b286b295829597ba87ba74ba64b9b4a9a9b8a6b895b8b5a8))).map Grid.toRows)
private def box12077_15_gram53_run0 : Option (Grid 12) := box12077_15_gram53_run0Rows.map Grid.ofRows
private theorem box12077_15_gram53_run0_eq : (box12077_15_gram52_left.bind (run row12077Orientation.signs 32 0x643161b991b861b863a86198b1a791a781a7b194a1947194917221303210219792b643a6a376b295729576a875a863a8a38792b6b286b295829597ba87ba74ba64b9b4a9a9b8a6b895b8b5a8)) = box12077_15_gram53_run0 := by decide +kernel

private def box12077_15_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram53_run0.bind (run row12077Orientation.signs 6 0x643161b991b861b863a86198))).map Grid.toRows)
private def box12077_15_gram53_run32 : Option (Grid 12) := box12077_15_gram53_run32Rows.map Grid.ofRows
private theorem box12077_15_gram53_run32_eq : (box12077_15_gram53_run0.bind (run row12077Orientation.signs 6 0x643161b991b861b863a86198)) = box12077_15_gram53_run32 := by decide +kernel

private theorem box12077_15_gram53_run : box12077_15_gram52_left.bind (run row12077Orientation.signs 38 0x643161b991b861b863a86198b1a791a781a7b194a1947194917221303210219792b643a6a376b295729576a875a863a8a38792b6b286b295829597ba87ba74ba64b9b4a9a9b8a6b895b8b5a8) = box12077_15_gram53_run32 :=
  run_from_eq row12077Orientation.signs 32 6 0x643161b991b861b863a86198b1a791a781a7b194a1947194917221303210219792b643a6a376b295729576a875a863a8a38792b6b286b295829597ba87ba74ba64b9b4a9a9b8a6b895b8b5a8 box12077_15_gram53_run0_eq (box12077_15_gram53_run32_eq)

def box12077_15_gram53 : Tree 12 := .close 38 0x643161b991b861b863a86198b1a791a781a7b194a1947194917221303210219792b643a6a376b295729576a875a863a8a38792b6b286b295829597ba87ba74ba64b9b4a9a9b8a6b895b8b5a8
private theorem box12077_15_gram53_checked : box12077_15_gram53.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram52_left = true :=
  Tree.checkToFrom_close_eq box12077_15_gram53_run (by decide +kernel)

private def box12077_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram52_right.bind (run row12077Orientation.signs 18 0x974191a7a1947194917292b6b286b2958295729591a497ba74bab4a9a9b895b8b5a875a8))).map Grid.toRows)
private def box12077_15_gram54_run0 : Option (Grid 12) := box12077_15_gram54_run0Rows.map Grid.ofRows
private theorem box12077_15_gram54_run0_eq : (box12077_15_gram52_right.bind (run row12077Orientation.signs 18 0x974191a7a1947194917292b6b286b2958295729591a497ba74bab4a9a9b895b8b5a875a8)) = box12077_15_gram54_run0 := by decide +kernel

private theorem box12077_15_gram54_run : box12077_15_gram52_right.bind (run row12077Orientation.signs 18 0x974191a7a1947194917292b6b286b2958295729591a497ba74bab4a9a9b895b8b5a875a8) = box12077_15_gram54_run0 :=
  box12077_15_gram54_run0_eq

def box12077_15_gram54 : Tree 12 := .close 18 0x974191a7a1947194917292b6b286b2958295729591a497ba74bab4a9a9b895b8b5a875a8
private theorem box12077_15_gram54_checked : box12077_15_gram54.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram52_right = true :=
  Tree.checkToFrom_close_eq box12077_15_gram54_run (by decide +kernel)

def box12077_15_gram52 : Tree 12 := .split 3 0xb5a775a887ba 8 10 (-83293727974209) box12077_15_gram53 box12077_15_gram54
private theorem box12077_15_gram52_checked : box12077_15_gram52.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram51_left = true :=
  Tree.checkToFrom_split_eq box12077_15_gram52_run box12077_15_gram52_left_eq box12077_15_gram52_right_eq box12077_15_gram53_checked box12077_15_gram54_checked

private def box12077_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram51_right.bind (run row12077Orientation.signs 8 0x65b9b5a8b5a7a37676a875a887baa6b8))).map Grid.toRows)
private def box12077_15_gram55_run0 : Option (Grid 12) := box12077_15_gram55_run0Rows.map Grid.ofRows
private theorem box12077_15_gram55_run0_eq : (box12077_15_gram51_right.bind (run row12077Orientation.signs 8 0x65b9b5a8b5a7a37676a875a887baa6b8)) = box12077_15_gram55_run0 := by decide +kernel

private theorem box12077_15_gram55_run : box12077_15_gram51_right.bind (run row12077Orientation.signs 8 0x65b9b5a8b5a7a37676a875a887baa6b8) = box12077_15_gram55_run0 :=
  box12077_15_gram55_run0_eq

private def box12077_15_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram55_run0 0 0 8 10 (-83293727974209) false).map Grid.toRows)
private def box12077_15_gram55_left : Option (Grid 12) := box12077_15_gram55_leftRows.map Grid.ofRows
private theorem box12077_15_gram55_left_eq : splitChild? row12077Orientation.signs box12077_15_gram55_run0 0 0 8 10 (-83293727974209) false = box12077_15_gram55_left := by decide +kernel

private def box12077_15_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram55_run0 0 0 8 10 (-83293727974209) true).map Grid.toRows)
private def box12077_15_gram55_right : Option (Grid 12) := box12077_15_gram55_rightRows.map Grid.ofRows
private theorem box12077_15_gram55_right_eq : splitChild? row12077Orientation.signs box12077_15_gram55_run0 0 0 8 10 (-83293727974209) true = box12077_15_gram55_right := by decide +kernel

private def box12077_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram55_left.bind (run row12077Orientation.signs 32 0x643161b961a991b861b86198b1a791a781a743a6b194a194b17391722130321063a872a8b3a72197a38792b682b6b286a376b29582957295a285826597ba87ba64b9b4a9a9b8a6b895b865b8b5a875a8))).map Grid.toRows)
private def box12077_15_gram56_run0 : Option (Grid 12) := box12077_15_gram56_run0Rows.map Grid.ofRows
private theorem box12077_15_gram56_run0_eq : (box12077_15_gram55_left.bind (run row12077Orientation.signs 32 0x643161b961a991b861b86198b1a791a781a743a6b194a194b17391722130321063a872a8b3a72197a38792b682b6b286a376b29582957295a285826597ba87ba64b9b4a9a9b8a6b895b865b8b5a875a8)) = box12077_15_gram56_run0 := by decide +kernel

private def box12077_15_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram56_run0.bind (run row12077Orientation.signs 8 0x643161b961a991b861b86198b1a791a7))).map Grid.toRows)
private def box12077_15_gram56_run32 : Option (Grid 12) := box12077_15_gram56_run32Rows.map Grid.ofRows
private theorem box12077_15_gram56_run32_eq : (box12077_15_gram56_run0.bind (run row12077Orientation.signs 8 0x643161b961a991b861b86198b1a791a7)) = box12077_15_gram56_run32 := by decide +kernel

private theorem box12077_15_gram56_run : box12077_15_gram55_left.bind (run row12077Orientation.signs 40 0x643161b961a991b861b86198b1a791a781a743a6b194a194b17391722130321063a872a8b3a72197a38792b682b6b286a376b29582957295a285826597ba87ba64b9b4a9a9b8a6b895b865b8b5a875a8) = box12077_15_gram56_run32 :=
  run_from_eq row12077Orientation.signs 32 8 0x643161b961a991b861b86198b1a791a781a743a6b194a194b17391722130321063a872a8b3a72197a38792b682b6b286a376b29582957295a285826597ba87ba64b9b4a9a9b8a6b895b865b8b5a875a8 box12077_15_gram56_run0_eq (box12077_15_gram56_run32_eq)

def box12077_15_gram56 : Tree 12 := .close 40 0x643161b961a991b861b86198b1a791a781a743a6b194a194b17391722130321063a872a8b3a72197a38792b682b6b286a376b29582957295a285826597ba87ba64b9b4a9a9b8a6b895b865b8b5a875a8
private theorem box12077_15_gram56_checked : box12077_15_gram56.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram55_left = true :=
  Tree.checkToFrom_close_eq box12077_15_gram56_run (by decide +kernel)

private def box12077_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram55_right.bind (run row12077Orientation.signs 20 0x719491647183816363a8a38774a691a46174613097ba87ba74ba64b9b4a9a9b8a6b876a863a8a387))).map Grid.toRows)
private def box12077_15_gram57_run0 : Option (Grid 12) := box12077_15_gram57_run0Rows.map Grid.ofRows
private theorem box12077_15_gram57_run0_eq : (box12077_15_gram55_right.bind (run row12077Orientation.signs 20 0x719491647183816363a8a38774a691a46174613097ba87ba74ba64b9b4a9a9b8a6b876a863a8a387)) = box12077_15_gram57_run0 := by decide +kernel

private theorem box12077_15_gram57_run : box12077_15_gram55_right.bind (run row12077Orientation.signs 20 0x719491647183816363a8a38774a691a46174613097ba87ba74ba64b9b4a9a9b8a6b876a863a8a387) = box12077_15_gram57_run0 :=
  box12077_15_gram57_run0_eq

def box12077_15_gram57 : Tree 12 := .close 20 0x719491647183816363a8a38774a691a46174613097ba87ba74ba64b9b4a9a9b8a6b876a863a8a387
private theorem box12077_15_gram57_checked : box12077_15_gram57.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram55_right = true :=
  Tree.checkToFrom_close_eq box12077_15_gram57_run (by decide +kernel)

def box12077_15_gram55 : Tree 12 := .split 8 0x65b9b5a8b5a7a37676a875a887baa6b8 8 10 (-83293727974209) box12077_15_gram56 box12077_15_gram57
private theorem box12077_15_gram55_checked : box12077_15_gram55.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram51_right = true :=
  Tree.checkToFrom_split_eq box12077_15_gram55_run box12077_15_gram55_left_eq box12077_15_gram55_right_eq box12077_15_gram56_checked box12077_15_gram57_checked

def box12077_15_gram51 : Tree 12 := .split 2 0xa6b9a9b8 10 11 (-175982141581470) box12077_15_gram52 box12077_15_gram55
private theorem box12077_15_gram51_checked : box12077_15_gram51.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram43_right = true :=
  Tree.checkToFrom_split_eq box12077_15_gram51_run box12077_15_gram51_left_eq box12077_15_gram51_right_eq box12077_15_gram52_checked box12077_15_gram55_checked

def box12077_15_gram43 : Tree 12 := .split 0 0x0 8 10 (-93977199178330) box12077_15_gram44 box12077_15_gram51
private theorem box12077_15_gram43_checked : box12077_15_gram43.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram27_right = true :=
  Tree.checkToFrom_split_eq box12077_15_gram43_run box12077_15_gram43_left_eq box12077_15_gram43_right_eq box12077_15_gram44_checked box12077_15_gram51_checked

def box12077_15_gram27 : Tree 12 := .split 0 0x0 10 11 (-187221046937460) box12077_15_gram28 box12077_15_gram43
theorem box12077_15_gram27_checked : box12077_15_gram27.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram26_left = true :=
  Tree.checkToFrom_split_eq box12077_15_gram27_run box12077_15_gram27_left_eq box12077_15_gram27_right_eq box12077_15_gram28_checked box12077_15_gram43_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
