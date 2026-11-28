module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box07.Bounds

/-! # Gram checks for row 30328 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_7_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram81_right.bind (run row30328Orientation.signs 6 0x605275a665b765a771b5ba75))).map Grid.toRows)
private def box30328_7_gram213_run0 : Option (Grid 12) := box30328_7_gram213_run0Rows.map Grid.ofRows
private theorem box30328_7_gram213_run0_eq : (box30328_7_gram81_right.bind (run row30328Orientation.signs 6 0x605275a665b765a771b5ba75)) = box30328_7_gram213_run0 := by decide +kernel

private theorem box30328_7_gram213_run : box30328_7_gram81_right.bind (run row30328Orientation.signs 6 0x605275a665b765a771b5ba75) = box30328_7_gram213_run0 :=
  box30328_7_gram213_run0_eq

private def box30328_7_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram213_run0 0 0 0 5 (158290810099673) false).map Grid.toRows)
private def box30328_7_gram213_left : Option (Grid 12) := box30328_7_gram213_leftRows.map Grid.ofRows
private theorem box30328_7_gram213_left_eq : splitChild? row30328Orientation.signs box30328_7_gram213_run0 0 0 0 5 (158290810099673) false = box30328_7_gram213_left := by decide +kernel

private def box30328_7_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram213_run0 0 0 0 5 (158290810099673) true).map Grid.toRows)
private def box30328_7_gram213_right : Option (Grid 12) := box30328_7_gram213_rightRows.map Grid.ofRows
private theorem box30328_7_gram213_right_eq : splitChild? row30328Orientation.signs box30328_7_gram213_run0 0 0 0 5 (158290810099673) true = box30328_7_gram213_right := by decide +kernel

private def box30328_7_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram213_left.bind (run row30328Orientation.signs 19 0x65b0b0a7ba75b065b0526052a05165707560a120b2a6a076a6b57065a0626052a05165702150))).map Grid.toRows)
private def box30328_7_gram214_run0 : Option (Grid 12) := box30328_7_gram214_run0Rows.map Grid.ofRows
private theorem box30328_7_gram214_run0_eq : (box30328_7_gram213_left.bind (run row30328Orientation.signs 19 0x65b0b0a7ba75b065b0526052a05165707560a120b2a6a076a6b57065a0626052a05165702150)) = box30328_7_gram214_run0 := by decide +kernel

private theorem box30328_7_gram214_run : box30328_7_gram213_left.bind (run row30328Orientation.signs 19 0x65b0b0a7ba75b065b0526052a05165707560a120b2a6a076a6b57065a0626052a05165702150) = box30328_7_gram214_run0 :=
  box30328_7_gram214_run0_eq

def box30328_7_gram214 : Tree 12 := .close 19 0x65b0b0a7ba75b065b0526052a05165707560a120b2a6a076a6b57065a0626052a05165702150
private theorem box30328_7_gram214_checked : box30328_7_gram214.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram213_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram214_run (by decide +kernel)

private def box30328_7_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram213_right.bind (run row30328Orientation.signs 4 0x6120a05260522150))).map Grid.toRows)
private def box30328_7_gram215_run0 : Option (Grid 12) := box30328_7_gram215_run0Rows.map Grid.ofRows
private theorem box30328_7_gram215_run0_eq : (box30328_7_gram213_right.bind (run row30328Orientation.signs 4 0x6120a05260522150)) = box30328_7_gram215_run0 := by decide +kernel

private theorem box30328_7_gram215_run : box30328_7_gram213_right.bind (run row30328Orientation.signs 4 0x6120a05260522150) = box30328_7_gram215_run0 :=
  box30328_7_gram215_run0_eq

private def box30328_7_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram215_run0 0 0 0 7 (64341176766531) false).map Grid.toRows)
private def box30328_7_gram215_left : Option (Grid 12) := box30328_7_gram215_leftRows.map Grid.ofRows
private theorem box30328_7_gram215_left_eq : splitChild? row30328Orientation.signs box30328_7_gram215_run0 0 0 0 7 (64341176766531) false = box30328_7_gram215_left := by decide +kernel

private def box30328_7_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram215_run0 0 0 0 7 (64341176766531) true).map Grid.toRows)
private def box30328_7_gram215_right : Option (Grid 12) := box30328_7_gram215_rightRows.map Grid.ofRows
private theorem box30328_7_gram215_right_eq : splitChild? row30328Orientation.signs box30328_7_gram215_run0 0 0 0 7 (64341176766531) true = box30328_7_gram215_right := by decide +kernel

private def box30328_7_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram215_left.bind (run row30328Orientation.signs 20 0x10a5a075a165706550626570617075606520a076a6b5506260526570652075a65062605265707130))).map Grid.toRows)
private def box30328_7_gram216_run0 : Option (Grid 12) := box30328_7_gram216_run0Rows.map Grid.ofRows
private theorem box30328_7_gram216_run0_eq : (box30328_7_gram215_left.bind (run row30328Orientation.signs 20 0x10a5a075a165706550626570617075606520a076a6b5506260526570652075a65062605265707130)) = box30328_7_gram216_run0 := by decide +kernel

private theorem box30328_7_gram216_run : box30328_7_gram215_left.bind (run row30328Orientation.signs 20 0x10a5a075a165706550626570617075606520a076a6b5506260526570652075a65062605265707130) = box30328_7_gram216_run0 :=
  box30328_7_gram216_run0_eq

def box30328_7_gram216 : Tree 12 := .close 20 0x10a5a075a165706550626570617075606520a076a6b5506260526570652075a65062605265707130
private theorem box30328_7_gram216_checked : box30328_7_gram216.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram215_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram216_run (by decide +kernel)

private def box30328_7_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram215_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_7_gram217_run0 : Option (Grid 12) := box30328_7_gram217_run0Rows.map Grid.ofRows
private theorem box30328_7_gram217_run0_eq : (box30328_7_gram215_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_7_gram217_run0 := by decide +kernel

private theorem box30328_7_gram217_run : box30328_7_gram215_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_7_gram217_run0 :=
  box30328_7_gram217_run0_eq

private def box30328_7_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram217_run0 0 0 5 7 (-73749588890059) false).map Grid.toRows)
private def box30328_7_gram217_left : Option (Grid 12) := box30328_7_gram217_leftRows.map Grid.ofRows
private theorem box30328_7_gram217_left_eq : splitChild? row30328Orientation.signs box30328_7_gram217_run0 0 0 5 7 (-73749588890059) false = box30328_7_gram217_left := by decide +kernel

private def box30328_7_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram217_run0 0 0 5 7 (-73749588890059) true).map Grid.toRows)
private def box30328_7_gram217_right : Option (Grid 12) := box30328_7_gram217_rightRows.map Grid.ofRows
private theorem box30328_7_gram217_right_eq : splitChild? row30328Orientation.signs box30328_7_gram217_run0 0 0 5 7 (-73749588890059) true = box30328_7_gram217_right := by decide +kernel

private def box30328_7_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram217_left.bind (run row30328Orientation.signs 8 0x72b565b7b3a7b2a672a687b5a6b5ba75))).map Grid.toRows)
private def box30328_7_gram218_run0 : Option (Grid 12) := box30328_7_gram218_run0Rows.map Grid.ofRows
private theorem box30328_7_gram218_run0_eq : (box30328_7_gram217_left.bind (run row30328Orientation.signs 8 0x72b565b7b3a7b2a672a687b5a6b5ba75)) = box30328_7_gram218_run0 := by decide +kernel

private theorem box30328_7_gram218_run : box30328_7_gram217_left.bind (run row30328Orientation.signs 8 0x72b565b7b3a7b2a672a687b5a6b5ba75) = box30328_7_gram218_run0 :=
  box30328_7_gram218_run0_eq

private def box30328_7_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram218_run0 0 0 0 5 (181778218432959) false).map Grid.toRows)
private def box30328_7_gram218_left : Option (Grid 12) := box30328_7_gram218_leftRows.map Grid.ofRows
private theorem box30328_7_gram218_left_eq : splitChild? row30328Orientation.signs box30328_7_gram218_run0 0 0 0 5 (181778218432959) false = box30328_7_gram218_left := by decide +kernel

private def box30328_7_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram218_run0 0 0 0 5 (181778218432959) true).map Grid.toRows)
private def box30328_7_gram218_right : Option (Grid 12) := box30328_7_gram218_rightRows.map Grid.ofRows
private theorem box30328_7_gram218_right_eq : splitChild? row30328Orientation.signs box30328_7_gram218_run0 0 0 0 5 (181778218432959) true = box30328_7_gram218_right := by decide +kernel

private def box30328_7_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram218_left.bind (run row30328Orientation.signs 3 0xa15260522150))).map Grid.toRows)
private def box30328_7_gram219_run0 : Option (Grid 12) := box30328_7_gram219_run0Rows.map Grid.ofRows
private theorem box30328_7_gram219_run0_eq : (box30328_7_gram218_left.bind (run row30328Orientation.signs 3 0xa15260522150)) = box30328_7_gram219_run0 := by decide +kernel

private theorem box30328_7_gram219_run : box30328_7_gram218_left.bind (run row30328Orientation.signs 3 0xa15260522150) = box30328_7_gram219_run0 :=
  box30328_7_gram219_run0_eq

private def box30328_7_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram219_run0 0 0 0 7 (87828585099816) false).map Grid.toRows)
private def box30328_7_gram219_left : Option (Grid 12) := box30328_7_gram219_leftRows.map Grid.ofRows
private theorem box30328_7_gram219_left_eq : splitChild? row30328Orientation.signs box30328_7_gram219_run0 0 0 0 7 (87828585099816) false = box30328_7_gram219_left := by decide +kernel

private def box30328_7_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram219_run0 0 0 0 7 (87828585099816) true).map Grid.toRows)
private def box30328_7_gram219_right : Option (Grid 12) := box30328_7_gram219_rightRows.map Grid.ofRows
private theorem box30328_7_gram219_right_eq : splitChild? row30328Orientation.signs box30328_7_gram219_run0 0 0 0 7 (87828585099816) true = box30328_7_gram219_right := by decide +kernel

private def box30328_7_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram219_left.bind (run row30328Orientation.signs 10 0x51707560765071506520712071a5726560526570))).map Grid.toRows)
private def box30328_7_gram220_run0 : Option (Grid 12) := box30328_7_gram220_run0Rows.map Grid.ofRows
private theorem box30328_7_gram220_run0_eq : (box30328_7_gram219_left.bind (run row30328Orientation.signs 10 0x51707560765071506520712071a5726560526570)) = box30328_7_gram220_run0 := by decide +kernel

private theorem box30328_7_gram220_run : box30328_7_gram219_left.bind (run row30328Orientation.signs 10 0x51707560765071506520712071a5726560526570) = box30328_7_gram220_run0 :=
  box30328_7_gram220_run0_eq

def box30328_7_gram220 : Tree 12 := .close 10 0x51707560765071506520712071a5726560526570
private theorem box30328_7_gram220_checked : box30328_7_gram220.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram219_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram220_run (by decide +kernel)

private def box30328_7_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram219_right.bind (run row30328Orientation.signs 19 0x706360526570763063b8b3766370637232707285873080528230327082b672a08670a0738073))).map Grid.toRows)
private def box30328_7_gram221_run0 : Option (Grid 12) := box30328_7_gram221_run0Rows.map Grid.ofRows
private theorem box30328_7_gram221_run0_eq : (box30328_7_gram219_right.bind (run row30328Orientation.signs 19 0x706360526570763063b8b3766370637232707285873080528230327082b672a08670a0738073)) = box30328_7_gram221_run0 := by decide +kernel

private theorem box30328_7_gram221_run : box30328_7_gram219_right.bind (run row30328Orientation.signs 19 0x706360526570763063b8b3766370637232707285873080528230327082b672a08670a0738073) = box30328_7_gram221_run0 :=
  box30328_7_gram221_run0_eq

def box30328_7_gram221 : Tree 12 := .close 19 0x706360526570763063b8b3766370637232707285873080528230327082b672a08670a0738073
private theorem box30328_7_gram221_checked : box30328_7_gram221.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram219_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram221_run (by decide +kernel)

def box30328_7_gram219 : Tree 12 := .split 3 0xa15260522150 0 7 (87828585099816) box30328_7_gram220 box30328_7_gram221
private theorem box30328_7_gram219_checked : box30328_7_gram219.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram218_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram219_run box30328_7_gram219_left_eq box30328_7_gram219_right_eq box30328_7_gram220_checked box30328_7_gram221_checked

private def box30328_7_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram218_right.bind (run row30328Orientation.signs 12 0x87656520605265206052652060526520a152605221506520))).map Grid.toRows)
private def box30328_7_gram222_run0 : Option (Grid 12) := box30328_7_gram222_run0Rows.map Grid.ofRows
private theorem box30328_7_gram222_run0_eq : (box30328_7_gram218_right.bind (run row30328Orientation.signs 12 0x87656520605265206052652060526520a152605221506520)) = box30328_7_gram222_run0 := by decide +kernel

private theorem box30328_7_gram222_run : box30328_7_gram218_right.bind (run row30328Orientation.signs 12 0x87656520605265206052652060526520a152605221506520) = box30328_7_gram222_run0 :=
  box30328_7_gram222_run0_eq

private def box30328_7_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram222_run0 0 0 0 7 (87828585099816) false).map Grid.toRows)
private def box30328_7_gram222_left : Option (Grid 12) := box30328_7_gram222_leftRows.map Grid.ofRows
private theorem box30328_7_gram222_left_eq : splitChild? row30328Orientation.signs box30328_7_gram222_run0 0 0 0 7 (87828585099816) false = box30328_7_gram222_left := by decide +kernel

private def box30328_7_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram222_run0 0 0 0 7 (87828585099816) true).map Grid.toRows)
private def box30328_7_gram222_right : Option (Grid 12) := box30328_7_gram222_rightRows.map Grid.ofRows
private theorem box30328_7_gram222_right_eq : splitChild? row30328Orientation.signs box30328_7_gram222_run0 0 0 0 7 (87828585099816) true = box30328_7_gram222_right := by decide +kernel

private theorem box30328_7_gram223_run : box30328_7_gram222_left.bind (run row30328Orientation.signs 0 0x0) = box30328_7_gram222_left :=
  run_from_zero row30328Orientation.signs 0 box30328_7_gram222_left

private def box30328_7_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram222_left 0 0 5 7 (-94397227135348) false).map Grid.toRows)
private def box30328_7_gram223_left : Option (Grid 12) := box30328_7_gram223_leftRows.map Grid.ofRows
private theorem box30328_7_gram223_left_eq : splitChild? row30328Orientation.signs box30328_7_gram222_left 0 0 5 7 (-94397227135348) false = box30328_7_gram223_left := by decide +kernel

private def box30328_7_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram222_left 0 0 5 7 (-94397227135348) true).map Grid.toRows)
private def box30328_7_gram223_right : Option (Grid 12) := box30328_7_gram223_rightRows.map Grid.ofRows
private theorem box30328_7_gram223_right_eq : splitChild? row30328Orientation.signs box30328_7_gram222_left 0 0 5 7 (-94397227135348) true = box30328_7_gram223_right := by decide +kernel

private def box30328_7_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram223_left.bind (run row30328Orientation.signs 14 0xa2b572b587656052713065203120b2a660523270a6b765b772b5ba75))).map Grid.toRows)
private def box30328_7_gram224_run0 : Option (Grid 12) := box30328_7_gram224_run0Rows.map Grid.ofRows
private theorem box30328_7_gram224_run0_eq : (box30328_7_gram223_left.bind (run row30328Orientation.signs 14 0xa2b572b587656052713065203120b2a660523270a6b765b772b5ba75)) = box30328_7_gram224_run0 := by decide +kernel

private theorem box30328_7_gram224_run : box30328_7_gram223_left.bind (run row30328Orientation.signs 14 0xa2b572b587656052713065203120b2a660523270a6b765b772b5ba75) = box30328_7_gram224_run0 :=
  box30328_7_gram224_run0_eq

private def box30328_7_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram224_run0 0 0 0 5 (193521922599602) false).map Grid.toRows)
private def box30328_7_gram224_left : Option (Grid 12) := box30328_7_gram224_leftRows.map Grid.ofRows
private theorem box30328_7_gram224_left_eq : splitChild? row30328Orientation.signs box30328_7_gram224_run0 0 0 0 5 (193521922599602) false = box30328_7_gram224_left := by decide +kernel

private def box30328_7_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram224_run0 0 0 0 5 (193521922599602) true).map Grid.toRows)
private def box30328_7_gram224_right : Option (Grid 12) := box30328_7_gram224_rightRows.map Grid.ofRows
private theorem box30328_7_gram224_right_eq : splitChild? row30328Orientation.signs box30328_7_gram224_run0 0 0 0 5 (193521922599602) true = box30328_7_gram224_right := by decide +kernel

private def box30328_7_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram224_left.bind (run row30328Orientation.signs 6 0x721071a5a152715272502150))).map Grid.toRows)
private def box30328_7_gram225_run0 : Option (Grid 12) := box30328_7_gram225_run0Rows.map Grid.ofRows
private theorem box30328_7_gram225_run0_eq : (box30328_7_gram224_left.bind (run row30328Orientation.signs 6 0x721071a5a152715272502150)) = box30328_7_gram225_run0 := by decide +kernel

private theorem box30328_7_gram225_run : box30328_7_gram224_left.bind (run row30328Orientation.signs 6 0x721071a5a152715272502150) = box30328_7_gram225_run0 :=
  box30328_7_gram225_run0_eq

def box30328_7_gram225 : Tree 12 := .close 6 0x721071a5a152715272502150
private theorem box30328_7_gram225_checked : box30328_7_gram225.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram224_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram225_run (by decide +kernel)

private def box30328_7_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram224_right.bind (run row30328Orientation.signs 32 0x1075708380a2a072a832a051827032708760873071307210a8b782b6a2b572b571a58675a175876580736572a372317280526052b27182a032708230652071207210a8b782b6a2b572b571a5867587658073a152a0526052b25172a021506520))).map Grid.toRows)
private def box30328_7_gram226_run0 : Option (Grid 12) := box30328_7_gram226_run0Rows.map Grid.ofRows
private theorem box30328_7_gram226_run0_eq : (box30328_7_gram224_right.bind (run row30328Orientation.signs 32 0x1075708380a2a072a832a051827032708760873071307210a8b782b6a2b572b571a58675a175876580736572a372317280526052b27182a032708230652071207210a8b782b6a2b572b571a5867587658073a152a0526052b25172a021506520)) = box30328_7_gram226_run0 := by decide +kernel

private def box30328_7_gram226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram226_run0.bind (run row30328Orientation.signs 16 0x1075708380a2a072a832a051827032708760873071307210a8b782b6a2b572b5))).map Grid.toRows)
private def box30328_7_gram226_run32 : Option (Grid 12) := box30328_7_gram226_run32Rows.map Grid.ofRows
private theorem box30328_7_gram226_run32_eq : (box30328_7_gram226_run0.bind (run row30328Orientation.signs 16 0x1075708380a2a072a832a051827032708760873071307210a8b782b6a2b572b5)) = box30328_7_gram226_run32 := by decide +kernel

private theorem box30328_7_gram226_run : box30328_7_gram224_right.bind (run row30328Orientation.signs 48 0x1075708380a2a072a832a051827032708760873071307210a8b782b6a2b572b571a58675a175876580736572a372317280526052b27182a032708230652071207210a8b782b6a2b572b571a5867587658073a152a0526052b25172a021506520) = box30328_7_gram226_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x1075708380a2a072a832a051827032708760873071307210a8b782b6a2b572b571a58675a175876580736572a372317280526052b27182a032708230652071207210a8b782b6a2b572b571a5867587658073a152a0526052b25172a021506520 box30328_7_gram226_run0_eq (box30328_7_gram226_run32_eq)

def box30328_7_gram226 : Tree 12 := .close 48 0x1075708380a2a072a832a051827032708760873071307210a8b782b6a2b572b571a58675a175876580736572a372317280526052b27182a032708230652071207210a8b782b6a2b572b571a5867587658073a152a0526052b25172a021506520
private theorem box30328_7_gram226_checked : box30328_7_gram226.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram224_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram226_run (by decide +kernel)

def box30328_7_gram224 : Tree 12 := .split 14 0xa2b572b587656052713065203120b2a660523270a6b765b772b5ba75 0 5 (193521922599602) box30328_7_gram225 box30328_7_gram226
private theorem box30328_7_gram224_checked : box30328_7_gram224.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram223_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram224_run box30328_7_gram224_left_eq box30328_7_gram224_right_eq box30328_7_gram225_checked box30328_7_gram226_checked

private def box30328_7_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram223_right.bind (run row30328Orientation.signs 6 0x7150712071a5726550626570))).map Grid.toRows)
private def box30328_7_gram227_run0 : Option (Grid 12) := box30328_7_gram227_run0Rows.map Grid.ofRows
private theorem box30328_7_gram227_run0_eq : (box30328_7_gram223_right.bind (run row30328Orientation.signs 6 0x7150712071a5726550626570)) = box30328_7_gram227_run0 := by decide +kernel

private theorem box30328_7_gram227_run : box30328_7_gram223_right.bind (run row30328Orientation.signs 6 0x7150712071a5726550626570) = box30328_7_gram227_run0 :=
  box30328_7_gram227_run0_eq

def box30328_7_gram227 : Tree 12 := .close 6 0x7150712071a5726550626570
private theorem box30328_7_gram227_checked : box30328_7_gram227.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram223_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram227_run (by decide +kernel)

def box30328_7_gram223 : Tree 12 := .split 0 0x0 5 7 (-94397227135348) box30328_7_gram224 box30328_7_gram227
private theorem box30328_7_gram223_checked : box30328_7_gram223.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram222_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram223_run box30328_7_gram223_left_eq box30328_7_gram223_right_eq box30328_7_gram224_checked box30328_7_gram227_checked

private def box30328_7_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram222_right.bind (run row30328Orientation.signs 18 0x60b8b0a7708380738052867087608250823082b6807386708760b0768675a07380733270))).map Grid.toRows)
private def box30328_7_gram228_run0 : Option (Grid 12) := box30328_7_gram228_run0Rows.map Grid.ofRows
private theorem box30328_7_gram228_run0_eq : (box30328_7_gram222_right.bind (run row30328Orientation.signs 18 0x60b8b0a7708380738052867087608250823082b6807386708760b0768675a07380733270)) = box30328_7_gram228_run0 := by decide +kernel

private theorem box30328_7_gram228_run : box30328_7_gram222_right.bind (run row30328Orientation.signs 18 0x60b8b0a7708380738052867087608250823082b6807386708760b0768675a07380733270) = box30328_7_gram228_run0 :=
  box30328_7_gram228_run0_eq

def box30328_7_gram228 : Tree 12 := .close 18 0x60b8b0a7708380738052867087608250823082b6807386708760b0768675a07380733270
private theorem box30328_7_gram228_checked : box30328_7_gram228.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram222_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram228_run (by decide +kernel)

def box30328_7_gram222 : Tree 12 := .split 12 0x87656520605265206052652060526520a152605221506520 0 7 (87828585099816) box30328_7_gram223 box30328_7_gram228
private theorem box30328_7_gram222_checked : box30328_7_gram222.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram218_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram222_run box30328_7_gram222_left_eq box30328_7_gram222_right_eq box30328_7_gram223_checked box30328_7_gram228_checked

def box30328_7_gram218 : Tree 12 := .split 8 0x72b565b7b3a7b2a672a687b5a6b5ba75 0 5 (181778218432959) box30328_7_gram219 box30328_7_gram222
private theorem box30328_7_gram218_checked : box30328_7_gram218.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram217_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram218_run box30328_7_gram218_left_eq box30328_7_gram218_right_eq box30328_7_gram219_checked box30328_7_gram222_checked

private def box30328_7_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram217_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_7_gram229_run0 : Option (Grid 12) := box30328_7_gram229_run0Rows.map Grid.ofRows
private theorem box30328_7_gram229_run0_eq : (box30328_7_gram217_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_7_gram229_run0 := by decide +kernel

private theorem box30328_7_gram229_run : box30328_7_gram217_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_7_gram229_run0 :=
  box30328_7_gram229_run0_eq

def box30328_7_gram229 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_7_gram229_checked : box30328_7_gram229.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram217_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram229_run (by decide +kernel)

def box30328_7_gram217 : Tree 12 := .split 1 0xa073 5 7 (-73749588890059) box30328_7_gram218 box30328_7_gram229
private theorem box30328_7_gram217_checked : box30328_7_gram217.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram215_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram217_run box30328_7_gram217_left_eq box30328_7_gram217_right_eq box30328_7_gram218_checked box30328_7_gram229_checked

def box30328_7_gram215 : Tree 12 := .split 4 0x6120a05260522150 0 7 (64341176766531) box30328_7_gram216 box30328_7_gram217
private theorem box30328_7_gram215_checked : box30328_7_gram215.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram213_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram215_run box30328_7_gram215_left_eq box30328_7_gram215_right_eq box30328_7_gram216_checked box30328_7_gram217_checked

def box30328_7_gram213 : Tree 12 := .split 6 0x605275a665b765a771b5ba75 0 5 (158290810099673) box30328_7_gram214 box30328_7_gram215
theorem box30328_7_gram213_checked : box30328_7_gram213.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram81_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram213_run box30328_7_gram213_left_eq box30328_7_gram213_right_eq box30328_7_gram214_checked box30328_7_gram215_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
