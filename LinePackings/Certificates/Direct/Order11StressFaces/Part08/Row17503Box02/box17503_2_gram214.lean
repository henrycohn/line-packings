module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

/-! # Gram checks for row 17503 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_2_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram188_right.bind (run row17503Orientation.signs 1 0x75a8))).map Grid.toRows)
private def box17503_2_gram214_run0 : Option (Grid 11) := box17503_2_gram214_run0Rows.map Grid.ofRows
private theorem box17503_2_gram214_run0_eq : (box17503_2_gram188_right.bind (run row17503Orientation.signs 1 0x75a8)) = box17503_2_gram214_run0 := by decide +kernel

private theorem box17503_2_gram214_run : box17503_2_gram188_right.bind (run row17503Orientation.signs 1 0x75a8) = box17503_2_gram214_run0 :=
  box17503_2_gram214_run0_eq

private def box17503_2_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram214_run0 0 0 1 8 (170531361739392) false).map Grid.toRows)
private def box17503_2_gram214_left : Option (Grid 11) := box17503_2_gram214_leftRows.map Grid.ofRows
private theorem box17503_2_gram214_left_eq : splitChild? row17503Orientation.signs box17503_2_gram214_run0 0 0 1 8 (170531361739392) false = box17503_2_gram214_left := by decide +kernel

private def box17503_2_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram214_run0 0 0 1 8 (170531361739392) true).map Grid.toRows)
private def box17503_2_gram214_right : Option (Grid 11) := box17503_2_gram214_rightRows.map Grid.ofRows
private theorem box17503_2_gram214_right_eq : splitChild? row17503Orientation.signs box17503_2_gram214_run0 0 0 1 8 (170531361739392) true = box17503_2_gram214_right := by decide +kernel

private def box17503_2_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram214_left.bind (run row17503Orientation.signs 2 0xa3818031))).map Grid.toRows)
private def box17503_2_gram215_run0 : Option (Grid 11) := box17503_2_gram215_run0Rows.map Grid.ofRows
private theorem box17503_2_gram215_run0_eq : (box17503_2_gram214_left.bind (run row17503Orientation.signs 2 0xa3818031)) = box17503_2_gram215_run0 := by decide +kernel

private theorem box17503_2_gram215_run : box17503_2_gram214_left.bind (run row17503Orientation.signs 2 0xa3818031) = box17503_2_gram215_run0 :=
  box17503_2_gram215_run0_eq

private def box17503_2_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram215_run0 0 0 1 10 (79303983267751) false).map Grid.toRows)
private def box17503_2_gram215_left : Option (Grid 11) := box17503_2_gram215_leftRows.map Grid.ofRows
private theorem box17503_2_gram215_left_eq : splitChild? row17503Orientation.signs box17503_2_gram215_run0 0 0 1 10 (79303983267751) false = box17503_2_gram215_left := by decide +kernel

private def box17503_2_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram215_run0 0 0 1 10 (79303983267751) true).map Grid.toRows)
private def box17503_2_gram215_right : Option (Grid 11) := box17503_2_gram215_rightRows.map Grid.ofRows
private theorem box17503_2_gram215_right_eq : splitChild? row17503Orientation.signs box17503_2_gram215_run0 0 0 1 10 (79303983267751) true = box17503_2_gram215_right := by decide +kernel

private def box17503_2_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram215_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121305120a210321021a950879276a97475a174a19781a251725175a851a85187a08771a49183708387a174a17481938175a8918487a384a1a381a081a371))).map Grid.toRows)
private def box17503_2_gram216_run0 : Option (Grid 11) := box17503_2_gram216_run0Rows.map Grid.ofRows
private theorem box17503_2_gram216_run0_eq : (box17503_2_gram215_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121305120a210321021a950879276a97475a174a19781a251725175a851a85187a08771a49183708387a174a17481938175a8918487a384a1a381a081a371)) = box17503_2_gram216_run0 := by decide +kernel

private def box17503_2_gram216_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram216_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121305120a210321021a950879276a97475a174a19781a251725175a851a85187a08771a49183708387a174a17481))).map Grid.toRows)
private def box17503_2_gram216_run8 : Option (Grid 11) := box17503_2_gram216_run8Rows.map Grid.ofRows
private theorem box17503_2_gram216_run8_eq : (box17503_2_gram216_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121305120a210321021a950879276a97475a174a19781a251725175a851a85187a08771a49183708387a174a17481)) = box17503_2_gram216_run8 := by decide +kernel

private def box17503_2_gram216_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram216_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121305120a210321021a950879276a97475a174a19781a251725175a851a8))).map Grid.toRows)
private def box17503_2_gram216_run16 : Option (Grid 11) := box17503_2_gram216_run16Rows.map Grid.ofRows
private theorem box17503_2_gram216_run16_eq : (box17503_2_gram216_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121305120a210321021a950879276a97475a174a19781a251725175a851a8)) = box17503_2_gram216_run16 := by decide +kernel

private def box17503_2_gram216_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram216_run16.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121305120a210321021a950879276))).map Grid.toRows)
private def box17503_2_gram216_run24 : Option (Grid 11) := box17503_2_gram216_run24Rows.map Grid.ofRows
private theorem box17503_2_gram216_run24_eq : (box17503_2_gram216_run16.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121305120a210321021a950879276)) = box17503_2_gram216_run24 := by decide +kernel

private def box17503_2_gram216_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram216_run24.bind (run row17503Orientation.signs 5 0x976297a192a172a1a251))).map Grid.toRows)
private def box17503_2_gram216_run32 : Option (Grid 11) := box17503_2_gram216_run32Rows.map Grid.ofRows
private theorem box17503_2_gram216_run32_eq : (box17503_2_gram216_run24.bind (run row17503Orientation.signs 5 0x976297a192a172a1a251)) = box17503_2_gram216_run32 := by decide +kernel

private theorem box17503_2_gram216_run : box17503_2_gram215_left.bind (run row17503Orientation.signs 37 0x976297a192a172a1a251a92121305120a210321021a950879276a97475a174a19781a251725175a851a85187a08771a49183708387a174a17481938175a8918487a384a1a381a081a371) = box17503_2_gram216_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x976297a192a172a1a251a92121305120a210321021a950879276a97475a174a19781a251725175a851a85187a08771a49183708387a174a17481938175a8918487a384a1a381a081a371 box17503_2_gram216_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x976297a192a172a1a251a92121305120a210321021a950879276a97475a174a19781a251725175a851a85187a08771a49183708387a174a17481 box17503_2_gram216_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x976297a192a172a1a251a92121305120a210321021a950879276a97475a174a19781a251725175a851a8 box17503_2_gram216_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x976297a192a172a1a251a92121305120a210321021a950879276 box17503_2_gram216_run24_eq (box17503_2_gram216_run32_eq))))

def box17503_2_gram216 : Tree 11 := .close 37 0x976297a192a172a1a251a92121305120a210321021a950879276a97475a174a19781a251725175a851a85187a08771a49183708387a174a17481938175a8918487a384a1a381a081a371
private theorem box17503_2_gram216_checked : box17503_2_gram216.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram215_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram216_run (by decide +kernel)

private def box17503_2_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram215_right.bind (run row17503Orientation.signs 8 0x91839381438175a8918487a384a1a381a371a031))).map Grid.toRows)
private def box17503_2_gram217_run0 : Option (Grid 11) := box17503_2_gram217_run0Rows.map Grid.ofRows
private theorem box17503_2_gram217_run0_eq : (box17503_2_gram215_right.bind (run row17503Orientation.signs 8 0x91839381438175a8918487a384a1a381a371a031)) = box17503_2_gram217_run0 := by decide +kernel

private def box17503_2_gram217_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram217_run0.bind (run row17503Orientation.signs 2 0x91839381))).map Grid.toRows)
private def box17503_2_gram217_run8 : Option (Grid 11) := box17503_2_gram217_run8Rows.map Grid.ofRows
private theorem box17503_2_gram217_run8_eq : (box17503_2_gram217_run0.bind (run row17503Orientation.signs 2 0x91839381)) = box17503_2_gram217_run8 := by decide +kernel

private theorem box17503_2_gram217_run : box17503_2_gram215_right.bind (run row17503Orientation.signs 10 0x91839381438175a8918487a384a1a381a371a031) = box17503_2_gram217_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x91839381438175a8918487a384a1a381a371a031 box17503_2_gram217_run0_eq (box17503_2_gram217_run8_eq)

private def box17503_2_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram217_run8 0 0 8 10 (-105126949014550) false).map Grid.toRows)
private def box17503_2_gram217_left : Option (Grid 11) := box17503_2_gram217_leftRows.map Grid.ofRows
private theorem box17503_2_gram217_left_eq : splitChild? row17503Orientation.signs box17503_2_gram217_run8 0 0 8 10 (-105126949014550) false = box17503_2_gram217_left := by decide +kernel

private def box17503_2_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram217_run8 0 0 8 10 (-105126949014550) true).map Grid.toRows)
private def box17503_2_gram217_right : Option (Grid 11) := box17503_2_gram217_rightRows.map Grid.ofRows
private theorem box17503_2_gram217_right_eq : splitChild? row17503Orientation.signs box17503_2_gram217_run8 0 0 8 10 (-105126949014550) true = box17503_2_gram217_right := by decide +kernel

private def box17503_2_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram217_left.bind (run row17503Orientation.signs 8 0x312021a932a89276a285a974a371725182a021a082a597a471a475a174a17481a25151a85187918487a184a1a081))).map Grid.toRows)
private def box17503_2_gram218_run0 : Option (Grid 11) := box17503_2_gram218_run0Rows.map Grid.ofRows
private theorem box17503_2_gram218_run0_eq : (box17503_2_gram217_left.bind (run row17503Orientation.signs 8 0x312021a932a89276a285a974a371725182a021a082a597a471a475a174a17481a25151a85187918487a184a1a081)) = box17503_2_gram218_run0 := by decide +kernel

private def box17503_2_gram218_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram218_run0.bind (run row17503Orientation.signs 8 0x312021a932a89276a285a974a371725182a021a082a597a471a475a174a1))).map Grid.toRows)
private def box17503_2_gram218_run8 : Option (Grid 11) := box17503_2_gram218_run8Rows.map Grid.ofRows
private theorem box17503_2_gram218_run8_eq : (box17503_2_gram218_run0.bind (run row17503Orientation.signs 8 0x312021a932a89276a285a974a371725182a021a082a597a471a475a174a1)) = box17503_2_gram218_run8 := by decide +kernel

private def box17503_2_gram218_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram218_run8.bind (run row17503Orientation.signs 7 0x312021a932a89276a285a974a371))).map Grid.toRows)
private def box17503_2_gram218_run16 : Option (Grid 11) := box17503_2_gram218_run16Rows.map Grid.ofRows
private theorem box17503_2_gram218_run16_eq : (box17503_2_gram218_run8.bind (run row17503Orientation.signs 7 0x312021a932a89276a285a974a371)) = box17503_2_gram218_run16 := by decide +kernel

private theorem box17503_2_gram218_run : box17503_2_gram217_left.bind (run row17503Orientation.signs 23 0x312021a932a89276a285a974a371725182a021a082a597a471a475a174a17481a25151a85187918487a184a1a081) = box17503_2_gram218_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x312021a932a89276a285a974a371725182a021a082a597a471a475a174a17481a25151a85187918487a184a1a081 box17503_2_gram218_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x312021a932a89276a285a974a371725182a021a082a597a471a475a174a1 box17503_2_gram218_run8_eq (box17503_2_gram218_run16_eq))

def box17503_2_gram218 : Tree 11 := .close 23 0x312021a932a89276a285a974a371725182a021a082a597a471a475a174a17481a25151a85187918487a184a1a081
private theorem box17503_2_gram218_checked : box17503_2_gram218.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram217_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram218_run (by decide +kernel)

private def box17503_2_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram217_right.bind (run row17503Orientation.signs 8 0xa052a291a051a921502121305120321021a951879276a974918375a174a197817481a251725175a851a850a85187a0879384918487a184a1a081))).map Grid.toRows)
private def box17503_2_gram219_run0 : Option (Grid 11) := box17503_2_gram219_run0Rows.map Grid.ofRows
private theorem box17503_2_gram219_run0_eq : (box17503_2_gram217_right.bind (run row17503Orientation.signs 8 0xa052a291a051a921502121305120321021a951879276a974918375a174a197817481a251725175a851a850a85187a0879384918487a184a1a081)) = box17503_2_gram219_run0 := by decide +kernel

private def box17503_2_gram219_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram219_run0.bind (run row17503Orientation.signs 8 0xa052a291a051a921502121305120321021a951879276a974918375a174a197817481a251725175a851a8))).map Grid.toRows)
private def box17503_2_gram219_run8 : Option (Grid 11) := box17503_2_gram219_run8Rows.map Grid.ofRows
private theorem box17503_2_gram219_run8_eq : (box17503_2_gram219_run0.bind (run row17503Orientation.signs 8 0xa052a291a051a921502121305120321021a951879276a974918375a174a197817481a251725175a851a8)) = box17503_2_gram219_run8 := by decide +kernel

private def box17503_2_gram219_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram219_run8.bind (run row17503Orientation.signs 8 0xa052a291a051a921502121305120321021a951879276a9749183))).map Grid.toRows)
private def box17503_2_gram219_run16 : Option (Grid 11) := box17503_2_gram219_run16Rows.map Grid.ofRows
private theorem box17503_2_gram219_run16_eq : (box17503_2_gram219_run8.bind (run row17503Orientation.signs 8 0xa052a291a051a921502121305120321021a951879276a9749183)) = box17503_2_gram219_run16 := by decide +kernel

private def box17503_2_gram219_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram219_run16.bind (run row17503Orientation.signs 5 0xa052a291a051a9215021))).map Grid.toRows)
private def box17503_2_gram219_run24 : Option (Grid 11) := box17503_2_gram219_run24Rows.map Grid.ofRows
private theorem box17503_2_gram219_run24_eq : (box17503_2_gram219_run16.bind (run row17503Orientation.signs 5 0xa052a291a051a9215021)) = box17503_2_gram219_run24 := by decide +kernel

private theorem box17503_2_gram219_run : box17503_2_gram217_right.bind (run row17503Orientation.signs 29 0xa052a291a051a921502121305120321021a951879276a974918375a174a197817481a251725175a851a850a85187a0879384918487a184a1a081) = box17503_2_gram219_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa052a291a051a921502121305120321021a951879276a974918375a174a197817481a251725175a851a850a85187a0879384918487a184a1a081 box17503_2_gram219_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa052a291a051a921502121305120321021a951879276a974918375a174a197817481a251725175a851a8 box17503_2_gram219_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa052a291a051a921502121305120321021a951879276a9749183 box17503_2_gram219_run16_eq (box17503_2_gram219_run24_eq)))

def box17503_2_gram219 : Tree 11 := .close 29 0xa052a291a051a921502121305120321021a951879276a974918375a174a197817481a251725175a851a850a85187a0879384918487a184a1a081
private theorem box17503_2_gram219_checked : box17503_2_gram219.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram217_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram219_run (by decide +kernel)

def box17503_2_gram217 : Tree 11 := .split 10 0x91839381438175a8918487a384a1a381a371a031 8 10 (-105126949014550) box17503_2_gram218 box17503_2_gram219
private theorem box17503_2_gram217_checked : box17503_2_gram217.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram215_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram217_run box17503_2_gram217_left_eq box17503_2_gram217_right_eq box17503_2_gram218_checked box17503_2_gram219_checked

def box17503_2_gram215 : Tree 11 := .split 2 0xa3818031 1 10 (79303983267751) box17503_2_gram216 box17503_2_gram217
private theorem box17503_2_gram215_checked : box17503_2_gram215.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram214_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram215_run box17503_2_gram215_left_eq box17503_2_gram215_right_eq box17503_2_gram216_checked box17503_2_gram217_checked

private def box17503_2_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram214_right.bind (run row17503Orientation.signs 3 0x51a884318031))).map Grid.toRows)
private def box17503_2_gram220_run0 : Option (Grid 11) := box17503_2_gram220_run0Rows.map Grid.ofRows
private theorem box17503_2_gram220_run0_eq : (box17503_2_gram214_right.bind (run row17503Orientation.signs 3 0x51a884318031)) = box17503_2_gram220_run0 := by decide +kernel

private theorem box17503_2_gram220_run : box17503_2_gram214_right.bind (run row17503Orientation.signs 3 0x51a884318031) = box17503_2_gram220_run0 :=
  box17503_2_gram220_run0_eq

private def box17503_2_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram220_run0 0 0 1 10 (79303983267751) false).map Grid.toRows)
private def box17503_2_gram220_left : Option (Grid 11) := box17503_2_gram220_leftRows.map Grid.ofRows
private theorem box17503_2_gram220_left_eq : splitChild? row17503Orientation.signs box17503_2_gram220_run0 0 0 1 10 (79303983267751) false = box17503_2_gram220_left := by decide +kernel

private def box17503_2_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram220_run0 0 0 1 10 (79303983267751) true).map Grid.toRows)
private def box17503_2_gram220_right : Option (Grid 11) := box17503_2_gram220_rightRows.map Grid.ofRows
private theorem box17503_2_gram220_right_eq : splitChild? row17503Orientation.signs box17503_2_gram220_run0 0 0 1 10 (79303983267751) true = box17503_2_gram220_right := by decide +kernel

private def box17503_2_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram220_left.bind (run row17503Orientation.signs 2 0x75a1a371))).map Grid.toRows)
private def box17503_2_gram221_run0 : Option (Grid 11) := box17503_2_gram221_run0Rows.map Grid.ofRows
private theorem box17503_2_gram221_run0_eq : (box17503_2_gram220_left.bind (run row17503Orientation.signs 2 0x75a1a371)) = box17503_2_gram221_run0 := by decide +kernel

private theorem box17503_2_gram221_run : box17503_2_gram220_left.bind (run row17503Orientation.signs 2 0x75a1a371) = box17503_2_gram221_run0 :=
  box17503_2_gram221_run0_eq

private def box17503_2_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram221_run0 0 0 8 10 (-105126949014550) false).map Grid.toRows)
private def box17503_2_gram221_left : Option (Grid 11) := box17503_2_gram221_leftRows.map Grid.ofRows
private theorem box17503_2_gram221_left_eq : splitChild? row17503Orientation.signs box17503_2_gram221_run0 0 0 8 10 (-105126949014550) false = box17503_2_gram221_left := by decide +kernel

private def box17503_2_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram221_run0 0 0 8 10 (-105126949014550) true).map Grid.toRows)
private def box17503_2_gram221_right : Option (Grid 11) := box17503_2_gram221_rightRows.map Grid.ofRows
private theorem box17503_2_gram221_right_eq : splitChild? row17503Orientation.signs box17503_2_gram221_run0 0 0 8 10 (-105126949014550) true = box17503_2_gram221_right := by decide +kernel

private def box17503_2_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram221_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_2_gram222_run0 : Option (Grid 11) := box17503_2_gram222_run0Rows.map Grid.ofRows
private theorem box17503_2_gram222_run0_eq : (box17503_2_gram221_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_2_gram222_run0 := by decide +kernel

private theorem box17503_2_gram222_run : box17503_2_gram221_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_2_gram222_run0 :=
  box17503_2_gram222_run0_eq

private def box17503_2_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram222_run0 0 0 1 8 (183019345433864) false).map Grid.toRows)
private def box17503_2_gram222_left : Option (Grid 11) := box17503_2_gram222_leftRows.map Grid.ofRows
private theorem box17503_2_gram222_left_eq : splitChild? row17503Orientation.signs box17503_2_gram222_run0 0 0 1 8 (183019345433864) false = box17503_2_gram222_left := by decide +kernel

private def box17503_2_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram222_run0 0 0 1 8 (183019345433864) true).map Grid.toRows)
private def box17503_2_gram222_right : Option (Grid 11) := box17503_2_gram222_rightRows.map Grid.ofRows
private theorem box17503_2_gram222_right_eq : splitChild? row17503Orientation.signs box17503_2_gram222_run0 0 0 1 8 (183019345433864) true = box17503_2_gram222_right := by decide +kernel

private def box17503_2_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram222_left.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a981a251215051a850a85187918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_2_gram223_run0 : Option (Grid 11) := box17503_2_gram223_run0Rows.map Grid.ofRows
private theorem box17503_2_gram223_run0_eq : (box17503_2_gram222_left.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a981a251215051a850a85187918487a384a1a381a0818031)) = box17503_2_gram223_run0 := by decide +kernel

private def box17503_2_gram223_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram223_run0.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a981a251215051a8))).map Grid.toRows)
private def box17503_2_gram223_run8 : Option (Grid 11) := box17503_2_gram223_run8Rows.map Grid.ofRows
private theorem box17503_2_gram223_run8_eq : (box17503_2_gram223_run0.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a981a251215051a8)) = box17503_2_gram223_run8 := by decide +kernel

private theorem box17503_2_gram223_run : box17503_2_gram222_left.bind (run row17503Orientation.signs 16 0x21a7729697a192a1a981a251215051a850a85187918487a384a1a381a0818031) = box17503_2_gram223_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x21a7729697a192a1a981a251215051a850a85187918487a384a1a381a0818031 box17503_2_gram223_run0_eq (box17503_2_gram223_run8_eq)

def box17503_2_gram223 : Tree 11 := .close 16 0x21a7729697a192a1a981a251215051a850a85187918487a384a1a381a0818031
private theorem box17503_2_gram223_checked : box17503_2_gram223.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram222_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram223_run (by decide +kernel)

private def box17503_2_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram222_right.bind (run row17503Orientation.signs 8 0x21a9a2877296927682a597a491a474a192a1a2517251a941873121a091a851a8a98571a4954387a175a174a154a174814381a2512150512053a851a850a89384918487a384a1a3814381a0818031))).map Grid.toRows)
private def box17503_2_gram224_run0 : Option (Grid 11) := box17503_2_gram224_run0Rows.map Grid.ofRows
private theorem box17503_2_gram224_run0_eq : (box17503_2_gram222_right.bind (run row17503Orientation.signs 8 0x21a9a2877296927682a597a491a474a192a1a2517251a941873121a091a851a8a98571a4954387a175a174a154a174814381a2512150512053a851a850a89384918487a384a1a3814381a0818031)) = box17503_2_gram224_run0 := by decide +kernel

private def box17503_2_gram224_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram224_run0.bind (run row17503Orientation.signs 8 0x21a9a2877296927682a597a491a474a192a1a2517251a941873121a091a851a8a98571a4954387a175a174a154a174814381a2512150512053a851a850a8))).map Grid.toRows)
private def box17503_2_gram224_run8 : Option (Grid 11) := box17503_2_gram224_run8Rows.map Grid.ofRows
private theorem box17503_2_gram224_run8_eq : (box17503_2_gram224_run0.bind (run row17503Orientation.signs 8 0x21a9a2877296927682a597a491a474a192a1a2517251a941873121a091a851a8a98571a4954387a175a174a154a174814381a2512150512053a851a850a8)) = box17503_2_gram224_run8 := by decide +kernel

private def box17503_2_gram224_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram224_run8.bind (run row17503Orientation.signs 8 0x21a9a2877296927682a597a491a474a192a1a2517251a941873121a091a851a8a98571a4954387a175a174a154a1))).map Grid.toRows)
private def box17503_2_gram224_run16 : Option (Grid 11) := box17503_2_gram224_run16Rows.map Grid.ofRows
private theorem box17503_2_gram224_run16_eq : (box17503_2_gram224_run8.bind (run row17503Orientation.signs 8 0x21a9a2877296927682a597a491a474a192a1a2517251a941873121a091a851a8a98571a4954387a175a174a154a1)) = box17503_2_gram224_run16 := by decide +kernel

private def box17503_2_gram224_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram224_run16.bind (run row17503Orientation.signs 8 0x21a9a2877296927682a597a491a474a192a1a2517251a941873121a091a8))).map Grid.toRows)
private def box17503_2_gram224_run24 : Option (Grid 11) := box17503_2_gram224_run24Rows.map Grid.ofRows
private theorem box17503_2_gram224_run24_eq : (box17503_2_gram224_run16.bind (run row17503Orientation.signs 8 0x21a9a2877296927682a597a491a474a192a1a2517251a941873121a091a8)) = box17503_2_gram224_run24 := by decide +kernel

private def box17503_2_gram224_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram224_run24.bind (run row17503Orientation.signs 7 0x21a9a2877296927682a597a491a4))).map Grid.toRows)
private def box17503_2_gram224_run32 : Option (Grid 11) := box17503_2_gram224_run32Rows.map Grid.ofRows
private theorem box17503_2_gram224_run32_eq : (box17503_2_gram224_run24.bind (run row17503Orientation.signs 7 0x21a9a2877296927682a597a491a4)) = box17503_2_gram224_run32 := by decide +kernel

private theorem box17503_2_gram224_run : box17503_2_gram222_right.bind (run row17503Orientation.signs 39 0x21a9a2877296927682a597a491a474a192a1a2517251a941873121a091a851a8a98571a4954387a175a174a154a174814381a2512150512053a851a850a89384918487a384a1a3814381a0818031) = box17503_2_gram224_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x21a9a2877296927682a597a491a474a192a1a2517251a941873121a091a851a8a98571a4954387a175a174a154a174814381a2512150512053a851a850a89384918487a384a1a3814381a0818031 box17503_2_gram224_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x21a9a2877296927682a597a491a474a192a1a2517251a941873121a091a851a8a98571a4954387a175a174a154a174814381a2512150512053a851a850a8 box17503_2_gram224_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x21a9a2877296927682a597a491a474a192a1a2517251a941873121a091a851a8a98571a4954387a175a174a154a1 box17503_2_gram224_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x21a9a2877296927682a597a491a474a192a1a2517251a941873121a091a8 box17503_2_gram224_run24_eq (box17503_2_gram224_run32_eq))))

def box17503_2_gram224 : Tree 11 := .close 39 0x21a9a2877296927682a597a491a474a192a1a2517251a941873121a091a851a8a98571a4954387a175a174a154a174814381a2512150512053a851a850a89384918487a384a1a3814381a0818031
private theorem box17503_2_gram224_checked : box17503_2_gram224.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram222_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram224_run (by decide +kernel)

def box17503_2_gram222 : Tree 11 := .split 4 0xa0414031438184a1 1 8 (183019345433864) box17503_2_gram223 box17503_2_gram224
private theorem box17503_2_gram222_checked : box17503_2_gram222.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram221_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram222_run box17503_2_gram222_left_eq box17503_2_gram222_right_eq box17503_2_gram223_checked box17503_2_gram224_checked

private def box17503_2_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram221_right.bind (run row17503Orientation.signs 8 0x9243439292a142a1a251425121305120321021a950874296927697a4a97474a17251873187a597a471a475a174a17451a25151a89384518354a1438153a851a884a1a381))).map Grid.toRows)
private def box17503_2_gram225_run0 : Option (Grid 11) := box17503_2_gram225_run0Rows.map Grid.ofRows
private theorem box17503_2_gram225_run0_eq : (box17503_2_gram221_right.bind (run row17503Orientation.signs 8 0x9243439292a142a1a251425121305120321021a950874296927697a4a97474a17251873187a597a471a475a174a17451a25151a89384518354a1438153a851a884a1a381)) = box17503_2_gram225_run0 := by decide +kernel

private def box17503_2_gram225_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram225_run0.bind (run row17503Orientation.signs 8 0x9243439292a142a1a251425121305120321021a950874296927697a4a97474a17251873187a597a471a475a174a17451a25151a8))).map Grid.toRows)
private def box17503_2_gram225_run8 : Option (Grid 11) := box17503_2_gram225_run8Rows.map Grid.ofRows
private theorem box17503_2_gram225_run8_eq : (box17503_2_gram225_run0.bind (run row17503Orientation.signs 8 0x9243439292a142a1a251425121305120321021a950874296927697a4a97474a17251873187a597a471a475a174a17451a25151a8)) = box17503_2_gram225_run8 := by decide +kernel

private def box17503_2_gram225_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram225_run8.bind (run row17503Orientation.signs 8 0x9243439292a142a1a251425121305120321021a950874296927697a4a97474a172518731))).map Grid.toRows)
private def box17503_2_gram225_run16 : Option (Grid 11) := box17503_2_gram225_run16Rows.map Grid.ofRows
private theorem box17503_2_gram225_run16_eq : (box17503_2_gram225_run8.bind (run row17503Orientation.signs 8 0x9243439292a142a1a251425121305120321021a950874296927697a4a97474a172518731)) = box17503_2_gram225_run16 := by decide +kernel

private def box17503_2_gram225_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram225_run16.bind (run row17503Orientation.signs 8 0x9243439292a142a1a251425121305120321021a9))).map Grid.toRows)
private def box17503_2_gram225_run24 : Option (Grid 11) := box17503_2_gram225_run24Rows.map Grid.ofRows
private theorem box17503_2_gram225_run24_eq : (box17503_2_gram225_run16.bind (run row17503Orientation.signs 8 0x9243439292a142a1a251425121305120321021a9)) = box17503_2_gram225_run24 := by decide +kernel

private def box17503_2_gram225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram225_run24.bind (run row17503Orientation.signs 2 0x92434392))).map Grid.toRows)
private def box17503_2_gram225_run32 : Option (Grid 11) := box17503_2_gram225_run32Rows.map Grid.ofRows
private theorem box17503_2_gram225_run32_eq : (box17503_2_gram225_run24.bind (run row17503Orientation.signs 2 0x92434392)) = box17503_2_gram225_run32 := by decide +kernel

private theorem box17503_2_gram225_run : box17503_2_gram221_right.bind (run row17503Orientation.signs 34 0x9243439292a142a1a251425121305120321021a950874296927697a4a97474a17251873187a597a471a475a174a17451a25151a89384518354a1438153a851a884a1a381) = box17503_2_gram225_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x9243439292a142a1a251425121305120321021a950874296927697a4a97474a17251873187a597a471a475a174a17451a25151a89384518354a1438153a851a884a1a381 box17503_2_gram225_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x9243439292a142a1a251425121305120321021a950874296927697a4a97474a17251873187a597a471a475a174a17451a25151a8 box17503_2_gram225_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x9243439292a142a1a251425121305120321021a950874296927697a4a97474a172518731 box17503_2_gram225_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x9243439292a142a1a251425121305120321021a9 box17503_2_gram225_run24_eq (box17503_2_gram225_run32_eq))))

def box17503_2_gram225 : Tree 11 := .close 34 0x9243439292a142a1a251425121305120321021a950874296927697a4a97474a17251873187a597a471a475a174a17451a25151a89384518354a1438153a851a884a1a381
private theorem box17503_2_gram225_checked : box17503_2_gram225.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram221_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram225_run (by decide +kernel)

def box17503_2_gram221 : Tree 11 := .split 2 0x75a1a371 8 10 (-105126949014550) box17503_2_gram222 box17503_2_gram225
private theorem box17503_2_gram221_checked : box17503_2_gram221.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram220_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram221_run box17503_2_gram221_left_eq box17503_2_gram221_right_eq box17503_2_gram222_checked box17503_2_gram225_checked

private def box17503_2_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram220_right.bind (run row17503Orientation.signs 4 0x4031438191a451a4))).map Grid.toRows)
private def box17503_2_gram226_run0 : Option (Grid 11) := box17503_2_gram226_run0Rows.map Grid.ofRows
private theorem box17503_2_gram226_run0_eq : (box17503_2_gram220_right.bind (run row17503Orientation.signs 4 0x4031438191a451a4)) = box17503_2_gram226_run0 := by decide +kernel

private theorem box17503_2_gram226_run : box17503_2_gram220_right.bind (run row17503Orientation.signs 4 0x4031438191a451a4) = box17503_2_gram226_run0 :=
  box17503_2_gram226_run0_eq

private def box17503_2_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram226_run0 0 0 8 10 (-105126949014550) false).map Grid.toRows)
private def box17503_2_gram226_left : Option (Grid 11) := box17503_2_gram226_leftRows.map Grid.ofRows
private theorem box17503_2_gram226_left_eq : splitChild? row17503Orientation.signs box17503_2_gram226_run0 0 0 8 10 (-105126949014550) false = box17503_2_gram226_left := by decide +kernel

private def box17503_2_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram226_run0 0 0 8 10 (-105126949014550) true).map Grid.toRows)
private def box17503_2_gram226_right : Option (Grid 11) := box17503_2_gram226_rightRows.map Grid.ofRows
private theorem box17503_2_gram226_right_eq : splitChild? row17503Orientation.signs box17503_2_gram226_run0 0 0 8 10 (-105126949014550) true = box17503_2_gram226_right := by decide +kernel

private def box17503_2_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram226_left.bind (run row17503Orientation.signs 8 0xa0414031504354a1438153a851a8a28584a1))).map Grid.toRows)
private def box17503_2_gram227_run0 : Option (Grid 11) := box17503_2_gram227_run0Rows.map Grid.ofRows
private theorem box17503_2_gram227_run0_eq : (box17503_2_gram226_left.bind (run row17503Orientation.signs 8 0xa0414031504354a1438153a851a8a28584a1)) = box17503_2_gram227_run0 := by decide +kernel

private def box17503_2_gram227_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram227_run0.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_2_gram227_run8 : Option (Grid 11) := box17503_2_gram227_run8Rows.map Grid.ofRows
private theorem box17503_2_gram227_run8_eq : (box17503_2_gram227_run0.bind (run row17503Orientation.signs 1 0xa041)) = box17503_2_gram227_run8 := by decide +kernel

private theorem box17503_2_gram227_run : box17503_2_gram226_left.bind (run row17503Orientation.signs 9 0xa0414031504354a1438153a851a8a28584a1) = box17503_2_gram227_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa0414031504354a1438153a851a8a28584a1 box17503_2_gram227_run0_eq (box17503_2_gram227_run8_eq)

private def box17503_2_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram227_run8 0 0 1 8 (183019345433864) false).map Grid.toRows)
private def box17503_2_gram227_left : Option (Grid 11) := box17503_2_gram227_leftRows.map Grid.ofRows
private theorem box17503_2_gram227_left_eq : splitChild? row17503Orientation.signs box17503_2_gram227_run8 0 0 1 8 (183019345433864) false = box17503_2_gram227_left := by decide +kernel

private def box17503_2_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram227_run8 0 0 1 8 (183019345433864) true).map Grid.toRows)
private def box17503_2_gram227_right : Option (Grid 11) := box17503_2_gram227_rightRows.map Grid.ofRows
private theorem box17503_2_gram227_right_eq : splitChild? row17503Orientation.signs box17503_2_gram227_run8 0 0 1 8 (183019345433864) true = box17503_2_gram227_right := by decide +kernel

private def box17503_2_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram227_left.bind (run row17503Orientation.signs 8 0x21a7219772969276978591a4954375a154a192a19381a2517251a9418731215075a891a851a8a98571a4954387a154a1748193814381512053a850a8918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_2_gram228_run0 : Option (Grid 11) := box17503_2_gram228_run0Rows.map Grid.ofRows
private theorem box17503_2_gram228_run0_eq : (box17503_2_gram227_left.bind (run row17503Orientation.signs 8 0x21a7219772969276978591a4954375a154a192a19381a2517251a9418731215075a891a851a8a98571a4954387a154a1748193814381512053a850a8918487a384a1a381a0818031)) = box17503_2_gram228_run0 := by decide +kernel

private def box17503_2_gram228_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram228_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276978591a4954375a154a192a19381a2517251a9418731215075a891a851a8a98571a4954387a154a17481938143815120))).map Grid.toRows)
private def box17503_2_gram228_run8 : Option (Grid 11) := box17503_2_gram228_run8Rows.map Grid.ofRows
private theorem box17503_2_gram228_run8_eq : (box17503_2_gram228_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276978591a4954375a154a192a19381a2517251a9418731215075a891a851a8a98571a4954387a154a17481938143815120)) = box17503_2_gram228_run8 := by decide +kernel

private def box17503_2_gram228_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram228_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276978591a4954375a154a192a19381a2517251a9418731215075a891a851a8a985))).map Grid.toRows)
private def box17503_2_gram228_run16 : Option (Grid 11) := box17503_2_gram228_run16Rows.map Grid.ofRows
private theorem box17503_2_gram228_run16_eq : (box17503_2_gram228_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276978591a4954375a154a192a19381a2517251a9418731215075a891a851a8a985)) = box17503_2_gram228_run16 := by decide +kernel

private def box17503_2_gram228_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram228_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276978591a4954375a154a192a19381a251))).map Grid.toRows)
private def box17503_2_gram228_run24 : Option (Grid 11) := box17503_2_gram228_run24Rows.map Grid.ofRows
private theorem box17503_2_gram228_run24_eq : (box17503_2_gram228_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276978591a4954375a154a192a19381a251)) = box17503_2_gram228_run24 := by decide +kernel

private def box17503_2_gram228_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram228_run24.bind (run row17503Orientation.signs 4 0x21a7219772969276))).map Grid.toRows)
private def box17503_2_gram228_run32 : Option (Grid 11) := box17503_2_gram228_run32Rows.map Grid.ofRows
private theorem box17503_2_gram228_run32_eq : (box17503_2_gram228_run24.bind (run row17503Orientation.signs 4 0x21a7219772969276)) = box17503_2_gram228_run32 := by decide +kernel

private theorem box17503_2_gram228_run : box17503_2_gram227_left.bind (run row17503Orientation.signs 36 0x21a7219772969276978591a4954375a154a192a19381a2517251a9418731215075a891a851a8a98571a4954387a154a1748193814381512053a850a8918487a384a1a381a0818031) = box17503_2_gram228_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x21a7219772969276978591a4954375a154a192a19381a2517251a9418731215075a891a851a8a98571a4954387a154a1748193814381512053a850a8918487a384a1a381a0818031 box17503_2_gram228_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x21a7219772969276978591a4954375a154a192a19381a2517251a9418731215075a891a851a8a98571a4954387a154a17481938143815120 box17503_2_gram228_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x21a7219772969276978591a4954375a154a192a19381a2517251a9418731215075a891a851a8a985 box17503_2_gram228_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x21a7219772969276978591a4954375a154a192a19381a251 box17503_2_gram228_run24_eq (box17503_2_gram228_run32_eq))))

def box17503_2_gram228 : Tree 11 := .close 36 0x21a7219772969276978591a4954375a154a192a19381a2517251a9418731215075a891a851a8a98571a4954387a154a1748193814381512053a850a8918487a384a1a381a0818031
private theorem box17503_2_gram228_checked : box17503_2_gram228.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram227_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram228_run (by decide +kernel)

private def box17503_2_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram227_right.bind (run row17503Orientation.signs 8 0xa21021a99276a98597a491a4954374a154a192a1a2517251a94121a091a851a85198a98571a47453954375a154a193814381a081a0414031512053a891a851a850a884a1a3814381a08184318031))).map Grid.toRows)
private def box17503_2_gram229_run0 : Option (Grid 11) := box17503_2_gram229_run0Rows.map Grid.ofRows
private theorem box17503_2_gram229_run0_eq : (box17503_2_gram227_right.bind (run row17503Orientation.signs 8 0xa21021a99276a98597a491a4954374a154a192a1a2517251a94121a091a851a85198a98571a47453954375a154a193814381a081a0414031512053a891a851a850a884a1a3814381a08184318031)) = box17503_2_gram229_run0 := by decide +kernel

private def box17503_2_gram229_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram229_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a98597a491a4954374a154a192a1a2517251a94121a091a851a85198a98571a47453954375a154a193814381a081a0414031512053a891a8))).map Grid.toRows)
private def box17503_2_gram229_run8 : Option (Grid 11) := box17503_2_gram229_run8Rows.map Grid.ofRows
private theorem box17503_2_gram229_run8_eq : (box17503_2_gram229_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a98597a491a4954374a154a192a1a2517251a94121a091a851a85198a98571a47453954375a154a193814381a081a0414031512053a891a8)) = box17503_2_gram229_run8 := by decide +kernel

private def box17503_2_gram229_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram229_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a98597a491a4954374a154a192a1a2517251a94121a091a851a85198a98571a47453954375a154a1))).map Grid.toRows)
private def box17503_2_gram229_run16 : Option (Grid 11) := box17503_2_gram229_run16Rows.map Grid.ofRows
private theorem box17503_2_gram229_run16_eq : (box17503_2_gram229_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a98597a491a4954374a154a192a1a2517251a94121a091a851a85198a98571a47453954375a154a1)) = box17503_2_gram229_run16 := by decide +kernel

private def box17503_2_gram229_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram229_run16.bind (run row17503Orientation.signs 8 0xa21021a99276a98597a491a4954374a154a192a1a2517251a94121a091a8))).map Grid.toRows)
private def box17503_2_gram229_run24 : Option (Grid 11) := box17503_2_gram229_run24Rows.map Grid.ofRows
private theorem box17503_2_gram229_run24_eq : (box17503_2_gram229_run16.bind (run row17503Orientation.signs 8 0xa21021a99276a98597a491a4954374a154a192a1a2517251a94121a091a8)) = box17503_2_gram229_run24 := by decide +kernel

private def box17503_2_gram229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram229_run24.bind (run row17503Orientation.signs 7 0xa21021a99276a98597a491a49543))).map Grid.toRows)
private def box17503_2_gram229_run32 : Option (Grid 11) := box17503_2_gram229_run32Rows.map Grid.ofRows
private theorem box17503_2_gram229_run32_eq : (box17503_2_gram229_run24.bind (run row17503Orientation.signs 7 0xa21021a99276a98597a491a49543)) = box17503_2_gram229_run32 := by decide +kernel

private theorem box17503_2_gram229_run : box17503_2_gram227_right.bind (run row17503Orientation.signs 39 0xa21021a99276a98597a491a4954374a154a192a1a2517251a94121a091a851a85198a98571a47453954375a154a193814381a081a0414031512053a891a851a850a884a1a3814381a08184318031) = box17503_2_gram229_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0xa21021a99276a98597a491a4954374a154a192a1a2517251a94121a091a851a85198a98571a47453954375a154a193814381a081a0414031512053a891a851a850a884a1a3814381a08184318031 box17503_2_gram229_run0_eq (run_from_eq row17503Orientation.signs 8 23 0xa21021a99276a98597a491a4954374a154a192a1a2517251a94121a091a851a85198a98571a47453954375a154a193814381a081a0414031512053a891a8 box17503_2_gram229_run8_eq (run_from_eq row17503Orientation.signs 8 15 0xa21021a99276a98597a491a4954374a154a192a1a2517251a94121a091a851a85198a98571a47453954375a154a1 box17503_2_gram229_run16_eq (run_from_eq row17503Orientation.signs 8 7 0xa21021a99276a98597a491a4954374a154a192a1a2517251a94121a091a8 box17503_2_gram229_run24_eq (box17503_2_gram229_run32_eq))))

def box17503_2_gram229 : Tree 11 := .close 39 0xa21021a99276a98597a491a4954374a154a192a1a2517251a94121a091a851a85198a98571a47453954375a154a193814381a081a0414031512053a891a851a850a884a1a3814381a08184318031
private theorem box17503_2_gram229_checked : box17503_2_gram229.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram227_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram229_run (by decide +kernel)

def box17503_2_gram227 : Tree 11 := .split 9 0xa0414031504354a1438153a851a8a28584a1 1 8 (183019345433864) box17503_2_gram228 box17503_2_gram229
private theorem box17503_2_gram227_checked : box17503_2_gram227.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram226_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram227_run box17503_2_gram227_left_eq box17503_2_gram227_right_eq box17503_2_gram228_checked box17503_2_gram229_checked

private def box17503_2_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram226_right.bind (run row17503Orientation.signs 5 0x54a151a8a08384a1a381))).map Grid.toRows)
private def box17503_2_gram230_run0 : Option (Grid 11) := box17503_2_gram230_run0Rows.map Grid.ofRows
private theorem box17503_2_gram230_run0_eq : (box17503_2_gram226_right.bind (run row17503Orientation.signs 5 0x54a151a8a08384a1a381)) = box17503_2_gram230_run0 := by decide +kernel

private theorem box17503_2_gram230_run : box17503_2_gram226_right.bind (run row17503Orientation.signs 5 0x54a151a8a08384a1a381) = box17503_2_gram230_run0 :=
  box17503_2_gram230_run0_eq

private def box17503_2_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram230_run0 0 0 1 8 (183019345433864) false).map Grid.toRows)
private def box17503_2_gram230_left : Option (Grid 11) := box17503_2_gram230_leftRows.map Grid.ofRows
private theorem box17503_2_gram230_left_eq : splitChild? row17503Orientation.signs box17503_2_gram230_run0 0 0 1 8 (183019345433864) false = box17503_2_gram230_left := by decide +kernel

private def box17503_2_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram230_run0 0 0 1 8 (183019345433864) true).map Grid.toRows)
private def box17503_2_gram230_right : Option (Grid 11) := box17503_2_gram230_rightRows.map Grid.ofRows
private theorem box17503_2_gram230_right_eq : splitChild? row17503Orientation.signs box17503_2_gram230_run0 0 0 1 8 (183019345433864) true = box17503_2_gram230_right := by decide +kernel

private def box17503_2_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram230_left.bind (run row17503Orientation.signs 8 0x429882a742a77296927682a59785954387a175a174a154a192a172a142a1a981a25142512150743053a851a870a850a89384918487a384a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_2_gram231_run0 : Option (Grid 11) := box17503_2_gram231_run0Rows.map Grid.ofRows
private theorem box17503_2_gram231_run0_eq : (box17503_2_gram230_left.bind (run row17503Orientation.signs 8 0x429882a742a77296927682a59785954387a175a174a154a192a172a142a1a981a25142512150743053a851a870a850a89384918487a384a140a1a3814381a0818031)) = box17503_2_gram231_run0 := by decide +kernel

private def box17503_2_gram231_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram231_run0.bind (run row17503Orientation.signs 8 0x429882a742a77296927682a59785954387a175a174a154a192a172a142a1a981a25142512150743053a851a870a850a89384))).map Grid.toRows)
private def box17503_2_gram231_run8 : Option (Grid 11) := box17503_2_gram231_run8Rows.map Grid.ofRows
private theorem box17503_2_gram231_run8_eq : (box17503_2_gram231_run0.bind (run row17503Orientation.signs 8 0x429882a742a77296927682a59785954387a175a174a154a192a172a142a1a981a25142512150743053a851a870a850a89384)) = box17503_2_gram231_run8 := by decide +kernel

private def box17503_2_gram231_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram231_run8.bind (run row17503Orientation.signs 8 0x429882a742a77296927682a59785954387a175a174a154a192a172a142a1a981a251))).map Grid.toRows)
private def box17503_2_gram231_run16 : Option (Grid 11) := box17503_2_gram231_run16Rows.map Grid.ofRows
private theorem box17503_2_gram231_run16_eq : (box17503_2_gram231_run8.bind (run row17503Orientation.signs 8 0x429882a742a77296927682a59785954387a175a174a154a192a172a142a1a981a251)) = box17503_2_gram231_run16 := by decide +kernel

private def box17503_2_gram231_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram231_run16.bind (run row17503Orientation.signs 8 0x429882a742a77296927682a59785954387a1))).map Grid.toRows)
private def box17503_2_gram231_run24 : Option (Grid 11) := box17503_2_gram231_run24Rows.map Grid.ofRows
private theorem box17503_2_gram231_run24_eq : (box17503_2_gram231_run16.bind (run row17503Orientation.signs 8 0x429882a742a77296927682a59785954387a1)) = box17503_2_gram231_run24 := by decide +kernel

private def box17503_2_gram231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram231_run24.bind (run row17503Orientation.signs 1 0x4298))).map Grid.toRows)
private def box17503_2_gram231_run32 : Option (Grid 11) := box17503_2_gram231_run32Rows.map Grid.ofRows
private theorem box17503_2_gram231_run32_eq : (box17503_2_gram231_run24.bind (run row17503Orientation.signs 1 0x4298)) = box17503_2_gram231_run32 := by decide +kernel

private theorem box17503_2_gram231_run : box17503_2_gram230_left.bind (run row17503Orientation.signs 33 0x429882a742a77296927682a59785954387a175a174a154a192a172a142a1a981a25142512150743053a851a870a850a89384918487a384a140a1a3814381a0818031) = box17503_2_gram231_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x429882a742a77296927682a59785954387a175a174a154a192a172a142a1a981a25142512150743053a851a870a850a89384918487a384a140a1a3814381a0818031 box17503_2_gram231_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x429882a742a77296927682a59785954387a175a174a154a192a172a142a1a981a25142512150743053a851a870a850a89384 box17503_2_gram231_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x429882a742a77296927682a59785954387a175a174a154a192a172a142a1a981a251 box17503_2_gram231_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x429882a742a77296927682a59785954387a1 box17503_2_gram231_run24_eq (box17503_2_gram231_run32_eq))))

def box17503_2_gram231 : Tree 11 := .close 33 0x429882a742a77296927682a59785954387a175a174a154a192a172a142a1a981a25142512150743053a851a870a850a89384918487a384a140a1a3814381a0818031
private theorem box17503_2_gram231_checked : box17503_2_gram231.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram230_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram231_run (by decide +kernel)

private def box17503_2_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram230_right.bind (run row17503Orientation.signs 8 0x907390a270929762905292a17081a2517251a941873121a091a872969276a98571a493849084954397a187a175a174a154a192a172a190a143817451a251a9419041215053a891a851a850a89384918487a384a140a1a381a0818031))).map Grid.toRows)
private def box17503_2_gram232_run0 : Option (Grid 11) := box17503_2_gram232_run0Rows.map Grid.ofRows
private theorem box17503_2_gram232_run0_eq : (box17503_2_gram230_right.bind (run row17503Orientation.signs 8 0x907390a270929762905292a17081a2517251a941873121a091a872969276a98571a493849084954397a187a175a174a154a192a172a190a143817451a251a9419041215053a891a851a850a89384918487a384a140a1a381a0818031)) = box17503_2_gram232_run0 := by decide +kernel

private def box17503_2_gram232_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram232_run0.bind (run row17503Orientation.signs 8 0x907390a270929762905292a17081a2517251a941873121a091a872969276a98571a493849084954397a187a175a174a154a192a172a190a143817451a251a9419041215053a891a851a850a8))).map Grid.toRows)
private def box17503_2_gram232_run8 : Option (Grid 11) := box17503_2_gram232_run8Rows.map Grid.ofRows
private theorem box17503_2_gram232_run8_eq : (box17503_2_gram232_run0.bind (run row17503Orientation.signs 8 0x907390a270929762905292a17081a2517251a941873121a091a872969276a98571a493849084954397a187a175a174a154a192a172a190a143817451a251a9419041215053a891a851a850a8)) = box17503_2_gram232_run8 := by decide +kernel

private def box17503_2_gram232_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram232_run8.bind (run row17503Orientation.signs 8 0x907390a270929762905292a17081a2517251a941873121a091a872969276a98571a493849084954397a187a175a174a154a192a172a190a143817451))).map Grid.toRows)
private def box17503_2_gram232_run16 : Option (Grid 11) := box17503_2_gram232_run16Rows.map Grid.ofRows
private theorem box17503_2_gram232_run16_eq : (box17503_2_gram232_run8.bind (run row17503Orientation.signs 8 0x907390a270929762905292a17081a2517251a941873121a091a872969276a98571a493849084954397a187a175a174a154a192a172a190a143817451)) = box17503_2_gram232_run16 := by decide +kernel

private def box17503_2_gram232_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram232_run16.bind (run row17503Orientation.signs 8 0x907390a270929762905292a17081a2517251a941873121a091a872969276a98571a493849084954397a187a1))).map Grid.toRows)
private def box17503_2_gram232_run24 : Option (Grid 11) := box17503_2_gram232_run24Rows.map Grid.ofRows
private theorem box17503_2_gram232_run24_eq : (box17503_2_gram232_run16.bind (run row17503Orientation.signs 8 0x907390a270929762905292a17081a2517251a941873121a091a872969276a98571a493849084954397a187a1)) = box17503_2_gram232_run24 := by decide +kernel

private def box17503_2_gram232_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram232_run24.bind (run row17503Orientation.signs 8 0x907390a270929762905292a17081a2517251a941873121a091a87296))).map Grid.toRows)
private def box17503_2_gram232_run32 : Option (Grid 11) := box17503_2_gram232_run32Rows.map Grid.ofRows
private theorem box17503_2_gram232_run32_eq : (box17503_2_gram232_run24.bind (run row17503Orientation.signs 8 0x907390a270929762905292a17081a2517251a941873121a091a87296)) = box17503_2_gram232_run32 := by decide +kernel

private def box17503_2_gram232_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram232_run32.bind (run row17503Orientation.signs 6 0x907390a270929762905292a1))).map Grid.toRows)
private def box17503_2_gram232_run40 : Option (Grid 11) := box17503_2_gram232_run40Rows.map Grid.ofRows
private theorem box17503_2_gram232_run40_eq : (box17503_2_gram232_run32.bind (run row17503Orientation.signs 6 0x907390a270929762905292a1)) = box17503_2_gram232_run40 := by decide +kernel

private theorem box17503_2_gram232_run : box17503_2_gram230_right.bind (run row17503Orientation.signs 46 0x907390a270929762905292a17081a2517251a941873121a091a872969276a98571a493849084954397a187a175a174a154a192a172a190a143817451a251a9419041215053a891a851a850a89384918487a384a140a1a381a0818031) = box17503_2_gram232_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x907390a270929762905292a17081a2517251a941873121a091a872969276a98571a493849084954397a187a175a174a154a192a172a190a143817451a251a9419041215053a891a851a850a89384918487a384a140a1a381a0818031 box17503_2_gram232_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x907390a270929762905292a17081a2517251a941873121a091a872969276a98571a493849084954397a187a175a174a154a192a172a190a143817451a251a9419041215053a891a851a850a8 box17503_2_gram232_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x907390a270929762905292a17081a2517251a941873121a091a872969276a98571a493849084954397a187a175a174a154a192a172a190a143817451 box17503_2_gram232_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x907390a270929762905292a17081a2517251a941873121a091a872969276a98571a493849084954397a187a1 box17503_2_gram232_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x907390a270929762905292a17081a2517251a941873121a091a87296 box17503_2_gram232_run32_eq (box17503_2_gram232_run40_eq)))))

def box17503_2_gram232 : Tree 11 := .close 46 0x907390a270929762905292a17081a2517251a941873121a091a872969276a98571a493849084954397a187a175a174a154a192a172a190a143817451a251a9419041215053a891a851a850a89384918487a384a140a1a381a0818031
private theorem box17503_2_gram232_checked : box17503_2_gram232.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram230_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram232_run (by decide +kernel)

def box17503_2_gram230 : Tree 11 := .split 5 0x54a151a8a08384a1a381 1 8 (183019345433864) box17503_2_gram231 box17503_2_gram232
private theorem box17503_2_gram230_checked : box17503_2_gram230.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram226_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram230_run box17503_2_gram230_left_eq box17503_2_gram230_right_eq box17503_2_gram231_checked box17503_2_gram232_checked

def box17503_2_gram226 : Tree 11 := .split 4 0x4031438191a451a4 8 10 (-105126949014550) box17503_2_gram227 box17503_2_gram230
private theorem box17503_2_gram226_checked : box17503_2_gram226.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram220_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram226_run box17503_2_gram226_left_eq box17503_2_gram226_right_eq box17503_2_gram227_checked box17503_2_gram230_checked

def box17503_2_gram220 : Tree 11 := .split 3 0x51a884318031 1 10 (79303983267751) box17503_2_gram221 box17503_2_gram226
private theorem box17503_2_gram220_checked : box17503_2_gram220.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram214_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram220_run box17503_2_gram220_left_eq box17503_2_gram220_right_eq box17503_2_gram221_checked box17503_2_gram226_checked

def box17503_2_gram214 : Tree 11 := .split 1 0x75a8 1 8 (170531361739392) box17503_2_gram215 box17503_2_gram220
theorem box17503_2_gram214_checked : box17503_2_gram214.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram188_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram214_run box17503_2_gram214_left_eq box17503_2_gram214_right_eq box17503_2_gram215_checked box17503_2_gram220_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
