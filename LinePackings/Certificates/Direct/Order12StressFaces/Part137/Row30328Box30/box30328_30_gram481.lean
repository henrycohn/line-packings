module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

/-! # Gram checks for row 30328 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_30_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram465_right.bind (run row30328Orientation.signs 7 0x72b572a0b2a6a0b5a672b052ba75))).map Grid.toRows)
private def box30328_30_gram481_run0 : Option (Grid 12) := box30328_30_gram481_run0Rows.map Grid.ofRows
private theorem box30328_30_gram481_run0_eq : (box30328_30_gram465_right.bind (run row30328Orientation.signs 7 0x72b572a0b2a6a0b5a672b052ba75)) = box30328_30_gram481_run0 := by decide +kernel

private theorem box30328_30_gram481_run : box30328_30_gram465_right.bind (run row30328Orientation.signs 7 0x72b572a0b2a6a0b5a672b052ba75) = box30328_30_gram481_run0 :=
  box30328_30_gram481_run0_eq

private def box30328_30_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram481_run0 0 0 0 7 (108467895340888) false).map Grid.toRows)
private def box30328_30_gram481_left : Option (Grid 12) := box30328_30_gram481_leftRows.map Grid.ofRows
private theorem box30328_30_gram481_left_eq : splitChild? row30328Orientation.signs box30328_30_gram481_run0 0 0 0 7 (108467895340888) false = box30328_30_gram481_left := by decide +kernel

private def box30328_30_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram481_run0 0 0 0 7 (108467895340888) true).map Grid.toRows)
private def box30328_30_gram481_right : Option (Grid 12) := box30328_30_gram481_rightRows.map Grid.ofRows
private theorem box30328_30_gram481_right_eq : splitChild? row30328Orientation.signs box30328_30_gram481_run0 0 0 0 7 (108467895340888) true = box30328_30_gram481_right := by decide +kernel

private def box30328_30_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram481_left.bind (run row30328Orientation.signs 7 0x72b5b3a7b2a6a672637272a03270))).map Grid.toRows)
private def box30328_30_gram482_run0 : Option (Grid 12) := box30328_30_gram482_run0Rows.map Grid.ofRows
private theorem box30328_30_gram482_run0_eq : (box30328_30_gram481_left.bind (run row30328Orientation.signs 7 0x72b5b3a7b2a6a672637272a03270)) = box30328_30_gram482_run0 := by decide +kernel

private theorem box30328_30_gram482_run : box30328_30_gram481_left.bind (run row30328Orientation.signs 7 0x72b5b3a7b2a6a672637272a03270) = box30328_30_gram482_run0 :=
  box30328_30_gram482_run0_eq

private def box30328_30_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram482_run0 0 0 0 5 (153377337276481) false).map Grid.toRows)
private def box30328_30_gram482_left : Option (Grid 12) := box30328_30_gram482_leftRows.map Grid.ofRows
private theorem box30328_30_gram482_left_eq : splitChild? row30328Orientation.signs box30328_30_gram482_run0 0 0 0 5 (153377337276481) false = box30328_30_gram482_left := by decide +kernel

private def box30328_30_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram482_run0 0 0 0 5 (153377337276481) true).map Grid.toRows)
private def box30328_30_gram482_right : Option (Grid 12) := box30328_30_gram482_rightRows.map Grid.ofRows
private theorem box30328_30_gram482_right_eq : splitChild? row30328Orientation.signs box30328_30_gram482_run0 0 0 0 5 (153377337276481) true = box30328_30_gram482_right := by decide +kernel

private def box30328_30_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram482_left.bind (run row30328Orientation.signs 32 0x87656583876386537653538263728732763285326532825082305310321063b853b782b680b68073865365726372537272a032a0b370a37031707120b310531063b8a0b753a7a2b572b5b1a58675b275a1758765657231726072b05271b0b3a072a032a0a370b210a0b7b0a772b571a5b052a051a12071203120a0b7b2a6a672b0522150))).map Grid.toRows)
private def box30328_30_gram483_run0 : Option (Grid 12) := box30328_30_gram483_run0Rows.map Grid.ofRows
private theorem box30328_30_gram483_run0_eq : (box30328_30_gram482_left.bind (run row30328Orientation.signs 32 0x87656583876386537653538263728732763285326532825082305310321063b853b782b680b68073865365726372537272a032a0b370a37031707120b310531063b8a0b753a7a2b572b5b1a58675b275a1758765657231726072b05271b0b3a072a032a0a370b210a0b7b0a772b571a5b052a051a12071203120a0b7b2a6a672b0522150)) = box30328_30_gram483_run0 := by decide +kernel

private def box30328_30_gram483_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram483_run0.bind (run row30328Orientation.signs 32 0x87656583876386537653538263728732763285326532825082305310321063b853b782b680b68073865365726372537272a032a0b370a37031707120b310531063b8a0b7))).map Grid.toRows)
private def box30328_30_gram483_run32 : Option (Grid 12) := box30328_30_gram483_run32Rows.map Grid.ofRows
private theorem box30328_30_gram483_run32_eq : (box30328_30_gram483_run0.bind (run row30328Orientation.signs 32 0x87656583876386537653538263728732763285326532825082305310321063b853b782b680b68073865365726372537272a032a0b370a37031707120b310531063b8a0b7)) = box30328_30_gram483_run32 := by decide +kernel

private def box30328_30_gram483_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram483_run32.bind (run row30328Orientation.signs 2 0x87656583))).map Grid.toRows)
private def box30328_30_gram483_run64 : Option (Grid 12) := box30328_30_gram483_run64Rows.map Grid.ofRows
private theorem box30328_30_gram483_run64_eq : (box30328_30_gram483_run32.bind (run row30328Orientation.signs 2 0x87656583)) = box30328_30_gram483_run64 := by decide +kernel

private theorem box30328_30_gram483_run : box30328_30_gram482_left.bind (run row30328Orientation.signs 66 0x87656583876386537653538263728732763285326532825082305310321063b853b782b680b68073865365726372537272a032a0b370a37031707120b310531063b8a0b753a7a2b572b5b1a58675b275a1758765657231726072b05271b0b3a072a032a0a370b210a0b7b0a772b571a5b052a051a12071203120a0b7b2a6a672b0522150) = box30328_30_gram483_run64 :=
  run_from_eq row30328Orientation.signs 32 34 0x87656583876386537653538263728732763285326532825082305310321063b853b782b680b68073865365726372537272a032a0b370a37031707120b310531063b8a0b753a7a2b572b5b1a58675b275a1758765657231726072b05271b0b3a072a032a0a370b210a0b7b0a772b571a5b052a051a12071203120a0b7b2a6a672b0522150 box30328_30_gram483_run0_eq (run_from_eq row30328Orientation.signs 32 2 0x87656583876386537653538263728732763285326532825082305310321063b853b782b680b68073865365726372537272a032a0b370a37031707120b310531063b8a0b7 box30328_30_gram483_run32_eq (box30328_30_gram483_run64_eq))

def box30328_30_gram483 : Tree 12 := .close 66 0x87656583876386537653538263728732763285326532825082305310321063b853b782b680b68073865365726372537272a032a0b370a37031707120b310531063b8a0b753a7a2b572b5b1a58675b275a1758765657231726072b05271b0b3a072a032a0a370b210a0b7b0a772b571a5b052a051a12071203120a0b7b2a6a672b0522150
private theorem box30328_30_gram483_checked : box30328_30_gram483.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram482_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram483_run (by decide +kernel)

private def box30328_30_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram482_right.bind (run row30328Orientation.signs 7 0xb052b2a6a67272b5b2a6a6722150))).map Grid.toRows)
private def box30328_30_gram484_run0 : Option (Grid 12) := box30328_30_gram484_run0Rows.map Grid.ofRows
private theorem box30328_30_gram484_run0_eq : (box30328_30_gram482_right.bind (run row30328Orientation.signs 7 0xb052b2a6a67272b5b2a6a6722150)) = box30328_30_gram484_run0 := by decide +kernel

private theorem box30328_30_gram484_run : box30328_30_gram482_right.bind (run row30328Orientation.signs 7 0xb052b2a6a67272b5b2a6a6722150) = box30328_30_gram484_run0 :=
  box30328_30_gram484_run0_eq

private def box30328_30_gram484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram484_run0 0 0 5 7 (-140103213958555) false).map Grid.toRows)
private def box30328_30_gram484_left : Option (Grid 12) := box30328_30_gram484_leftRows.map Grid.ofRows
private theorem box30328_30_gram484_left_eq : splitChild? row30328Orientation.signs box30328_30_gram484_run0 0 0 5 7 (-140103213958555) false = box30328_30_gram484_left := by decide +kernel

private def box30328_30_gram484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram484_run0 0 0 5 7 (-140103213958555) true).map Grid.toRows)
private def box30328_30_gram484_right : Option (Grid 12) := box30328_30_gram484_rightRows.map Grid.ofRows
private theorem box30328_30_gram484_right_eq : splitChild? row30328Orientation.signs box30328_30_gram484_run0 0 0 5 7 (-140103213958555) true = box30328_30_gram484_right := by decide +kernel

private def box30328_30_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram484_left.bind (run row30328Orientation.signs 32 0x76535382653232a063b8a3b782b6a2b5b275865382536532a05182a072a0b3708230b3105310321063b8a8b78673807363703170b31063b8b0a7b1a5a8758675a1758765657231726072b052a051a1b071b0b3a0b2a072a0a37032707210a0b7b3a7b0a7a2b572b5b1a571a5b052a051a1b0b2a0a0b7b0a7a2b5b1a5b052a051a1b0b2a6a0b5b0a5ba75))).map Grid.toRows)
private def box30328_30_gram485_run0 : Option (Grid 12) := box30328_30_gram485_run0Rows.map Grid.ofRows
private theorem box30328_30_gram485_run0_eq : (box30328_30_gram484_left.bind (run row30328Orientation.signs 32 0x76535382653232a063b8a3b782b6a2b5b275865382536532a05182a072a0b3708230b3105310321063b8a8b78673807363703170b31063b8b0a7b1a5a8758675a1758765657231726072b052a051a1b071b0b3a0b2a072a0a37032707210a0b7b3a7b0a7a2b572b5b1a571a5b052a051a1b0b2a0a0b7b0a7a2b5b1a5b052a051a1b0b2a6a0b5b0a5ba75)) = box30328_30_gram485_run0 := by decide +kernel

private def box30328_30_gram485_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram485_run0.bind (run row30328Orientation.signs 32 0x76535382653232a063b8a3b782b6a2b5b275865382536532a05182a072a0b3708230b3105310321063b8a8b78673807363703170b31063b8b0a7b1a5a8758675a1758765657231726072))).map Grid.toRows)
private def box30328_30_gram485_run32 : Option (Grid 12) := box30328_30_gram485_run32Rows.map Grid.ofRows
private theorem box30328_30_gram485_run32_eq : (box30328_30_gram485_run0.bind (run row30328Orientation.signs 32 0x76535382653232a063b8a3b782b6a2b5b275865382536532a05182a072a0b3708230b3105310321063b8a8b78673807363703170b31063b8b0a7b1a5a8758675a1758765657231726072)) = box30328_30_gram485_run32 := by decide +kernel

private def box30328_30_gram485_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram485_run32.bind (run row30328Orientation.signs 5 0x76535382653232a063b8))).map Grid.toRows)
private def box30328_30_gram485_run64 : Option (Grid 12) := box30328_30_gram485_run64Rows.map Grid.ofRows
private theorem box30328_30_gram485_run64_eq : (box30328_30_gram485_run32.bind (run row30328Orientation.signs 5 0x76535382653232a063b8)) = box30328_30_gram485_run64 := by decide +kernel

private theorem box30328_30_gram485_run : box30328_30_gram484_left.bind (run row30328Orientation.signs 69 0x76535382653232a063b8a3b782b6a2b5b275865382536532a05182a072a0b3708230b3105310321063b8a8b78673807363703170b31063b8b0a7b1a5a8758675a1758765657231726072b052a051a1b071b0b3a0b2a072a0a37032707210a0b7b3a7b0a7a2b572b5b1a571a5b052a051a1b0b2a0a0b7b0a7a2b5b1a5b052a051a1b0b2a6a0b5b0a5ba75) = box30328_30_gram485_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0x76535382653232a063b8a3b782b6a2b5b275865382536532a05182a072a0b3708230b3105310321063b8a8b78673807363703170b31063b8b0a7b1a5a8758675a1758765657231726072b052a051a1b071b0b3a0b2a072a0a37032707210a0b7b3a7b0a7a2b572b5b1a571a5b052a051a1b0b2a0a0b7b0a7a2b5b1a5b052a051a1b0b2a6a0b5b0a5ba75 box30328_30_gram485_run0_eq (run_from_eq row30328Orientation.signs 32 5 0x76535382653232a063b8a3b782b6a2b5b275865382536532a05182a072a0b3708230b3105310321063b8a8b78673807363703170b31063b8b0a7b1a5a8758675a1758765657231726072 box30328_30_gram485_run32_eq (box30328_30_gram485_run64_eq))

def box30328_30_gram485 : Tree 12 := .close 69 0x76535382653232a063b8a3b782b6a2b5b275865382536532a05182a072a0b3708230b3105310321063b8a8b78673807363703170b31063b8b0a7b1a5a8758675a1758765657231726072b052a051a1b071b0b3a0b2a072a0a37032707210a0b7b3a7b0a7a2b572b5b1a571a5b052a051a1b0b2a0a0b7b0a7a2b5b1a5b052a051a1b0b2a6a0b5b0a5ba75
private theorem box30328_30_gram485_checked : box30328_30_gram485.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram484_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram485_run (by decide +kernel)

private def box30328_30_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram484_right.bind (run row30328Orientation.signs 32 0x852082b680b68675827580736073726360a2b05287326532a6b082a032a06370873063b8a8b753b7a0b7b0a782b680b6a2b58675b275876580736572a3726072b052a051b3a072a032a0a370a120a0b7b3a7b0a7a2b572b5b275b052a05172a0a120a0b7b2a687b5a2b5ba75))).map Grid.toRows)
private def box30328_30_gram486_run0 : Option (Grid 12) := box30328_30_gram486_run0Rows.map Grid.ofRows
private theorem box30328_30_gram486_run0_eq : (box30328_30_gram484_right.bind (run row30328Orientation.signs 32 0x852082b680b68675827580736073726360a2b05287326532a6b082a032a06370873063b8a8b753b7a0b7b0a782b680b6a2b58675b275876580736572a3726072b052a051b3a072a032a0a370a120a0b7b3a7b0a7a2b572b5b275b052a05172a0a120a0b7b2a687b5a2b5ba75)) = box30328_30_gram486_run0 := by decide +kernel

private def box30328_30_gram486_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram486_run0.bind (run row30328Orientation.signs 22 0x852082b680b68675827580736073726360a2b05287326532a6b082a032a06370873063b8a8b753b7a0b7b0a7))).map Grid.toRows)
private def box30328_30_gram486_run32 : Option (Grid 12) := box30328_30_gram486_run32Rows.map Grid.ofRows
private theorem box30328_30_gram486_run32_eq : (box30328_30_gram486_run0.bind (run row30328Orientation.signs 22 0x852082b680b68675827580736073726360a2b05287326532a6b082a032a06370873063b8a8b753b7a0b7b0a7)) = box30328_30_gram486_run32 := by decide +kernel

private theorem box30328_30_gram486_run : box30328_30_gram484_right.bind (run row30328Orientation.signs 54 0x852082b680b68675827580736073726360a2b05287326532a6b082a032a06370873063b8a8b753b7a0b7b0a782b680b6a2b58675b275876580736572a3726072b052a051b3a072a032a0a370a120a0b7b3a7b0a7a2b572b5b275b052a05172a0a120a0b7b2a687b5a2b5ba75) = box30328_30_gram486_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x852082b680b68675827580736073726360a2b05287326532a6b082a032a06370873063b8a8b753b7a0b7b0a782b680b6a2b58675b275876580736572a3726072b052a051b3a072a032a0a370a120a0b7b3a7b0a7a2b572b5b275b052a05172a0a120a0b7b2a687b5a2b5ba75 box30328_30_gram486_run0_eq (box30328_30_gram486_run32_eq)

def box30328_30_gram486 : Tree 12 := .close 54 0x852082b680b68675827580736073726360a2b05287326532a6b082a032a06370873063b8a8b753b7a0b7b0a782b680b6a2b58675b275876580736572a3726072b052a051b3a072a032a0a370a120a0b7b3a7b0a7a2b572b5b275b052a05172a0a120a0b7b2a687b5a2b5ba75
private theorem box30328_30_gram486_checked : box30328_30_gram486.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram484_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram486_run (by decide +kernel)

def box30328_30_gram484 : Tree 12 := .split 7 0xb052b2a6a67272b5b2a6a6722150 5 7 (-140103213958555) box30328_30_gram485 box30328_30_gram486
private theorem box30328_30_gram484_checked : box30328_30_gram484.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram482_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram484_run box30328_30_gram484_left_eq box30328_30_gram484_right_eq box30328_30_gram485_checked box30328_30_gram486_checked

def box30328_30_gram482 : Tree 12 := .split 7 0x72b5b3a7b2a6a672637272a03270 0 5 (153377337276481) box30328_30_gram483 box30328_30_gram484
private theorem box30328_30_gram482_checked : box30328_30_gram482.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram481_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram482_run box30328_30_gram482_left_eq box30328_30_gram482_right_eq box30328_30_gram483_checked box30328_30_gram484_checked

private def box30328_30_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram481_right.bind (run row30328Orientation.signs 4 0xa073637232707230))).map Grid.toRows)
private def box30328_30_gram487_run0 : Option (Grid 12) := box30328_30_gram487_run0Rows.map Grid.ofRows
private theorem box30328_30_gram487_run0_eq : (box30328_30_gram481_right.bind (run row30328Orientation.signs 4 0xa073637232707230)) = box30328_30_gram487_run0 := by decide +kernel

private theorem box30328_30_gram487_run : box30328_30_gram481_right.bind (run row30328Orientation.signs 4 0xa073637232707230) = box30328_30_gram487_run0 :=
  box30328_30_gram487_run0_eq

private def box30328_30_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram487_run0 0 0 0 5 (153377337276481) false).map Grid.toRows)
private def box30328_30_gram487_left : Option (Grid 12) := box30328_30_gram487_leftRows.map Grid.ofRows
private theorem box30328_30_gram487_left_eq : splitChild? row30328Orientation.signs box30328_30_gram487_run0 0 0 0 5 (153377337276481) false = box30328_30_gram487_left := by decide +kernel

private def box30328_30_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram487_run0 0 0 0 5 (153377337276481) true).map Grid.toRows)
private def box30328_30_gram487_right : Option (Grid 12) := box30328_30_gram487_rightRows.map Grid.ofRows
private theorem box30328_30_gram487_right_eq : splitChild? row30328Orientation.signs box30328_30_gram487_run0 0 0 0 5 (153377337276481) true = box30328_30_gram487_right := by decide +kernel

private def box30328_30_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram487_left.bind (run row30328Orientation.signs 5 0xb052b2a6a67231202150))).map Grid.toRows)
private def box30328_30_gram488_run0 : Option (Grid 12) := box30328_30_gram488_run0Rows.map Grid.ofRows
private theorem box30328_30_gram488_run0_eq : (box30328_30_gram487_left.bind (run row30328Orientation.signs 5 0xb052b2a6a67231202150)) = box30328_30_gram488_run0 := by decide +kernel

private theorem box30328_30_gram488_run : box30328_30_gram487_left.bind (run row30328Orientation.signs 5 0xb052b2a6a67231202150) = box30328_30_gram488_run0 :=
  box30328_30_gram488_run0_eq

private def box30328_30_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram488_run0 0 0 5 7 (-140103213958555) false).map Grid.toRows)
private def box30328_30_gram488_left : Option (Grid 12) := box30328_30_gram488_leftRows.map Grid.ofRows
private theorem box30328_30_gram488_left_eq : splitChild? row30328Orientation.signs box30328_30_gram488_run0 0 0 5 7 (-140103213958555) false = box30328_30_gram488_left := by decide +kernel

private def box30328_30_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram488_run0 0 0 5 7 (-140103213958555) true).map Grid.toRows)
private def box30328_30_gram488_right : Option (Grid 12) := box30328_30_gram488_rightRows.map Grid.ofRows
private theorem box30328_30_gram488_right_eq : splitChild? row30328Orientation.signs box30328_30_gram488_run0 0 0 5 7 (-140103213958555) true = box30328_30_gram488_right := by decide +kernel

private def box30328_30_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram488_left.bind (run row30328Orientation.signs 32 0x76535382653263b853b782b6865382536532b3708230b3105310321063b88673b07380738753b3a063703170531063b853b786756572a37231726072b05271b0b3a0b2a072a032a0a370a0b7b0a7a2b572b5b1a571a5b052a051a1b0b2a0a0b7a2b5b1a5b052a1b0b2a0a0b7b3a7b0a7ba75))).map Grid.toRows)
private def box30328_30_gram489_run0 : Option (Grid 12) := box30328_30_gram489_run0Rows.map Grid.ofRows
private theorem box30328_30_gram489_run0_eq : (box30328_30_gram488_left.bind (run row30328Orientation.signs 32 0x76535382653263b853b782b6865382536532b3708230b3105310321063b88673b07380738753b3a063703170531063b853b786756572a37231726072b05271b0b3a0b2a072a032a0a370a0b7b0a7a2b572b5b1a571a5b052a051a1b0b2a0a0b7a2b5b1a5b052a1b0b2a0a0b7b3a7b0a7ba75)) = box30328_30_gram489_run0 := by decide +kernel

private def box30328_30_gram489_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram489_run0.bind (run row30328Orientation.signs 25 0x76535382653263b853b782b6865382536532b3708230b3105310321063b88673b07380738753b3a063703170531063b853b7))).map Grid.toRows)
private def box30328_30_gram489_run32 : Option (Grid 12) := box30328_30_gram489_run32Rows.map Grid.ofRows
private theorem box30328_30_gram489_run32_eq : (box30328_30_gram489_run0.bind (run row30328Orientation.signs 25 0x76535382653263b853b782b6865382536532b3708230b3105310321063b88673b07380738753b3a063703170531063b853b7)) = box30328_30_gram489_run32 := by decide +kernel

private theorem box30328_30_gram489_run : box30328_30_gram488_left.bind (run row30328Orientation.signs 57 0x76535382653263b853b782b6865382536532b3708230b3105310321063b88673b07380738753b3a063703170531063b853b786756572a37231726072b05271b0b3a0b2a072a032a0a370a0b7b0a7a2b572b5b1a571a5b052a051a1b0b2a0a0b7a2b5b1a5b052a1b0b2a0a0b7b3a7b0a7ba75) = box30328_30_gram489_run32 :=
  run_from_eq row30328Orientation.signs 32 25 0x76535382653263b853b782b6865382536532b3708230b3105310321063b88673b07380738753b3a063703170531063b853b786756572a37231726072b05271b0b3a0b2a072a032a0a370a0b7b0a7a2b572b5b1a571a5b052a051a1b0b2a0a0b7a2b5b1a5b052a1b0b2a0a0b7b3a7b0a7ba75 box30328_30_gram489_run0_eq (box30328_30_gram489_run32_eq)

def box30328_30_gram489 : Tree 12 := .close 57 0x76535382653263b853b782b6865382536532b3708230b3105310321063b88673b07380738753b3a063703170531063b853b786756572a37231726072b05271b0b3a0b2a072a032a0a370a0b7b0a7a2b572b5b1a571a5b052a051a1b0b2a0a0b7a2b5b1a5b052a1b0b2a0a0b7b3a7b0a7ba75
private theorem box30328_30_gram489_checked : box30328_30_gram489.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram488_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram489_run (by decide +kernel)

private def box30328_30_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram488_right.bind (run row30328Orientation.signs 32 0x8765658365738763637287327632653282a032a08730531063b8a8b7a3b753b731b782b680b6a2b5b1a58675b275a17580736572607287b071b0b3a072a0a370a0b7b0a7a2b572b5b1a571a5b052a051a120b210a0b7b3a7b0a7a2b5ba75))).map Grid.toRows)
private def box30328_30_gram490_run0 : Option (Grid 12) := box30328_30_gram490_run0Rows.map Grid.ofRows
private theorem box30328_30_gram490_run0_eq : (box30328_30_gram488_right.bind (run row30328Orientation.signs 32 0x8765658365738763637287327632653282a032a08730531063b8a8b7a3b753b731b782b680b6a2b5b1a58675b275a17580736572607287b071b0b3a072a0a370a0b7b0a7a2b572b5b1a571a5b052a051a120b210a0b7b3a7b0a7a2b5ba75)) = box30328_30_gram490_run0 := by decide +kernel

private def box30328_30_gram490_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram490_run0.bind (run row30328Orientation.signs 15 0x8765658365738763637287327632653282a032a08730531063b8a8b7a3b7))).map Grid.toRows)
private def box30328_30_gram490_run32 : Option (Grid 12) := box30328_30_gram490_run32Rows.map Grid.ofRows
private theorem box30328_30_gram490_run32_eq : (box30328_30_gram490_run0.bind (run row30328Orientation.signs 15 0x8765658365738763637287327632653282a032a08730531063b8a8b7a3b7)) = box30328_30_gram490_run32 := by decide +kernel

private theorem box30328_30_gram490_run : box30328_30_gram488_right.bind (run row30328Orientation.signs 47 0x8765658365738763637287327632653282a032a08730531063b8a8b7a3b753b731b782b680b6a2b5b1a58675b275a17580736572607287b071b0b3a072a0a370a0b7b0a7a2b572b5b1a571a5b052a051a120b210a0b7b3a7b0a7a2b5ba75) = box30328_30_gram490_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x8765658365738763637287327632653282a032a08730531063b8a8b7a3b753b731b782b680b6a2b5b1a58675b275a17580736572607287b071b0b3a072a0a370a0b7b0a7a2b572b5b1a571a5b052a051a120b210a0b7b3a7b0a7a2b5ba75 box30328_30_gram490_run0_eq (box30328_30_gram490_run32_eq)

def box30328_30_gram490 : Tree 12 := .close 47 0x8765658365738763637287327632653282a032a08730531063b8a8b7a3b753b731b782b680b6a2b5b1a58675b275a17580736572607287b071b0b3a072a0a370a0b7b0a7a2b572b5b1a571a5b052a051a120b210a0b7b3a7b0a7a2b5ba75
private theorem box30328_30_gram490_checked : box30328_30_gram490.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram488_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram490_run (by decide +kernel)

def box30328_30_gram488 : Tree 12 := .split 5 0xb052b2a6a67231202150 5 7 (-140103213958555) box30328_30_gram489 box30328_30_gram490
private theorem box30328_30_gram488_checked : box30328_30_gram488.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram487_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram488_run box30328_30_gram488_left_eq box30328_30_gram488_right_eq box30328_30_gram489_checked box30328_30_gram490_checked

private def box30328_30_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram487_right.bind (run row30328Orientation.signs 13 0xb2a072a0a0b5b0a5b052b2a0a0b5b052b2a0a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_30_gram491_run0 : Option (Grid 12) := box30328_30_gram491_run0Rows.map Grid.ofRows
private theorem box30328_30_gram491_run0_eq : (box30328_30_gram487_right.bind (run row30328Orientation.signs 13 0xb2a072a0a0b5b0a5b052b2a0a0b5b052b2a0a0b5b0a5b0522150)) = box30328_30_gram491_run0 := by decide +kernel

private theorem box30328_30_gram491_run : box30328_30_gram487_right.bind (run row30328Orientation.signs 13 0xb2a072a0a0b5b0a5b052b2a0a0b5b052b2a0a0b5b0a5b0522150) = box30328_30_gram491_run0 :=
  box30328_30_gram491_run0_eq

private def box30328_30_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram491_run0 0 0 5 7 (-140103213958555) false).map Grid.toRows)
private def box30328_30_gram491_left : Option (Grid 12) := box30328_30_gram491_leftRows.map Grid.ofRows
private theorem box30328_30_gram491_left_eq : splitChild? row30328Orientation.signs box30328_30_gram491_run0 0 0 5 7 (-140103213958555) false = box30328_30_gram491_left := by decide +kernel

private def box30328_30_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram491_run0 0 0 5 7 (-140103213958555) true).map Grid.toRows)
private def box30328_30_gram491_right : Option (Grid 12) := box30328_30_gram491_rightRows.map Grid.ofRows
private theorem box30328_30_gram491_right_eq : splitChild? row30328Orientation.signs box30328_30_gram491_run0 0 0 5 7 (-140103213958555) true = box30328_30_gram491_right := by decide +kernel

private def box30328_30_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram491_left.bind (run row30328Orientation.signs 32 0x8073805282b687658653653263b8867387538253b3a082a05310321063b8a3b7a0b586738073a8538753b3a063703170531053b7a3723172b052605271b0b3a0b2a072a032a0a2b563a26572a372b052b2a072a032a0a3708230a8b7a2b572b5a0b5b1a571a58073b05287b0a1b0b2a0b3a7a2b5a0b5b0a5ba75))).map Grid.toRows)
private def box30328_30_gram492_run0 : Option (Grid 12) := box30328_30_gram492_run0Rows.map Grid.ofRows
private theorem box30328_30_gram492_run0_eq : (box30328_30_gram491_left.bind (run row30328Orientation.signs 32 0x8073805282b687658653653263b8867387538253b3a082a05310321063b8a3b7a0b586738073a8538753b3a063703170531053b7a3723172b052605271b0b3a0b2a072a032a0a2b563a26572a372b052b2a072a032a0a3708230a8b7a2b572b5a0b5b1a571a58073b05287b0a1b0b2a0b3a7a2b5a0b5b0a5ba75)) = box30328_30_gram492_run0 := by decide +kernel

private def box30328_30_gram492_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram492_run0.bind (run row30328Orientation.signs 29 0x8073805282b687658653653263b8867387538253b3a082a05310321063b8a3b7a0b586738073a8538753b3a063703170531053b7a3723172b052))).map Grid.toRows)
private def box30328_30_gram492_run32 : Option (Grid 12) := box30328_30_gram492_run32Rows.map Grid.ofRows
private theorem box30328_30_gram492_run32_eq : (box30328_30_gram492_run0.bind (run row30328Orientation.signs 29 0x8073805282b687658653653263b8867387538253b3a082a05310321063b8a3b7a0b586738073a8538753b3a063703170531053b7a3723172b052)) = box30328_30_gram492_run32 := by decide +kernel

private theorem box30328_30_gram492_run : box30328_30_gram491_left.bind (run row30328Orientation.signs 61 0x8073805282b687658653653263b8867387538253b3a082a05310321063b8a3b7a0b586738073a8538753b3a063703170531053b7a3723172b052605271b0b3a0b2a072a032a0a2b563a26572a372b052b2a072a032a0a3708230a8b7a2b572b5a0b5b1a571a58073b05287b0a1b0b2a0b3a7a2b5a0b5b0a5ba75) = box30328_30_gram492_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x8073805282b687658653653263b8867387538253b3a082a05310321063b8a3b7a0b586738073a8538753b3a063703170531053b7a3723172b052605271b0b3a0b2a072a032a0a2b563a26572a372b052b2a072a032a0a3708230a8b7a2b572b5a0b5b1a571a58073b05287b0a1b0b2a0b3a7a2b5a0b5b0a5ba75 box30328_30_gram492_run0_eq (box30328_30_gram492_run32_eq)

def box30328_30_gram492 : Tree 12 := .close 61 0x8073805282b687658653653263b8867387538253b3a082a05310321063b8a3b7a0b586738073a8538753b3a063703170531053b7a3723172b052605271b0b3a0b2a072a032a0a2b563a26572a372b052b2a072a032a0a3708230a8b7a2b572b5a0b5b1a571a58073b05287b0a1b0b2a0b3a7a2b5a0b5b0a5ba75
private theorem box30328_30_gram492_checked : box30328_30_gram492.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram491_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram492_run (by decide +kernel)

private def box30328_30_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram491_right.bind (run row30328Orientation.signs 32 0x7685867587638732763265b063707260873076306520321063b882b680b6607386536072653232a03170b310531063b853b7b1a5a1758673a372317271b0b3a072a032a0637063b8a0b7a2b5b1a571a58675b275a1758765b3a26572a372a1726072b05272a032707120b3a7b0a7a2b572b5a0b571a5ba75b275a1b0))).map Grid.toRows)
private def box30328_30_gram493_run0 : Option (Grid 12) := box30328_30_gram493_run0Rows.map Grid.ofRows
private theorem box30328_30_gram493_run0_eq : (box30328_30_gram491_right.bind (run row30328Orientation.signs 32 0x7685867587638732763265b063707260873076306520321063b882b680b6607386536072653232a03170b310531063b853b7b1a5a1758673a372317271b0b3a072a032a0637063b8a0b7a2b5b1a571a58675b275a1758765b3a26572a372a1726072b05272a032707120b3a7b0a7a2b572b5a0b571a5ba75b275a1b0)) = box30328_30_gram493_run0 := by decide +kernel

private def box30328_30_gram493_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram493_run0.bind (run row30328Orientation.signs 30 0x7685867587638732763265b063707260873076306520321063b882b680b6607386536072653232a03170b310531063b853b7b1a5a1758673a3723172))).map Grid.toRows)
private def box30328_30_gram493_run32 : Option (Grid 12) := box30328_30_gram493_run32Rows.map Grid.ofRows
private theorem box30328_30_gram493_run32_eq : (box30328_30_gram493_run0.bind (run row30328Orientation.signs 30 0x7685867587638732763265b063707260873076306520321063b882b680b6607386536072653232a03170b310531063b853b7b1a5a1758673a3723172)) = box30328_30_gram493_run32 := by decide +kernel

private theorem box30328_30_gram493_run : box30328_30_gram491_right.bind (run row30328Orientation.signs 62 0x7685867587638732763265b063707260873076306520321063b882b680b6607386536072653232a03170b310531063b853b7b1a5a1758673a372317271b0b3a072a032a0637063b8a0b7a2b5b1a571a58675b275a1758765b3a26572a372a1726072b05272a032707120b3a7b0a7a2b572b5a0b571a5ba75b275a1b0) = box30328_30_gram493_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x7685867587638732763265b063707260873076306520321063b882b680b6607386536072653232a03170b310531063b853b7b1a5a1758673a372317271b0b3a072a032a0637063b8a0b7a2b5b1a571a58675b275a1758765b3a26572a372a1726072b05272a032707120b3a7b0a7a2b572b5a0b571a5ba75b275a1b0 box30328_30_gram493_run0_eq (box30328_30_gram493_run32_eq)

def box30328_30_gram493 : Tree 12 := .close 62 0x7685867587638732763265b063707260873076306520321063b882b680b6607386536072653232a03170b310531063b853b7b1a5a1758673a372317271b0b3a072a032a0637063b8a0b7a2b5b1a571a58675b275a1758765b3a26572a372a1726072b05272a032707120b3a7b0a7a2b572b5a0b571a5ba75b275a1b0
private theorem box30328_30_gram493_checked : box30328_30_gram493.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram491_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram493_run (by decide +kernel)

def box30328_30_gram491 : Tree 12 := .split 13 0xb2a072a0a0b5b0a5b052b2a0a0b5b052b2a0a0b5b0a5b0522150 5 7 (-140103213958555) box30328_30_gram492 box30328_30_gram493
private theorem box30328_30_gram491_checked : box30328_30_gram491.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram487_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram491_run box30328_30_gram491_left_eq box30328_30_gram491_right_eq box30328_30_gram492_checked box30328_30_gram493_checked

def box30328_30_gram487 : Tree 12 := .split 4 0xa073637232707230 0 5 (153377337276481) box30328_30_gram488 box30328_30_gram491
private theorem box30328_30_gram487_checked : box30328_30_gram487.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram481_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram487_run box30328_30_gram487_left_eq box30328_30_gram487_right_eq box30328_30_gram488_checked box30328_30_gram491_checked

def box30328_30_gram481 : Tree 12 := .split 7 0x72b572a0b2a6a0b5a672b052ba75 0 7 (108467895340888) box30328_30_gram482 box30328_30_gram487
theorem box30328_30_gram481_checked : box30328_30_gram481.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram465_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram481_run box30328_30_gram481_left_eq box30328_30_gram481_right_eq box30328_30_gram482_checked box30328_30_gram487_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
