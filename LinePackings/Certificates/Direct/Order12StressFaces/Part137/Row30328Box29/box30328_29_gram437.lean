module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

/-! # Gram checks for row 30328 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_29_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram421_right.bind (run row30328Orientation.signs 4 0x72a065a7a0b5ba75))).map Grid.toRows)
private def box30328_29_gram437_run0 : Option (Grid 12) := box30328_29_gram437_run0Rows.map Grid.ofRows
private theorem box30328_29_gram437_run0_eq : (box30328_29_gram421_right.bind (run row30328Orientation.signs 4 0x72a065a7a0b5ba75)) = box30328_29_gram437_run0 := by decide +kernel

private theorem box30328_29_gram437_run : box30328_29_gram421_right.bind (run row30328Orientation.signs 4 0x72a065a7a0b5ba75) = box30328_29_gram437_run0 :=
  box30328_29_gram437_run0_eq

private def box30328_29_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram437_run0 0 0 0 7 (108078129635756) false).map Grid.toRows)
private def box30328_29_gram437_left : Option (Grid 12) := box30328_29_gram437_leftRows.map Grid.ofRows
private theorem box30328_29_gram437_left_eq : splitChild? row30328Orientation.signs box30328_29_gram437_run0 0 0 0 7 (108078129635756) false = box30328_29_gram437_left := by decide +kernel

private def box30328_29_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram437_run0 0 0 0 7 (108078129635756) true).map Grid.toRows)
private def box30328_29_gram437_right : Option (Grid 12) := box30328_29_gram437_rightRows.map Grid.ofRows
private theorem box30328_29_gram437_right_eq : splitChild? row30328Orientation.signs box30328_29_gram437_run0 0 0 0 7 (108078129635756) true = box30328_29_gram437_right := by decide +kernel

private def box30328_29_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram437_left.bind (run row30328Orientation.signs 9 0xa0b772b5b052b3a7b2a6a672637272a03270))).map Grid.toRows)
private def box30328_29_gram438_run0 : Option (Grid 12) := box30328_29_gram438_run0Rows.map Grid.ofRows
private theorem box30328_29_gram438_run0_eq : (box30328_29_gram437_left.bind (run row30328Orientation.signs 9 0xa0b772b5b052b3a7b2a6a672637272a03270)) = box30328_29_gram438_run0 := by decide +kernel

private theorem box30328_29_gram438_run : box30328_29_gram437_left.bind (run row30328Orientation.signs 9 0xa0b772b5b052b3a7b2a6a672637272a03270) = box30328_29_gram438_run0 :=
  box30328_29_gram438_run0_eq

private def box30328_29_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram438_run0 0 0 0 5 (153078703905422) false).map Grid.toRows)
private def box30328_29_gram438_left : Option (Grid 12) := box30328_29_gram438_leftRows.map Grid.ofRows
private theorem box30328_29_gram438_left_eq : splitChild? row30328Orientation.signs box30328_29_gram438_run0 0 0 0 5 (153078703905422) false = box30328_29_gram438_left := by decide +kernel

private def box30328_29_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram438_run0 0 0 0 5 (153078703905422) true).map Grid.toRows)
private def box30328_29_gram438_right : Option (Grid 12) := box30328_29_gram438_rightRows.map Grid.ofRows
private theorem box30328_29_gram438_right_eq : splitChild? row30328Orientation.signs box30328_29_gram438_run0 0 0 0 5 (153078703905422) true = box30328_29_gram438_right := by decide +kernel

private def box30328_29_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram438_left.bind (run row30328Orientation.signs 32 0x65737653538265328250321063b853b782b680b680738653657263725372607253a072a032a0b370a37031707120b310531063b853b7a0b7a2b572b5b1a58675b275876565723172b052b3a072a032a0a370b210a0b7b0a771a5b052a051a12071203120a0b7b2a6a672b05272a02150))).map Grid.toRows)
private def box30328_29_gram439_run0 : Option (Grid 12) := box30328_29_gram439_run0Rows.map Grid.ofRows
private theorem box30328_29_gram439_run0_eq : (box30328_29_gram438_left.bind (run row30328Orientation.signs 32 0x65737653538265328250321063b853b782b680b680738653657263725372607253a072a032a0b370a37031707120b310531063b853b7a0b7a2b572b5b1a58675b275876565723172b052b3a072a032a0a370b210a0b7b0a771a5b052a051a12071203120a0b7b2a6a672b05272a02150)) = box30328_29_gram439_run0 := by decide +kernel

private def box30328_29_gram439_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram439_run0.bind (run row30328Orientation.signs 24 0x65737653538265328250321063b853b782b680b680738653657263725372607253a072a032a0b370a37031707120b310))).map Grid.toRows)
private def box30328_29_gram439_run32 : Option (Grid 12) := box30328_29_gram439_run32Rows.map Grid.ofRows
private theorem box30328_29_gram439_run32_eq : (box30328_29_gram439_run0.bind (run row30328Orientation.signs 24 0x65737653538265328250321063b853b782b680b680738653657263725372607253a072a032a0b370a37031707120b310)) = box30328_29_gram439_run32 := by decide +kernel

private theorem box30328_29_gram439_run : box30328_29_gram438_left.bind (run row30328Orientation.signs 56 0x65737653538265328250321063b853b782b680b680738653657263725372607253a072a032a0b370a37031707120b310531063b853b7a0b7a2b572b5b1a58675b275876565723172b052b3a072a032a0a370b210a0b7b0a771a5b052a051a12071203120a0b7b2a6a672b05272a02150) = box30328_29_gram439_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x65737653538265328250321063b853b782b680b680738653657263725372607253a072a032a0b370a37031707120b310531063b853b7a0b7a2b572b5b1a58675b275876565723172b052b3a072a032a0a370b210a0b7b0a771a5b052a051a12071203120a0b7b2a6a672b05272a02150 box30328_29_gram439_run0_eq (box30328_29_gram439_run32_eq)

def box30328_29_gram439 : Tree 12 := .close 56 0x65737653538265328250321063b853b782b680b680738653657263725372607253a072a032a0b370a37031707120b310531063b853b7a0b7a2b572b5b1a58675b275876565723172b052b3a072a032a0a370b210a0b7b0a771a5b052a051a12071203120a0b7b2a6a672b05272a02150
private theorem box30328_29_gram439_checked : box30328_29_gram439.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram438_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram439_run (by decide +kernel)

private def box30328_29_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram438_right.bind (run row30328Orientation.signs 13 0xb2a6a67272b5b052b2a6a672a1b072b5b2a6b0a5a67272a02150))).map Grid.toRows)
private def box30328_29_gram440_run0 : Option (Grid 12) := box30328_29_gram440_run0Rows.map Grid.ofRows
private theorem box30328_29_gram440_run0_eq : (box30328_29_gram438_right.bind (run row30328Orientation.signs 13 0xb2a6a67272b5b052b2a6a672a1b072b5b2a6b0a5a67272a02150)) = box30328_29_gram440_run0 := by decide +kernel

private theorem box30328_29_gram440_run : box30328_29_gram438_right.bind (run row30328Orientation.signs 13 0xb2a6a67272b5b052b2a6a672a1b072b5b2a6b0a5a67272a02150) = box30328_29_gram440_run0 :=
  box30328_29_gram440_run0_eq

private def box30328_29_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram440_run0 0 0 5 7 (-139431499210143) false).map Grid.toRows)
private def box30328_29_gram440_left : Option (Grid 12) := box30328_29_gram440_leftRows.map Grid.ofRows
private theorem box30328_29_gram440_left_eq : splitChild? row30328Orientation.signs box30328_29_gram440_run0 0 0 5 7 (-139431499210143) false = box30328_29_gram440_left := by decide +kernel

private def box30328_29_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram440_run0 0 0 5 7 (-139431499210143) true).map Grid.toRows)
private def box30328_29_gram440_right : Option (Grid 12) := box30328_29_gram440_rightRows.map Grid.ofRows
private theorem box30328_29_gram440_right_eq : splitChild? row30328Orientation.signs box30328_29_gram440_run0 0 0 5 7 (-139431499210143) true = box30328_29_gram440_right := by decide +kernel

private def box30328_29_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram440_left.bind (run row30328Orientation.signs 32 0x876587638653637287327632653282a072a032a063b8a8b7a3b753b782b6807386536572a05172a0b3706370b310531063b853b7b1a58675a175876563a265723172a0726072b052a051a1b071b0b3a0b2a072a0a37032707210a0b7b3a7b0a7a2b572b5b1a571a5b275b052a051a1b0b2a07210a0b7b0a7b1a571a5b052a051a1b0b2a6a0b5b0a5ba75))).map Grid.toRows)
private def box30328_29_gram441_run0 : Option (Grid 12) := box30328_29_gram441_run0Rows.map Grid.ofRows
private theorem box30328_29_gram441_run0_eq : (box30328_29_gram440_left.bind (run row30328Orientation.signs 32 0x876587638653637287327632653282a072a032a063b8a8b7a3b753b782b6807386536572a05172a0b3706370b310531063b853b7b1a58675a175876563a265723172a0726072b052a051a1b071b0b3a0b2a072a0a37032707210a0b7b3a7b0a7a2b572b5b1a571a5b275b052a051a1b0b2a07210a0b7b0a7b1a571a5b052a051a1b0b2a6a0b5b0a5ba75)) = box30328_29_gram441_run0 := by decide +kernel

private def box30328_29_gram441_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram441_run0.bind (run row30328Orientation.signs 32 0x876587638653637287327632653282a072a032a063b8a8b7a3b753b782b6807386536572a05172a0b3706370b310531063b853b7b1a58675a175876563a265723172a0726072b052a051))).map Grid.toRows)
private def box30328_29_gram441_run32 : Option (Grid 12) := box30328_29_gram441_run32Rows.map Grid.ofRows
private theorem box30328_29_gram441_run32_eq : (box30328_29_gram441_run0.bind (run row30328Orientation.signs 32 0x876587638653637287327632653282a072a032a063b8a8b7a3b753b782b6807386536572a05172a0b3706370b310531063b853b7b1a58675a175876563a265723172a0726072b052a051)) = box30328_29_gram441_run32 := by decide +kernel

private def box30328_29_gram441_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram441_run32.bind (run row30328Orientation.signs 5 0x87658763865363728732))).map Grid.toRows)
private def box30328_29_gram441_run64 : Option (Grid 12) := box30328_29_gram441_run64Rows.map Grid.ofRows
private theorem box30328_29_gram441_run64_eq : (box30328_29_gram441_run32.bind (run row30328Orientation.signs 5 0x87658763865363728732)) = box30328_29_gram441_run64 := by decide +kernel

private theorem box30328_29_gram441_run : box30328_29_gram440_left.bind (run row30328Orientation.signs 69 0x876587638653637287327632653282a072a032a063b8a8b7a3b753b782b6807386536572a05172a0b3706370b310531063b853b7b1a58675a175876563a265723172a0726072b052a051a1b071b0b3a0b2a072a0a37032707210a0b7b3a7b0a7a2b572b5b1a571a5b275b052a051a1b0b2a07210a0b7b0a7b1a571a5b052a051a1b0b2a6a0b5b0a5ba75) = box30328_29_gram441_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0x876587638653637287327632653282a072a032a063b8a8b7a3b753b782b6807386536572a05172a0b3706370b310531063b853b7b1a58675a175876563a265723172a0726072b052a051a1b071b0b3a0b2a072a0a37032707210a0b7b3a7b0a7a2b572b5b1a571a5b275b052a051a1b0b2a07210a0b7b0a7b1a571a5b052a051a1b0b2a6a0b5b0a5ba75 box30328_29_gram441_run0_eq (run_from_eq row30328Orientation.signs 32 5 0x876587638653637287327632653282a072a032a063b8a8b7a3b753b782b6807386536572a05172a0b3706370b310531063b853b7b1a58675a175876563a265723172a0726072b052a051 box30328_29_gram441_run32_eq (box30328_29_gram441_run64_eq))

def box30328_29_gram441 : Tree 12 := .close 69 0x876587638653637287327632653282a072a032a063b8a8b7a3b753b782b6807386536572a05172a0b3706370b310531063b853b7b1a58675a175876563a265723172a0726072b052a051a1b071b0b3a0b2a072a0a37032707210a0b7b3a7b0a7a2b572b5b1a571a5b275b052a051a1b0b2a07210a0b7b0a7b1a571a5b052a051a1b0b2a6a0b5b0a5ba75
private theorem box30328_29_gram441_checked : box30328_29_gram441.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram440_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram441_run (by decide +kernel)

private def box30328_29_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram440_right.bind (run row30328Orientation.signs 32 0x807676858675876580736073876363a260a2a372873276326532a6b072a032a0873063b853b7a0b782b680b6a2b58675b275876580736572a3726072b052a051b3a072a032a0a370a120b210a0b7b3a7b0a7a2b572b5b1a5b275a175b052a05172a0a1207120a0b7b2a6a2b572b571a5ba75))).map Grid.toRows)
private def box30328_29_gram442_run0 : Option (Grid 12) := box30328_29_gram442_run0Rows.map Grid.ofRows
private theorem box30328_29_gram442_run0_eq : (box30328_29_gram440_right.bind (run row30328Orientation.signs 32 0x807676858675876580736073876363a260a2a372873276326532a6b072a032a0873063b853b7a0b782b680b6a2b58675b275876580736572a3726072b052a051b3a072a032a0a370a120b210a0b7b3a7b0a7a2b572b5b1a5b275a175b052a05172a0a1207120a0b7b2a6a2b572b571a5ba75)) = box30328_29_gram442_run0 := by decide +kernel

private def box30328_29_gram442_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram442_run0.bind (run row30328Orientation.signs 25 0x807676858675876580736073876363a260a2a372873276326532a6b072a032a0873063b853b7a0b782b680b6a2b58675b275))).map Grid.toRows)
private def box30328_29_gram442_run32 : Option (Grid 12) := box30328_29_gram442_run32Rows.map Grid.ofRows
private theorem box30328_29_gram442_run32_eq : (box30328_29_gram442_run0.bind (run row30328Orientation.signs 25 0x807676858675876580736073876363a260a2a372873276326532a6b072a032a0873063b853b7a0b782b680b6a2b58675b275)) = box30328_29_gram442_run32 := by decide +kernel

private theorem box30328_29_gram442_run : box30328_29_gram440_right.bind (run row30328Orientation.signs 57 0x807676858675876580736073876363a260a2a372873276326532a6b072a032a0873063b853b7a0b782b680b6a2b58675b275876580736572a3726072b052a051b3a072a032a0a370a120b210a0b7b3a7b0a7a2b572b5b1a5b275a175b052a05172a0a1207120a0b7b2a6a2b572b571a5ba75) = box30328_29_gram442_run32 :=
  run_from_eq row30328Orientation.signs 32 25 0x807676858675876580736073876363a260a2a372873276326532a6b072a032a0873063b853b7a0b782b680b6a2b58675b275876580736572a3726072b052a051b3a072a032a0a370a120b210a0b7b3a7b0a7a2b572b5b1a5b275a175b052a05172a0a1207120a0b7b2a6a2b572b571a5ba75 box30328_29_gram442_run0_eq (box30328_29_gram442_run32_eq)

def box30328_29_gram442 : Tree 12 := .close 57 0x807676858675876580736073876363a260a2a372873276326532a6b072a032a0873063b853b7a0b782b680b6a2b58675b275876580736572a3726072b052a051b3a072a032a0a370a120b210a0b7b3a7b0a7a2b572b5b1a5b275a175b052a05172a0a1207120a0b7b2a6a2b572b571a5ba75
private theorem box30328_29_gram442_checked : box30328_29_gram442.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram440_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram442_run (by decide +kernel)

def box30328_29_gram440 : Tree 12 := .split 13 0xb2a6a67272b5b052b2a6a672a1b072b5b2a6b0a5a67272a02150 5 7 (-139431499210143) box30328_29_gram441 box30328_29_gram442
private theorem box30328_29_gram440_checked : box30328_29_gram440.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram438_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram440_run box30328_29_gram440_left_eq box30328_29_gram440_right_eq box30328_29_gram441_checked box30328_29_gram442_checked

def box30328_29_gram438 : Tree 12 := .split 9 0xa0b772b5b052b3a7b2a6a672637272a03270 0 5 (153078703905422) box30328_29_gram439 box30328_29_gram440
private theorem box30328_29_gram438_checked : box30328_29_gram438.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram437_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram438_run box30328_29_gram438_left_eq box30328_29_gram438_right_eq box30328_29_gram439_checked box30328_29_gram440_checked

private def box30328_29_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram437_right.bind (run row30328Orientation.signs 5 0xb2a6a073637232707230))).map Grid.toRows)
private def box30328_29_gram443_run0 : Option (Grid 12) := box30328_29_gram443_run0Rows.map Grid.ofRows
private theorem box30328_29_gram443_run0_eq : (box30328_29_gram437_right.bind (run row30328Orientation.signs 5 0xb2a6a073637232707230)) = box30328_29_gram443_run0 := by decide +kernel

private theorem box30328_29_gram443_run : box30328_29_gram437_right.bind (run row30328Orientation.signs 5 0xb2a6a073637232707230) = box30328_29_gram443_run0 :=
  box30328_29_gram443_run0_eq

private def box30328_29_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram443_run0 0 0 0 5 (153078703905422) false).map Grid.toRows)
private def box30328_29_gram443_left : Option (Grid 12) := box30328_29_gram443_leftRows.map Grid.ofRows
private theorem box30328_29_gram443_left_eq : splitChild? row30328Orientation.signs box30328_29_gram443_run0 0 0 0 5 (153078703905422) false = box30328_29_gram443_left := by decide +kernel

private def box30328_29_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram443_run0 0 0 0 5 (153078703905422) true).map Grid.toRows)
private def box30328_29_gram443_right : Option (Grid 12) := box30328_29_gram443_rightRows.map Grid.ofRows
private theorem box30328_29_gram443_right_eq : splitChild? row30328Orientation.signs box30328_29_gram443_run0 0 0 0 5 (153078703905422) true = box30328_29_gram443_right := by decide +kernel

private def box30328_29_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram443_left.bind (run row30328Orientation.signs 12 0xa17272a0a0b7b052b2a6a67272a071203120a0b7b0522150))).map Grid.toRows)
private def box30328_29_gram444_run0 : Option (Grid 12) := box30328_29_gram444_run0Rows.map Grid.ofRows
private theorem box30328_29_gram444_run0_eq : (box30328_29_gram443_left.bind (run row30328Orientation.signs 12 0xa17272a0a0b7b052b2a6a67272a071203120a0b7b0522150)) = box30328_29_gram444_run0 := by decide +kernel

private theorem box30328_29_gram444_run : box30328_29_gram443_left.bind (run row30328Orientation.signs 12 0xa17272a0a0b7b052b2a6a67272a071203120a0b7b0522150) = box30328_29_gram444_run0 :=
  box30328_29_gram444_run0_eq

private def box30328_29_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram444_run0 0 0 5 7 (-139431499210143) false).map Grid.toRows)
private def box30328_29_gram444_left : Option (Grid 12) := box30328_29_gram444_leftRows.map Grid.ofRows
private theorem box30328_29_gram444_left_eq : splitChild? row30328Orientation.signs box30328_29_gram444_run0 0 0 5 7 (-139431499210143) false = box30328_29_gram444_left := by decide +kernel

private def box30328_29_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram444_run0 0 0 5 7 (-139431499210143) true).map Grid.toRows)
private def box30328_29_gram444_right : Option (Grid 12) := box30328_29_gram444_rightRows.map Grid.ofRows
private theorem box30328_29_gram444_right_eq : splitChild? row30328Orientation.signs box30328_29_gram444_run0 0 0 5 7 (-139431499210143) true = box30328_29_gram444_right := by decide +kernel

private def box30328_29_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram444_left.bind (run row30328Orientation.signs 32 0x765353826532321063b853b782b686538253657282a072a032a0b370637031708230b310531063b8a8b7a3b753b7a2b5b1a58675b2758073a85387536572a3723172b3a072a032a05310a3b753b7a0b7b0a7a2b572b571a5b275a17531726072b052a051a1b071b0b3a0b2a072a032a0a370a0b772b571a5b052a051a1b0b2a0a0b7b3a7b0a7ba75))).map Grid.toRows)
private def box30328_29_gram445_run0 : Option (Grid 12) := box30328_29_gram445_run0Rows.map Grid.ofRows
private theorem box30328_29_gram445_run0_eq : (box30328_29_gram444_left.bind (run row30328Orientation.signs 32 0x765353826532321063b853b782b686538253657282a072a032a0b370637031708230b310531063b8a8b7a3b753b7a2b5b1a58675b2758073a85387536572a3723172b3a072a032a05310a3b753b7a0b7b0a7a2b572b571a5b275a17531726072b052a051a1b071b0b3a0b2a072a032a0a370a0b772b571a5b052a051a1b0b2a0a0b7b3a7b0a7ba75)) = box30328_29_gram445_run0 := by decide +kernel

private def box30328_29_gram445_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram445_run0.bind (run row30328Orientation.signs 32 0x765353826532321063b853b782b686538253657282a072a032a0b370637031708230b310531063b8a8b7a3b753b7a2b5b1a58675b2758073a85387536572a3723172b3a072a032a0))).map Grid.toRows)
private def box30328_29_gram445_run32 : Option (Grid 12) := box30328_29_gram445_run32Rows.map Grid.ofRows
private theorem box30328_29_gram445_run32_eq : (box30328_29_gram445_run0.bind (run row30328Orientation.signs 32 0x765353826532321063b853b782b686538253657282a072a032a0b370637031708230b310531063b8a8b7a3b753b7a2b5b1a58675b2758073a85387536572a3723172b3a072a032a0)) = box30328_29_gram445_run32 := by decide +kernel

private def box30328_29_gram445_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram445_run32.bind (run row30328Orientation.signs 4 0x7653538265323210))).map Grid.toRows)
private def box30328_29_gram445_run64 : Option (Grid 12) := box30328_29_gram445_run64Rows.map Grid.ofRows
private theorem box30328_29_gram445_run64_eq : (box30328_29_gram445_run32.bind (run row30328Orientation.signs 4 0x7653538265323210)) = box30328_29_gram445_run64 := by decide +kernel

private theorem box30328_29_gram445_run : box30328_29_gram444_left.bind (run row30328Orientation.signs 68 0x765353826532321063b853b782b686538253657282a072a032a0b370637031708230b310531063b8a8b7a3b753b7a2b5b1a58675b2758073a85387536572a3723172b3a072a032a05310a3b753b7a0b7b0a7a2b572b571a5b275a17531726072b052a051a1b071b0b3a0b2a072a032a0a370a0b772b571a5b052a051a1b0b2a0a0b7b3a7b0a7ba75) = box30328_29_gram445_run64 :=
  run_from_eq row30328Orientation.signs 32 36 0x765353826532321063b853b782b686538253657282a072a032a0b370637031708230b310531063b8a8b7a3b753b7a2b5b1a58675b2758073a85387536572a3723172b3a072a032a05310a3b753b7a0b7b0a7a2b572b571a5b275a17531726072b052a051a1b071b0b3a0b2a072a032a0a370a0b772b571a5b052a051a1b0b2a0a0b7b3a7b0a7ba75 box30328_29_gram445_run0_eq (run_from_eq row30328Orientation.signs 32 4 0x765353826532321063b853b782b686538253657282a072a032a0b370637031708230b310531063b8a8b7a3b753b7a2b5b1a58675b2758073a85387536572a3723172b3a072a032a0 box30328_29_gram445_run32_eq (box30328_29_gram445_run64_eq))

def box30328_29_gram445 : Tree 12 := .close 68 0x765353826532321063b853b782b686538253657282a072a032a0b370637031708230b310531063b8a8b7a3b753b7a2b5b1a58675b2758073a85387536572a3723172b3a072a032a05310a3b753b7a0b7b0a7a2b572b571a5b275a17531726072b052a051a1b071b0b3a0b2a072a032a0a370a0b772b571a5b052a051a1b0b2a0a0b7b3a7b0a7ba75
private theorem box30328_29_gram445_checked : box30328_29_gram445.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram444_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram445_run (by decide +kernel)

private def box30328_29_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram444_right.bind (run row30328Orientation.signs 32 0x76535382653232a0531063b8a3b731b782b686538253657271b0b3a053a082a072a032a0a37063708230531063b853b7a0b7a2b5b1a586758073657231726072b052a051a1b0b3a072a032a0a370b210a8b7a0b7b3a7b0a787b5a2b571a5ba75))).map Grid.toRows)
private def box30328_29_gram446_run0 : Option (Grid 12) := box30328_29_gram446_run0Rows.map Grid.ofRows
private theorem box30328_29_gram446_run0_eq : (box30328_29_gram444_right.bind (run row30328Orientation.signs 32 0x76535382653232a0531063b8a3b731b782b686538253657271b0b3a053a082a072a032a0a37063708230531063b853b7a0b7a2b5b1a586758073657231726072b052a051a1b0b3a072a032a0a370b210a8b7a0b7b3a7b0a787b5a2b571a5ba75)) = box30328_29_gram446_run0 := by decide +kernel

private def box30328_29_gram446_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram446_run0.bind (run row30328Orientation.signs 16 0x76535382653232a0531063b8a3b731b782b686538253657271b0b3a053a082a0))).map Grid.toRows)
private def box30328_29_gram446_run32 : Option (Grid 12) := box30328_29_gram446_run32Rows.map Grid.ofRows
private theorem box30328_29_gram446_run32_eq : (box30328_29_gram446_run0.bind (run row30328Orientation.signs 16 0x76535382653232a0531063b8a3b731b782b686538253657271b0b3a053a082a0)) = box30328_29_gram446_run32 := by decide +kernel

private theorem box30328_29_gram446_run : box30328_29_gram444_right.bind (run row30328Orientation.signs 48 0x76535382653232a0531063b8a3b731b782b686538253657271b0b3a053a082a072a032a0a37063708230531063b853b7a0b7a2b5b1a586758073657231726072b052a051a1b0b3a072a032a0a370b210a8b7a0b7b3a7b0a787b5a2b571a5ba75) = box30328_29_gram446_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x76535382653232a0531063b8a3b731b782b686538253657271b0b3a053a082a072a032a0a37063708230531063b853b7a0b7a2b5b1a586758073657231726072b052a051a1b0b3a072a032a0a370b210a8b7a0b7b3a7b0a787b5a2b571a5ba75 box30328_29_gram446_run0_eq (box30328_29_gram446_run32_eq)

def box30328_29_gram446 : Tree 12 := .close 48 0x76535382653232a0531063b8a3b731b782b686538253657271b0b3a053a082a072a032a0a37063708230531063b853b7a0b7a2b5b1a586758073657231726072b052a051a1b0b3a072a032a0a370b210a8b7a0b7b3a7b0a787b5a2b571a5ba75
private theorem box30328_29_gram446_checked : box30328_29_gram446.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram444_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram446_run (by decide +kernel)

def box30328_29_gram444 : Tree 12 := .split 12 0xa17272a0a0b7b052b2a6a67272a071203120a0b7b0522150 5 7 (-139431499210143) box30328_29_gram445 box30328_29_gram446
private theorem box30328_29_gram444_checked : box30328_29_gram444.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram443_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram444_run box30328_29_gram444_left_eq box30328_29_gram444_right_eq box30328_29_gram445_checked box30328_29_gram446_checked

private def box30328_29_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram443_right.bind (run row30328Orientation.signs 14 0xb052b2a0a0b5b052b2a072a0a0b5b0a5b052b2a0a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_29_gram447_run0 : Option (Grid 12) := box30328_29_gram447_run0Rows.map Grid.ofRows
private theorem box30328_29_gram447_run0_eq : (box30328_29_gram443_right.bind (run row30328Orientation.signs 14 0xb052b2a0a0b5b052b2a072a0a0b5b0a5b052b2a0a0b5b0a5b0522150)) = box30328_29_gram447_run0 := by decide +kernel

private theorem box30328_29_gram447_run : box30328_29_gram443_right.bind (run row30328Orientation.signs 14 0xb052b2a0a0b5b052b2a072a0a0b5b0a5b052b2a0a0b5b0a5b0522150) = box30328_29_gram447_run0 :=
  box30328_29_gram447_run0_eq

private def box30328_29_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram447_run0 0 0 5 7 (-139431499210143) false).map Grid.toRows)
private def box30328_29_gram447_left : Option (Grid 12) := box30328_29_gram447_leftRows.map Grid.ofRows
private theorem box30328_29_gram447_left_eq : splitChild? row30328Orientation.signs box30328_29_gram447_run0 0 0 5 7 (-139431499210143) false = box30328_29_gram447_left := by decide +kernel

private def box30328_29_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram447_run0 0 0 5 7 (-139431499210143) true).map Grid.toRows)
private def box30328_29_gram447_right : Option (Grid 12) := box30328_29_gram447_rightRows.map Grid.ofRows
private theorem box30328_29_gram447_right_eq : splitChild? row30328Orientation.signs box30328_29_gram447_run0 0 0 5 7 (-139431499210143) true = box30328_29_gram447_right := by decide +kernel

private def box30328_29_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram447_left.bind (run row30328Orientation.signs 32 0x70867685867587656583708365738073607353828672805287326532873063b882b687658653825380526532b3a063b882b6867382738753a3726370b3105310321063b8b0526052b3a0b2a03170b1a586756572a3723172a1b071b072a032a0a370a2b572b5a0b5b1a571a5b052a1b0b2a0b3a7a2b5a0b5b0a5ba75))).map Grid.toRows)
private def box30328_29_gram448_run0 : Option (Grid 12) := box30328_29_gram448_run0Rows.map Grid.ofRows
private theorem box30328_29_gram448_run0_eq : (box30328_29_gram447_left.bind (run row30328Orientation.signs 32 0x70867685867587656583708365738073607353828672805287326532873063b882b687658653825380526532b3a063b882b6867382738753a3726370b3105310321063b8b0526052b3a0b2a03170b1a586756572a3723172a1b071b072a032a0a370a2b572b5a0b5b1a571a5b052a1b0b2a0b3a7a2b5a0b5b0a5ba75)) = box30328_29_gram448_run0 := by decide +kernel

private def box30328_29_gram448_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram448_run0.bind (run row30328Orientation.signs 30 0x70867685867587656583708365738073607353828672805287326532873063b882b687658653825380526532b3a063b882b6867382738753a3726370))).map Grid.toRows)
private def box30328_29_gram448_run32 : Option (Grid 12) := box30328_29_gram448_run32Rows.map Grid.ofRows
private theorem box30328_29_gram448_run32_eq : (box30328_29_gram448_run0.bind (run row30328Orientation.signs 30 0x70867685867587656583708365738073607353828672805287326532873063b882b687658653825380526532b3a063b882b6867382738753a3726370)) = box30328_29_gram448_run32 := by decide +kernel

private theorem box30328_29_gram448_run : box30328_29_gram447_left.bind (run row30328Orientation.signs 62 0x70867685867587656583708365738073607353828672805287326532873063b882b687658653825380526532b3a063b882b6867382738753a3726370b3105310321063b8b0526052b3a0b2a03170b1a586756572a3723172a1b071b072a032a0a370a2b572b5a0b5b1a571a5b052a1b0b2a0b3a7a2b5a0b5b0a5ba75) = box30328_29_gram448_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x70867685867587656583708365738073607353828672805287326532873063b882b687658653825380526532b3a063b882b6867382738753a3726370b3105310321063b8b0526052b3a0b2a03170b1a586756572a3723172a1b071b072a032a0a370a2b572b5a0b5b1a571a5b052a1b0b2a0b3a7a2b5a0b5b0a5ba75 box30328_29_gram448_run0_eq (box30328_29_gram448_run32_eq)

def box30328_29_gram448 : Tree 12 := .close 62 0x70867685867587656583708365738073607353828672805287326532873063b882b687658653825380526532b3a063b882b6867382738753a3726370b3105310321063b8b0526052b3a0b2a03170b1a586756572a3723172a1b071b072a032a0a370a2b572b5a0b5b1a571a5b052a1b0b2a0b3a7a2b5a0b5b0a5ba75
private theorem box30328_29_gram448_checked : box30328_29_gram448.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram447_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram448_run (by decide +kernel)

private def box30328_29_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram447_right.bind (run row30328Orientation.signs 32 0x207676857285867560737263605287327632653265b087305310321063b882b660738653b0528052653282a032a063703170b310531063b8a8b753b7a0b782b6a2b5b1a571a58675b275a17580736572a37231726072b05271b0b3a072a032a07120a0b7a2b572b5b1a571a5b27587656572a372b052a1b072a03270b3a7b2a7b0a7a2b572b5a0b5b1a5ba75a1b0))).map Grid.toRows)
private def box30328_29_gram449_run0 : Option (Grid 12) := box30328_29_gram449_run0Rows.map Grid.ofRows
private theorem box30328_29_gram449_run0_eq : (box30328_29_gram447_right.bind (run row30328Orientation.signs 32 0x207676857285867560737263605287327632653265b087305310321063b882b660738653b0528052653282a032a063703170b310531063b8a8b753b7a0b782b6a2b5b1a571a58675b275a17580736572a37231726072b05271b0b3a072a032a07120a0b7a2b572b5b1a571a5b27587656572a372b052a1b072a03270b3a7b2a7b0a7a2b572b5a0b5b1a5ba75a1b0)) = box30328_29_gram449_run0 := by decide +kernel

private def box30328_29_gram449_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram449_run0.bind (run row30328Orientation.signs 32 0x207676857285867560737263605287327632653265b087305310321063b882b660738653b0528052653282a032a063703170b310531063b8a8b753b7a0b782b6a2b5b1a571a58675b275a1758073))).map Grid.toRows)
private def box30328_29_gram449_run32 : Option (Grid 12) := box30328_29_gram449_run32Rows.map Grid.ofRows
private theorem box30328_29_gram449_run32_eq : (box30328_29_gram449_run0.bind (run row30328Orientation.signs 32 0x207676857285867560737263605287327632653265b087305310321063b882b660738653b0528052653282a032a063703170b310531063b8a8b753b7a0b782b6a2b5b1a571a58675b275a1758073)) = box30328_29_gram449_run32 := by decide +kernel

private def box30328_29_gram449_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram449_run32.bind (run row30328Orientation.signs 7 0x2076768572858675607372636052))).map Grid.toRows)
private def box30328_29_gram449_run64 : Option (Grid 12) := box30328_29_gram449_run64Rows.map Grid.ofRows
private theorem box30328_29_gram449_run64_eq : (box30328_29_gram449_run32.bind (run row30328Orientation.signs 7 0x2076768572858675607372636052)) = box30328_29_gram449_run64 := by decide +kernel

private theorem box30328_29_gram449_run : box30328_29_gram447_right.bind (run row30328Orientation.signs 71 0x207676857285867560737263605287327632653265b087305310321063b882b660738653b0528052653282a032a063703170b310531063b8a8b753b7a0b782b6a2b5b1a571a58675b275a17580736572a37231726072b05271b0b3a072a032a07120a0b7a2b572b5b1a571a5b27587656572a372b052a1b072a03270b3a7b2a7b0a7a2b572b5a0b5b1a5ba75a1b0) = box30328_29_gram449_run64 :=
  run_from_eq row30328Orientation.signs 32 39 0x207676857285867560737263605287327632653265b087305310321063b882b660738653b0528052653282a032a063703170b310531063b8a8b753b7a0b782b6a2b5b1a571a58675b275a17580736572a37231726072b05271b0b3a072a032a07120a0b7a2b572b5b1a571a5b27587656572a372b052a1b072a03270b3a7b2a7b0a7a2b572b5a0b5b1a5ba75a1b0 box30328_29_gram449_run0_eq (run_from_eq row30328Orientation.signs 32 7 0x207676857285867560737263605287327632653265b087305310321063b882b660738653b0528052653282a032a063703170b310531063b8a8b753b7a0b782b6a2b5b1a571a58675b275a1758073 box30328_29_gram449_run32_eq (box30328_29_gram449_run64_eq))

def box30328_29_gram449 : Tree 12 := .close 71 0x207676857285867560737263605287327632653265b087305310321063b882b660738653b0528052653282a032a063703170b310531063b8a8b753b7a0b782b6a2b5b1a571a58675b275a17580736572a37231726072b05271b0b3a072a032a07120a0b7a2b572b5b1a571a5b27587656572a372b052a1b072a03270b3a7b2a7b0a7a2b572b5a0b5b1a5ba75a1b0
private theorem box30328_29_gram449_checked : box30328_29_gram449.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram447_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram449_run (by decide +kernel)

def box30328_29_gram447 : Tree 12 := .split 14 0xb052b2a0a0b5b052b2a072a0a0b5b0a5b052b2a0a0b5b0a5b0522150 5 7 (-139431499210143) box30328_29_gram448 box30328_29_gram449
private theorem box30328_29_gram447_checked : box30328_29_gram447.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram443_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram447_run box30328_29_gram447_left_eq box30328_29_gram447_right_eq box30328_29_gram448_checked box30328_29_gram449_checked

def box30328_29_gram443 : Tree 12 := .split 5 0xb2a6a073637232707230 0 5 (153078703905422) box30328_29_gram444 box30328_29_gram447
private theorem box30328_29_gram443_checked : box30328_29_gram443.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram437_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram443_run box30328_29_gram443_left_eq box30328_29_gram443_right_eq box30328_29_gram444_checked box30328_29_gram447_checked

def box30328_29_gram437 : Tree 12 := .split 4 0x72a065a7a0b5ba75 0 7 (108078129635756) box30328_29_gram438 box30328_29_gram443
theorem box30328_29_gram437_checked : box30328_29_gram437.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram421_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram437_run box30328_29_gram437_left_eq box30328_29_gram437_right_eq box30328_29_gram438_checked box30328_29_gram443_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
