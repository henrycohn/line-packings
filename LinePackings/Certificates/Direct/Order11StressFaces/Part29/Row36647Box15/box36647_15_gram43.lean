module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

/-! # Gram checks for row 36647 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram31_right.bind (run row36647Orientation.signs 6 0x86a443a8a465a452a2654265))).map Grid.toRows)
private def box36647_15_gram43_run0 : Option (Grid 11) := box36647_15_gram43_run0Rows.map Grid.ofRows
private theorem box36647_15_gram43_run0_eq : (box36647_15_gram31_right.bind (run row36647Orientation.signs 6 0x86a443a8a465a452a2654265)) = box36647_15_gram43_run0 := by decide +kernel

private theorem box36647_15_gram43_run : box36647_15_gram31_right.bind (run row36647Orientation.signs 6 0x86a443a8a465a452a2654265) = box36647_15_gram43_run0 :=
  box36647_15_gram43_run0_eq

private def box36647_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram43_run0 0 0 4 5 (16915968338578) false).map Grid.toRows)
private def box36647_15_gram43_left : Option (Grid 11) := box36647_15_gram43_leftRows.map Grid.ofRows
private theorem box36647_15_gram43_left_eq : splitChild? row36647Orientation.signs box36647_15_gram43_run0 0 0 4 5 (16915968338578) false = box36647_15_gram43_left := by decide +kernel

private def box36647_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram43_run0 0 0 4 5 (16915968338578) true).map Grid.toRows)
private def box36647_15_gram43_right : Option (Grid 11) := box36647_15_gram43_rightRows.map Grid.ofRows
private theorem box36647_15_gram43_right_eq : splitChild? row36647Orientation.signs box36647_15_gram43_run0 0 0 4 5 (16915968338578) true = box36647_15_gram43_right := by decide +kernel

private def box36647_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram43_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a686543270704185a6749595649154715460527451405195415041))).map Grid.toRows)
private def box36647_15_gram44_run0 : Option (Grid 11) := box36647_15_gram44_run0Rows.map Grid.ofRows
private theorem box36647_15_gram44_run0_eq : (box36647_15_gram43_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a686543270704185a6749595649154715460527451405195415041)) = box36647_15_gram44_run0 := by decide +kernel

private def box36647_15_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram44_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a686543270704185a67495))).map Grid.toRows)
private def box36647_15_gram44_run8 : Option (Grid 11) := box36647_15_gram44_run8Rows.map Grid.ofRows
private theorem box36647_15_gram44_run8_eq : (box36647_15_gram44_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a686543270704185a67495)) = box36647_15_gram44_run8 := by decide +kernel

private def box36647_15_gram44_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram44_run8.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a68654))).map Grid.toRows)
private def box36647_15_gram44_run16 : Option (Grid 11) := box36647_15_gram44_run16Rows.map Grid.ofRows
private theorem box36647_15_gram44_run16_eq : (box36647_15_gram44_run8.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a68654)) = box36647_15_gram44_run16 := by decide +kernel

private theorem box36647_15_gram44_run : box36647_15_gram43_left.bind (run row36647Orientation.signs 24 0x85a6865485a6865485a6865485a6865485a6865485a686543270704185a6749595649154715460527451405195415041) = box36647_15_gram44_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x85a6865485a6865485a6865485a6865485a6865485a686543270704185a6749595649154715460527451405195415041 box36647_15_gram44_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x85a6865485a6865485a6865485a6865485a6865485a686543270704185a67495 box36647_15_gram44_run8_eq (box36647_15_gram44_run16_eq))

private def box36647_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram44_run16 0 0 4 6 (-188816934543098) false).map Grid.toRows)
private def box36647_15_gram44_left : Option (Grid 11) := box36647_15_gram44_leftRows.map Grid.ofRows
private theorem box36647_15_gram44_left_eq : splitChild? row36647Orientation.signs box36647_15_gram44_run16 0 0 4 6 (-188816934543098) false = box36647_15_gram44_left := by decide +kernel

private def box36647_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram44_run16 0 0 4 6 (-188816934543098) true).map Grid.toRows)
private def box36647_15_gram44_right : Option (Grid 11) := box36647_15_gram44_rightRows.map Grid.ofRows
private theorem box36647_15_gram44_right_eq : splitChild? row36647Orientation.signs box36647_15_gram44_run16 0 0 4 6 (-188816934543098) true = box36647_15_gram44_right := by decide +kernel

private def box36647_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram44_left.bind (run row36647Orientation.signs 8 0x53979387879695869385937576949864865476548753745353423270539785a642a6958674959385438598648654708380a9a498539785a6a98695869864875486549382a052905195419041502185a682a68265986485648654925491542154a0614051502185a642a67495a465216586946194956486546154))).map Grid.toRows)
private def box36647_15_gram45_run0 : Option (Grid 11) := box36647_15_gram45_run0Rows.map Grid.ofRows
private theorem box36647_15_gram45_run0_eq : (box36647_15_gram44_left.bind (run row36647Orientation.signs 8 0x53979387879695869385937576949864865476548753745353423270539785a642a6958674959385438598648654708380a9a498539785a6a98695869864875486549382a052905195419041502185a682a68265986485648654925491542154a0614051502185a642a67495a465216586946194956486546154)) = box36647_15_gram45_run0 := by decide +kernel

private def box36647_15_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram45_run0.bind (run row36647Orientation.signs 8 0x53979387879695869385937576949864865476548753745353423270539785a642a6958674959385438598648654708380a9a498539785a6a98695869864875486549382a052905195419041502185a682a68265986485648654925491542154a0614051502185a642a6))).map Grid.toRows)
private def box36647_15_gram45_run8 : Option (Grid 11) := box36647_15_gram45_run8Rows.map Grid.ofRows
private theorem box36647_15_gram45_run8_eq : (box36647_15_gram45_run0.bind (run row36647Orientation.signs 8 0x53979387879695869385937576949864865476548753745353423270539785a642a6958674959385438598648654708380a9a498539785a6a98695869864875486549382a052905195419041502185a682a68265986485648654925491542154a0614051502185a642a6)) = box36647_15_gram45_run8 := by decide +kernel

private def box36647_15_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram45_run8.bind (run row36647Orientation.signs 8 0x53979387879695869385937576949864865476548753745353423270539785a642a6958674959385438598648654708380a9a498539785a6a98695869864875486549382a052905195419041502185a682a68265986485648654))).map Grid.toRows)
private def box36647_15_gram45_run16 : Option (Grid 11) := box36647_15_gram45_run16Rows.map Grid.ofRows
private theorem box36647_15_gram45_run16_eq : (box36647_15_gram45_run8.bind (run row36647Orientation.signs 8 0x53979387879695869385937576949864865476548753745353423270539785a642a6958674959385438598648654708380a9a498539785a6a98695869864875486549382a052905195419041502185a682a68265986485648654)) = box36647_15_gram45_run16 := by decide +kernel

private def box36647_15_gram45_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram45_run16.bind (run row36647Orientation.signs 8 0x53979387879695869385937576949864865476548753745353423270539785a642a6958674959385438598648654708380a9a498539785a6a98695869864875486549382a05290519541))).map Grid.toRows)
private def box36647_15_gram45_run24 : Option (Grid 11) := box36647_15_gram45_run24Rows.map Grid.ofRows
private theorem box36647_15_gram45_run24_eq : (box36647_15_gram45_run16.bind (run row36647Orientation.signs 8 0x53979387879695869385937576949864865476548753745353423270539785a642a6958674959385438598648654708380a9a498539785a6a98695869864875486549382a05290519541)) = box36647_15_gram45_run24 := by decide +kernel

private def box36647_15_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram45_run24.bind (run row36647Orientation.signs 8 0x53979387879695869385937576949864865476548753745353423270539785a642a6958674959385438598648654708380a9a498539785a6a986))).map Grid.toRows)
private def box36647_15_gram45_run32 : Option (Grid 11) := box36647_15_gram45_run32Rows.map Grid.ofRows
private theorem box36647_15_gram45_run32_eq : (box36647_15_gram45_run24.bind (run row36647Orientation.signs 8 0x53979387879695869385937576949864865476548753745353423270539785a642a6958674959385438598648654708380a9a498539785a6a986)) = box36647_15_gram45_run32 := by decide +kernel

private def box36647_15_gram45_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram45_run32.bind (run row36647Orientation.signs 8 0x53979387879695869385937576949864865476548753745353423270539785a642a69586749593854385))).map Grid.toRows)
private def box36647_15_gram45_run40 : Option (Grid 11) := box36647_15_gram45_run40Rows.map Grid.ofRows
private theorem box36647_15_gram45_run40_eq : (box36647_15_gram45_run32.bind (run row36647Orientation.signs 8 0x53979387879695869385937576949864865476548753745353423270539785a642a69586749593854385)) = box36647_15_gram45_run40 := by decide +kernel

private def box36647_15_gram45_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram45_run40.bind (run row36647Orientation.signs 8 0x5397938787969586938593757694986486547654875374535342))).map Grid.toRows)
private def box36647_15_gram45_run48 : Option (Grid 11) := box36647_15_gram45_run48Rows.map Grid.ofRows
private theorem box36647_15_gram45_run48_eq : (box36647_15_gram45_run40.bind (run row36647Orientation.signs 8 0x5397938787969586938593757694986486547654875374535342)) = box36647_15_gram45_run48 := by decide +kernel

private def box36647_15_gram45_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram45_run48.bind (run row36647Orientation.signs 5 0x53979387879695869385))).map Grid.toRows)
private def box36647_15_gram45_run56 : Option (Grid 11) := box36647_15_gram45_run56Rows.map Grid.ofRows
private theorem box36647_15_gram45_run56_eq : (box36647_15_gram45_run48.bind (run row36647Orientation.signs 5 0x53979387879695869385)) = box36647_15_gram45_run56 := by decide +kernel

private theorem box36647_15_gram45_run : box36647_15_gram44_left.bind (run row36647Orientation.signs 61 0x53979387879695869385937576949864865476548753745353423270539785a642a6958674959385438598648654708380a9a498539785a6a98695869864875486549382a052905195419041502185a682a68265986485648654925491542154a0614051502185a642a67495a465216586946194956486546154) = box36647_15_gram45_run56 :=
  run_from_eq row36647Orientation.signs 8 53 0x53979387879695869385937576949864865476548753745353423270539785a642a6958674959385438598648654708380a9a498539785a6a98695869864875486549382a052905195419041502185a682a68265986485648654925491542154a0614051502185a642a67495a465216586946194956486546154 box36647_15_gram45_run0_eq (run_from_eq row36647Orientation.signs 8 45 0x53979387879695869385937576949864865476548753745353423270539785a642a6958674959385438598648654708380a9a498539785a6a98695869864875486549382a052905195419041502185a682a68265986485648654925491542154a0614051502185a642a6 box36647_15_gram45_run8_eq (run_from_eq row36647Orientation.signs 8 37 0x53979387879695869385937576949864865476548753745353423270539785a642a6958674959385438598648654708380a9a498539785a6a98695869864875486549382a052905195419041502185a682a68265986485648654 box36647_15_gram45_run16_eq (run_from_eq row36647Orientation.signs 8 29 0x53979387879695869385937576949864865476548753745353423270539785a642a6958674959385438598648654708380a9a498539785a6a98695869864875486549382a05290519541 box36647_15_gram45_run24_eq (run_from_eq row36647Orientation.signs 8 21 0x53979387879695869385937576949864865476548753745353423270539785a642a6958674959385438598648654708380a9a498539785a6a986 box36647_15_gram45_run32_eq (run_from_eq row36647Orientation.signs 8 13 0x53979387879695869385937576949864865476548753745353423270539785a642a69586749593854385 box36647_15_gram45_run40_eq (run_from_eq row36647Orientation.signs 8 5 0x5397938787969586938593757694986486547654875374535342 box36647_15_gram45_run48_eq (box36647_15_gram45_run56_eq)))))))

def box36647_15_gram45 : Tree 11 := .close 61 0x53979387879695869385937576949864865476548753745353423270539785a642a6958674959385438598648654708380a9a498539785a6a98695869864875486549382a052905195419041502185a682a68265986485648654925491542154a0614051502185a642a67495a465216586946194956486546154
private theorem box36647_15_gram45_checked : box36647_15_gram45.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram44_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram45_run (by decide +kernel)

private def box36647_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram44_right.bind (run row36647Orientation.signs 8 0x85a6865485a68654925472549154502185a6749542652165619495648654))).map Grid.toRows)
private def box36647_15_gram46_run0 : Option (Grid 11) := box36647_15_gram46_run0Rows.map Grid.ofRows
private theorem box36647_15_gram46_run0_eq : (box36647_15_gram44_right.bind (run row36647Orientation.signs 8 0x85a6865485a68654925472549154502185a6749542652165619495648654)) = box36647_15_gram46_run0 := by decide +kernel

private def box36647_15_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram46_run0.bind (run row36647Orientation.signs 7 0x85a6865485a68654925472549154))).map Grid.toRows)
private def box36647_15_gram46_run8 : Option (Grid 11) := box36647_15_gram46_run8Rows.map Grid.ofRows
private theorem box36647_15_gram46_run8_eq : (box36647_15_gram46_run0.bind (run row36647Orientation.signs 7 0x85a6865485a68654925472549154)) = box36647_15_gram46_run8 := by decide +kernel

private theorem box36647_15_gram46_run : box36647_15_gram44_right.bind (run row36647Orientation.signs 15 0x85a6865485a68654925472549154502185a6749542652165619495648654) = box36647_15_gram46_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x85a6865485a68654925472549154502185a6749542652165619495648654 box36647_15_gram46_run0_eq (box36647_15_gram46_run8_eq)

private def box36647_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram46_run8 0 0 5 6 (90587810997658) false).map Grid.toRows)
private def box36647_15_gram46_left : Option (Grid 11) := box36647_15_gram46_leftRows.map Grid.ofRows
private theorem box36647_15_gram46_left_eq : splitChild? row36647Orientation.signs box36647_15_gram46_run8 0 0 5 6 (90587810997658) false = box36647_15_gram46_left := by decide +kernel

private def box36647_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram46_run8 0 0 5 6 (90587810997658) true).map Grid.toRows)
private def box36647_15_gram46_right : Option (Grid 11) := box36647_15_gram46_rightRows.map Grid.ofRows
private theorem box36647_15_gram46_right_eq : splitChild? row36647Orientation.signs box36647_15_gram46_run8 0 0 5 6 (90587810997658) true = box36647_15_gram46_right := by decide +kernel

private def box36647_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram46_left.bind (run row36647Orientation.signs 8 0x7254728342738792749243829842874232708230329792a682a6a9868065a984865472547083938287428061502185a682a67495a465a26582654265816521658065819498649564856486546154))).map Grid.toRows)
private def box36647_15_gram47_run0 : Option (Grid 11) := box36647_15_gram47_run0Rows.map Grid.ofRows
private theorem box36647_15_gram47_run0_eq : (box36647_15_gram46_left.bind (run row36647Orientation.signs 8 0x7254728342738792749243829842874232708230329792a682a6a9868065a984865472547083938287428061502185a682a67495a465a26582654265816521658065819498649564856486546154)) = box36647_15_gram47_run0 := by decide +kernel

private def box36647_15_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram47_run0.bind (run row36647Orientation.signs 8 0x7254728342738792749243829842874232708230329792a682a6a9868065a984865472547083938287428061502185a682a67495a465a265826542658165))).map Grid.toRows)
private def box36647_15_gram47_run8 : Option (Grid 11) := box36647_15_gram47_run8Rows.map Grid.ofRows
private theorem box36647_15_gram47_run8_eq : (box36647_15_gram47_run0.bind (run row36647Orientation.signs 8 0x7254728342738792749243829842874232708230329792a682a6a9868065a984865472547083938287428061502185a682a67495a465a265826542658165)) = box36647_15_gram47_run8 := by decide +kernel

private def box36647_15_gram47_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram47_run8.bind (run row36647Orientation.signs 8 0x7254728342738792749243829842874232708230329792a682a6a9868065a9848654725470839382874280615021))).map Grid.toRows)
private def box36647_15_gram47_run16 : Option (Grid 11) := box36647_15_gram47_run16Rows.map Grid.ofRows
private theorem box36647_15_gram47_run16_eq : (box36647_15_gram47_run8.bind (run row36647Orientation.signs 8 0x7254728342738792749243829842874232708230329792a682a6a9868065a9848654725470839382874280615021)) = box36647_15_gram47_run16 := by decide +kernel

private def box36647_15_gram47_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram47_run16.bind (run row36647Orientation.signs 8 0x7254728342738792749243829842874232708230329792a682a6a9868065))).map Grid.toRows)
private def box36647_15_gram47_run24 : Option (Grid 11) := box36647_15_gram47_run24Rows.map Grid.ofRows
private theorem box36647_15_gram47_run24_eq : (box36647_15_gram47_run16.bind (run row36647Orientation.signs 8 0x7254728342738792749243829842874232708230329792a682a6a9868065)) = box36647_15_gram47_run24 := by decide +kernel

private def box36647_15_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram47_run24.bind (run row36647Orientation.signs 7 0x7254728342738792749243829842))).map Grid.toRows)
private def box36647_15_gram47_run32 : Option (Grid 11) := box36647_15_gram47_run32Rows.map Grid.ofRows
private theorem box36647_15_gram47_run32_eq : (box36647_15_gram47_run24.bind (run row36647Orientation.signs 7 0x7254728342738792749243829842)) = box36647_15_gram47_run32 := by decide +kernel

private theorem box36647_15_gram47_run : box36647_15_gram46_left.bind (run row36647Orientation.signs 39 0x7254728342738792749243829842874232708230329792a682a6a9868065a984865472547083938287428061502185a682a67495a465a26582654265816521658065819498649564856486546154) = box36647_15_gram47_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x7254728342738792749243829842874232708230329792a682a6a9868065a984865472547083938287428061502185a682a67495a465a26582654265816521658065819498649564856486546154 box36647_15_gram47_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x7254728342738792749243829842874232708230329792a682a6a9868065a984865472547083938287428061502185a682a67495a465a265826542658165 box36647_15_gram47_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x7254728342738792749243829842874232708230329792a682a6a9868065a9848654725470839382874280615021 box36647_15_gram47_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x7254728342738792749243829842874232708230329792a682a6a9868065 box36647_15_gram47_run24_eq (box36647_15_gram47_run32_eq))))

def box36647_15_gram47 : Tree 11 := .close 39 0x7254728342738792749243829842874232708230329792a682a6a9868065a984865472547083938287428061502185a682a67495a465a26582654265816521658065819498649564856486546154
private theorem box36647_15_gram47_checked : box36647_15_gram47.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram46_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram47_run (by decide +kernel)

private def box36647_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram46_right.bind (run row36647Orientation.signs 8 0x823082a6327486547254807387927492809243829041821085a692a682a6816580658194a98498648654725460524051502185a6a465a265426521656154))).map Grid.toRows)
private def box36647_15_gram48_run0 : Option (Grid 11) := box36647_15_gram48_run0Rows.map Grid.ofRows
private theorem box36647_15_gram48_run0_eq : (box36647_15_gram46_right.bind (run row36647Orientation.signs 8 0x823082a6327486547254807387927492809243829041821085a692a682a6816580658194a98498648654725460524051502185a6a465a265426521656154)) = box36647_15_gram48_run0 := by decide +kernel

private def box36647_15_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram48_run0.bind (run row36647Orientation.signs 8 0x823082a6327486547254807387927492809243829041821085a692a682a6816580658194a9849864865472546052))).map Grid.toRows)
private def box36647_15_gram48_run8 : Option (Grid 11) := box36647_15_gram48_run8Rows.map Grid.ofRows
private theorem box36647_15_gram48_run8_eq : (box36647_15_gram48_run0.bind (run row36647Orientation.signs 8 0x823082a6327486547254807387927492809243829041821085a692a682a6816580658194a9849864865472546052)) = box36647_15_gram48_run8 := by decide +kernel

private def box36647_15_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram48_run8.bind (run row36647Orientation.signs 8 0x823082a6327486547254807387927492809243829041821085a692a682a6))).map Grid.toRows)
private def box36647_15_gram48_run16 : Option (Grid 11) := box36647_15_gram48_run16Rows.map Grid.ofRows
private theorem box36647_15_gram48_run16_eq : (box36647_15_gram48_run8.bind (run row36647Orientation.signs 8 0x823082a6327486547254807387927492809243829041821085a692a682a6)) = box36647_15_gram48_run16 := by decide +kernel

private def box36647_15_gram48_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram48_run16.bind (run row36647Orientation.signs 7 0x823082a632748654725480738792))).map Grid.toRows)
private def box36647_15_gram48_run24 : Option (Grid 11) := box36647_15_gram48_run24Rows.map Grid.ofRows
private theorem box36647_15_gram48_run24_eq : (box36647_15_gram48_run16.bind (run row36647Orientation.signs 7 0x823082a632748654725480738792)) = box36647_15_gram48_run24 := by decide +kernel

private theorem box36647_15_gram48_run : box36647_15_gram46_right.bind (run row36647Orientation.signs 31 0x823082a6327486547254807387927492809243829041821085a692a682a6816580658194a98498648654725460524051502185a6a465a265426521656154) = box36647_15_gram48_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x823082a6327486547254807387927492809243829041821085a692a682a6816580658194a98498648654725460524051502185a6a465a265426521656154 box36647_15_gram48_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x823082a6327486547254807387927492809243829041821085a692a682a6816580658194a9849864865472546052 box36647_15_gram48_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x823082a6327486547254807387927492809243829041821085a692a682a6 box36647_15_gram48_run16_eq (box36647_15_gram48_run24_eq)))

def box36647_15_gram48 : Tree 11 := .close 31 0x823082a6327486547254807387927492809243829041821085a692a682a6816580658194a98498648654725460524051502185a6a465a265426521656154
private theorem box36647_15_gram48_checked : box36647_15_gram48.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram46_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram48_run (by decide +kernel)

def box36647_15_gram46 : Tree 11 := .split 15 0x85a6865485a68654925472549154502185a6749542652165619495648654 5 6 (90587810997658) box36647_15_gram47 box36647_15_gram48
private theorem box36647_15_gram46_checked : box36647_15_gram46.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram44_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram46_run box36647_15_gram46_left_eq box36647_15_gram46_right_eq box36647_15_gram47_checked box36647_15_gram48_checked

def box36647_15_gram44 : Tree 11 := .split 24 0x85a6865485a6865485a6865485a6865485a6865485a686543270704185a6749595649154715460527451405195415041 4 6 (-188816934543098) box36647_15_gram45 box36647_15_gram46
private theorem box36647_15_gram44_checked : box36647_15_gram44.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram43_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram44_run box36647_15_gram44_left_eq box36647_15_gram44_right_eq box36647_15_gram45_checked box36647_15_gram46_checked

private theorem box36647_15_gram49_run : box36647_15_gram43_right.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram43_right :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram43_right

private def box36647_15_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram43_right 0 0 4 6 (-188816934543098) false).map Grid.toRows)
private def box36647_15_gram49_left : Option (Grid 11) := box36647_15_gram49_leftRows.map Grid.ofRows
private theorem box36647_15_gram49_left_eq : splitChild? row36647Orientation.signs box36647_15_gram43_right 0 0 4 6 (-188816934543098) false = box36647_15_gram49_left := by decide +kernel

private def box36647_15_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram43_right 0 0 4 6 (-188816934543098) true).map Grid.toRows)
private def box36647_15_gram49_right : Option (Grid 11) := box36647_15_gram49_rightRows.map Grid.ofRows
private theorem box36647_15_gram49_right_eq : splitChild? row36647Orientation.signs box36647_15_gram43_right 0 0 4 6 (-188816934543098) true = box36647_15_gram49_right := by decide +kernel

private def box36647_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram49_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a685648654925485a6426586949564))).map Grid.toRows)
private def box36647_15_gram50_run0 : Option (Grid 11) := box36647_15_gram50_run0Rows.map Grid.ofRows
private theorem box36647_15_gram50_run0_eq : (box36647_15_gram49_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a685648654925485a6426586949564)) = box36647_15_gram50_run0 := by decide +kernel

private def box36647_15_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram50_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a68654))).map Grid.toRows)
private def box36647_15_gram50_run8 : Option (Grid 11) := box36647_15_gram50_run8Rows.map Grid.ofRows
private theorem box36647_15_gram50_run8_eq : (box36647_15_gram50_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a68654)) = box36647_15_gram50_run8 := by decide +kernel

private theorem box36647_15_gram50_run : box36647_15_gram49_left.bind (run row36647Orientation.signs 16 0x85a6865485a6865485a6865485a6865485a685648654925485a6426586949564) = box36647_15_gram50_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x85a6865485a6865485a6865485a6865485a685648654925485a6426586949564 box36647_15_gram50_run0_eq (box36647_15_gram50_run8_eq)

private def box36647_15_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram50_run8 0 0 5 6 (90587810997658) false).map Grid.toRows)
private def box36647_15_gram50_left : Option (Grid 11) := box36647_15_gram50_leftRows.map Grid.ofRows
private theorem box36647_15_gram50_left_eq : splitChild? row36647Orientation.signs box36647_15_gram50_run8 0 0 5 6 (90587810997658) false = box36647_15_gram50_left := by decide +kernel

private def box36647_15_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram50_run8 0 0 5 6 (90587810997658) true).map Grid.toRows)
private def box36647_15_gram50_right : Option (Grid 11) := box36647_15_gram50_rightRows.map Grid.ofRows
private theorem box36647_15_gram50_right_eq : splitChild? row36647Orientation.signs box36647_15_gram50_run8 0 0 5 6 (90587810997658) true = box36647_15_gram50_right := by decide +kernel

private def box36647_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram50_left.bind (run row36647Orientation.signs 8 0x87428732325174313270823071203120539782a69586438553743274865472547154708387927492809293824382534290418041327085a692a682a6a986a9849864865472549154438270424051502143a8a49885a682a642a6a9867495a465a26542658165216598649564856486546154))).map Grid.toRows)
private def box36647_15_gram51_run0 : Option (Grid 11) := box36647_15_gram51_run0Rows.map Grid.ofRows
private theorem box36647_15_gram51_run0_eq : (box36647_15_gram50_left.bind (run row36647Orientation.signs 8 0x87428732325174313270823071203120539782a69586438553743274865472547154708387927492809293824382534290418041327085a692a682a6a986a9849864865472549154438270424051502143a8a49885a682a642a6a9867495a465a26542658165216598649564856486546154)) = box36647_15_gram51_run0 := by decide +kernel

private def box36647_15_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram51_run0.bind (run row36647Orientation.signs 8 0x87428732325174313270823071203120539782a69586438553743274865472547154708387927492809293824382534290418041327085a692a682a6a986a9849864865472549154438270424051502143a8a49885a682a642a6a9867495a465a265))).map Grid.toRows)
private def box36647_15_gram51_run8 : Option (Grid 11) := box36647_15_gram51_run8Rows.map Grid.ofRows
private theorem box36647_15_gram51_run8_eq : (box36647_15_gram51_run0.bind (run row36647Orientation.signs 8 0x87428732325174313270823071203120539782a69586438553743274865472547154708387927492809293824382534290418041327085a692a682a6a986a9849864865472549154438270424051502143a8a49885a682a642a6a9867495a465a265)) = box36647_15_gram51_run8 := by decide +kernel

private def box36647_15_gram51_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram51_run8.bind (run row36647Orientation.signs 8 0x87428732325174313270823071203120539782a69586438553743274865472547154708387927492809293824382534290418041327085a692a682a6a986a9849864865472549154438270424051502143a8))).map Grid.toRows)
private def box36647_15_gram51_run16 : Option (Grid 11) := box36647_15_gram51_run16Rows.map Grid.ofRows
private theorem box36647_15_gram51_run16_eq : (box36647_15_gram51_run8.bind (run row36647Orientation.signs 8 0x87428732325174313270823071203120539782a69586438553743274865472547154708387927492809293824382534290418041327085a692a682a6a986a9849864865472549154438270424051502143a8)) = box36647_15_gram51_run16 := by decide +kernel

private def box36647_15_gram51_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram51_run16.bind (run row36647Orientation.signs 8 0x87428732325174313270823071203120539782a69586438553743274865472547154708387927492809293824382534290418041327085a692a682a6a986a9849864))).map Grid.toRows)
private def box36647_15_gram51_run24 : Option (Grid 11) := box36647_15_gram51_run24Rows.map Grid.ofRows
private theorem box36647_15_gram51_run24_eq : (box36647_15_gram51_run16.bind (run row36647Orientation.signs 8 0x87428732325174313270823071203120539782a69586438553743274865472547154708387927492809293824382534290418041327085a692a682a6a986a9849864)) = box36647_15_gram51_run24 := by decide +kernel

private def box36647_15_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram51_run24.bind (run row36647Orientation.signs 8 0x87428732325174313270823071203120539782a6958643855374327486547254715470838792749280929382438253429041))).map Grid.toRows)
private def box36647_15_gram51_run32 : Option (Grid 11) := box36647_15_gram51_run32Rows.map Grid.ofRows
private theorem box36647_15_gram51_run32_eq : (box36647_15_gram51_run24.bind (run row36647Orientation.signs 8 0x87428732325174313270823071203120539782a6958643855374327486547254715470838792749280929382438253429041)) = box36647_15_gram51_run32 := by decide +kernel

private def box36647_15_gram51_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram51_run32.bind (run row36647Orientation.signs 8 0x87428732325174313270823071203120539782a69586438553743274865472547154))).map Grid.toRows)
private def box36647_15_gram51_run40 : Option (Grid 11) := box36647_15_gram51_run40Rows.map Grid.ofRows
private theorem box36647_15_gram51_run40_eq : (box36647_15_gram51_run32.bind (run row36647Orientation.signs 8 0x87428732325174313270823071203120539782a69586438553743274865472547154)) = box36647_15_gram51_run40 := by decide +kernel

private def box36647_15_gram51_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram51_run40.bind (run row36647Orientation.signs 8 0x874287323251743132708230712031205397))).map Grid.toRows)
private def box36647_15_gram51_run48 : Option (Grid 11) := box36647_15_gram51_run48Rows.map Grid.ofRows
private theorem box36647_15_gram51_run48_eq : (box36647_15_gram51_run40.bind (run row36647Orientation.signs 8 0x874287323251743132708230712031205397)) = box36647_15_gram51_run48 := by decide +kernel

private def box36647_15_gram51_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram51_run48.bind (run row36647Orientation.signs 1 0x8742))).map Grid.toRows)
private def box36647_15_gram51_run56 : Option (Grid 11) := box36647_15_gram51_run56Rows.map Grid.ofRows
private theorem box36647_15_gram51_run56_eq : (box36647_15_gram51_run48.bind (run row36647Orientation.signs 1 0x8742)) = box36647_15_gram51_run56 := by decide +kernel

private theorem box36647_15_gram51_run : box36647_15_gram50_left.bind (run row36647Orientation.signs 57 0x87428732325174313270823071203120539782a69586438553743274865472547154708387927492809293824382534290418041327085a692a682a6a986a9849864865472549154438270424051502143a8a49885a682a642a6a9867495a465a26542658165216598649564856486546154) = box36647_15_gram51_run56 :=
  run_from_eq row36647Orientation.signs 8 49 0x87428732325174313270823071203120539782a69586438553743274865472547154708387927492809293824382534290418041327085a692a682a6a986a9849864865472549154438270424051502143a8a49885a682a642a6a9867495a465a26542658165216598649564856486546154 box36647_15_gram51_run0_eq (run_from_eq row36647Orientation.signs 8 41 0x87428732325174313270823071203120539782a69586438553743274865472547154708387927492809293824382534290418041327085a692a682a6a986a9849864865472549154438270424051502143a8a49885a682a642a6a9867495a465a265 box36647_15_gram51_run8_eq (run_from_eq row36647Orientation.signs 8 33 0x87428732325174313270823071203120539782a69586438553743274865472547154708387927492809293824382534290418041327085a692a682a6a986a9849864865472549154438270424051502143a8 box36647_15_gram51_run16_eq (run_from_eq row36647Orientation.signs 8 25 0x87428732325174313270823071203120539782a69586438553743274865472547154708387927492809293824382534290418041327085a692a682a6a986a9849864 box36647_15_gram51_run24_eq (run_from_eq row36647Orientation.signs 8 17 0x87428732325174313270823071203120539782a6958643855374327486547254715470838792749280929382438253429041 box36647_15_gram51_run32_eq (run_from_eq row36647Orientation.signs 8 9 0x87428732325174313270823071203120539782a69586438553743274865472547154 box36647_15_gram51_run40_eq (run_from_eq row36647Orientation.signs 8 1 0x874287323251743132708230712031205397 box36647_15_gram51_run48_eq (box36647_15_gram51_run56_eq)))))))

def box36647_15_gram51 : Tree 11 := .close 57 0x87428732325174313270823071203120539782a69586438553743274865472547154708387927492809293824382534290418041327085a692a682a6a986a9849864865472549154438270424051502143a8a49885a682a642a6a9867495a465a26542658165216598649564856486546154
private theorem box36647_15_gram51_checked : box36647_15_gram51.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram50_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram51_run (by decide +kernel)

private def box36647_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram50_right.bind (run row36647Orientation.signs 8 0x5398859795878796958693757694957498648654765487537453749253423270539785a642a695869385438598648654725470837492a498539785a692a6a9868065a9849864875486547254938260525061502185a682a642a67495a465a265426521659864956486546154))).map Grid.toRows)
private def box36647_15_gram52_run0 : Option (Grid 11) := box36647_15_gram52_run0Rows.map Grid.ofRows
private theorem box36647_15_gram52_run0_eq : (box36647_15_gram50_right.bind (run row36647Orientation.signs 8 0x5398859795878796958693757694957498648654765487537453749253423270539785a642a695869385438598648654725470837492a498539785a692a6a9868065a9849864875486547254938260525061502185a682a642a67495a465a265426521659864956486546154)) = box36647_15_gram52_run0 := by decide +kernel

private def box36647_15_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram52_run0.bind (run row36647Orientation.signs 8 0x5398859795878796958693757694957498648654765487537453749253423270539785a642a695869385438598648654725470837492a498539785a692a6a9868065a9849864875486547254938260525061502185a682a642a67495))).map Grid.toRows)
private def box36647_15_gram52_run8 : Option (Grid 11) := box36647_15_gram52_run8Rows.map Grid.ofRows
private theorem box36647_15_gram52_run8_eq : (box36647_15_gram52_run0.bind (run row36647Orientation.signs 8 0x5398859795878796958693757694957498648654765487537453749253423270539785a642a695869385438598648654725470837492a498539785a692a6a9868065a9849864875486547254938260525061502185a682a642a67495)) = box36647_15_gram52_run8 := by decide +kernel

private def box36647_15_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram52_run8.bind (run row36647Orientation.signs 8 0x5398859795878796958693757694957498648654765487537453749253423270539785a642a695869385438598648654725470837492a498539785a692a6a9868065a9849864875486547254))).map Grid.toRows)
private def box36647_15_gram52_run16 : Option (Grid 11) := box36647_15_gram52_run16Rows.map Grid.ofRows
private theorem box36647_15_gram52_run16_eq : (box36647_15_gram52_run8.bind (run row36647Orientation.signs 8 0x5398859795878796958693757694957498648654765487537453749253423270539785a642a695869385438598648654725470837492a498539785a692a6a9868065a9849864875486547254)) = box36647_15_gram52_run16 := by decide +kernel

private def box36647_15_gram52_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram52_run16.bind (run row36647Orientation.signs 8 0x5398859795878796958693757694957498648654765487537453749253423270539785a642a695869385438598648654725470837492a498539785a6))).map Grid.toRows)
private def box36647_15_gram52_run24 : Option (Grid 11) := box36647_15_gram52_run24Rows.map Grid.ofRows
private theorem box36647_15_gram52_run24_eq : (box36647_15_gram52_run16.bind (run row36647Orientation.signs 8 0x5398859795878796958693757694957498648654765487537453749253423270539785a642a695869385438598648654725470837492a498539785a6)) = box36647_15_gram52_run24 := by decide +kernel

private def box36647_15_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram52_run24.bind (run row36647Orientation.signs 8 0x5398859795878796958693757694957498648654765487537453749253423270539785a642a6958693854385))).map Grid.toRows)
private def box36647_15_gram52_run32 : Option (Grid 11) := box36647_15_gram52_run32Rows.map Grid.ofRows
private theorem box36647_15_gram52_run32_eq : (box36647_15_gram52_run24.bind (run row36647Orientation.signs 8 0x5398859795878796958693757694957498648654765487537453749253423270539785a642a6958693854385)) = box36647_15_gram52_run32 := by decide +kernel

private def box36647_15_gram52_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram52_run32.bind (run row36647Orientation.signs 8 0x53988597958787969586937576949574986486547654875374537492))).map Grid.toRows)
private def box36647_15_gram52_run40 : Option (Grid 11) := box36647_15_gram52_run40Rows.map Grid.ofRows
private theorem box36647_15_gram52_run40_eq : (box36647_15_gram52_run32.bind (run row36647Orientation.signs 8 0x53988597958787969586937576949574986486547654875374537492)) = box36647_15_gram52_run40 := by decide +kernel

private def box36647_15_gram52_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram52_run40.bind (run row36647Orientation.signs 6 0x539885979587879695869375))).map Grid.toRows)
private def box36647_15_gram52_run48 : Option (Grid 11) := box36647_15_gram52_run48Rows.map Grid.ofRows
private theorem box36647_15_gram52_run48_eq : (box36647_15_gram52_run40.bind (run row36647Orientation.signs 6 0x539885979587879695869375)) = box36647_15_gram52_run48 := by decide +kernel

private theorem box36647_15_gram52_run : box36647_15_gram50_right.bind (run row36647Orientation.signs 54 0x5398859795878796958693757694957498648654765487537453749253423270539785a642a695869385438598648654725470837492a498539785a692a6a9868065a9849864875486547254938260525061502185a682a642a67495a465a265426521659864956486546154) = box36647_15_gram52_run48 :=
  run_from_eq row36647Orientation.signs 8 46 0x5398859795878796958693757694957498648654765487537453749253423270539785a642a695869385438598648654725470837492a498539785a692a6a9868065a9849864875486547254938260525061502185a682a642a67495a465a265426521659864956486546154 box36647_15_gram52_run0_eq (run_from_eq row36647Orientation.signs 8 38 0x5398859795878796958693757694957498648654765487537453749253423270539785a642a695869385438598648654725470837492a498539785a692a6a9868065a9849864875486547254938260525061502185a682a642a67495 box36647_15_gram52_run8_eq (run_from_eq row36647Orientation.signs 8 30 0x5398859795878796958693757694957498648654765487537453749253423270539785a642a695869385438598648654725470837492a498539785a692a6a9868065a9849864875486547254 box36647_15_gram52_run16_eq (run_from_eq row36647Orientation.signs 8 22 0x5398859795878796958693757694957498648654765487537453749253423270539785a642a695869385438598648654725470837492a498539785a6 box36647_15_gram52_run24_eq (run_from_eq row36647Orientation.signs 8 14 0x5398859795878796958693757694957498648654765487537453749253423270539785a642a6958693854385 box36647_15_gram52_run32_eq (run_from_eq row36647Orientation.signs 8 6 0x53988597958787969586937576949574986486547654875374537492 box36647_15_gram52_run40_eq (box36647_15_gram52_run48_eq))))))

def box36647_15_gram52 : Tree 11 := .close 54 0x5398859795878796958693757694957498648654765487537453749253423270539785a642a695869385438598648654725470837492a498539785a692a6a9868065a9849864875486547254938260525061502185a682a642a67495a465a265426521659864956486546154
private theorem box36647_15_gram52_checked : box36647_15_gram52.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram50_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram52_run (by decide +kernel)

def box36647_15_gram50 : Tree 11 := .split 16 0x85a6865485a6865485a6865485a6865485a685648654925485a6426586949564 5 6 (90587810997658) box36647_15_gram51 box36647_15_gram52
private theorem box36647_15_gram50_checked : box36647_15_gram50.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram49_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram50_run box36647_15_gram50_left_eq box36647_15_gram50_right_eq box36647_15_gram51_checked box36647_15_gram52_checked

private def box36647_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram49_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a68654502185a68654215485a642a64265216585646154))).map Grid.toRows)
private def box36647_15_gram53_run0 : Option (Grid 11) := box36647_15_gram53_run0Rows.map Grid.ofRows
private theorem box36647_15_gram53_run0_eq : (box36647_15_gram49_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a68654502185a68654215485a642a64265216585646154)) = box36647_15_gram53_run0 := by decide +kernel

private def box36647_15_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram53_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a68654502185a6))).map Grid.toRows)
private def box36647_15_gram53_run8 : Option (Grid 11) := box36647_15_gram53_run8Rows.map Grid.ofRows
private theorem box36647_15_gram53_run8_eq : (box36647_15_gram53_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a68654502185a6)) = box36647_15_gram53_run8 := by decide +kernel

private def box36647_15_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram53_run8.bind (run row36647Orientation.signs 6 0x85a6865485a6865485a68654))).map Grid.toRows)
private def box36647_15_gram53_run16 : Option (Grid 11) := box36647_15_gram53_run16Rows.map Grid.ofRows
private theorem box36647_15_gram53_run16_eq : (box36647_15_gram53_run8.bind (run row36647Orientation.signs 6 0x85a6865485a6865485a68654)) = box36647_15_gram53_run16 := by decide +kernel

private theorem box36647_15_gram53_run : box36647_15_gram49_right.bind (run row36647Orientation.signs 22 0x85a6865485a6865485a6865485a6865485a6865485a68654502185a68654215485a642a64265216585646154) = box36647_15_gram53_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x85a6865485a6865485a6865485a6865485a6865485a68654502185a68654215485a642a64265216585646154 box36647_15_gram53_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x85a6865485a6865485a6865485a6865485a6865485a68654502185a6 box36647_15_gram53_run8_eq (box36647_15_gram53_run16_eq))

private def box36647_15_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram53_run16 0 0 5 6 (90587810997658) false).map Grid.toRows)
private def box36647_15_gram53_left : Option (Grid 11) := box36647_15_gram53_leftRows.map Grid.ofRows
private theorem box36647_15_gram53_left_eq : splitChild? row36647Orientation.signs box36647_15_gram53_run16 0 0 5 6 (90587810997658) false = box36647_15_gram53_left := by decide +kernel

private def box36647_15_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram53_run16 0 0 5 6 (90587810997658) true).map Grid.toRows)
private def box36647_15_gram53_right : Option (Grid 11) := box36647_15_gram53_rightRows.map Grid.ofRows
private theorem box36647_15_gram53_right_eq : splitChild? row36647Orientation.signs box36647_15_gram53_run16 0 0 5 6 (90587810997658) true = box36647_15_gram53_right := by decide +kernel

private def box36647_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram53_left.bind (run row36647Orientation.signs 8 0x52a885a682a6a28686a585738273875387425341327082303120329882a643853284986486547254708382737492809293724372907287423270539785a68654725470838792749280929382904185a692a682a68065a984a9649864865472549154605250614051502185a642a67495a465a2654265216595648564865461546052))).map Grid.toRows)
private def box36647_15_gram54_run0 : Option (Grid 11) := box36647_15_gram54_run0Rows.map Grid.ofRows
private theorem box36647_15_gram54_run0_eq : (box36647_15_gram53_left.bind (run row36647Orientation.signs 8 0x52a885a682a6a28686a585738273875387425341327082303120329882a643853284986486547254708382737492809293724372907287423270539785a68654725470838792749280929382904185a692a682a68065a984a9649864865472549154605250614051502185a642a67495a465a2654265216595648564865461546052)) = box36647_15_gram54_run0 := by decide +kernel

private def box36647_15_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram54_run0.bind (run row36647Orientation.signs 8 0x52a885a682a6a28686a585738273875387425341327082303120329882a643853284986486547254708382737492809293724372907287423270539785a68654725470838792749280929382904185a692a682a68065a984a9649864865472549154605250614051502185a642a67495a465))).map Grid.toRows)
private def box36647_15_gram54_run8 : Option (Grid 11) := box36647_15_gram54_run8Rows.map Grid.ofRows
private theorem box36647_15_gram54_run8_eq : (box36647_15_gram54_run0.bind (run row36647Orientation.signs 8 0x52a885a682a6a28686a585738273875387425341327082303120329882a643853284986486547254708382737492809293724372907287423270539785a68654725470838792749280929382904185a692a682a68065a984a9649864865472549154605250614051502185a642a67495a465)) = box36647_15_gram54_run8 := by decide +kernel

private def box36647_15_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram54_run8.bind (run row36647Orientation.signs 8 0x52a885a682a6a28686a585738273875387425341327082303120329882a643853284986486547254708382737492809293724372907287423270539785a68654725470838792749280929382904185a692a682a68065a984a9649864865472549154))).map Grid.toRows)
private def box36647_15_gram54_run16 : Option (Grid 11) := box36647_15_gram54_run16Rows.map Grid.ofRows
private theorem box36647_15_gram54_run16_eq : (box36647_15_gram54_run8.bind (run row36647Orientation.signs 8 0x52a885a682a6a28686a585738273875387425341327082303120329882a643853284986486547254708382737492809293724372907287423270539785a68654725470838792749280929382904185a692a682a68065a984a9649864865472549154)) = box36647_15_gram54_run16 := by decide +kernel

private def box36647_15_gram54_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram54_run16.bind (run row36647Orientation.signs 8 0x52a885a682a6a28686a585738273875387425341327082303120329882a643853284986486547254708382737492809293724372907287423270539785a68654725470838792749280929382904185a692a6))).map Grid.toRows)
private def box36647_15_gram54_run24 : Option (Grid 11) := box36647_15_gram54_run24Rows.map Grid.ofRows
private theorem box36647_15_gram54_run24_eq : (box36647_15_gram54_run16.bind (run row36647Orientation.signs 8 0x52a885a682a6a28686a585738273875387425341327082303120329882a643853284986486547254708382737492809293724372907287423270539785a68654725470838792749280929382904185a692a6)) = box36647_15_gram54_run24 := by decide +kernel

private def box36647_15_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram54_run24.bind (run row36647Orientation.signs 8 0x52a885a682a6a28686a585738273875387425341327082303120329882a643853284986486547254708382737492809293724372907287423270539785a686547254))).map Grid.toRows)
private def box36647_15_gram54_run32 : Option (Grid 11) := box36647_15_gram54_run32Rows.map Grid.ofRows
private theorem box36647_15_gram54_run32_eq : (box36647_15_gram54_run24.bind (run row36647Orientation.signs 8 0x52a885a682a6a28686a585738273875387425341327082303120329882a643853284986486547254708382737492809293724372907287423270539785a686547254)) = box36647_15_gram54_run32 := by decide +kernel

private def box36647_15_gram54_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram54_run32.bind (run row36647Orientation.signs 8 0x52a885a682a6a28686a585738273875387425341327082303120329882a64385328498648654725470838273749280929372))).map Grid.toRows)
private def box36647_15_gram54_run40 : Option (Grid 11) := box36647_15_gram54_run40Rows.map Grid.ofRows
private theorem box36647_15_gram54_run40_eq : (box36647_15_gram54_run32.bind (run row36647Orientation.signs 8 0x52a885a682a6a28686a585738273875387425341327082303120329882a64385328498648654725470838273749280929372)) = box36647_15_gram54_run40 := by decide +kernel

private def box36647_15_gram54_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram54_run40.bind (run row36647Orientation.signs 8 0x52a885a682a6a28686a585738273875387425341327082303120329882a643853284))).map Grid.toRows)
private def box36647_15_gram54_run48 : Option (Grid 11) := box36647_15_gram54_run48Rows.map Grid.ofRows
private theorem box36647_15_gram54_run48_eq : (box36647_15_gram54_run40.bind (run row36647Orientation.signs 8 0x52a885a682a6a28686a585738273875387425341327082303120329882a643853284)) = box36647_15_gram54_run48 := by decide +kernel

private def box36647_15_gram54_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram54_run48.bind (run row36647Orientation.signs 8 0x52a885a682a6a28686a58573827387538742))).map Grid.toRows)
private def box36647_15_gram54_run56 : Option (Grid 11) := box36647_15_gram54_run56Rows.map Grid.ofRows
private theorem box36647_15_gram54_run56_eq : (box36647_15_gram54_run48.bind (run row36647Orientation.signs 8 0x52a885a682a6a28686a58573827387538742)) = box36647_15_gram54_run56 := by decide +kernel

private def box36647_15_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram54_run56.bind (run row36647Orientation.signs 1 0x52a8))).map Grid.toRows)
private def box36647_15_gram54_run64 : Option (Grid 11) := box36647_15_gram54_run64Rows.map Grid.ofRows
private theorem box36647_15_gram54_run64_eq : (box36647_15_gram54_run56.bind (run row36647Orientation.signs 1 0x52a8)) = box36647_15_gram54_run64 := by decide +kernel

private theorem box36647_15_gram54_run : box36647_15_gram53_left.bind (run row36647Orientation.signs 65 0x52a885a682a6a28686a585738273875387425341327082303120329882a643853284986486547254708382737492809293724372907287423270539785a68654725470838792749280929382904185a692a682a68065a984a9649864865472549154605250614051502185a642a67495a465a2654265216595648564865461546052) = box36647_15_gram54_run64 :=
  run_from_eq row36647Orientation.signs 8 57 0x52a885a682a6a28686a585738273875387425341327082303120329882a643853284986486547254708382737492809293724372907287423270539785a68654725470838792749280929382904185a692a682a68065a984a9649864865472549154605250614051502185a642a67495a465a2654265216595648564865461546052 box36647_15_gram54_run0_eq (run_from_eq row36647Orientation.signs 8 49 0x52a885a682a6a28686a585738273875387425341327082303120329882a643853284986486547254708382737492809293724372907287423270539785a68654725470838792749280929382904185a692a682a68065a984a9649864865472549154605250614051502185a642a67495a465 box36647_15_gram54_run8_eq (run_from_eq row36647Orientation.signs 8 41 0x52a885a682a6a28686a585738273875387425341327082303120329882a643853284986486547254708382737492809293724372907287423270539785a68654725470838792749280929382904185a692a682a68065a984a9649864865472549154 box36647_15_gram54_run16_eq (run_from_eq row36647Orientation.signs 8 33 0x52a885a682a6a28686a585738273875387425341327082303120329882a643853284986486547254708382737492809293724372907287423270539785a68654725470838792749280929382904185a692a6 box36647_15_gram54_run24_eq (run_from_eq row36647Orientation.signs 8 25 0x52a885a682a6a28686a585738273875387425341327082303120329882a643853284986486547254708382737492809293724372907287423270539785a686547254 box36647_15_gram54_run32_eq (run_from_eq row36647Orientation.signs 8 17 0x52a885a682a6a28686a585738273875387425341327082303120329882a64385328498648654725470838273749280929372 box36647_15_gram54_run40_eq (run_from_eq row36647Orientation.signs 8 9 0x52a885a682a6a28686a585738273875387425341327082303120329882a643853284 box36647_15_gram54_run48_eq (run_from_eq row36647Orientation.signs 8 1 0x52a885a682a6a28686a58573827387538742 box36647_15_gram54_run56_eq (box36647_15_gram54_run64_eq))))))))

def box36647_15_gram54 : Tree 11 := .close 65 0x52a885a682a6a28686a585738273875387425341327082303120329882a643853284986486547254708382737492809293724372907287423270539785a68654725470838792749280929382904185a692a682a68065a984a9649864865472549154605250614051502185a642a67495a465a2654265216595648564865461546052
private theorem box36647_15_gram54_checked : box36647_15_gram54.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram53_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram54_run (by decide +kernel)

private def box36647_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram53_right.bind (run row36647Orientation.signs 8 0x543243514251325154312130312032105397439774964385937576949574765493543254745343828542534282303120539782a64385806586549354325453423270539785a643858654708393823270539785a682a68065986487548654708374929382327085a682a6806598648754865472547083749260528742506185a682a6806586549254725460525061502185a642a67495a465a26542652165956461546152))).map Grid.toRows)
private def box36647_15_gram55_run0 : Option (Grid 11) := box36647_15_gram55_run0Rows.map Grid.ofRows
private theorem box36647_15_gram55_run0_eq : (box36647_15_gram53_right.bind (run row36647Orientation.signs 8 0x543243514251325154312130312032105397439774964385937576949574765493543254745343828542534282303120539782a64385806586549354325453423270539785a643858654708393823270539785a682a68065986487548654708374929382327085a682a6806598648754865472547083749260528742506185a682a6806586549254725460525061502185a642a67495a465a26542652165956461546152)) = box36647_15_gram55_run0 := by decide +kernel

private def box36647_15_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram55_run0.bind (run row36647Orientation.signs 8 0x543243514251325154312130312032105397439774964385937576949574765493543254745343828542534282303120539782a64385806586549354325453423270539785a643858654708393823270539785a682a68065986487548654708374929382327085a682a6806598648754865472547083749260528742506185a682a6806586549254725460525061502185a642a6))).map Grid.toRows)
private def box36647_15_gram55_run8 : Option (Grid 11) := box36647_15_gram55_run8Rows.map Grid.ofRows
private theorem box36647_15_gram55_run8_eq : (box36647_15_gram55_run0.bind (run row36647Orientation.signs 8 0x543243514251325154312130312032105397439774964385937576949574765493543254745343828542534282303120539782a64385806586549354325453423270539785a643858654708393823270539785a682a68065986487548654708374929382327085a682a6806598648754865472547083749260528742506185a682a6806586549254725460525061502185a642a6)) = box36647_15_gram55_run8 := by decide +kernel

private def box36647_15_gram55_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram55_run8.bind (run row36647Orientation.signs 8 0x543243514251325154312130312032105397439774964385937576949574765493543254745343828542534282303120539782a64385806586549354325453423270539785a643858654708393823270539785a682a68065986487548654708374929382327085a682a6806598648754865472547083749260528742506185a682a68065))).map Grid.toRows)
private def box36647_15_gram55_run16 : Option (Grid 11) := box36647_15_gram55_run16Rows.map Grid.ofRows
private theorem box36647_15_gram55_run16_eq : (box36647_15_gram55_run8.bind (run row36647Orientation.signs 8 0x543243514251325154312130312032105397439774964385937576949574765493543254745343828542534282303120539782a64385806586549354325453423270539785a643858654708393823270539785a682a68065986487548654708374929382327085a682a6806598648754865472547083749260528742506185a682a68065)) = box36647_15_gram55_run16 := by decide +kernel

private def box36647_15_gram55_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram55_run16.bind (run row36647Orientation.signs 8 0x543243514251325154312130312032105397439774964385937576949574765493543254745343828542534282303120539782a64385806586549354325453423270539785a643858654708393823270539785a682a68065986487548654708374929382327085a682a680659864875486547254))).map Grid.toRows)
private def box36647_15_gram55_run24 : Option (Grid 11) := box36647_15_gram55_run24Rows.map Grid.ofRows
private theorem box36647_15_gram55_run24_eq : (box36647_15_gram55_run16.bind (run row36647Orientation.signs 8 0x543243514251325154312130312032105397439774964385937576949574765493543254745343828542534282303120539782a64385806586549354325453423270539785a643858654708393823270539785a682a68065986487548654708374929382327085a682a680659864875486547254)) = box36647_15_gram55_run24 := by decide +kernel

private def box36647_15_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram55_run24.bind (run row36647Orientation.signs 8 0x543243514251325154312130312032105397439774964385937576949574765493543254745343828542534282303120539782a64385806586549354325453423270539785a643858654708393823270539785a682a68065986487548654708374929382))).map Grid.toRows)
private def box36647_15_gram55_run32 : Option (Grid 11) := box36647_15_gram55_run32Rows.map Grid.ofRows
private theorem box36647_15_gram55_run32_eq : (box36647_15_gram55_run24.bind (run row36647Orientation.signs 8 0x543243514251325154312130312032105397439774964385937576949574765493543254745343828542534282303120539782a64385806586549354325453423270539785a643858654708393823270539785a682a68065986487548654708374929382)) = box36647_15_gram55_run32 := by decide +kernel

private def box36647_15_gram55_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram55_run32.bind (run row36647Orientation.signs 8 0x543243514251325154312130312032105397439774964385937576949574765493543254745343828542534282303120539782a64385806586549354325453423270539785a643858654708393823270539785a6))).map Grid.toRows)
private def box36647_15_gram55_run40 : Option (Grid 11) := box36647_15_gram55_run40Rows.map Grid.ofRows
private theorem box36647_15_gram55_run40_eq : (box36647_15_gram55_run32.bind (run row36647Orientation.signs 8 0x543243514251325154312130312032105397439774964385937576949574765493543254745343828542534282303120539782a64385806586549354325453423270539785a643858654708393823270539785a6)) = box36647_15_gram55_run40 := by decide +kernel

private def box36647_15_gram55_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram55_run40.bind (run row36647Orientation.signs 8 0x543243514251325154312130312032105397439774964385937576949574765493543254745343828542534282303120539782a643858065865493543254534232705397))).map Grid.toRows)
private def box36647_15_gram55_run48 : Option (Grid 11) := box36647_15_gram55_run48Rows.map Grid.ofRows
private theorem box36647_15_gram55_run48_eq : (box36647_15_gram55_run40.bind (run row36647Orientation.signs 8 0x543243514251325154312130312032105397439774964385937576949574765493543254745343828542534282303120539782a643858065865493543254534232705397)) = box36647_15_gram55_run48 := by decide +kernel

private def box36647_15_gram55_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram55_run48.bind (run row36647Orientation.signs 8 0x543243514251325154312130312032105397439774964385937576949574765493543254745343828542534282303120539782a6))).map Grid.toRows)
private def box36647_15_gram55_run56 : Option (Grid 11) := box36647_15_gram55_run56Rows.map Grid.ofRows
private theorem box36647_15_gram55_run56_eq : (box36647_15_gram55_run48.bind (run row36647Orientation.signs 8 0x543243514251325154312130312032105397439774964385937576949574765493543254745343828542534282303120539782a6)) = box36647_15_gram55_run56 := by decide +kernel

private def box36647_15_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram55_run56.bind (run row36647Orientation.signs 8 0x543243514251325154312130312032105397439774964385937576949574765493543254))).map Grid.toRows)
private def box36647_15_gram55_run64 : Option (Grid 11) := box36647_15_gram55_run64Rows.map Grid.ofRows
private theorem box36647_15_gram55_run64_eq : (box36647_15_gram55_run56.bind (run row36647Orientation.signs 8 0x543243514251325154312130312032105397439774964385937576949574765493543254)) = box36647_15_gram55_run64 := by decide +kernel

private def box36647_15_gram55_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram55_run64.bind (run row36647Orientation.signs 8 0x5432435142513251543121303120321053974397))).map Grid.toRows)
private def box36647_15_gram55_run72 : Option (Grid 11) := box36647_15_gram55_run72Rows.map Grid.ofRows
private theorem box36647_15_gram55_run72_eq : (box36647_15_gram55_run64.bind (run row36647Orientation.signs 8 0x5432435142513251543121303120321053974397)) = box36647_15_gram55_run72 := by decide +kernel

private def box36647_15_gram55_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram55_run72.bind (run row36647Orientation.signs 2 0x54324351))).map Grid.toRows)
private def box36647_15_gram55_run80 : Option (Grid 11) := box36647_15_gram55_run80Rows.map Grid.ofRows
private theorem box36647_15_gram55_run80_eq : (box36647_15_gram55_run72.bind (run row36647Orientation.signs 2 0x54324351)) = box36647_15_gram55_run80 := by decide +kernel

private theorem box36647_15_gram55_run : box36647_15_gram53_right.bind (run row36647Orientation.signs 82 0x543243514251325154312130312032105397439774964385937576949574765493543254745343828542534282303120539782a64385806586549354325453423270539785a643858654708393823270539785a682a68065986487548654708374929382327085a682a6806598648754865472547083749260528742506185a682a6806586549254725460525061502185a642a67495a465a26542652165956461546152) = box36647_15_gram55_run80 :=
  run_from_eq row36647Orientation.signs 8 74 0x543243514251325154312130312032105397439774964385937576949574765493543254745343828542534282303120539782a64385806586549354325453423270539785a643858654708393823270539785a682a68065986487548654708374929382327085a682a6806598648754865472547083749260528742506185a682a6806586549254725460525061502185a642a67495a465a26542652165956461546152 box36647_15_gram55_run0_eq (run_from_eq row36647Orientation.signs 8 66 0x543243514251325154312130312032105397439774964385937576949574765493543254745343828542534282303120539782a64385806586549354325453423270539785a643858654708393823270539785a682a68065986487548654708374929382327085a682a6806598648754865472547083749260528742506185a682a6806586549254725460525061502185a642a6 box36647_15_gram55_run8_eq (run_from_eq row36647Orientation.signs 8 58 0x543243514251325154312130312032105397439774964385937576949574765493543254745343828542534282303120539782a64385806586549354325453423270539785a643858654708393823270539785a682a68065986487548654708374929382327085a682a6806598648754865472547083749260528742506185a682a68065 box36647_15_gram55_run16_eq (run_from_eq row36647Orientation.signs 8 50 0x543243514251325154312130312032105397439774964385937576949574765493543254745343828542534282303120539782a64385806586549354325453423270539785a643858654708393823270539785a682a68065986487548654708374929382327085a682a680659864875486547254 box36647_15_gram55_run24_eq (run_from_eq row36647Orientation.signs 8 42 0x543243514251325154312130312032105397439774964385937576949574765493543254745343828542534282303120539782a64385806586549354325453423270539785a643858654708393823270539785a682a68065986487548654708374929382 box36647_15_gram55_run32_eq (run_from_eq row36647Orientation.signs 8 34 0x543243514251325154312130312032105397439774964385937576949574765493543254745343828542534282303120539782a64385806586549354325453423270539785a643858654708393823270539785a6 box36647_15_gram55_run40_eq (run_from_eq row36647Orientation.signs 8 26 0x543243514251325154312130312032105397439774964385937576949574765493543254745343828542534282303120539782a643858065865493543254534232705397 box36647_15_gram55_run48_eq (run_from_eq row36647Orientation.signs 8 18 0x543243514251325154312130312032105397439774964385937576949574765493543254745343828542534282303120539782a6 box36647_15_gram55_run56_eq (run_from_eq row36647Orientation.signs 8 10 0x543243514251325154312130312032105397439774964385937576949574765493543254 box36647_15_gram55_run64_eq (run_from_eq row36647Orientation.signs 8 2 0x5432435142513251543121303120321053974397 box36647_15_gram55_run72_eq (box36647_15_gram55_run80_eq))))))))))

def box36647_15_gram55 : Tree 11 := .close 82 0x543243514251325154312130312032105397439774964385937576949574765493543254745343828542534282303120539782a64385806586549354325453423270539785a643858654708393823270539785a682a68065986487548654708374929382327085a682a6806598648754865472547083749260528742506185a682a6806586549254725460525061502185a642a67495a465a26542652165956461546152
private theorem box36647_15_gram55_checked : box36647_15_gram55.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram53_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram55_run (by decide +kernel)

def box36647_15_gram53 : Tree 11 := .split 22 0x85a6865485a6865485a6865485a6865485a6865485a68654502185a68654215485a642a64265216585646154 5 6 (90587810997658) box36647_15_gram54 box36647_15_gram55
private theorem box36647_15_gram53_checked : box36647_15_gram53.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram49_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram53_run box36647_15_gram53_left_eq box36647_15_gram53_right_eq box36647_15_gram54_checked box36647_15_gram55_checked

def box36647_15_gram49 : Tree 11 := .split 0 0x0 4 6 (-188816934543098) box36647_15_gram50 box36647_15_gram53
private theorem box36647_15_gram49_checked : box36647_15_gram49.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram43_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram49_run box36647_15_gram49_left_eq box36647_15_gram49_right_eq box36647_15_gram50_checked box36647_15_gram53_checked

def box36647_15_gram43 : Tree 11 := .split 6 0x86a443a8a465a452a2654265 4 5 (16915968338578) box36647_15_gram44 box36647_15_gram49
theorem box36647_15_gram43_checked : box36647_15_gram43.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram31_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram43_run box36647_15_gram43_left_eq box36647_15_gram43_right_eq box36647_15_gram44_checked box36647_15_gram49_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
