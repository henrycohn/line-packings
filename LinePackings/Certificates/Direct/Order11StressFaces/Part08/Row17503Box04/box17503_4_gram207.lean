module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

/-! # Gram checks for row 17503 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_4_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram206_left.bind (run row17503Orientation.signs 2 0x75a8a285))).map Grid.toRows)
private def box17503_4_gram207_run0 : Option (Grid 11) := box17503_4_gram207_run0Rows.map Grid.ofRows
private theorem box17503_4_gram207_run0_eq : (box17503_4_gram206_left.bind (run row17503Orientation.signs 2 0x75a8a285)) = box17503_4_gram207_run0 := by decide +kernel

private theorem box17503_4_gram207_run : box17503_4_gram206_left.bind (run row17503Orientation.signs 2 0x75a8a285) = box17503_4_gram207_run0 :=
  box17503_4_gram207_run0_eq

private def box17503_4_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram207_run0 0 0 1 8 (171556306646228) false).map Grid.toRows)
private def box17503_4_gram207_left : Option (Grid 11) := box17503_4_gram207_leftRows.map Grid.ofRows
private theorem box17503_4_gram207_left_eq : splitChild? row17503Orientation.signs box17503_4_gram207_run0 0 0 1 8 (171556306646228) false = box17503_4_gram207_left := by decide +kernel

private def box17503_4_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram207_run0 0 0 1 8 (171556306646228) true).map Grid.toRows)
private def box17503_4_gram207_right : Option (Grid 11) := box17503_4_gram207_rightRows.map Grid.ofRows
private theorem box17503_4_gram207_right_eq : splitChild? row17503Orientation.signs box17503_4_gram207_run0 0 0 1 8 (171556306646228) true = box17503_4_gram207_right := by decide +kernel

private def box17503_4_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram207_left.bind (run row17503Orientation.signs 2 0x51a88031))).map Grid.toRows)
private def box17503_4_gram208_run0 : Option (Grid 11) := box17503_4_gram208_run0Rows.map Grid.ofRows
private theorem box17503_4_gram208_run0_eq : (box17503_4_gram207_left.bind (run row17503Orientation.signs 2 0x51a88031)) = box17503_4_gram208_run0 := by decide +kernel

private theorem box17503_4_gram208_run : box17503_4_gram207_left.bind (run row17503Orientation.signs 2 0x51a88031) = box17503_4_gram208_run0 :=
  box17503_4_gram208_run0_eq

private def box17503_4_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram208_run0 0 0 1 10 (81023708771912) false).map Grid.toRows)
private def box17503_4_gram208_left : Option (Grid 11) := box17503_4_gram208_leftRows.map Grid.ofRows
private theorem box17503_4_gram208_left_eq : splitChild? row17503Orientation.signs box17503_4_gram208_run0 0 0 1 10 (81023708771912) false = box17503_4_gram208_left := by decide +kernel

private def box17503_4_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram208_run0 0 0 1 10 (81023708771912) true).map Grid.toRows)
private def box17503_4_gram208_right : Option (Grid 11) := box17503_4_gram208_rightRows.map Grid.ofRows
private theorem box17503_4_gram208_right_eq : splitChild? row17503Orientation.signs box17503_4_gram208_run0 0 0 1 10 (81023708771912) true = box17503_4_gram208_right := by decide +kernel

private def box17503_4_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram208_left.bind (run row17503Orientation.signs 2 0x75a1a371))).map Grid.toRows)
private def box17503_4_gram209_run0 : Option (Grid 11) := box17503_4_gram209_run0Rows.map Grid.ofRows
private theorem box17503_4_gram209_run0_eq : (box17503_4_gram208_left.bind (run row17503Orientation.signs 2 0x75a1a371)) = box17503_4_gram209_run0 := by decide +kernel

private theorem box17503_4_gram209_run : box17503_4_gram208_left.bind (run row17503Orientation.signs 2 0x75a1a371) = box17503_4_gram209_run0 :=
  box17503_4_gram209_run0_eq

private def box17503_4_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram209_run0 0 0 8 10 (-132287420100098) false).map Grid.toRows)
private def box17503_4_gram209_left : Option (Grid 11) := box17503_4_gram209_leftRows.map Grid.ofRows
private theorem box17503_4_gram209_left_eq : splitChild? row17503Orientation.signs box17503_4_gram209_run0 0 0 8 10 (-132287420100098) false = box17503_4_gram209_left := by decide +kernel

private def box17503_4_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram209_run0 0 0 8 10 (-132287420100098) true).map Grid.toRows)
private def box17503_4_gram209_right : Option (Grid 11) := box17503_4_gram209_rightRows.map Grid.ofRows
private theorem box17503_4_gram209_right_eq : splitChild? row17503Orientation.signs box17503_4_gram209_run0 0 0 8 10 (-132287420100098) true = box17503_4_gram209_right := by decide +kernel

private def box17503_4_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram209_left.bind (run row17503Orientation.signs 6 0xa0414031438182a5a28584a1))).map Grid.toRows)
private def box17503_4_gram210_run0 : Option (Grid 11) := box17503_4_gram210_run0Rows.map Grid.ofRows
private theorem box17503_4_gram210_run0_eq : (box17503_4_gram209_left.bind (run row17503Orientation.signs 6 0xa0414031438182a5a28584a1)) = box17503_4_gram210_run0 := by decide +kernel

private theorem box17503_4_gram210_run : box17503_4_gram209_left.bind (run row17503Orientation.signs 6 0xa0414031438182a5a28584a1) = box17503_4_gram210_run0 :=
  box17503_4_gram210_run0_eq

private def box17503_4_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram210_run0 0 0 1 8 (159150930339178) false).map Grid.toRows)
private def box17503_4_gram210_left : Option (Grid 11) := box17503_4_gram210_leftRows.map Grid.ofRows
private theorem box17503_4_gram210_left_eq : splitChild? row17503Orientation.signs box17503_4_gram210_run0 0 0 1 8 (159150930339178) false = box17503_4_gram210_left := by decide +kernel

private def box17503_4_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram210_run0 0 0 1 8 (159150930339178) true).map Grid.toRows)
private def box17503_4_gram210_right : Option (Grid 11) := box17503_4_gram210_rightRows.map Grid.ofRows
private theorem box17503_4_gram210_right_eq : splitChild? row17503Orientation.signs box17503_4_gram210_run0 0 0 1 8 (159150930339178) true = box17503_4_gram210_right := by decide +kernel

private def box17503_4_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram210_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a981a251215051a850a85187918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_4_gram211_run0 : Option (Grid 11) := box17503_4_gram211_run0Rows.map Grid.ofRows
private theorem box17503_4_gram211_run0_eq : (box17503_4_gram210_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a981a251215051a850a85187918487a384a1a381a0818031)) = box17503_4_gram211_run0 := by decide +kernel

private def box17503_4_gram211_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram211_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a981a251215051a8))).map Grid.toRows)
private def box17503_4_gram211_run8 : Option (Grid 11) := box17503_4_gram211_run8Rows.map Grid.ofRows
private theorem box17503_4_gram211_run8_eq : (box17503_4_gram211_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a981a251215051a8)) = box17503_4_gram211_run8 := by decide +kernel

private theorem box17503_4_gram211_run : box17503_4_gram210_left.bind (run row17503Orientation.signs 16 0x927697a192a172a1a981a251215051a850a85187918487a384a1a381a0818031) = box17503_4_gram211_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x927697a192a172a1a981a251215051a850a85187918487a384a1a381a0818031 box17503_4_gram211_run0_eq (box17503_4_gram211_run8_eq)

def box17503_4_gram211 : Tree 11 := .close 16 0x927697a192a172a1a981a251215051a850a85187918487a384a1a381a0818031
private theorem box17503_4_gram211_checked : box17503_4_gram211.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram210_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram211_run (by decide +kernel)

private def box17503_4_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram210_right.bind (run row17503Orientation.signs 8 0x312021a932a89276a28597a172a1a251a94182a021a0512051a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_4_gram212_run0 : Option (Grid 11) := box17503_4_gram212_run0Rows.map Grid.ofRows
private theorem box17503_4_gram212_run0_eq : (box17503_4_gram210_right.bind (run row17503Orientation.signs 8 0x312021a932a89276a28597a172a1a251a94182a021a0512051a850a8918484a1a381a0818031)) = box17503_4_gram212_run0 := by decide +kernel

private def box17503_4_gram212_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram212_run0.bind (run row17503Orientation.signs 8 0x312021a932a89276a28597a172a1a251a94182a021a0))).map Grid.toRows)
private def box17503_4_gram212_run8 : Option (Grid 11) := box17503_4_gram212_run8Rows.map Grid.ofRows
private theorem box17503_4_gram212_run8_eq : (box17503_4_gram212_run0.bind (run row17503Orientation.signs 8 0x312021a932a89276a28597a172a1a251a94182a021a0)) = box17503_4_gram212_run8 := by decide +kernel

private def box17503_4_gram212_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram212_run8.bind (run row17503Orientation.signs 3 0x312021a932a8))).map Grid.toRows)
private def box17503_4_gram212_run16 : Option (Grid 11) := box17503_4_gram212_run16Rows.map Grid.ofRows
private theorem box17503_4_gram212_run16_eq : (box17503_4_gram212_run8.bind (run row17503Orientation.signs 3 0x312021a932a8)) = box17503_4_gram212_run16 := by decide +kernel

private theorem box17503_4_gram212_run : box17503_4_gram210_right.bind (run row17503Orientation.signs 19 0x312021a932a89276a28597a172a1a251a94182a021a0512051a850a8918484a1a381a0818031) = box17503_4_gram212_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x312021a932a89276a28597a172a1a251a94182a021a0512051a850a8918484a1a381a0818031 box17503_4_gram212_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x312021a932a89276a28597a172a1a251a94182a021a0 box17503_4_gram212_run8_eq (box17503_4_gram212_run16_eq))

def box17503_4_gram212 : Tree 11 := .close 19 0x312021a932a89276a28597a172a1a251a94182a021a0512051a850a8918484a1a381a0818031
private theorem box17503_4_gram212_checked : box17503_4_gram212.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram210_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram212_run (by decide +kernel)

def box17503_4_gram210 : Tree 11 := .split 6 0xa0414031438182a5a28584a1 1 8 (159150930339178) box17503_4_gram211 box17503_4_gram212
private theorem box17503_4_gram210_checked : box17503_4_gram210.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram209_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram210_run box17503_4_gram210_left_eq box17503_4_gram210_right_eq box17503_4_gram211_checked box17503_4_gram212_checked

private def box17503_4_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram209_right.bind (run row17503Orientation.signs 8 0xa94242a14251a9212130321021a932a842989276a28597a474a1a371725182a021a082a5a98571a47453954375a154a1a25151a8938451834381a081a03153a8918484a1a381))).map Grid.toRows)
private def box17503_4_gram213_run0 : Option (Grid 11) := box17503_4_gram213_run0Rows.map Grid.ofRows
private theorem box17503_4_gram213_run0_eq : (box17503_4_gram209_right.bind (run row17503Orientation.signs 8 0xa94242a14251a9212130321021a932a842989276a28597a474a1a371725182a021a082a5a98571a47453954375a154a1a25151a8938451834381a081a03153a8918484a1a381)) = box17503_4_gram213_run0 := by decide +kernel

private def box17503_4_gram213_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram213_run0.bind (run row17503Orientation.signs 8 0xa94242a14251a9212130321021a932a842989276a28597a474a1a371725182a021a082a5a98571a47453954375a154a1a25151a89384))).map Grid.toRows)
private def box17503_4_gram213_run8 : Option (Grid 11) := box17503_4_gram213_run8Rows.map Grid.ofRows
private theorem box17503_4_gram213_run8_eq : (box17503_4_gram213_run0.bind (run row17503Orientation.signs 8 0xa94242a14251a9212130321021a932a842989276a28597a474a1a371725182a021a082a5a98571a47453954375a154a1a25151a89384)) = box17503_4_gram213_run8 := by decide +kernel

private def box17503_4_gram213_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram213_run8.bind (run row17503Orientation.signs 8 0xa94242a14251a9212130321021a932a842989276a28597a474a1a371725182a021a082a5a985))).map Grid.toRows)
private def box17503_4_gram213_run16 : Option (Grid 11) := box17503_4_gram213_run16Rows.map Grid.ofRows
private theorem box17503_4_gram213_run16_eq : (box17503_4_gram213_run8.bind (run row17503Orientation.signs 8 0xa94242a14251a9212130321021a932a842989276a28597a474a1a371725182a021a082a5a985)) = box17503_4_gram213_run16 := by decide +kernel

private def box17503_4_gram213_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram213_run16.bind (run row17503Orientation.signs 8 0xa94242a14251a9212130321021a932a842989276a285))).map Grid.toRows)
private def box17503_4_gram213_run24 : Option (Grid 11) := box17503_4_gram213_run24Rows.map Grid.ofRows
private theorem box17503_4_gram213_run24_eq : (box17503_4_gram213_run16.bind (run row17503Orientation.signs 8 0xa94242a14251a9212130321021a932a842989276a285)) = box17503_4_gram213_run24 := by decide +kernel

private def box17503_4_gram213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram213_run24.bind (run row17503Orientation.signs 3 0xa94242a14251))).map Grid.toRows)
private def box17503_4_gram213_run32 : Option (Grid 11) := box17503_4_gram213_run32Rows.map Grid.ofRows
private theorem box17503_4_gram213_run32_eq : (box17503_4_gram213_run24.bind (run row17503Orientation.signs 3 0xa94242a14251)) = box17503_4_gram213_run32 := by decide +kernel

private theorem box17503_4_gram213_run : box17503_4_gram209_right.bind (run row17503Orientation.signs 35 0xa94242a14251a9212130321021a932a842989276a28597a474a1a371725182a021a082a5a98571a47453954375a154a1a25151a8938451834381a081a03153a8918484a1a381) = box17503_4_gram213_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa94242a14251a9212130321021a932a842989276a28597a474a1a371725182a021a082a5a98571a47453954375a154a1a25151a8938451834381a081a03153a8918484a1a381 box17503_4_gram213_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa94242a14251a9212130321021a932a842989276a28597a474a1a371725182a021a082a5a98571a47453954375a154a1a25151a89384 box17503_4_gram213_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa94242a14251a9212130321021a932a842989276a28597a474a1a371725182a021a082a5a985 box17503_4_gram213_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa94242a14251a9212130321021a932a842989276a285 box17503_4_gram213_run24_eq (box17503_4_gram213_run32_eq))))

def box17503_4_gram213 : Tree 11 := .close 35 0xa94242a14251a9212130321021a932a842989276a28597a474a1a371725182a021a082a5a98571a47453954375a154a1a25151a8938451834381a081a03153a8918484a1a381
private theorem box17503_4_gram213_checked : box17503_4_gram213.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram209_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram213_run (by decide +kernel)

def box17503_4_gram209 : Tree 11 := .split 2 0x75a1a371 8 10 (-132287420100098) box17503_4_gram210 box17503_4_gram213
private theorem box17503_4_gram209_checked : box17503_4_gram209.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram208_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram209_run box17503_4_gram209_left_eq box17503_4_gram209_right_eq box17503_4_gram210_checked box17503_4_gram213_checked

private def box17503_4_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram208_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_4_gram214_run0 : Option (Grid 11) := box17503_4_gram214_run0Rows.map Grid.ofRows
private theorem box17503_4_gram214_run0_eq : (box17503_4_gram208_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_4_gram214_run0 := by decide +kernel

private theorem box17503_4_gram214_run : box17503_4_gram208_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_4_gram214_run0 :=
  box17503_4_gram214_run0_eq

private def box17503_4_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram214_run0 0 0 8 10 (-132287420100098) false).map Grid.toRows)
private def box17503_4_gram214_left : Option (Grid 11) := box17503_4_gram214_leftRows.map Grid.ofRows
private theorem box17503_4_gram214_left_eq : splitChild? row17503Orientation.signs box17503_4_gram214_run0 0 0 8 10 (-132287420100098) false = box17503_4_gram214_left := by decide +kernel

private def box17503_4_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram214_run0 0 0 8 10 (-132287420100098) true).map Grid.toRows)
private def box17503_4_gram214_right : Option (Grid 11) := box17503_4_gram214_rightRows.map Grid.ofRows
private theorem box17503_4_gram214_right_eq : splitChild? row17503Orientation.signs box17503_4_gram214_run0 0 0 8 10 (-132287420100098) true = box17503_4_gram214_right := by decide +kernel

private def box17503_4_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram214_left.bind (run row17503Orientation.signs 8 0xa341a0414031908393814381a94191a882a5a28584a1))).map Grid.toRows)
private def box17503_4_gram215_run0 : Option (Grid 11) := box17503_4_gram215_run0Rows.map Grid.ofRows
private theorem box17503_4_gram215_run0_eq : (box17503_4_gram214_left.bind (run row17503Orientation.signs 8 0xa341a0414031908393814381a94191a882a5a28584a1)) = box17503_4_gram215_run0 := by decide +kernel

private def box17503_4_gram215_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram215_run0.bind (run row17503Orientation.signs 3 0xa341a0414031))).map Grid.toRows)
private def box17503_4_gram215_run8 : Option (Grid 11) := box17503_4_gram215_run8Rows.map Grid.ofRows
private theorem box17503_4_gram215_run8_eq : (box17503_4_gram215_run0.bind (run row17503Orientation.signs 3 0xa341a0414031)) = box17503_4_gram215_run8 := by decide +kernel

private theorem box17503_4_gram215_run : box17503_4_gram214_left.bind (run row17503Orientation.signs 11 0xa341a0414031908393814381a94191a882a5a28584a1) = box17503_4_gram215_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa341a0414031908393814381a94191a882a5a28584a1 box17503_4_gram215_run0_eq (box17503_4_gram215_run8_eq)

private def box17503_4_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram215_run8 0 0 1 8 (159150930339178) false).map Grid.toRows)
private def box17503_4_gram215_left : Option (Grid 11) := box17503_4_gram215_leftRows.map Grid.ofRows
private theorem box17503_4_gram215_left_eq : splitChild? row17503Orientation.signs box17503_4_gram215_run8 0 0 1 8 (159150930339178) false = box17503_4_gram215_left := by decide +kernel

private def box17503_4_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram215_run8 0 0 1 8 (159150930339178) true).map Grid.toRows)
private def box17503_4_gram215_right : Option (Grid 11) := box17503_4_gram215_rightRows.map Grid.ofRows
private theorem box17503_4_gram215_right_eq : splitChild? row17503Orientation.signs box17503_4_gram215_run8 0 0 1 8 (159150930339178) true = box17503_4_gram215_right := by decide +kernel

private def box17503_4_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram215_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0a980512051a850a89184908484a190a140a1a0818031))).map Grid.toRows)
private def box17503_4_gram216_run0 : Option (Grid 11) := box17503_4_gram216_run0Rows.map Grid.ofRows
private theorem box17503_4_gram216_run0_eq : (box17503_4_gram215_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0a980512051a850a89184908484a190a140a1a0818031)) = box17503_4_gram216_run0 := by decide +kernel

private def box17503_4_gram216_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram216_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0a980512051a8))).map Grid.toRows)
private def box17503_4_gram216_run8 : Option (Grid 11) := box17503_4_gram216_run8Rows.map Grid.ofRows
private theorem box17503_4_gram216_run8_eq : (box17503_4_gram216_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0a980512051a8)) = box17503_4_gram216_run8 := by decide +kernel

private def box17503_4_gram216_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram216_run8.bind (run row17503Orientation.signs 3 0x21a77296a285))).map Grid.toRows)
private def box17503_4_gram216_run16 : Option (Grid 11) := box17503_4_gram216_run16Rows.map Grid.ofRows
private theorem box17503_4_gram216_run16_eq : (box17503_4_gram216_run8.bind (run row17503Orientation.signs 3 0x21a77296a285)) = box17503_4_gram216_run16 := by decide +kernel

private theorem box17503_4_gram216_run : box17503_4_gram215_left.bind (run row17503Orientation.signs 19 0x21a77296a28597a192a1a25182a021a0a980512051a850a89184908484a190a140a1a0818031) = box17503_4_gram216_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x21a77296a28597a192a1a25182a021a0a980512051a850a89184908484a190a140a1a0818031 box17503_4_gram216_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x21a77296a28597a192a1a25182a021a0a980512051a8 box17503_4_gram216_run8_eq (box17503_4_gram216_run16_eq))

def box17503_4_gram216 : Tree 11 := .close 19 0x21a77296a28597a192a1a25182a021a0a980512051a850a89184908484a190a140a1a0818031
private theorem box17503_4_gram216_checked : box17503_4_gram216.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram215_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram216_run (by decide +kernel)

private def box17503_4_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram215_right.bind (run row17503Orientation.signs 8 0x217661946453659263729172976292a1a271a25172512130321021a932a87296927675a154a192a172a1a25121a051a8519871a47453954397a175a154a14381a941a041403153a891a851a884a1a38193814381a08184318031))).map Grid.toRows)
private def box17503_4_gram217_run0 : Option (Grid 11) := box17503_4_gram217_run0Rows.map Grid.ofRows
private theorem box17503_4_gram217_run0_eq : (box17503_4_gram215_right.bind (run row17503Orientation.signs 8 0x217661946453659263729172976292a1a271a25172512130321021a932a87296927675a154a192a172a1a25121a051a8519871a47453954397a175a154a14381a941a041403153a891a851a884a1a38193814381a08184318031)) = box17503_4_gram217_run0 := by decide +kernel

private def box17503_4_gram217_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram217_run0.bind (run row17503Orientation.signs 8 0x217661946453659263729172976292a1a271a25172512130321021a932a87296927675a154a192a172a1a25121a051a8519871a47453954397a175a154a14381a941a041403153a891a8))).map Grid.toRows)
private def box17503_4_gram217_run8 : Option (Grid 11) := box17503_4_gram217_run8Rows.map Grid.ofRows
private theorem box17503_4_gram217_run8_eq : (box17503_4_gram217_run0.bind (run row17503Orientation.signs 8 0x217661946453659263729172976292a1a271a25172512130321021a932a87296927675a154a192a172a1a25121a051a8519871a47453954397a175a154a14381a941a041403153a891a8)) = box17503_4_gram217_run8 := by decide +kernel

private def box17503_4_gram217_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram217_run8.bind (run row17503Orientation.signs 8 0x217661946453659263729172976292a1a271a25172512130321021a932a87296927675a154a192a172a1a25121a051a8519871a47453954397a1))).map Grid.toRows)
private def box17503_4_gram217_run16 : Option (Grid 11) := box17503_4_gram217_run16Rows.map Grid.ofRows
private theorem box17503_4_gram217_run16_eq : (box17503_4_gram217_run8.bind (run row17503Orientation.signs 8 0x217661946453659263729172976292a1a271a25172512130321021a932a87296927675a154a192a172a1a25121a051a8519871a47453954397a1)) = box17503_4_gram217_run16 := by decide +kernel

private def box17503_4_gram217_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram217_run16.bind (run row17503Orientation.signs 8 0x217661946453659263729172976292a1a271a25172512130321021a932a87296927675a154a192a172a1))).map Grid.toRows)
private def box17503_4_gram217_run24 : Option (Grid 11) := box17503_4_gram217_run24Rows.map Grid.ofRows
private theorem box17503_4_gram217_run24_eq : (box17503_4_gram217_run16.bind (run row17503Orientation.signs 8 0x217661946453659263729172976292a1a271a25172512130321021a932a87296927675a154a192a172a1)) = box17503_4_gram217_run24 := by decide +kernel

private def box17503_4_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram217_run24.bind (run row17503Orientation.signs 8 0x217661946453659263729172976292a1a271a251725121303210))).map Grid.toRows)
private def box17503_4_gram217_run32 : Option (Grid 11) := box17503_4_gram217_run32Rows.map Grid.ofRows
private theorem box17503_4_gram217_run32_eq : (box17503_4_gram217_run24.bind (run row17503Orientation.signs 8 0x217661946453659263729172976292a1a271a251725121303210)) = box17503_4_gram217_run32 := by decide +kernel

private def box17503_4_gram217_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram217_run32.bind (run row17503Orientation.signs 5 0x21766194645365926372))).map Grid.toRows)
private def box17503_4_gram217_run40 : Option (Grid 11) := box17503_4_gram217_run40Rows.map Grid.ofRows
private theorem box17503_4_gram217_run40_eq : (box17503_4_gram217_run32.bind (run row17503Orientation.signs 5 0x21766194645365926372)) = box17503_4_gram217_run40 := by decide +kernel

private theorem box17503_4_gram217_run : box17503_4_gram215_right.bind (run row17503Orientation.signs 45 0x217661946453659263729172976292a1a271a25172512130321021a932a87296927675a154a192a172a1a25121a051a8519871a47453954397a175a154a14381a941a041403153a891a851a884a1a38193814381a08184318031) = box17503_4_gram217_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x217661946453659263729172976292a1a271a25172512130321021a932a87296927675a154a192a172a1a25121a051a8519871a47453954397a175a154a14381a941a041403153a891a851a884a1a38193814381a08184318031 box17503_4_gram217_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x217661946453659263729172976292a1a271a25172512130321021a932a87296927675a154a192a172a1a25121a051a8519871a47453954397a175a154a14381a941a041403153a891a8 box17503_4_gram217_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x217661946453659263729172976292a1a271a25172512130321021a932a87296927675a154a192a172a1a25121a051a8519871a47453954397a1 box17503_4_gram217_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x217661946453659263729172976292a1a271a25172512130321021a932a87296927675a154a192a172a1 box17503_4_gram217_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x217661946453659263729172976292a1a271a251725121303210 box17503_4_gram217_run32_eq (box17503_4_gram217_run40_eq)))))

def box17503_4_gram217 : Tree 11 := .close 45 0x217661946453659263729172976292a1a271a25172512130321021a932a87296927675a154a192a172a1a25121a051a8519871a47453954397a175a154a14381a941a041403153a891a851a884a1a38193814381a08184318031
private theorem box17503_4_gram217_checked : box17503_4_gram217.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram215_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram217_run (by decide +kernel)

def box17503_4_gram215 : Tree 11 := .split 11 0xa341a0414031908393814381a94191a882a5a28584a1 1 8 (159150930339178) box17503_4_gram216 box17503_4_gram217
private theorem box17503_4_gram215_checked : box17503_4_gram215.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram214_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram215_run box17503_4_gram215_left_eq box17503_4_gram215_right_eq box17503_4_gram216_checked box17503_4_gram217_checked

private def box17503_4_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram214_right.bind (run row17503Orientation.signs 2 0xa083a381))).map Grid.toRows)
private def box17503_4_gram218_run0 : Option (Grid 11) := box17503_4_gram218_run0Rows.map Grid.ofRows
private theorem box17503_4_gram218_run0_eq : (box17503_4_gram214_right.bind (run row17503Orientation.signs 2 0xa083a381)) = box17503_4_gram218_run0 := by decide +kernel

private theorem box17503_4_gram218_run : box17503_4_gram214_right.bind (run row17503Orientation.signs 2 0xa083a381) = box17503_4_gram218_run0 :=
  box17503_4_gram218_run0_eq

private def box17503_4_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram218_run0 0 0 1 8 (159150930339178) false).map Grid.toRows)
private def box17503_4_gram218_left : Option (Grid 11) := box17503_4_gram218_leftRows.map Grid.ofRows
private theorem box17503_4_gram218_left_eq : splitChild? row17503Orientation.signs box17503_4_gram218_run0 0 0 1 8 (159150930339178) false = box17503_4_gram218_left := by decide +kernel

private def box17503_4_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram218_run0 0 0 1 8 (159150930339178) true).map Grid.toRows)
private def box17503_4_gram218_right : Option (Grid 11) := box17503_4_gram218_rightRows.map Grid.ofRows
private theorem box17503_4_gram218_right_eq : splitChild? row17503Orientation.signs box17503_4_gram218_run0 0 0 1 8 (159150930339178) true = box17503_4_gram218_right := by decide +kernel

private def box17503_4_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram218_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a981a251215051a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_4_gram219_run0 : Option (Grid 11) := box17503_4_gram219_run0Rows.map Grid.ofRows
private theorem box17503_4_gram219_run0_eq : (box17503_4_gram218_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a981a251215051a850a8918484a1a0818031)) = box17503_4_gram219_run0 := by decide +kernel

private def box17503_4_gram219_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram219_run0.bind (run row17503Orientation.signs 5 0x927697a192a172a1a981))).map Grid.toRows)
private def box17503_4_gram219_run8 : Option (Grid 11) := box17503_4_gram219_run8Rows.map Grid.ofRows
private theorem box17503_4_gram219_run8_eq : (box17503_4_gram219_run0.bind (run row17503Orientation.signs 5 0x927697a192a172a1a981)) = box17503_4_gram219_run8 := by decide +kernel

private theorem box17503_4_gram219_run : box17503_4_gram218_left.bind (run row17503Orientation.signs 13 0x927697a192a172a1a981a251215051a850a8918484a1a0818031) = box17503_4_gram219_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x927697a192a172a1a981a251215051a850a8918484a1a0818031 box17503_4_gram219_run0_eq (box17503_4_gram219_run8_eq)

def box17503_4_gram219 : Tree 11 := .close 13 0x927697a192a172a1a981a251215051a850a8918484a1a0818031
private theorem box17503_4_gram219_checked : box17503_4_gram219.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram218_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram219_run (by decide +kernel)

private def box17503_4_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram218_right.bind (run row17503Orientation.signs 8 0x927692a172a1a25121a051a8a28597a1a94182a0512050a8918484a1a0818031))).map Grid.toRows)
private def box17503_4_gram220_run0 : Option (Grid 11) := box17503_4_gram220_run0Rows.map Grid.ofRows
private theorem box17503_4_gram220_run0_eq : (box17503_4_gram218_right.bind (run row17503Orientation.signs 8 0x927692a172a1a25121a051a8a28597a1a94182a0512050a8918484a1a0818031)) = box17503_4_gram220_run0 := by decide +kernel

private def box17503_4_gram220_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram220_run0.bind (run row17503Orientation.signs 8 0x927692a172a1a25121a051a8a28597a1))).map Grid.toRows)
private def box17503_4_gram220_run8 : Option (Grid 11) := box17503_4_gram220_run8Rows.map Grid.ofRows
private theorem box17503_4_gram220_run8_eq : (box17503_4_gram220_run0.bind (run row17503Orientation.signs 8 0x927692a172a1a25121a051a8a28597a1)) = box17503_4_gram220_run8 := by decide +kernel

private theorem box17503_4_gram220_run : box17503_4_gram218_right.bind (run row17503Orientation.signs 16 0x927692a172a1a25121a051a8a28597a1a94182a0512050a8918484a1a0818031) = box17503_4_gram220_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x927692a172a1a25121a051a8a28597a1a94182a0512050a8918484a1a0818031 box17503_4_gram220_run0_eq (box17503_4_gram220_run8_eq)

def box17503_4_gram220 : Tree 11 := .close 16 0x927692a172a1a25121a051a8a28597a1a94182a0512050a8918484a1a0818031
private theorem box17503_4_gram220_checked : box17503_4_gram220.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram218_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram220_run (by decide +kernel)

def box17503_4_gram218 : Tree 11 := .split 2 0xa083a381 1 8 (159150930339178) box17503_4_gram219 box17503_4_gram220
private theorem box17503_4_gram218_checked : box17503_4_gram218.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram214_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram218_run box17503_4_gram218_left_eq box17503_4_gram218_right_eq box17503_4_gram219_checked box17503_4_gram220_checked

def box17503_4_gram214 : Tree 11 := .split 2 0x91a451a4 8 10 (-132287420100098) box17503_4_gram215 box17503_4_gram218
private theorem box17503_4_gram214_checked : box17503_4_gram214.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram208_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram214_run box17503_4_gram214_left_eq box17503_4_gram214_right_eq box17503_4_gram215_checked box17503_4_gram218_checked

def box17503_4_gram208 : Tree 11 := .split 2 0x51a88031 1 10 (81023708771912) box17503_4_gram209 box17503_4_gram214
private theorem box17503_4_gram208_checked : box17503_4_gram208.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram207_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram208_run box17503_4_gram208_left_eq box17503_4_gram208_right_eq box17503_4_gram209_checked box17503_4_gram214_checked

private def box17503_4_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram207_right.bind (run row17503Orientation.signs 2 0x84318031))).map Grid.toRows)
private def box17503_4_gram221_run0 : Option (Grid 11) := box17503_4_gram221_run0Rows.map Grid.ofRows
private theorem box17503_4_gram221_run0_eq : (box17503_4_gram207_right.bind (run row17503Orientation.signs 2 0x84318031)) = box17503_4_gram221_run0 := by decide +kernel

private theorem box17503_4_gram221_run : box17503_4_gram207_right.bind (run row17503Orientation.signs 2 0x84318031) = box17503_4_gram221_run0 :=
  box17503_4_gram221_run0_eq

private def box17503_4_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram221_run0 0 0 1 10 (81023708771912) false).map Grid.toRows)
private def box17503_4_gram221_left : Option (Grid 11) := box17503_4_gram221_leftRows.map Grid.ofRows
private theorem box17503_4_gram221_left_eq : splitChild? row17503Orientation.signs box17503_4_gram221_run0 0 0 1 10 (81023708771912) false = box17503_4_gram221_left := by decide +kernel

private def box17503_4_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram221_run0 0 0 1 10 (81023708771912) true).map Grid.toRows)
private def box17503_4_gram221_right : Option (Grid 11) := box17503_4_gram221_rightRows.map Grid.ofRows
private theorem box17503_4_gram221_right_eq : splitChild? row17503Orientation.signs box17503_4_gram221_run0 0 0 1 10 (81023708771912) true = box17503_4_gram221_right := by decide +kernel

private def box17503_4_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram221_left.bind (run row17503Orientation.signs 6 0xa341a0414031438184a1a371))).map Grid.toRows)
private def box17503_4_gram222_run0 : Option (Grid 11) := box17503_4_gram222_run0Rows.map Grid.ofRows
private theorem box17503_4_gram222_run0_eq : (box17503_4_gram221_left.bind (run row17503Orientation.signs 6 0xa341a0414031438184a1a371)) = box17503_4_gram222_run0 := by decide +kernel

private theorem box17503_4_gram222_run : box17503_4_gram221_left.bind (run row17503Orientation.signs 6 0xa341a0414031438184a1a371) = box17503_4_gram222_run0 :=
  box17503_4_gram222_run0_eq

private def box17503_4_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram222_run0 0 0 8 10 (-132287420100098) false).map Grid.toRows)
private def box17503_4_gram222_left : Option (Grid 11) := box17503_4_gram222_leftRows.map Grid.ofRows
private theorem box17503_4_gram222_left_eq : splitChild? row17503Orientation.signs box17503_4_gram222_run0 0 0 8 10 (-132287420100098) false = box17503_4_gram222_left := by decide +kernel

private def box17503_4_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram222_run0 0 0 8 10 (-132287420100098) true).map Grid.toRows)
private def box17503_4_gram222_right : Option (Grid 11) := box17503_4_gram222_rightRows.map Grid.ofRows
private theorem box17503_4_gram222_right_eq : splitChild? row17503Orientation.signs box17503_4_gram222_run0 0 0 8 10 (-132287420100098) true = box17503_4_gram222_right := by decide +kernel

private def box17503_4_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram222_left.bind (run row17503Orientation.signs 8 0xa285a27182312130321032a8729682a592a172a1a27182312130a31032a8729682a571a4a08274a192a1a2713210729682a5745375a154a192a1a27121a0512050a8729692a1a271a341a0414031729697a192a14381a94121a053a891a851a8a28584a1a081))).map Grid.toRows)
private def box17503_4_gram223_run0 : Option (Grid 11) := box17503_4_gram223_run0Rows.map Grid.ofRows
private theorem box17503_4_gram223_run0_eq : (box17503_4_gram222_left.bind (run row17503Orientation.signs 8 0xa285a27182312130321032a8729682a592a172a1a27182312130a31032a8729682a571a4a08274a192a1a2713210729682a5745375a154a192a1a27121a0512050a8729692a1a271a341a0414031729697a192a14381a94121a053a891a851a8a28584a1a081)) = box17503_4_gram223_run0 := by decide +kernel

private def box17503_4_gram223_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram223_run0.bind (run row17503Orientation.signs 8 0xa285a27182312130321032a8729682a592a172a1a27182312130a31032a8729682a571a4a08274a192a1a2713210729682a5745375a154a192a1a27121a0512050a8729692a1a271a341a0414031729697a192a14381))).map Grid.toRows)
private def box17503_4_gram223_run8 : Option (Grid 11) := box17503_4_gram223_run8Rows.map Grid.ofRows
private theorem box17503_4_gram223_run8_eq : (box17503_4_gram223_run0.bind (run row17503Orientation.signs 8 0xa285a27182312130321032a8729682a592a172a1a27182312130a31032a8729682a571a4a08274a192a1a2713210729682a5745375a154a192a1a27121a0512050a8729692a1a271a341a0414031729697a192a14381)) = box17503_4_gram223_run8 := by decide +kernel

private def box17503_4_gram223_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram223_run8.bind (run row17503Orientation.signs 8 0xa285a27182312130321032a8729682a592a172a1a27182312130a31032a8729682a571a4a08274a192a1a2713210729682a5745375a154a192a1a27121a0512050a8729692a1))).map Grid.toRows)
private def box17503_4_gram223_run16 : Option (Grid 11) := box17503_4_gram223_run16Rows.map Grid.ofRows
private theorem box17503_4_gram223_run16_eq : (box17503_4_gram223_run8.bind (run row17503Orientation.signs 8 0xa285a27182312130321032a8729682a592a172a1a27182312130a31032a8729682a571a4a08274a192a1a2713210729682a5745375a154a192a1a27121a0512050a8729692a1)) = box17503_4_gram223_run16 := by decide +kernel

private def box17503_4_gram223_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram223_run16.bind (run row17503Orientation.signs 8 0xa285a27182312130321032a8729682a592a172a1a27182312130a31032a8729682a571a4a08274a192a1a2713210729682a5745375a1))).map Grid.toRows)
private def box17503_4_gram223_run24 : Option (Grid 11) := box17503_4_gram223_run24Rows.map Grid.ofRows
private theorem box17503_4_gram223_run24_eq : (box17503_4_gram223_run16.bind (run row17503Orientation.signs 8 0xa285a27182312130321032a8729682a592a172a1a27182312130a31032a8729682a571a4a08274a192a1a2713210729682a5745375a1)) = box17503_4_gram223_run24 := by decide +kernel

private def box17503_4_gram223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram223_run24.bind (run row17503Orientation.signs 8 0xa285a27182312130321032a8729682a592a172a1a27182312130a31032a8729682a571a4a082))).map Grid.toRows)
private def box17503_4_gram223_run32 : Option (Grid 11) := box17503_4_gram223_run32Rows.map Grid.ofRows
private theorem box17503_4_gram223_run32_eq : (box17503_4_gram223_run24.bind (run row17503Orientation.signs 8 0xa285a27182312130321032a8729682a592a172a1a27182312130a31032a8729682a571a4a082)) = box17503_4_gram223_run32 := by decide +kernel

private def box17503_4_gram223_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram223_run32.bind (run row17503Orientation.signs 8 0xa285a27182312130321032a8729682a592a172a1a271))).map Grid.toRows)
private def box17503_4_gram223_run40 : Option (Grid 11) := box17503_4_gram223_run40Rows.map Grid.ofRows
private theorem box17503_4_gram223_run40_eq : (box17503_4_gram223_run32.bind (run row17503Orientation.signs 8 0xa285a27182312130321032a8729682a592a172a1a271)) = box17503_4_gram223_run40 := by decide +kernel

private def box17503_4_gram223_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram223_run40.bind (run row17503Orientation.signs 3 0xa285a2718231))).map Grid.toRows)
private def box17503_4_gram223_run48 : Option (Grid 11) := box17503_4_gram223_run48Rows.map Grid.ofRows
private theorem box17503_4_gram223_run48_eq : (box17503_4_gram223_run40.bind (run row17503Orientation.signs 3 0xa285a2718231)) = box17503_4_gram223_run48 := by decide +kernel

private theorem box17503_4_gram223_run : box17503_4_gram222_left.bind (run row17503Orientation.signs 51 0xa285a27182312130321032a8729682a592a172a1a27182312130a31032a8729682a571a4a08274a192a1a2713210729682a5745375a154a192a1a27121a0512050a8729692a1a271a341a0414031729697a192a14381a94121a053a891a851a8a28584a1a081) = box17503_4_gram223_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0xa285a27182312130321032a8729682a592a172a1a27182312130a31032a8729682a571a4a08274a192a1a2713210729682a5745375a154a192a1a27121a0512050a8729692a1a271a341a0414031729697a192a14381a94121a053a891a851a8a28584a1a081 box17503_4_gram223_run0_eq (run_from_eq row17503Orientation.signs 8 35 0xa285a27182312130321032a8729682a592a172a1a27182312130a31032a8729682a571a4a08274a192a1a2713210729682a5745375a154a192a1a27121a0512050a8729692a1a271a341a0414031729697a192a14381 box17503_4_gram223_run8_eq (run_from_eq row17503Orientation.signs 8 27 0xa285a27182312130321032a8729682a592a172a1a27182312130a31032a8729682a571a4a08274a192a1a2713210729682a5745375a154a192a1a27121a0512050a8729692a1 box17503_4_gram223_run16_eq (run_from_eq row17503Orientation.signs 8 19 0xa285a27182312130321032a8729682a592a172a1a27182312130a31032a8729682a571a4a08274a192a1a2713210729682a5745375a1 box17503_4_gram223_run24_eq (run_from_eq row17503Orientation.signs 8 11 0xa285a27182312130321032a8729682a592a172a1a27182312130a31032a8729682a571a4a082 box17503_4_gram223_run32_eq (run_from_eq row17503Orientation.signs 8 3 0xa285a27182312130321032a8729682a592a172a1a271 box17503_4_gram223_run40_eq (box17503_4_gram223_run48_eq))))))

def box17503_4_gram223 : Tree 11 := .close 51 0xa285a27182312130321032a8729682a592a172a1a27182312130a31032a8729682a571a4a08274a192a1a2713210729682a5745375a154a192a1a27121a0512050a8729692a1a271a341a0414031729697a192a14381a94121a053a891a851a8a28584a1a081
private theorem box17503_4_gram223_checked : box17503_4_gram223.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram222_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram223_run (by decide +kernel)

private theorem box17503_4_gram224_run : box17503_4_gram222_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram222_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram222_right

private def box17503_4_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram222_right 0 0 1 8 (183961682953278) false).map Grid.toRows)
private def box17503_4_gram224_left : Option (Grid 11) := box17503_4_gram224_leftRows.map Grid.ofRows
private theorem box17503_4_gram224_left_eq : splitChild? row17503Orientation.signs box17503_4_gram222_right 0 0 1 8 (183961682953278) false = box17503_4_gram224_left := by decide +kernel

private def box17503_4_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram222_right 0 0 1 8 (183961682953278) true).map Grid.toRows)
private def box17503_4_gram224_right : Option (Grid 11) := box17503_4_gram224_rightRows.map Grid.ofRows
private theorem box17503_4_gram224_right_eq : splitChild? row17503Orientation.signs box17503_4_gram222_right 0 0 1 8 (183961682953278) true = box17503_4_gram224_right := by decide +kernel

private def box17503_4_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram224_left.bind (run row17503Orientation.signs 8 0xa21021a99276a9859785954375a154a172a1a251873121a051a8518771a4938487a175a174a17481438153a851a887a384a1a381a0818031))).map Grid.toRows)
private def box17503_4_gram225_run0 : Option (Grid 11) := box17503_4_gram225_run0Rows.map Grid.ofRows
private theorem box17503_4_gram225_run0_eq : (box17503_4_gram224_left.bind (run row17503Orientation.signs 8 0xa21021a99276a9859785954375a154a172a1a251873121a051a8518771a4938487a175a174a17481438153a851a887a384a1a381a0818031)) = box17503_4_gram225_run0 := by decide +kernel

private def box17503_4_gram225_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram225_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a9859785954375a154a172a1a251873121a051a8518771a4938487a175a174a17481))).map Grid.toRows)
private def box17503_4_gram225_run8 : Option (Grid 11) := box17503_4_gram225_run8Rows.map Grid.ofRows
private theorem box17503_4_gram225_run8_eq : (box17503_4_gram225_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a9859785954375a154a172a1a251873121a051a8518771a4938487a175a174a17481)) = box17503_4_gram225_run8 := by decide +kernel

private def box17503_4_gram225_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram225_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a9859785954375a154a172a1a251873121a0))).map Grid.toRows)
private def box17503_4_gram225_run16 : Option (Grid 11) := box17503_4_gram225_run16Rows.map Grid.ofRows
private theorem box17503_4_gram225_run16_eq : (box17503_4_gram225_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a9859785954375a154a172a1a251873121a0)) = box17503_4_gram225_run16 := by decide +kernel

private def box17503_4_gram225_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram225_run16.bind (run row17503Orientation.signs 4 0xa21021a99276a985))).map Grid.toRows)
private def box17503_4_gram225_run24 : Option (Grid 11) := box17503_4_gram225_run24Rows.map Grid.ofRows
private theorem box17503_4_gram225_run24_eq : (box17503_4_gram225_run16.bind (run row17503Orientation.signs 4 0xa21021a99276a985)) = box17503_4_gram225_run24 := by decide +kernel

private theorem box17503_4_gram225_run : box17503_4_gram224_left.bind (run row17503Orientation.signs 28 0xa21021a99276a9859785954375a154a172a1a251873121a051a8518771a4938487a175a174a17481438153a851a887a384a1a381a0818031) = box17503_4_gram225_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa21021a99276a9859785954375a154a172a1a251873121a051a8518771a4938487a175a174a17481438153a851a887a384a1a381a0818031 box17503_4_gram225_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa21021a99276a9859785954375a154a172a1a251873121a051a8518771a4938487a175a174a17481 box17503_4_gram225_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa21021a99276a9859785954375a154a172a1a251873121a0 box17503_4_gram225_run16_eq (box17503_4_gram225_run24_eq)))

def box17503_4_gram225 : Tree 11 := .close 28 0xa21021a99276a9859785954375a154a172a1a251873121a051a8518771a4938487a175a174a17481438153a851a887a384a1a381a0818031
private theorem box17503_4_gram225_checked : box17503_4_gram225.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram224_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram225_run (by decide +kernel)

private def box17503_4_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram224_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a251823121a032105198954397a154a1a251a941a041403121a0512053a891a851a850a893844381a08184318031))).map Grid.toRows)
private def box17503_4_gram226_run0 : Option (Grid 11) := box17503_4_gram226_run0Rows.map Grid.ofRows
private theorem box17503_4_gram226_run0_eq : (box17503_4_gram224_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a251823121a032105198954397a154a1a251a941a041403121a0512053a891a851a850a893844381a08184318031)) = box17503_4_gram226_run0 := by decide +kernel

private def box17503_4_gram226_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram226_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a251823121a032105198954397a154a1a251a941a041403121a0512053a8))).map Grid.toRows)
private def box17503_4_gram226_run8 : Option (Grid 11) := box17503_4_gram226_run8Rows.map Grid.ofRows
private theorem box17503_4_gram226_run8_eq : (box17503_4_gram226_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a251823121a032105198954397a154a1a251a941a041403121a0512053a8)) = box17503_4_gram226_run8 := by decide +kernel

private def box17503_4_gram226_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram226_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a251823121a032105198954397a1))).map Grid.toRows)
private def box17503_4_gram226_run16 : Option (Grid 11) := box17503_4_gram226_run16Rows.map Grid.ofRows
private theorem box17503_4_gram226_run16_eq : (box17503_4_gram226_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a251823121a032105198954397a1)) = box17503_4_gram226_run16 := by decide +kernel

private def box17503_4_gram226_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram226_run16.bind (run row17503Orientation.signs 3 0x21a77296a285))).map Grid.toRows)
private def box17503_4_gram226_run24 : Option (Grid 11) := box17503_4_gram226_run24Rows.map Grid.ofRows
private theorem box17503_4_gram226_run24_eq : (box17503_4_gram226_run16.bind (run row17503Orientation.signs 3 0x21a77296a285)) = box17503_4_gram226_run24 := by decide +kernel

private theorem box17503_4_gram226_run : box17503_4_gram224_right.bind (run row17503Orientation.signs 27 0x21a77296a28592a1a251823121a032105198954397a154a1a251a941a041403121a0512053a891a851a850a893844381a08184318031) = box17503_4_gram226_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x21a77296a28592a1a251823121a032105198954397a154a1a251a941a041403121a0512053a891a851a850a893844381a08184318031 box17503_4_gram226_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x21a77296a28592a1a251823121a032105198954397a154a1a251a941a041403121a0512053a8 box17503_4_gram226_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x21a77296a28592a1a251823121a032105198954397a1 box17503_4_gram226_run16_eq (box17503_4_gram226_run24_eq)))

def box17503_4_gram226 : Tree 11 := .close 27 0x21a77296a28592a1a251823121a032105198954397a154a1a251a941a041403121a0512053a891a851a850a893844381a08184318031
private theorem box17503_4_gram226_checked : box17503_4_gram226.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram224_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram226_run (by decide +kernel)

def box17503_4_gram224 : Tree 11 := .split 0 0x0 1 8 (183961682953278) box17503_4_gram225 box17503_4_gram226
private theorem box17503_4_gram224_checked : box17503_4_gram224.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram222_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram224_run box17503_4_gram224_left_eq box17503_4_gram224_right_eq box17503_4_gram225_checked box17503_4_gram226_checked

def box17503_4_gram222 : Tree 11 := .split 6 0xa341a0414031438184a1a371 8 10 (-132287420100098) box17503_4_gram223 box17503_4_gram224
private theorem box17503_4_gram222_checked : box17503_4_gram222.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram221_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram222_run box17503_4_gram222_left_eq box17503_4_gram222_right_eq box17503_4_gram223_checked box17503_4_gram224_checked

private def box17503_4_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram221_right.bind (run row17503Orientation.signs 8 0xa341a041403197a175a14381a94191a851a891a451a484a1a371))).map Grid.toRows)
private def box17503_4_gram227_run0 : Option (Grid 11) := box17503_4_gram227_run0Rows.map Grid.ofRows
private theorem box17503_4_gram227_run0_eq : (box17503_4_gram221_right.bind (run row17503Orientation.signs 8 0xa341a041403197a175a14381a94191a851a891a451a484a1a371)) = box17503_4_gram227_run0 := by decide +kernel

private def box17503_4_gram227_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram227_run0.bind (run row17503Orientation.signs 5 0xa341a041403197a175a1))).map Grid.toRows)
private def box17503_4_gram227_run8 : Option (Grid 11) := box17503_4_gram227_run8Rows.map Grid.ofRows
private theorem box17503_4_gram227_run8_eq : (box17503_4_gram227_run0.bind (run row17503Orientation.signs 5 0xa341a041403197a175a1)) = box17503_4_gram227_run8 := by decide +kernel

private theorem box17503_4_gram227_run : box17503_4_gram221_right.bind (run row17503Orientation.signs 13 0xa341a041403197a175a14381a94191a851a891a451a484a1a371) = box17503_4_gram227_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa341a041403197a175a14381a94191a851a891a451a484a1a371 box17503_4_gram227_run0_eq (box17503_4_gram227_run8_eq)

private def box17503_4_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram227_run8 0 0 8 10 (-132287420100098) false).map Grid.toRows)
private def box17503_4_gram227_left : Option (Grid 11) := box17503_4_gram227_leftRows.map Grid.ofRows
private theorem box17503_4_gram227_left_eq : splitChild? row17503Orientation.signs box17503_4_gram227_run8 0 0 8 10 (-132287420100098) false = box17503_4_gram227_left := by decide +kernel

private def box17503_4_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram227_run8 0 0 8 10 (-132287420100098) true).map Grid.toRows)
private def box17503_4_gram227_right : Option (Grid 11) := box17503_4_gram227_rightRows.map Grid.ofRows
private theorem box17503_4_gram227_right_eq : splitChild? row17503Orientation.signs box17503_4_gram227_run8 0 0 8 10 (-132287420100098) true = box17503_4_gram227_right := by decide +kernel

private def box17503_4_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram227_left.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a285a271725182312130321032a85198729682a5954375a154a192a1a27121a051987296954354a192a1a27151987296954354a192a172a121a0a31053a8519871a4954374a154a1a341a041403153a851987483954354a193814381a941a31053a891a851a8a28587a184a1a081))).map Grid.toRows)
private def box17503_4_gram228_run0 : Option (Grid 11) := box17503_4_gram228_run0Rows.map Grid.ofRows
private theorem box17503_4_gram228_run0_eq : (box17503_4_gram227_left.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a285a271725182312130321032a85198729682a5954375a154a192a1a27121a051987296954354a192a1a27151987296954354a192a172a121a0a31053a8519871a4954374a154a1a341a041403153a851987483954354a193814381a941a31053a891a851a8a28587a184a1a081)) = box17503_4_gram228_run0 := by decide +kernel

private def box17503_4_gram228_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram228_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a285a271725182312130321032a85198729682a5954375a154a192a1a27121a051987296954354a192a1a27151987296954354a192a172a121a0a31053a8519871a4954374a154a1a341a041403153a851987483954354a193814381a941))).map Grid.toRows)
private def box17503_4_gram228_run8 : Option (Grid 11) := box17503_4_gram228_run8Rows.map Grid.ofRows
private theorem box17503_4_gram228_run8_eq : (box17503_4_gram228_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a285a271725182312130321032a85198729682a5954375a154a192a1a27121a051987296954354a192a1a27151987296954354a192a172a121a0a31053a8519871a4954374a154a1a341a041403153a851987483954354a193814381a941)) = box17503_4_gram228_run8 := by decide +kernel

private def box17503_4_gram228_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram228_run8.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a285a271725182312130321032a85198729682a5954375a154a192a1a27121a051987296954354a192a1a27151987296954354a192a172a121a0a31053a8519871a4954374a154a1a341a0414031))).map Grid.toRows)
private def box17503_4_gram228_run16 : Option (Grid 11) := box17503_4_gram228_run16Rows.map Grid.ofRows
private theorem box17503_4_gram228_run16_eq : (box17503_4_gram228_run8.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a285a271725182312130321032a85198729682a5954375a154a192a1a27121a051987296954354a192a1a27151987296954354a192a172a121a0a31053a8519871a4954374a154a1a341a0414031)) = box17503_4_gram228_run16 := by decide +kernel

private def box17503_4_gram228_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram228_run16.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a285a271725182312130321032a85198729682a5954375a154a192a1a27121a051987296954354a192a1a27151987296954354a192a172a121a0a31053a8))).map Grid.toRows)
private def box17503_4_gram228_run24 : Option (Grid 11) := box17503_4_gram228_run24Rows.map Grid.ofRows
private theorem box17503_4_gram228_run24_eq : (box17503_4_gram228_run16.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a285a271725182312130321032a85198729682a5954375a154a192a1a27121a051987296954354a192a1a27151987296954354a192a172a121a0a31053a8)) = box17503_4_gram228_run24 := by decide +kernel

private def box17503_4_gram228_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram228_run24.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a285a271725182312130321032a85198729682a5954375a154a192a1a27121a051987296954354a192a1a2715198))).map Grid.toRows)
private def box17503_4_gram228_run32 : Option (Grid 11) := box17503_4_gram228_run32Rows.map Grid.ofRows
private theorem box17503_4_gram228_run32_eq : (box17503_4_gram228_run24.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a285a271725182312130321032a85198729682a5954375a154a192a1a27121a051987296954354a192a1a2715198)) = box17503_4_gram228_run32 := by decide +kernel

private def box17503_4_gram228_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram228_run32.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a285a271725182312130321032a85198729682a5954375a154a192a1a271))).map Grid.toRows)
private def box17503_4_gram228_run40 : Option (Grid 11) := box17503_4_gram228_run40Rows.map Grid.ofRows
private theorem box17503_4_gram228_run40_eq : (box17503_4_gram228_run32.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a285a271725182312130321032a85198729682a5954375a154a192a1a271)) = box17503_4_gram228_run40 := by decide +kernel

private def box17503_4_gram228_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram228_run40.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a285a271725182312130321032a8))).map Grid.toRows)
private def box17503_4_gram228_run48 : Option (Grid 11) := box17503_4_gram228_run48Rows.map Grid.ofRows
private theorem box17503_4_gram228_run48_eq : (box17503_4_gram228_run40.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a285a271725182312130321032a8)) = box17503_4_gram228_run48 := by decide +kernel

private def box17503_4_gram228_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram228_run48.bind (run row17503Orientation.signs 4 0x312021a932a89276))).map Grid.toRows)
private def box17503_4_gram228_run56 : Option (Grid 11) := box17503_4_gram228_run56Rows.map Grid.ofRows
private theorem box17503_4_gram228_run56_eq : (box17503_4_gram228_run48.bind (run row17503Orientation.signs 4 0x312021a932a89276)) = box17503_4_gram228_run56 := by decide +kernel

private theorem box17503_4_gram228_run : box17503_4_gram227_left.bind (run row17503Orientation.signs 60 0x312021a932a8927682a5a285a271725182312130321032a85198729682a5954375a154a192a1a27121a051987296954354a192a1a27151987296954354a192a172a121a0a31053a8519871a4954374a154a1a341a041403153a851987483954354a193814381a941a31053a891a851a8a28587a184a1a081) = box17503_4_gram228_run56 :=
  run_from_eq row17503Orientation.signs 8 52 0x312021a932a8927682a5a285a271725182312130321032a85198729682a5954375a154a192a1a27121a051987296954354a192a1a27151987296954354a192a172a121a0a31053a8519871a4954374a154a1a341a041403153a851987483954354a193814381a941a31053a891a851a8a28587a184a1a081 box17503_4_gram228_run0_eq (run_from_eq row17503Orientation.signs 8 44 0x312021a932a8927682a5a285a271725182312130321032a85198729682a5954375a154a192a1a27121a051987296954354a192a1a27151987296954354a192a172a121a0a31053a8519871a4954374a154a1a341a041403153a851987483954354a193814381a941 box17503_4_gram228_run8_eq (run_from_eq row17503Orientation.signs 8 36 0x312021a932a8927682a5a285a271725182312130321032a85198729682a5954375a154a192a1a27121a051987296954354a192a1a27151987296954354a192a172a121a0a31053a8519871a4954374a154a1a341a0414031 box17503_4_gram228_run16_eq (run_from_eq row17503Orientation.signs 8 28 0x312021a932a8927682a5a285a271725182312130321032a85198729682a5954375a154a192a1a27121a051987296954354a192a1a27151987296954354a192a172a121a0a31053a8 box17503_4_gram228_run24_eq (run_from_eq row17503Orientation.signs 8 20 0x312021a932a8927682a5a285a271725182312130321032a85198729682a5954375a154a192a1a27121a051987296954354a192a1a2715198 box17503_4_gram228_run32_eq (run_from_eq row17503Orientation.signs 8 12 0x312021a932a8927682a5a285a271725182312130321032a85198729682a5954375a154a192a1a271 box17503_4_gram228_run40_eq (run_from_eq row17503Orientation.signs 8 4 0x312021a932a8927682a5a285a271725182312130321032a8 box17503_4_gram228_run48_eq (box17503_4_gram228_run56_eq)))))))

def box17503_4_gram228 : Tree 11 := .close 60 0x312021a932a8927682a5a285a271725182312130321032a85198729682a5954375a154a192a1a27121a051987296954354a192a1a27151987296954354a192a172a121a0a31053a8519871a4954374a154a1a341a041403153a851987483954354a193814381a941a31053a891a851a8a28587a184a1a081
private theorem box17503_4_gram228_checked : box17503_4_gram228.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram227_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram228_run (by decide +kernel)

private def box17503_4_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram227_right.bind (run row17503Orientation.signs 3 0x54a153a851a8))).map Grid.toRows)
private def box17503_4_gram229_run0 : Option (Grid 11) := box17503_4_gram229_run0Rows.map Grid.ofRows
private theorem box17503_4_gram229_run0_eq : (box17503_4_gram227_right.bind (run row17503Orientation.signs 3 0x54a153a851a8)) = box17503_4_gram229_run0 := by decide +kernel

private theorem box17503_4_gram229_run : box17503_4_gram227_right.bind (run row17503Orientation.signs 3 0x54a153a851a8) = box17503_4_gram229_run0 :=
  box17503_4_gram229_run0_eq

private def box17503_4_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram229_run0 0 0 1 8 (183961682953278) false).map Grid.toRows)
private def box17503_4_gram229_left : Option (Grid 11) := box17503_4_gram229_leftRows.map Grid.ofRows
private theorem box17503_4_gram229_left_eq : splitChild? row17503Orientation.signs box17503_4_gram229_run0 0 0 1 8 (183961682953278) false = box17503_4_gram229_left := by decide +kernel

private def box17503_4_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram229_run0 0 0 1 8 (183961682953278) true).map Grid.toRows)
private def box17503_4_gram229_right : Option (Grid 11) := box17503_4_gram229_rightRows.map Grid.ofRows
private theorem box17503_4_gram229_right_eq : splitChild? row17503Orientation.signs box17503_4_gram229_run0 0 0 1 8 (183961682953278) true = box17503_4_gram229_right := by decide +kernel

private def box17503_4_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram229_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a48243976292a142a1a25172514251a94121a0321091a8729642969276a985954375a174a154a192a1a081a2517251a041403121a051a8519864a771a4954375a174a154a14381a041403151987453954384a193814381a0818031))).map Grid.toRows)
private def box17503_4_gram230_run0 : Option (Grid 11) := box17503_4_gram230_run0Rows.map Grid.ofRows
private theorem box17503_4_gram230_run0_eq : (box17503_4_gram229_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a48243976292a142a1a25172514251a94121a0321091a8729642969276a985954375a174a154a192a1a081a2517251a041403121a051a8519864a771a4954375a174a154a14381a041403151987453954384a193814381a0818031)) = box17503_4_gram230_run0 := by decide +kernel

private def box17503_4_gram230_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram230_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a48243976292a142a1a25172514251a94121a0321091a8729642969276a985954375a174a154a192a1a081a2517251a041403121a051a8519864a771a4954375a174a154a14381a0414031))).map Grid.toRows)
private def box17503_4_gram230_run8 : Option (Grid 11) := box17503_4_gram230_run8Rows.map Grid.ofRows
private theorem box17503_4_gram230_run8_eq : (box17503_4_gram230_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a48243976292a142a1a25172514251a94121a0321091a8729642969276a985954375a174a154a192a1a081a2517251a041403121a051a8519864a771a4954375a174a154a14381a0414031)) = box17503_4_gram230_run8 := by decide +kernel

private def box17503_4_gram230_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram230_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a48243976292a142a1a25172514251a94121a0321091a8729642969276a985954375a174a154a192a1a081a2517251a041403121a051a8519864a7))).map Grid.toRows)
private def box17503_4_gram230_run16 : Option (Grid 11) := box17503_4_gram230_run16Rows.map Grid.ofRows
private theorem box17503_4_gram230_run16_eq : (box17503_4_gram230_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a48243976292a142a1a25172514251a94121a0321091a8729642969276a985954375a174a154a192a1a081a2517251a041403121a051a8519864a7)) = box17503_4_gram230_run16 := by decide +kernel

private def box17503_4_gram230_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram230_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a48243976292a142a1a25172514251a94121a0321091a8729642969276a985954375a174a154a192a1a081))).map Grid.toRows)
private def box17503_4_gram230_run24 : Option (Grid 11) := box17503_4_gram230_run24Rows.map Grid.ofRows
private theorem box17503_4_gram230_run24_eq : (box17503_4_gram230_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a48243976292a142a1a25172514251a94121a0321091a8729642969276a985954375a174a154a192a1a081)) = box17503_4_gram230_run24 := by decide +kernel

private def box17503_4_gram230_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram230_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a48243976292a142a1a25172514251a94121a0321091a872964296))).map Grid.toRows)
private def box17503_4_gram230_run32 : Option (Grid 11) := box17503_4_gram230_run32Rows.map Grid.ofRows
private theorem box17503_4_gram230_run32_eq : (box17503_4_gram230_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a48243976292a142a1a25172514251a94121a0321091a872964296)) = box17503_4_gram230_run32 := by decide +kernel

private def box17503_4_gram230_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram230_run32.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a48243976292a142a1a251))).map Grid.toRows)
private def box17503_4_gram230_run40 : Option (Grid 11) := box17503_4_gram230_run40Rows.map Grid.ofRows
private theorem box17503_4_gram230_run40_eq : (box17503_4_gram230_run32.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a48243976292a142a1a251)) = box17503_4_gram230_run40 := by decide +kernel

private def box17503_4_gram230_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram230_run40.bind (run row17503Orientation.signs 4 0x21a7219772969276))).map Grid.toRows)
private def box17503_4_gram230_run48 : Option (Grid 11) := box17503_4_gram230_run48Rows.map Grid.ofRows
private theorem box17503_4_gram230_run48_eq : (box17503_4_gram230_run40.bind (run row17503Orientation.signs 4 0x21a7219772969276)) = box17503_4_gram230_run48 := by decide +kernel

private theorem box17503_4_gram230_run : box17503_4_gram229_left.bind (run row17503Orientation.signs 52 0x21a7219772969276a28597a491a48243976292a142a1a25172514251a94121a0321091a8729642969276a985954375a174a154a192a1a081a2517251a041403121a051a8519864a771a4954375a174a154a14381a041403151987453954384a193814381a0818031) = box17503_4_gram230_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x21a7219772969276a28597a491a48243976292a142a1a25172514251a94121a0321091a8729642969276a985954375a174a154a192a1a081a2517251a041403121a051a8519864a771a4954375a174a154a14381a041403151987453954384a193814381a0818031 box17503_4_gram230_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x21a7219772969276a28597a491a48243976292a142a1a25172514251a94121a0321091a8729642969276a985954375a174a154a192a1a081a2517251a041403121a051a8519864a771a4954375a174a154a14381a0414031 box17503_4_gram230_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x21a7219772969276a28597a491a48243976292a142a1a25172514251a94121a0321091a8729642969276a985954375a174a154a192a1a081a2517251a041403121a051a8519864a7 box17503_4_gram230_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x21a7219772969276a28597a491a48243976292a142a1a25172514251a94121a0321091a8729642969276a985954375a174a154a192a1a081 box17503_4_gram230_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x21a7219772969276a28597a491a48243976292a142a1a25172514251a94121a0321091a872964296 box17503_4_gram230_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x21a7219772969276a28597a491a48243976292a142a1a251 box17503_4_gram230_run40_eq (box17503_4_gram230_run48_eq))))))

def box17503_4_gram230 : Tree 11 := .close 52 0x21a7219772969276a28597a491a48243976292a142a1a25172514251a94121a0321091a8729642969276a985954375a174a154a192a1a081a2517251a041403121a051a8519864a771a4954375a174a154a14381a041403151987453954384a193814381a0818031
private theorem box17503_4_gram230_checked : box17503_4_gram230.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram229_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram230_run (by decide +kernel)

private def box17503_4_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram229_right.bind (run row17503Orientation.signs 8 0x21a772969276a28597a474a192a1a2517251a941823121a0321091a85198a98571a4954374a154a1a041403121a05120a21091a851a850a8745393814381a08184318031))).map Grid.toRows)
private def box17503_4_gram231_run0 : Option (Grid 11) := box17503_4_gram231_run0Rows.map Grid.ofRows
private theorem box17503_4_gram231_run0_eq : (box17503_4_gram229_right.bind (run row17503Orientation.signs 8 0x21a772969276a28597a474a192a1a2517251a941823121a0321091a85198a98571a4954374a154a1a041403121a05120a21091a851a850a8745393814381a08184318031)) = box17503_4_gram231_run0 := by decide +kernel

private def box17503_4_gram231_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram231_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28597a474a192a1a2517251a941823121a0321091a85198a98571a4954374a154a1a041403121a05120a21091a8))).map Grid.toRows)
private def box17503_4_gram231_run8 : Option (Grid 11) := box17503_4_gram231_run8Rows.map Grid.ofRows
private theorem box17503_4_gram231_run8_eq : (box17503_4_gram231_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28597a474a192a1a2517251a941823121a0321091a85198a98571a4954374a154a1a041403121a05120a21091a8)) = box17503_4_gram231_run8 := by decide +kernel

private def box17503_4_gram231_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram231_run8.bind (run row17503Orientation.signs 8 0x21a772969276a28597a474a192a1a2517251a941823121a0321091a85198a98571a49543))).map Grid.toRows)
private def box17503_4_gram231_run16 : Option (Grid 11) := box17503_4_gram231_run16Rows.map Grid.ofRows
private theorem box17503_4_gram231_run16_eq : (box17503_4_gram231_run8.bind (run row17503Orientation.signs 8 0x21a772969276a28597a474a192a1a2517251a941823121a0321091a85198a98571a49543)) = box17503_4_gram231_run16 := by decide +kernel

private def box17503_4_gram231_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram231_run16.bind (run row17503Orientation.signs 8 0x21a772969276a28597a474a192a1a2517251a941))).map Grid.toRows)
private def box17503_4_gram231_run24 : Option (Grid 11) := box17503_4_gram231_run24Rows.map Grid.ofRows
private theorem box17503_4_gram231_run24_eq : (box17503_4_gram231_run16.bind (run row17503Orientation.signs 8 0x21a772969276a28597a474a192a1a2517251a941)) = box17503_4_gram231_run24 := by decide +kernel

private def box17503_4_gram231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram231_run24.bind (run row17503Orientation.signs 2 0x21a77296))).map Grid.toRows)
private def box17503_4_gram231_run32 : Option (Grid 11) := box17503_4_gram231_run32Rows.map Grid.ofRows
private theorem box17503_4_gram231_run32_eq : (box17503_4_gram231_run24.bind (run row17503Orientation.signs 2 0x21a77296)) = box17503_4_gram231_run32 := by decide +kernel

private theorem box17503_4_gram231_run : box17503_4_gram229_right.bind (run row17503Orientation.signs 34 0x21a772969276a28597a474a192a1a2517251a941823121a0321091a85198a98571a4954374a154a1a041403121a05120a21091a851a850a8745393814381a08184318031) = box17503_4_gram231_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x21a772969276a28597a474a192a1a2517251a941823121a0321091a85198a98571a4954374a154a1a041403121a05120a21091a851a850a8745393814381a08184318031 box17503_4_gram231_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x21a772969276a28597a474a192a1a2517251a941823121a0321091a85198a98571a4954374a154a1a041403121a05120a21091a8 box17503_4_gram231_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x21a772969276a28597a474a192a1a2517251a941823121a0321091a85198a98571a49543 box17503_4_gram231_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x21a772969276a28597a474a192a1a2517251a941 box17503_4_gram231_run24_eq (box17503_4_gram231_run32_eq))))

def box17503_4_gram231 : Tree 11 := .close 34 0x21a772969276a28597a474a192a1a2517251a941823121a0321091a85198a98571a4954374a154a1a041403121a05120a21091a851a850a8745393814381a08184318031
private theorem box17503_4_gram231_checked : box17503_4_gram231.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram229_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram231_run (by decide +kernel)

def box17503_4_gram229 : Tree 11 := .split 3 0x54a153a851a8 1 8 (183961682953278) box17503_4_gram230 box17503_4_gram231
private theorem box17503_4_gram229_checked : box17503_4_gram229.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram227_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram229_run box17503_4_gram229_left_eq box17503_4_gram229_right_eq box17503_4_gram230_checked box17503_4_gram231_checked

def box17503_4_gram227 : Tree 11 := .split 13 0xa341a041403197a175a14381a94191a851a891a451a484a1a371 8 10 (-132287420100098) box17503_4_gram228 box17503_4_gram229
private theorem box17503_4_gram227_checked : box17503_4_gram227.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram221_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram227_run box17503_4_gram227_left_eq box17503_4_gram227_right_eq box17503_4_gram228_checked box17503_4_gram229_checked

def box17503_4_gram221 : Tree 11 := .split 2 0x84318031 1 10 (81023708771912) box17503_4_gram222 box17503_4_gram227
private theorem box17503_4_gram221_checked : box17503_4_gram221.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram207_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram221_run box17503_4_gram221_left_eq box17503_4_gram221_right_eq box17503_4_gram222_checked box17503_4_gram227_checked

def box17503_4_gram207 : Tree 11 := .split 2 0x75a8a285 1 8 (171556306646228) box17503_4_gram208 box17503_4_gram221
theorem box17503_4_gram207_checked : box17503_4_gram207.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram206_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram207_run box17503_4_gram207_left_eq box17503_4_gram207_right_eq box17503_4_gram208_checked box17503_4_gram221_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
