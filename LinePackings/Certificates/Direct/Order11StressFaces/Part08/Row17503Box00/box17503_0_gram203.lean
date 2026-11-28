module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

/-! # Gram checks for row 17503 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_0_gram203_run : box17503_0_gram1_right.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram1_right :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram1_right

private def box17503_0_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram1_right 0 0 1 8 (94090350652408) false).map Grid.toRows)
private def box17503_0_gram203_left : Option (Grid 11) := box17503_0_gram203_leftRows.map Grid.ofRows
private theorem box17503_0_gram203_left_eq : splitChild? row17503Orientation.signs box17503_0_gram1_right 0 0 1 8 (94090350652408) false = box17503_0_gram203_left := by decide +kernel

private def box17503_0_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram1_right 0 0 1 8 (94090350652408) true).map Grid.toRows)
private def box17503_0_gram203_right : Option (Grid 11) := box17503_0_gram203_rightRows.map Grid.ofRows
private theorem box17503_0_gram203_right_eq : splitChild? row17503Orientation.signs box17503_0_gram1_right 0 0 1 8 (94090350652408) true = box17503_0_gram203_right := by decide +kernel

private def box17503_0_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram203_left.bind (run row17503Orientation.signs 8 0x81a787a3a871a38787a387a1a871a38787a3a871a38787a3a871a38787a1))).map Grid.toRows)
private def box17503_0_gram204_run0 : Option (Grid 11) := box17503_0_gram204_run0Rows.map Grid.ofRows
private theorem box17503_0_gram204_run0_eq : (box17503_0_gram203_left.bind (run row17503Orientation.signs 8 0x81a787a3a871a38787a387a1a871a38787a3a871a38787a3a871a38787a1)) = box17503_0_gram204_run0 := by decide +kernel

private def box17503_0_gram204_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram204_run0.bind (run row17503Orientation.signs 7 0x81a787a3a871a38787a387a1a871))).map Grid.toRows)
private def box17503_0_gram204_run8 : Option (Grid 11) := box17503_0_gram204_run8Rows.map Grid.ofRows
private theorem box17503_0_gram204_run8_eq : (box17503_0_gram204_run0.bind (run row17503Orientation.signs 7 0x81a787a3a871a38787a387a1a871)) = box17503_0_gram204_run8 := by decide +kernel

private theorem box17503_0_gram204_run : box17503_0_gram203_left.bind (run row17503Orientation.signs 15 0x81a787a3a871a38787a387a1a871a38787a3a871a38787a3a871a38787a1) = box17503_0_gram204_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x81a787a3a871a38787a387a1a871a38787a3a871a38787a3a871a38787a1 box17503_0_gram204_run0_eq (box17503_0_gram204_run8_eq)

def box17503_0_gram204 : Tree 11 := .close 15 0x81a787a3a871a38787a387a1a871a38787a3a871a38787a3a871a38787a1
private theorem box17503_0_gram204_checked : box17503_0_gram204.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram203_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram204_run (by decide +kernel)

private theorem box17503_0_gram205_run : box17503_0_gram203_right.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram203_right :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram203_right

private def box17503_0_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram203_right 0 0 8 10 (-38571021834008) false).map Grid.toRows)
private def box17503_0_gram205_left : Option (Grid 11) := box17503_0_gram205_leftRows.map Grid.ofRows
private theorem box17503_0_gram205_left_eq : splitChild? row17503Orientation.signs box17503_0_gram203_right 0 0 8 10 (-38571021834008) false = box17503_0_gram205_left := by decide +kernel

private def box17503_0_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram203_right 0 0 8 10 (-38571021834008) true).map Grid.toRows)
private def box17503_0_gram205_right : Option (Grid 11) := box17503_0_gram205_rightRows.map Grid.ofRows
private theorem box17503_0_gram205_right_eq : splitChild? row17503Orientation.signs box17503_0_gram203_right 0 0 8 10 (-38571021834008) true = box17503_0_gram205_right := by decide +kernel

private theorem box17503_0_gram206_run : box17503_0_gram205_left.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram205_left :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram205_left

private def box17503_0_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram205_left 0 0 1 10 (38571021834007) false).map Grid.toRows)
private def box17503_0_gram206_left : Option (Grid 11) := box17503_0_gram206_leftRows.map Grid.ofRows
private theorem box17503_0_gram206_left_eq : splitChild? row17503Orientation.signs box17503_0_gram205_left 0 0 1 10 (38571021834007) false = box17503_0_gram206_left := by decide +kernel

private def box17503_0_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram205_left 0 0 1 10 (38571021834007) true).map Grid.toRows)
private def box17503_0_gram206_right : Option (Grid 11) := box17503_0_gram206_rightRows.map Grid.ofRows
private theorem box17503_0_gram206_right_eq : splitChild? row17503Orientation.signs box17503_0_gram205_left 0 0 1 10 (38571021834007) true = box17503_0_gram206_right := by decide +kernel

private theorem box17503_0_gram207_run : box17503_0_gram206_left.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram206_left :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram206_left

private def box17503_0_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram206_left 0 0 1 8 (144368974824377) false).map Grid.toRows)
private def box17503_0_gram207_left : Option (Grid 11) := box17503_0_gram207_leftRows.map Grid.ofRows
private theorem box17503_0_gram207_left_eq : splitChild? row17503Orientation.signs box17503_0_gram206_left 0 0 1 8 (144368974824377) false = box17503_0_gram207_left := by decide +kernel

private def box17503_0_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram206_left 0 0 1 8 (144368974824377) true).map Grid.toRows)
private def box17503_0_gram207_right : Option (Grid 11) := box17503_0_gram207_rightRows.map Grid.ofRows
private theorem box17503_0_gram207_right_eq : splitChild? row17503Orientation.signs box17503_0_gram206_left 0 0 1 8 (144368974824377) true = box17503_0_gram207_right := by decide +kernel

private def box17503_0_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram207_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_0_gram208_run0 : Option (Grid 11) := box17503_0_gram208_run0Rows.map Grid.ofRows
private theorem box17503_0_gram208_run0_eq : (box17503_0_gram207_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_0_gram208_run0 := by decide +kernel

private theorem box17503_0_gram208_run : box17503_0_gram207_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_0_gram208_run0 :=
  box17503_0_gram208_run0_eq

def box17503_0_gram208 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_0_gram208_checked : box17503_0_gram208.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram207_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram208_run (by decide +kernel)

private def box17503_0_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram207_right.bind (run row17503Orientation.signs 4 0x518353a89183a381))).map Grid.toRows)
private def box17503_0_gram209_run0 : Option (Grid 11) := box17503_0_gram209_run0Rows.map Grid.ofRows
private theorem box17503_0_gram209_run0_eq : (box17503_0_gram207_right.bind (run row17503Orientation.signs 4 0x518353a89183a381)) = box17503_0_gram209_run0 := by decide +kernel

private theorem box17503_0_gram209_run : box17503_0_gram207_right.bind (run row17503Orientation.signs 4 0x518353a89183a381) = box17503_0_gram209_run0 :=
  box17503_0_gram209_run0_eq

private def box17503_0_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram209_run0 0 0 8 10 (-64583784694398) false).map Grid.toRows)
private def box17503_0_gram209_left : Option (Grid 11) := box17503_0_gram209_leftRows.map Grid.ofRows
private theorem box17503_0_gram209_left_eq : splitChild? row17503Orientation.signs box17503_0_gram209_run0 0 0 8 10 (-64583784694398) false = box17503_0_gram209_left := by decide +kernel

private def box17503_0_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram209_run0 0 0 8 10 (-64583784694398) true).map Grid.toRows)
private def box17503_0_gram209_right : Option (Grid 11) := box17503_0_gram209_rightRows.map Grid.ofRows
private theorem box17503_0_gram209_right_eq : splitChild? row17503Orientation.signs box17503_0_gram209_run0 0 0 8 10 (-64583784694398) true = box17503_0_gram209_right := by decide +kernel

private def box17503_0_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram209_left.bind (run row17503Orientation.signs 8 0xa291a25121a0a980a2505187a087508792767285a1837083807387a175a182a19781a871a371a251873171a851a881a787a3a381))).map Grid.toRows)
private def box17503_0_gram210_run0 : Option (Grid 11) := box17503_0_gram210_run0Rows.map Grid.ofRows
private theorem box17503_0_gram210_run0_eq : (box17503_0_gram209_left.bind (run row17503Orientation.signs 8 0xa291a25121a0a980a2505187a087508792767285a1837083807387a175a182a19781a871a371a251873171a851a881a787a3a381)) = box17503_0_gram210_run0 := by decide +kernel

private def box17503_0_gram210_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram210_run0.bind (run row17503Orientation.signs 8 0xa291a25121a0a980a2505187a087508792767285a1837083807387a175a182a19781a871))).map Grid.toRows)
private def box17503_0_gram210_run8 : Option (Grid 11) := box17503_0_gram210_run8Rows.map Grid.ofRows
private theorem box17503_0_gram210_run8_eq : (box17503_0_gram210_run0.bind (run row17503Orientation.signs 8 0xa291a25121a0a980a2505187a087508792767285a1837083807387a175a182a19781a871)) = box17503_0_gram210_run8 := by decide +kernel

private def box17503_0_gram210_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram210_run8.bind (run row17503Orientation.signs 8 0xa291a25121a0a980a2505187a087508792767285))).map Grid.toRows)
private def box17503_0_gram210_run16 : Option (Grid 11) := box17503_0_gram210_run16Rows.map Grid.ofRows
private theorem box17503_0_gram210_run16_eq : (box17503_0_gram210_run8.bind (run row17503Orientation.signs 8 0xa291a25121a0a980a2505187a087508792767285)) = box17503_0_gram210_run16 := by decide +kernel

private def box17503_0_gram210_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram210_run16.bind (run row17503Orientation.signs 2 0xa291a251))).map Grid.toRows)
private def box17503_0_gram210_run24 : Option (Grid 11) := box17503_0_gram210_run24Rows.map Grid.ofRows
private theorem box17503_0_gram210_run24_eq : (box17503_0_gram210_run16.bind (run row17503Orientation.signs 2 0xa291a251)) = box17503_0_gram210_run24 := by decide +kernel

private theorem box17503_0_gram210_run : box17503_0_gram209_left.bind (run row17503Orientation.signs 26 0xa291a25121a0a980a2505187a087508792767285a1837083807387a175a182a19781a871a371a251873171a851a881a787a3a381) = box17503_0_gram210_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa291a25121a0a980a2505187a087508792767285a1837083807387a175a182a19781a871a371a251873171a851a881a787a3a381 box17503_0_gram210_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa291a25121a0a980a2505187a087508792767285a1837083807387a175a182a19781a871 box17503_0_gram210_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa291a25121a0a980a2505187a087508792767285 box17503_0_gram210_run16_eq (box17503_0_gram210_run24_eq)))

def box17503_0_gram210 : Tree 11 := .close 26 0xa291a25121a0a980a2505187a087508792767285a1837083807387a175a182a19781a871a371a251873171a851a881a787a3a381
private theorem box17503_0_gram210_checked : box17503_0_gram210.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram209_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram210_run (by decide +kernel)

private def box17503_0_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram209_right.bind (run row17503Orientation.signs 2 0xa87387a1))).map Grid.toRows)
private def box17503_0_gram211_run0 : Option (Grid 11) := box17503_0_gram211_run0Rows.map Grid.ofRows
private theorem box17503_0_gram211_run0_eq : (box17503_0_gram209_right.bind (run row17503Orientation.signs 2 0xa87387a1)) = box17503_0_gram211_run0 := by decide +kernel

private theorem box17503_0_gram211_run : box17503_0_gram209_right.bind (run row17503Orientation.signs 2 0xa87387a1) = box17503_0_gram211_run0 :=
  box17503_0_gram211_run0_eq

def box17503_0_gram211 : Tree 11 := .close 2 0xa87387a1
private theorem box17503_0_gram211_checked : box17503_0_gram211.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram209_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram211_run (by decide +kernel)

def box17503_0_gram209 : Tree 11 := .split 4 0x518353a89183a381 8 10 (-64583784694398) box17503_0_gram210 box17503_0_gram211
private theorem box17503_0_gram209_checked : box17503_0_gram209.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram207_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram209_run box17503_0_gram209_left_eq box17503_0_gram209_right_eq box17503_0_gram210_checked box17503_0_gram211_checked

def box17503_0_gram207 : Tree 11 := .split 0 0x0 1 8 (144368974824377) box17503_0_gram208 box17503_0_gram209
private theorem box17503_0_gram207_checked : box17503_0_gram207.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram206_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram207_run box17503_0_gram207_left_eq box17503_0_gram207_right_eq box17503_0_gram208_checked box17503_0_gram209_checked

private theorem box17503_0_gram212_run : box17503_0_gram206_right.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram206_right :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram206_right

private def box17503_0_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram206_right 0 0 1 8 (144368974824377) false).map Grid.toRows)
private def box17503_0_gram212_left : Option (Grid 11) := box17503_0_gram212_leftRows.map Grid.ofRows
private theorem box17503_0_gram212_left_eq : splitChild? row17503Orientation.signs box17503_0_gram206_right 0 0 1 8 (144368974824377) false = box17503_0_gram212_left := by decide +kernel

private def box17503_0_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram206_right 0 0 1 8 (144368974824377) true).map Grid.toRows)
private def box17503_0_gram212_right : Option (Grid 11) := box17503_0_gram212_rightRows.map Grid.ofRows
private theorem box17503_0_gram212_right_eq : splitChild? row17503Orientation.signs box17503_0_gram206_right 0 0 1 8 (144368974824377) true = box17503_0_gram212_right := by decide +kernel

private def box17503_0_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram212_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_0_gram213_run0 : Option (Grid 11) := box17503_0_gram213_run0Rows.map Grid.ofRows
private theorem box17503_0_gram213_run0_eq : (box17503_0_gram212_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_0_gram213_run0 := by decide +kernel

private theorem box17503_0_gram213_run : box17503_0_gram212_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_0_gram213_run0 :=
  box17503_0_gram213_run0_eq

private def box17503_0_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram213_run0 0 0 1 10 (64583784694397) false).map Grid.toRows)
private def box17503_0_gram213_left : Option (Grid 11) := box17503_0_gram213_leftRows.map Grid.ofRows
private theorem box17503_0_gram213_left_eq : splitChild? row17503Orientation.signs box17503_0_gram213_run0 0 0 1 10 (64583784694397) false = box17503_0_gram213_left := by decide +kernel

private def box17503_0_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram213_run0 0 0 1 10 (64583784694397) true).map Grid.toRows)
private def box17503_0_gram213_right : Option (Grid 11) := box17503_0_gram213_rightRows.map Grid.ofRows
private theorem box17503_0_gram213_right_eq : splitChild? row17503Orientation.signs box17503_0_gram213_run0 0 0 1 10 (64583784694397) true = box17503_0_gram213_right := by decide +kernel

private def box17503_0_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram213_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_0_gram214_run0 : Option (Grid 11) := box17503_0_gram214_run0Rows.map Grid.ofRows
private theorem box17503_0_gram214_run0_eq : (box17503_0_gram213_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_0_gram214_run0 := by decide +kernel

private theorem box17503_0_gram214_run : box17503_0_gram213_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_0_gram214_run0 :=
  box17503_0_gram214_run0_eq

def box17503_0_gram214 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_0_gram214_checked : box17503_0_gram214.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram213_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram214_run (by decide +kernel)

private def box17503_0_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram213_right.bind (run row17503Orientation.signs 2 0xa371a041))).map Grid.toRows)
private def box17503_0_gram215_run0 : Option (Grid 11) := box17503_0_gram215_run0Rows.map Grid.ofRows
private theorem box17503_0_gram215_run0_eq : (box17503_0_gram213_right.bind (run row17503Orientation.signs 2 0xa371a041)) = box17503_0_gram215_run0 := by decide +kernel

private theorem box17503_0_gram215_run : box17503_0_gram213_right.bind (run row17503Orientation.signs 2 0xa371a041) = box17503_0_gram215_run0 :=
  box17503_0_gram215_run0_eq

private def box17503_0_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram215_run0 0 0 8 10 (-64583784694398) false).map Grid.toRows)
private def box17503_0_gram215_left : Option (Grid 11) := box17503_0_gram215_leftRows.map Grid.ofRows
private theorem box17503_0_gram215_left_eq : splitChild? row17503Orientation.signs box17503_0_gram215_run0 0 0 8 10 (-64583784694398) false = box17503_0_gram215_left := by decide +kernel

private def box17503_0_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram215_run0 0 0 8 10 (-64583784694398) true).map Grid.toRows)
private def box17503_0_gram215_right : Option (Grid 11) := box17503_0_gram215_rightRows.map Grid.ofRows
private theorem box17503_0_gram215_right_eq : splitChild? row17503Orientation.signs box17503_0_gram215_run0 0 0 8 10 (-64583784694398) true = box17503_0_gram215_right := by decide +kernel

private def box17503_0_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram215_left.bind (run row17503Orientation.signs 8 0x817387a171a887a272a182a021a0a28582a0a28582a0a285a07382a1a25151a870a85183a08153a8a083a381))).map Grid.toRows)
private def box17503_0_gram216_run0 : Option (Grid 11) := box17503_0_gram216_run0Rows.map Grid.ofRows
private theorem box17503_0_gram216_run0_eq : (box17503_0_gram215_left.bind (run row17503Orientation.signs 8 0x817387a171a887a272a182a021a0a28582a0a28582a0a285a07382a1a25151a870a85183a08153a8a083a381)) = box17503_0_gram216_run0 := by decide +kernel

private def box17503_0_gram216_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram216_run0.bind (run row17503Orientation.signs 8 0x817387a171a887a272a182a021a0a28582a0a28582a0a285a07382a1))).map Grid.toRows)
private def box17503_0_gram216_run8 : Option (Grid 11) := box17503_0_gram216_run8Rows.map Grid.ofRows
private theorem box17503_0_gram216_run8_eq : (box17503_0_gram216_run0.bind (run row17503Orientation.signs 8 0x817387a171a887a272a182a021a0a28582a0a28582a0a285a07382a1)) = box17503_0_gram216_run8 := by decide +kernel

private def box17503_0_gram216_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram216_run8.bind (run row17503Orientation.signs 6 0x817387a171a887a272a182a0))).map Grid.toRows)
private def box17503_0_gram216_run16 : Option (Grid 11) := box17503_0_gram216_run16Rows.map Grid.ofRows
private theorem box17503_0_gram216_run16_eq : (box17503_0_gram216_run8.bind (run row17503Orientation.signs 6 0x817387a171a887a272a182a0)) = box17503_0_gram216_run16 := by decide +kernel

private theorem box17503_0_gram216_run : box17503_0_gram215_left.bind (run row17503Orientation.signs 22 0x817387a171a887a272a182a021a0a28582a0a28582a0a285a07382a1a25151a870a85183a08153a8a083a381) = box17503_0_gram216_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x817387a171a887a272a182a021a0a28582a0a28582a0a285a07382a1a25151a870a85183a08153a8a083a381 box17503_0_gram216_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x817387a171a887a272a182a021a0a28582a0a28582a0a285a07382a1 box17503_0_gram216_run8_eq (box17503_0_gram216_run16_eq))

def box17503_0_gram216 : Tree 11 := .close 22 0x817387a171a887a272a182a021a0a28582a0a28582a0a285a07382a1a25151a870a85183a08153a8a083a381
private theorem box17503_0_gram216_checked : box17503_0_gram216.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram215_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram216_run (by decide +kernel)

private def box17503_0_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram215_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_0_gram217_run0 : Option (Grid 11) := box17503_0_gram217_run0Rows.map Grid.ofRows
private theorem box17503_0_gram217_run0_eq : (box17503_0_gram215_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_0_gram217_run0 := by decide +kernel

private theorem box17503_0_gram217_run : box17503_0_gram215_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_0_gram217_run0 :=
  box17503_0_gram217_run0_eq

def box17503_0_gram217 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_0_gram217_checked : box17503_0_gram217.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram215_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram217_run (by decide +kernel)

def box17503_0_gram215 : Tree 11 := .split 2 0xa371a041 8 10 (-64583784694398) box17503_0_gram216 box17503_0_gram217
private theorem box17503_0_gram215_checked : box17503_0_gram215.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram213_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram215_run box17503_0_gram215_left_eq box17503_0_gram215_right_eq box17503_0_gram216_checked box17503_0_gram217_checked

def box17503_0_gram213 : Tree 11 := .split 1 0x8031 1 10 (64583784694397) box17503_0_gram214 box17503_0_gram215
private theorem box17503_0_gram213_checked : box17503_0_gram213.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram212_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram213_run box17503_0_gram213_left_eq box17503_0_gram213_right_eq box17503_0_gram214_checked box17503_0_gram215_checked

private def box17503_0_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram212_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_0_gram218_run0 : Option (Grid 11) := box17503_0_gram218_run0Rows.map Grid.ofRows
private theorem box17503_0_gram218_run0_eq : (box17503_0_gram212_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_0_gram218_run0 := by decide +kernel

private theorem box17503_0_gram218_run : box17503_0_gram212_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_0_gram218_run0 :=
  box17503_0_gram218_run0_eq

private def box17503_0_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram218_run0 0 0 1 10 (64583784694397) false).map Grid.toRows)
private def box17503_0_gram218_left : Option (Grid 11) := box17503_0_gram218_leftRows.map Grid.ofRows
private theorem box17503_0_gram218_left_eq : splitChild? row17503Orientation.signs box17503_0_gram218_run0 0 0 1 10 (64583784694397) false = box17503_0_gram218_left := by decide +kernel

private def box17503_0_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram218_run0 0 0 1 10 (64583784694397) true).map Grid.toRows)
private def box17503_0_gram218_right : Option (Grid 11) := box17503_0_gram218_rightRows.map Grid.ofRows
private theorem box17503_0_gram218_right_eq : splitChild? row17503Orientation.signs box17503_0_gram218_run0 0 0 1 10 (64583784694397) true = box17503_0_gram218_right := by decide +kernel

private theorem box17503_0_gram219_run : box17503_0_gram218_left.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram218_left :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram218_left

private def box17503_0_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram218_left 0 0 8 10 (-64583784694398) false).map Grid.toRows)
private def box17503_0_gram219_left : Option (Grid 11) := box17503_0_gram219_leftRows.map Grid.ofRows
private theorem box17503_0_gram219_left_eq : splitChild? row17503Orientation.signs box17503_0_gram218_left 0 0 8 10 (-64583784694398) false = box17503_0_gram219_left := by decide +kernel

private def box17503_0_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram218_left 0 0 8 10 (-64583784694398) true).map Grid.toRows)
private def box17503_0_gram219_right : Option (Grid 11) := box17503_0_gram219_rightRows.map Grid.ofRows
private theorem box17503_0_gram219_right_eq : splitChild? row17503Orientation.signs box17503_0_gram218_left 0 0 8 10 (-64583784694398) true = box17503_0_gram219_right := by decide +kernel

private def box17503_0_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram219_left.bind (run row17503Orientation.signs 3 0x518353a8a381))).map Grid.toRows)
private def box17503_0_gram220_run0 : Option (Grid 11) := box17503_0_gram220_run0Rows.map Grid.ofRows
private theorem box17503_0_gram220_run0_eq : (box17503_0_gram219_left.bind (run row17503Orientation.signs 3 0x518353a8a381)) = box17503_0_gram220_run0 := by decide +kernel

private theorem box17503_0_gram220_run : box17503_0_gram219_left.bind (run row17503Orientation.signs 3 0x518353a8a381) = box17503_0_gram220_run0 :=
  box17503_0_gram220_run0_eq

private def box17503_0_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram220_run0 0 0 1 8 (169508286910362) false).map Grid.toRows)
private def box17503_0_gram220_left : Option (Grid 11) := box17503_0_gram220_leftRows.map Grid.ofRows
private theorem box17503_0_gram220_left_eq : splitChild? row17503Orientation.signs box17503_0_gram220_run0 0 0 1 8 (169508286910362) false = box17503_0_gram220_left := by decide +kernel

private def box17503_0_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram220_run0 0 0 1 8 (169508286910362) true).map Grid.toRows)
private def box17503_0_gram220_right : Option (Grid 11) := box17503_0_gram220_rightRows.map Grid.ofRows
private theorem box17503_0_gram220_right_eq : splitChild? row17503Orientation.signs box17503_0_gram220_run0 0 0 1 8 (169508286910362) true = box17503_0_gram220_right := by decide +kernel

private def box17503_0_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram220_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_0_gram221_run0 : Option (Grid 11) := box17503_0_gram221_run0Rows.map Grid.ofRows
private theorem box17503_0_gram221_run0_eq : (box17503_0_gram220_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_0_gram221_run0 := by decide +kernel

private theorem box17503_0_gram221_run : box17503_0_gram220_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_0_gram221_run0 :=
  box17503_0_gram221_run0_eq

def box17503_0_gram221 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_0_gram221_checked : box17503_0_gram221.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram220_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram221_run (by decide +kernel)

private def box17503_0_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram220_right.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9518750879276a97475a174a197817451a251725175a871a85187a0879183708387a175a154a1938175a851a887a39183a381))).map Grid.toRows)
private def box17503_0_gram222_run0 : Option (Grid 11) := box17503_0_gram222_run0Rows.map Grid.ofRows
private theorem box17503_0_gram222_run0_eq : (box17503_0_gram220_right.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9518750879276a97475a174a197817451a251725175a871a85187a0879183708387a175a154a1938175a851a887a39183a381)) = box17503_0_gram222_run0 := by decide +kernel

private def box17503_0_gram222_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram222_run0.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9518750879276a97475a174a197817451a251725175a871a85187a0879183708387a1))).map Grid.toRows)
private def box17503_0_gram222_run8 : Option (Grid 11) := box17503_0_gram222_run8Rows.map Grid.ofRows
private theorem box17503_0_gram222_run8_eq : (box17503_0_gram222_run0.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9518750879276a97475a174a197817451a251725175a871a85187a0879183708387a1)) = box17503_0_gram222_run8 := by decide +kernel

private def box17503_0_gram222_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram222_run8.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9518750879276a97475a174a197817451a251))).map Grid.toRows)
private def box17503_0_gram222_run16 : Option (Grid 11) := box17503_0_gram222_run16Rows.map Grid.ofRows
private theorem box17503_0_gram222_run16_eq : (box17503_0_gram222_run8.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9518750879276a97475a174a197817451a251)) = box17503_0_gram222_run16 := by decide +kernel

private def box17503_0_gram222_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram222_run16.bind (run row17503Orientation.signs 6 0xa25121a05120a21021a95187))).map Grid.toRows)
private def box17503_0_gram222_run24 : Option (Grid 11) := box17503_0_gram222_run24Rows.map Grid.ofRows
private theorem box17503_0_gram222_run24_eq : (box17503_0_gram222_run16.bind (run row17503Orientation.signs 6 0xa25121a05120a21021a95187)) = box17503_0_gram222_run24 := by decide +kernel

private theorem box17503_0_gram222_run : box17503_0_gram220_right.bind (run row17503Orientation.signs 30 0xa25121a05120a21021a9518750879276a97475a174a197817451a251725175a871a85187a0879183708387a175a154a1938175a851a887a39183a381) = box17503_0_gram222_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa25121a05120a21021a9518750879276a97475a174a197817451a251725175a871a85187a0879183708387a175a154a1938175a851a887a39183a381 box17503_0_gram222_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa25121a05120a21021a9518750879276a97475a174a197817451a251725175a871a85187a0879183708387a1 box17503_0_gram222_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa25121a05120a21021a9518750879276a97475a174a197817451a251 box17503_0_gram222_run16_eq (box17503_0_gram222_run24_eq)))

def box17503_0_gram222 : Tree 11 := .close 30 0xa25121a05120a21021a9518750879276a97475a174a197817451a251725175a871a85187a0879183708387a175a154a1938175a851a887a39183a381
private theorem box17503_0_gram222_checked : box17503_0_gram222.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram220_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram222_run (by decide +kernel)

def box17503_0_gram220 : Tree 11 := .split 3 0x518353a8a381 1 8 (169508286910362) box17503_0_gram221 box17503_0_gram222
private theorem box17503_0_gram220_checked : box17503_0_gram220.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram219_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram220_run box17503_0_gram220_left_eq box17503_0_gram220_right_eq box17503_0_gram221_checked box17503_0_gram222_checked

private def box17503_0_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram219_right.bind (run row17503Orientation.signs 8 0xa291a251a94121a0a25091a851a850a881a7a187a0879276728597a491847083807387a175a184a174a182a17481a871a2518731843171a851a881a787a575a1518353a851a8a381))).map Grid.toRows)
private def box17503_0_gram223_run0 : Option (Grid 11) := box17503_0_gram223_run0Rows.map Grid.ofRows
private theorem box17503_0_gram223_run0_eq : (box17503_0_gram219_right.bind (run row17503Orientation.signs 8 0xa291a251a94121a0a25091a851a850a881a7a187a0879276728597a491847083807387a175a184a174a182a17481a871a2518731843171a851a881a787a575a1518353a851a8a381)) = box17503_0_gram223_run0 := by decide +kernel

private def box17503_0_gram223_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram223_run0.bind (run row17503Orientation.signs 8 0xa291a251a94121a0a25091a851a850a881a7a187a0879276728597a491847083807387a175a184a174a182a17481a871a2518731843171a8))).map Grid.toRows)
private def box17503_0_gram223_run8 : Option (Grid 11) := box17503_0_gram223_run8Rows.map Grid.ofRows
private theorem box17503_0_gram223_run8_eq : (box17503_0_gram223_run0.bind (run row17503Orientation.signs 8 0xa291a251a94121a0a25091a851a850a881a7a187a0879276728597a491847083807387a175a184a174a182a17481a871a2518731843171a8)) = box17503_0_gram223_run8 := by decide +kernel

private def box17503_0_gram223_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram223_run8.bind (run row17503Orientation.signs 8 0xa291a251a94121a0a25091a851a850a881a7a187a0879276728597a491847083807387a175a184a1))).map Grid.toRows)
private def box17503_0_gram223_run16 : Option (Grid 11) := box17503_0_gram223_run16Rows.map Grid.ofRows
private theorem box17503_0_gram223_run16_eq : (box17503_0_gram223_run8.bind (run row17503Orientation.signs 8 0xa291a251a94121a0a25091a851a850a881a7a187a0879276728597a491847083807387a175a184a1)) = box17503_0_gram223_run16 := by decide +kernel

private def box17503_0_gram223_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram223_run16.bind (run row17503Orientation.signs 8 0xa291a251a94121a0a25091a851a850a881a7a187a0879276))).map Grid.toRows)
private def box17503_0_gram223_run24 : Option (Grid 11) := box17503_0_gram223_run24Rows.map Grid.ofRows
private theorem box17503_0_gram223_run24_eq : (box17503_0_gram223_run16.bind (run row17503Orientation.signs 8 0xa291a251a94121a0a25091a851a850a881a7a187a0879276)) = box17503_0_gram223_run24 := by decide +kernel

private def box17503_0_gram223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram223_run24.bind (run row17503Orientation.signs 4 0xa291a251a94121a0))).map Grid.toRows)
private def box17503_0_gram223_run32 : Option (Grid 11) := box17503_0_gram223_run32Rows.map Grid.ofRows
private theorem box17503_0_gram223_run32_eq : (box17503_0_gram223_run24.bind (run row17503Orientation.signs 4 0xa291a251a94121a0)) = box17503_0_gram223_run32 := by decide +kernel

private theorem box17503_0_gram223_run : box17503_0_gram219_right.bind (run row17503Orientation.signs 36 0xa291a251a94121a0a25091a851a850a881a7a187a0879276728597a491847083807387a175a184a174a182a17481a871a2518731843171a851a881a787a575a1518353a851a8a381) = box17503_0_gram223_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa291a251a94121a0a25091a851a850a881a7a187a0879276728597a491847083807387a175a184a174a182a17481a871a2518731843171a851a881a787a575a1518353a851a8a381 box17503_0_gram223_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa291a251a94121a0a25091a851a850a881a7a187a0879276728597a491847083807387a175a184a174a182a17481a871a2518731843171a8 box17503_0_gram223_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa291a251a94121a0a25091a851a850a881a7a187a0879276728597a491847083807387a175a184a1 box17503_0_gram223_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa291a251a94121a0a25091a851a850a881a7a187a0879276 box17503_0_gram223_run24_eq (box17503_0_gram223_run32_eq))))

def box17503_0_gram223 : Tree 11 := .close 36 0xa291a251a94121a0a25091a851a850a881a7a187a0879276728597a491847083807387a175a184a174a182a17481a871a2518731843171a851a881a787a575a1518353a851a8a381
private theorem box17503_0_gram223_checked : box17503_0_gram223.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram219_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram223_run (by decide +kernel)

def box17503_0_gram219 : Tree 11 := .split 0 0x0 8 10 (-64583784694398) box17503_0_gram220 box17503_0_gram223
private theorem box17503_0_gram219_checked : box17503_0_gram219.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram218_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram219_run box17503_0_gram219_left_eq box17503_0_gram219_right_eq box17503_0_gram220_checked box17503_0_gram223_checked

private theorem box17503_0_gram224_run : box17503_0_gram218_right.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram218_right :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram218_right

private def box17503_0_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram218_right 0 0 8 10 (-64583784694398) false).map Grid.toRows)
private def box17503_0_gram224_left : Option (Grid 11) := box17503_0_gram224_leftRows.map Grid.ofRows
private theorem box17503_0_gram224_left_eq : splitChild? row17503Orientation.signs box17503_0_gram218_right 0 0 8 10 (-64583784694398) false = box17503_0_gram224_left := by decide +kernel

private def box17503_0_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram218_right 0 0 8 10 (-64583784694398) true).map Grid.toRows)
private def box17503_0_gram224_right : Option (Grid 11) := box17503_0_gram224_rightRows.map Grid.ofRows
private theorem box17503_0_gram224_right_eq : splitChild? row17503Orientation.signs box17503_0_gram218_right 0 0 8 10 (-64583784694398) true = box17503_0_gram224_right := by decide +kernel

private theorem box17503_0_gram225_run : box17503_0_gram224_left.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram224_left :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram224_left

private def box17503_0_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram224_left 0 0 1 8 (169508286910362) false).map Grid.toRows)
private def box17503_0_gram225_left : Option (Grid 11) := box17503_0_gram225_leftRows.map Grid.ofRows
private theorem box17503_0_gram225_left_eq : splitChild? row17503Orientation.signs box17503_0_gram224_left 0 0 1 8 (169508286910362) false = box17503_0_gram225_left := by decide +kernel

private def box17503_0_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram224_left 0 0 1 8 (169508286910362) true).map Grid.toRows)
private def box17503_0_gram225_right : Option (Grid 11) := box17503_0_gram225_rightRows.map Grid.ofRows
private theorem box17503_0_gram225_right_eq : splitChild? row17503Orientation.signs box17503_0_gram224_left 0 0 1 8 (169508286910362) true = box17503_0_gram225_right := by decide +kernel

private def box17503_0_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram225_left.bind (run row17503Orientation.signs 8 0xa21021a992769184a97474a197817481a251725184a075a871a851a85187a0879183518387a1a0814081403175a853a887a3a08384a1a38143818031))).map Grid.toRows)
private def box17503_0_gram226_run0 : Option (Grid 11) := box17503_0_gram226_run0Rows.map Grid.ofRows
private theorem box17503_0_gram226_run0_eq : (box17503_0_gram225_left.bind (run row17503Orientation.signs 8 0xa21021a992769184a97474a197817481a251725184a075a871a851a85187a0879183518387a1a0814081403175a853a887a3a08384a1a38143818031)) = box17503_0_gram226_run0 := by decide +kernel

private def box17503_0_gram226_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram226_run0.bind (run row17503Orientation.signs 8 0xa21021a992769184a97474a197817481a251725184a075a871a851a85187a0879183518387a1a08140814031))).map Grid.toRows)
private def box17503_0_gram226_run8 : Option (Grid 11) := box17503_0_gram226_run8Rows.map Grid.ofRows
private theorem box17503_0_gram226_run8_eq : (box17503_0_gram226_run0.bind (run row17503Orientation.signs 8 0xa21021a992769184a97474a197817481a251725184a075a871a851a85187a0879183518387a1a08140814031)) = box17503_0_gram226_run8 := by decide +kernel

private def box17503_0_gram226_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram226_run8.bind (run row17503Orientation.signs 8 0xa21021a992769184a97474a197817481a251725184a075a871a851a8))).map Grid.toRows)
private def box17503_0_gram226_run16 : Option (Grid 11) := box17503_0_gram226_run16Rows.map Grid.ofRows
private theorem box17503_0_gram226_run16_eq : (box17503_0_gram226_run8.bind (run row17503Orientation.signs 8 0xa21021a992769184a97474a197817481a251725184a075a871a851a8)) = box17503_0_gram226_run16 := by decide +kernel

private def box17503_0_gram226_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram226_run16.bind (run row17503Orientation.signs 6 0xa21021a992769184a97474a1))).map Grid.toRows)
private def box17503_0_gram226_run24 : Option (Grid 11) := box17503_0_gram226_run24Rows.map Grid.ofRows
private theorem box17503_0_gram226_run24_eq : (box17503_0_gram226_run16.bind (run row17503Orientation.signs 6 0xa21021a992769184a97474a1)) = box17503_0_gram226_run24 := by decide +kernel

private theorem box17503_0_gram226_run : box17503_0_gram225_left.bind (run row17503Orientation.signs 30 0xa21021a992769184a97474a197817481a251725184a075a871a851a85187a0879183518387a1a0814081403175a853a887a3a08384a1a38143818031) = box17503_0_gram226_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa21021a992769184a97474a197817481a251725184a075a871a851a85187a0879183518387a1a0814081403175a853a887a3a08384a1a38143818031 box17503_0_gram226_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa21021a992769184a97474a197817481a251725184a075a871a851a85187a0879183518387a1a08140814031 box17503_0_gram226_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa21021a992769184a97474a197817481a251725184a075a871a851a8 box17503_0_gram226_run16_eq (box17503_0_gram226_run24_eq)))

def box17503_0_gram226 : Tree 11 := .close 30 0xa21021a992769184a97474a197817481a251725184a075a871a851a85187a0879183518387a1a0814081403175a853a887a3a08384a1a38143818031
private theorem box17503_0_gram226_checked : box17503_0_gram226.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram225_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram226_run (by decide +kernel)

private def box17503_0_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram225_right.bind (run row17503Orientation.signs 3 0x918384318031))).map Grid.toRows)
private def box17503_0_gram227_run0 : Option (Grid 11) := box17503_0_gram227_run0Rows.map Grid.ofRows
private theorem box17503_0_gram227_run0_eq : (box17503_0_gram225_right.bind (run row17503Orientation.signs 3 0x918384318031)) = box17503_0_gram227_run0 := by decide +kernel

private theorem box17503_0_gram227_run : box17503_0_gram225_right.bind (run row17503Orientation.signs 3 0x918384318031) = box17503_0_gram227_run0 :=
  box17503_0_gram227_run0_eq

private def box17503_0_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram227_run0 0 0 1 10 (77590166124592) false).map Grid.toRows)
private def box17503_0_gram227_left : Option (Grid 11) := box17503_0_gram227_leftRows.map Grid.ofRows
private theorem box17503_0_gram227_left_eq : splitChild? row17503Orientation.signs box17503_0_gram227_run0 0 0 1 10 (77590166124592) false = box17503_0_gram227_left := by decide +kernel

private def box17503_0_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram227_run0 0 0 1 10 (77590166124592) true).map Grid.toRows)
private def box17503_0_gram227_right : Option (Grid 11) := box17503_0_gram227_rightRows.map Grid.ofRows
private theorem box17503_0_gram227_right_eq : splitChild? row17503Orientation.signs box17503_0_gram227_run0 0 0 1 10 (77590166124592) true = box17503_0_gram227_right := by decide +kernel

private def box17503_0_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram227_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858294976292a142a1a2517251425182a021a051874296927697a471a4a97475a174a154a197817481a251725175a851a85187a087918387a19381a08175a8918487a39183a08384a1a3819381a371))).map Grid.toRows)
private def box17503_0_gram228_run0 : Option (Grid 11) := box17503_0_gram228_run0Rows.map Grid.ofRows
private theorem box17503_0_gram228_run0_eq : (box17503_0_gram227_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858294976292a142a1a2517251425182a021a051874296927697a471a4a97475a174a154a197817481a251725175a851a85187a087918387a19381a08175a8918487a39183a08384a1a3819381a371)) = box17503_0_gram228_run0 := by decide +kernel

private def box17503_0_gram228_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram228_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858294976292a142a1a2517251425182a021a051874296927697a471a4a97475a174a154a197817481a251725175a851a85187a087918387a19381a08175a8))).map Grid.toRows)
private def box17503_0_gram228_run8 : Option (Grid 11) := box17503_0_gram228_run8Rows.map Grid.ofRows
private theorem box17503_0_gram228_run8_eq : (box17503_0_gram228_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858294976292a142a1a2517251425182a021a051874296927697a471a4a97475a174a154a197817481a251725175a851a85187a087918387a19381a08175a8)) = box17503_0_gram228_run8 := by decide +kernel

private def box17503_0_gram228_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram228_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858294976292a142a1a2517251425182a021a051874296927697a471a4a97475a174a154a197817481a251725175a8))).map Grid.toRows)
private def box17503_0_gram228_run16 : Option (Grid 11) := box17503_0_gram228_run16Rows.map Grid.ofRows
private theorem box17503_0_gram228_run16_eq : (box17503_0_gram228_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858294976292a142a1a2517251425182a021a051874296927697a471a4a97475a174a154a197817481a251725175a8)) = box17503_0_gram228_run16 := by decide +kernel

private def box17503_0_gram228_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram228_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858294976292a142a1a2517251425182a021a051874296927697a471a4a974))).map Grid.toRows)
private def box17503_0_gram228_run24 : Option (Grid 11) := box17503_0_gram228_run24Rows.map Grid.ofRows
private theorem box17503_0_gram228_run24_eq : (box17503_0_gram228_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858294976292a142a1a2517251425182a021a051874296927697a471a4a974)) = box17503_0_gram228_run24 := by decide +kernel

private def box17503_0_gram228_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram228_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858294976292a142a1a25172514251))).map Grid.toRows)
private def box17503_0_gram228_run32 : Option (Grid 11) := box17503_0_gram228_run32Rows.map Grid.ofRows
private theorem box17503_0_gram228_run32_eq : (box17503_0_gram228_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858294976292a142a1a25172514251)) = box17503_0_gram228_run32 := by decide +kernel

private def box17503_0_gram228_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram228_run32.bind (run row17503Orientation.signs 4 0x21a7219772969276))).map Grid.toRows)
private def box17503_0_gram228_run40 : Option (Grid 11) := box17503_0_gram228_run40Rows.map Grid.ofRows
private theorem box17503_0_gram228_run40_eq : (box17503_0_gram228_run32.bind (run row17503Orientation.signs 4 0x21a7219772969276)) = box17503_0_gram228_run40 := by decide +kernel

private theorem box17503_0_gram228_run : box17503_0_gram227_left.bind (run row17503Orientation.signs 44 0x21a7219772969276a2858294976292a142a1a2517251425182a021a051874296927697a471a4a97475a174a154a197817481a251725175a851a85187a087918387a19381a08175a8918487a39183a08384a1a3819381a371) = box17503_0_gram228_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x21a7219772969276a2858294976292a142a1a2517251425182a021a051874296927697a471a4a97475a174a154a197817481a251725175a851a85187a087918387a19381a08175a8918487a39183a08384a1a3819381a371 box17503_0_gram228_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x21a7219772969276a2858294976292a142a1a2517251425182a021a051874296927697a471a4a97475a174a154a197817481a251725175a851a85187a087918387a19381a08175a8 box17503_0_gram228_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x21a7219772969276a2858294976292a142a1a2517251425182a021a051874296927697a471a4a97475a174a154a197817481a251725175a8 box17503_0_gram228_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x21a7219772969276a2858294976292a142a1a2517251425182a021a051874296927697a471a4a974 box17503_0_gram228_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x21a7219772969276a2858294976292a142a1a25172514251 box17503_0_gram228_run32_eq (box17503_0_gram228_run40_eq)))))

def box17503_0_gram228 : Tree 11 := .close 44 0x21a7219772969276a2858294976292a142a1a2517251425182a021a051874296927697a471a4a97475a174a154a197817481a251725175a851a85187a087918387a19381a08175a8918487a39183a08384a1a3819381a371
private theorem box17503_0_gram228_checked : box17503_0_gram228.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram227_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram228_run (by decide +kernel)

private def box17503_0_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram227_right.bind (run row17503Orientation.signs 8 0x91839381918354a175a851a851a487a3a083a3819381a371))).map Grid.toRows)
private def box17503_0_gram229_run0 : Option (Grid 11) := box17503_0_gram229_run0Rows.map Grid.ofRows
private theorem box17503_0_gram229_run0_eq : (box17503_0_gram227_right.bind (run row17503Orientation.signs 8 0x91839381918354a175a851a851a487a3a083a3819381a371)) = box17503_0_gram229_run0 := by decide +kernel

private def box17503_0_gram229_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram229_run0.bind (run row17503Orientation.signs 4 0x91839381918354a1))).map Grid.toRows)
private def box17503_0_gram229_run8 : Option (Grid 11) := box17503_0_gram229_run8Rows.map Grid.ofRows
private theorem box17503_0_gram229_run8_eq : (box17503_0_gram229_run0.bind (run row17503Orientation.signs 4 0x91839381918354a1)) = box17503_0_gram229_run8 := by decide +kernel

private theorem box17503_0_gram229_run : box17503_0_gram227_right.bind (run row17503Orientation.signs 12 0x91839381918354a175a851a851a487a3a083a3819381a371) = box17503_0_gram229_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x91839381918354a175a851a851a487a3a083a3819381a371 box17503_0_gram229_run0_eq (box17503_0_gram229_run8_eq)

private def box17503_0_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram229_run8 0 0 8 10 (-77590166124593) false).map Grid.toRows)
private def box17503_0_gram229_left : Option (Grid 11) := box17503_0_gram229_leftRows.map Grid.ofRows
private theorem box17503_0_gram229_left_eq : splitChild? row17503Orientation.signs box17503_0_gram229_run8 0 0 8 10 (-77590166124593) false = box17503_0_gram229_left := by decide +kernel

private def box17503_0_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram229_run8 0 0 8 10 (-77590166124593) true).map Grid.toRows)
private def box17503_0_gram229_right : Option (Grid 11) := box17503_0_gram229_rightRows.map Grid.ofRows
private theorem box17503_0_gram229_right_eq : splitChild? row17503Orientation.signs box17503_0_gram229_run8 0 0 8 10 (-77590166124593) true = box17503_0_gram229_right := by decide +kernel

private def box17503_0_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram229_left.bind (run row17503Orientation.signs 8 0x512021a950a8a087927697a4a97474a1a2517251518797a471a487a175a174a1745151a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_0_gram230_run0 : Option (Grid 11) := box17503_0_gram230_run0Rows.map Grid.ofRows
private theorem box17503_0_gram230_run0_eq : (box17503_0_gram229_left.bind (run row17503Orientation.signs 8 0x512021a950a8a087927697a4a97474a1a2517251518797a471a487a175a174a1745151a8918487a384a1a381a081)) = box17503_0_gram230_run0 := by decide +kernel

private def box17503_0_gram230_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram230_run0.bind (run row17503Orientation.signs 8 0x512021a950a8a087927697a4a97474a1a2517251518797a471a487a175a1))).map Grid.toRows)
private def box17503_0_gram230_run8 : Option (Grid 11) := box17503_0_gram230_run8Rows.map Grid.ofRows
private theorem box17503_0_gram230_run8_eq : (box17503_0_gram230_run0.bind (run row17503Orientation.signs 8 0x512021a950a8a087927697a4a97474a1a2517251518797a471a487a175a1)) = box17503_0_gram230_run8 := by decide +kernel

private def box17503_0_gram230_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram230_run8.bind (run row17503Orientation.signs 7 0x512021a950a8a087927697a4a974))).map Grid.toRows)
private def box17503_0_gram230_run16 : Option (Grid 11) := box17503_0_gram230_run16Rows.map Grid.ofRows
private theorem box17503_0_gram230_run16_eq : (box17503_0_gram230_run8.bind (run row17503Orientation.signs 7 0x512021a950a8a087927697a4a974)) = box17503_0_gram230_run16 := by decide +kernel

private theorem box17503_0_gram230_run : box17503_0_gram229_left.bind (run row17503Orientation.signs 23 0x512021a950a8a087927697a4a97474a1a2517251518797a471a487a175a174a1745151a8918487a384a1a381a081) = box17503_0_gram230_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x512021a950a8a087927697a4a97474a1a2517251518797a471a487a175a174a1745151a8918487a384a1a381a081 box17503_0_gram230_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x512021a950a8a087927697a4a97474a1a2517251518797a471a487a175a1 box17503_0_gram230_run8_eq (box17503_0_gram230_run16_eq))

def box17503_0_gram230 : Tree 11 := .close 23 0x512021a950a8a087927697a4a97474a1a2517251518797a471a487a175a174a1745151a8918487a384a1a381a081
private theorem box17503_0_gram230_checked : box17503_0_gram230.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram229_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram230_run (by decide +kernel)

private def box17503_0_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram229_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a4976274a192a1a2517251a94182a021a05187a087927697a471a4918387a175a174a172a193817451a25151a8918487a384a1a081))).map Grid.toRows)
private def box17503_0_gram231_run0 : Option (Grid 11) := box17503_0_gram231_run0Rows.map Grid.ofRows
private theorem box17503_0_gram231_run0_eq : (box17503_0_gram229_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a4976274a192a1a2517251a94182a021a05187a087927697a471a4918387a175a174a172a193817451a25151a8918487a384a1a081)) = box17503_0_gram231_run0 := by decide +kernel

private def box17503_0_gram231_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram231_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a4976274a192a1a2517251a94182a021a05187a087927697a471a4918387a175a174a172a1))).map Grid.toRows)
private def box17503_0_gram231_run8 : Option (Grid 11) := box17503_0_gram231_run8Rows.map Grid.ofRows
private theorem box17503_0_gram231_run8_eq : (box17503_0_gram231_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a4976274a192a1a2517251a94182a021a05187a087927697a471a4918387a175a174a172a1)) = box17503_0_gram231_run8 := by decide +kernel

private def box17503_0_gram231_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram231_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a4976274a192a1a2517251a94182a021a05187a087))).map Grid.toRows)
private def box17503_0_gram231_run16 : Option (Grid 11) := box17503_0_gram231_run16Rows.map Grid.ofRows
private theorem box17503_0_gram231_run16_eq : (box17503_0_gram231_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a4976274a192a1a2517251a94182a021a05187a087)) = box17503_0_gram231_run16 := by decide +kernel

private def box17503_0_gram231_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram231_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a4976274a1))).map Grid.toRows)
private def box17503_0_gram231_run24 : Option (Grid 11) := box17503_0_gram231_run24Rows.map Grid.ofRows
private theorem box17503_0_gram231_run24_eq : (box17503_0_gram231_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a4976274a1)) = box17503_0_gram231_run24 := by decide +kernel

private theorem box17503_0_gram231_run : box17503_0_gram229_right.bind (run row17503Orientation.signs 32 0x21a7219772969276a28597a4976274a192a1a2517251a94182a021a05187a087927697a471a4918387a175a174a172a193817451a25151a8918487a384a1a081) = box17503_0_gram231_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x21a7219772969276a28597a4976274a192a1a2517251a94182a021a05187a087927697a471a4918387a175a174a172a193817451a25151a8918487a384a1a081 box17503_0_gram231_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x21a7219772969276a28597a4976274a192a1a2517251a94182a021a05187a087927697a471a4918387a175a174a172a1 box17503_0_gram231_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x21a7219772969276a28597a4976274a192a1a2517251a94182a021a05187a087 box17503_0_gram231_run16_eq (box17503_0_gram231_run24_eq)))

def box17503_0_gram231 : Tree 11 := .close 32 0x21a7219772969276a28597a4976274a192a1a2517251a94182a021a05187a087927697a471a4918387a175a174a172a193817451a25151a8918487a384a1a081
private theorem box17503_0_gram231_checked : box17503_0_gram231.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram229_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram231_run (by decide +kernel)

def box17503_0_gram229 : Tree 11 := .split 12 0x91839381918354a175a851a851a487a3a083a3819381a371 8 10 (-77590166124593) box17503_0_gram230 box17503_0_gram231
private theorem box17503_0_gram229_checked : box17503_0_gram229.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram227_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram229_run box17503_0_gram229_left_eq box17503_0_gram229_right_eq box17503_0_gram230_checked box17503_0_gram231_checked

def box17503_0_gram227 : Tree 11 := .split 3 0x918384318031 1 10 (77590166124592) box17503_0_gram228 box17503_0_gram229
private theorem box17503_0_gram227_checked : box17503_0_gram227.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram225_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram227_run box17503_0_gram227_left_eq box17503_0_gram227_right_eq box17503_0_gram228_checked box17503_0_gram229_checked

def box17503_0_gram225 : Tree 11 := .split 0 0x0 1 8 (169508286910362) box17503_0_gram226 box17503_0_gram227
private theorem box17503_0_gram225_checked : box17503_0_gram225.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram224_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram225_run box17503_0_gram225_left_eq box17503_0_gram225_right_eq box17503_0_gram226_checked box17503_0_gram227_checked

private def box17503_0_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram224_right.bind (run row17503Orientation.signs 2 0x53a8a381))).map Grid.toRows)
private def box17503_0_gram232_run0 : Option (Grid 11) := box17503_0_gram232_run0Rows.map Grid.ofRows
private theorem box17503_0_gram232_run0_eq : (box17503_0_gram224_right.bind (run row17503Orientation.signs 2 0x53a8a381)) = box17503_0_gram232_run0 := by decide +kernel

private theorem box17503_0_gram232_run : box17503_0_gram224_right.bind (run row17503Orientation.signs 2 0x53a8a381) = box17503_0_gram232_run0 :=
  box17503_0_gram232_run0_eq

private def box17503_0_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram232_run0 0 0 1 8 (169508286910362) false).map Grid.toRows)
private def box17503_0_gram232_left : Option (Grid 11) := box17503_0_gram232_leftRows.map Grid.ofRows
private theorem box17503_0_gram232_left_eq : splitChild? row17503Orientation.signs box17503_0_gram232_run0 0 0 1 8 (169508286910362) false = box17503_0_gram232_left := by decide +kernel

private def box17503_0_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram232_run0 0 0 1 8 (169508286910362) true).map Grid.toRows)
private def box17503_0_gram232_right : Option (Grid 11) := box17503_0_gram232_rightRows.map Grid.ofRows
private theorem box17503_0_gram232_right_eq : splitChild? row17503Orientation.signs box17503_0_gram232_run0 0 0 1 8 (169508286910362) true = box17503_0_gram232_right := by decide +kernel

private def box17503_0_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram232_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8a38792767285a97487a175a174a182a1978174819381a251873171a851a8918487a39183518384a1a3819381))).map Grid.toRows)
private def box17503_0_gram233_run0 : Option (Grid 11) := box17503_0_gram233_run0Rows.map Grid.ofRows
private theorem box17503_0_gram233_run0_eq : (box17503_0_gram232_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8a38792767285a97487a175a174a182a1978174819381a251873171a851a8918487a39183518384a1a3819381)) = box17503_0_gram233_run0 := by decide +kernel

private def box17503_0_gram233_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram233_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a38792767285a97487a175a174a182a1978174819381a251873171a8))).map Grid.toRows)
private def box17503_0_gram233_run8 : Option (Grid 11) := box17503_0_gram233_run8Rows.map Grid.ofRows
private theorem box17503_0_gram233_run8_eq : (box17503_0_gram233_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a38792767285a97487a175a174a182a1978174819381a251873171a8)) = box17503_0_gram233_run8 := by decide +kernel

private def box17503_0_gram233_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram233_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a38792767285a97487a175a1))).map Grid.toRows)
private def box17503_0_gram233_run16 : Option (Grid 11) := box17503_0_gram233_run16Rows.map Grid.ofRows
private theorem box17503_0_gram233_run16_eq : (box17503_0_gram233_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a38792767285a97487a175a1)) = box17503_0_gram233_run16 := by decide +kernel

private def box17503_0_gram233_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram233_run16.bind (run row17503Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box17503_0_gram233_run24 : Option (Grid 11) := box17503_0_gram233_run24Rows.map Grid.ofRows
private theorem box17503_0_gram233_run24_eq : (box17503_0_gram233_run16.bind (run row17503Orientation.signs 2 0x321032a9)) = box17503_0_gram233_run24 := by decide +kernel

private theorem box17503_0_gram233_run : box17503_0_gram232_left.bind (run row17503Orientation.signs 26 0x321032a921a993a8a38792767285a97487a175a174a182a1978174819381a251873171a851a8918487a39183518384a1a3819381) = box17503_0_gram233_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x321032a921a993a8a38792767285a97487a175a174a182a1978174819381a251873171a851a8918487a39183518384a1a3819381 box17503_0_gram233_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x321032a921a993a8a38792767285a97487a175a174a182a1978174819381a251873171a8 box17503_0_gram233_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a921a993a8a38792767285a97487a175a1 box17503_0_gram233_run16_eq (box17503_0_gram233_run24_eq)))

def box17503_0_gram233 : Tree 11 := .close 26 0x321032a921a993a8a38792767285a97487a175a174a182a1978174819381a251873171a851a8918487a39183518384a1a3819381
private theorem box17503_0_gram233_checked : box17503_0_gram233.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram232_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram233_run (by decide +kernel)

private def box17503_0_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram232_right.bind (run row17503Orientation.signs 8 0x91835183938175a853a8918487a3918384a1a3818431))).map Grid.toRows)
private def box17503_0_gram234_run0 : Option (Grid 11) := box17503_0_gram234_run0Rows.map Grid.ofRows
private theorem box17503_0_gram234_run0_eq : (box17503_0_gram232_right.bind (run row17503Orientation.signs 8 0x91835183938175a853a8918487a3918384a1a3818431)) = box17503_0_gram234_run0 := by decide +kernel

private def box17503_0_gram234_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram234_run0.bind (run row17503Orientation.signs 3 0x918351839381))).map Grid.toRows)
private def box17503_0_gram234_run8 : Option (Grid 11) := box17503_0_gram234_run8Rows.map Grid.ofRows
private theorem box17503_0_gram234_run8_eq : (box17503_0_gram234_run0.bind (run row17503Orientation.signs 3 0x918351839381)) = box17503_0_gram234_run8 := by decide +kernel

private theorem box17503_0_gram234_run : box17503_0_gram232_right.bind (run row17503Orientation.signs 11 0x91835183938175a853a8918487a3918384a1a3818431) = box17503_0_gram234_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x91835183938175a853a8918487a3918384a1a3818431 box17503_0_gram234_run0_eq (box17503_0_gram234_run8_eq)

private def box17503_0_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram234_run8 0 0 1 10 (77590166124592) false).map Grid.toRows)
private def box17503_0_gram234_left : Option (Grid 11) := box17503_0_gram234_leftRows.map Grid.ofRows
private theorem box17503_0_gram234_left_eq : splitChild? row17503Orientation.signs box17503_0_gram234_run8 0 0 1 10 (77590166124592) false = box17503_0_gram234_left := by decide +kernel

private def box17503_0_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram234_run8 0 0 1 10 (77590166124592) true).map Grid.toRows)
private def box17503_0_gram234_right : Option (Grid 11) := box17503_0_gram234_rightRows.map Grid.ofRows
private theorem box17503_0_gram234_right_eq : splitChild? row17503Orientation.signs box17503_0_gram234_run8 0 0 1 10 (77590166124592) true = box17503_0_gram234_right := by decide +kernel

private def box17503_0_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram234_left.bind (run row17503Orientation.signs 8 0x512021a991a851875087927697a4a97487a175a174a172a197817481a251873171a851a8918487a3918384a1a3819381a371))).map Grid.toRows)
private def box17503_0_gram235_run0 : Option (Grid 11) := box17503_0_gram235_run0Rows.map Grid.ofRows
private theorem box17503_0_gram235_run0_eq : (box17503_0_gram234_left.bind (run row17503Orientation.signs 8 0x512021a991a851875087927697a4a97487a175a174a172a197817481a251873171a851a8918487a3918384a1a3819381a371)) = box17503_0_gram235_run0 := by decide +kernel

private def box17503_0_gram235_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram235_run0.bind (run row17503Orientation.signs 8 0x512021a991a851875087927697a4a97487a175a174a172a197817481a251873171a8))).map Grid.toRows)
private def box17503_0_gram235_run8 : Option (Grid 11) := box17503_0_gram235_run8Rows.map Grid.ofRows
private theorem box17503_0_gram235_run8_eq : (box17503_0_gram235_run0.bind (run row17503Orientation.signs 8 0x512021a991a851875087927697a4a97487a175a174a172a197817481a251873171a8)) = box17503_0_gram235_run8 := by decide +kernel

private def box17503_0_gram235_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram235_run8.bind (run row17503Orientation.signs 8 0x512021a991a851875087927697a4a97487a1))).map Grid.toRows)
private def box17503_0_gram235_run16 : Option (Grid 11) := box17503_0_gram235_run16Rows.map Grid.ofRows
private theorem box17503_0_gram235_run16_eq : (box17503_0_gram235_run8.bind (run row17503Orientation.signs 8 0x512021a991a851875087927697a4a97487a1)) = box17503_0_gram235_run16 := by decide +kernel

private def box17503_0_gram235_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram235_run16.bind (run row17503Orientation.signs 1 0x5120))).map Grid.toRows)
private def box17503_0_gram235_run24 : Option (Grid 11) := box17503_0_gram235_run24Rows.map Grid.ofRows
private theorem box17503_0_gram235_run24_eq : (box17503_0_gram235_run16.bind (run row17503Orientation.signs 1 0x5120)) = box17503_0_gram235_run24 := by decide +kernel

private theorem box17503_0_gram235_run : box17503_0_gram234_left.bind (run row17503Orientation.signs 25 0x512021a991a851875087927697a4a97487a175a174a172a197817481a251873171a851a8918487a3918384a1a3819381a371) = box17503_0_gram235_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x512021a991a851875087927697a4a97487a175a174a172a197817481a251873171a851a8918487a3918384a1a3819381a371 box17503_0_gram235_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x512021a991a851875087927697a4a97487a175a174a172a197817481a251873171a8 box17503_0_gram235_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x512021a991a851875087927697a4a97487a1 box17503_0_gram235_run16_eq (box17503_0_gram235_run24_eq)))

def box17503_0_gram235 : Tree 11 := .close 25 0x512021a991a851875087927697a4a97487a175a174a172a197817481a251873171a851a8918487a3918384a1a3819381a371
private theorem box17503_0_gram235_checked : box17503_0_gram235.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram234_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram235_run (by decide +kernel)

private def box17503_0_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram234_right.bind (run row17503Orientation.signs 8 0xa21021a991a892769785a974957475a174a154a197817451a251725175a871a851a85187a0879183708387a175a154a1938151a4918487a384a1a371))).map Grid.toRows)
private def box17503_0_gram236_run0 : Option (Grid 11) := box17503_0_gram236_run0Rows.map Grid.ofRows
private theorem box17503_0_gram236_run0_eq : (box17503_0_gram234_right.bind (run row17503Orientation.signs 8 0xa21021a991a892769785a974957475a174a154a197817451a251725175a871a851a85187a0879183708387a175a154a1938151a4918487a384a1a371)) = box17503_0_gram236_run0 := by decide +kernel

private def box17503_0_gram236_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram236_run0.bind (run row17503Orientation.signs 8 0xa21021a991a892769785a974957475a174a154a197817451a251725175a871a851a85187a0879183708387a1))).map Grid.toRows)
private def box17503_0_gram236_run8 : Option (Grid 11) := box17503_0_gram236_run8Rows.map Grid.ofRows
private theorem box17503_0_gram236_run8_eq : (box17503_0_gram236_run0.bind (run row17503Orientation.signs 8 0xa21021a991a892769785a974957475a174a154a197817451a251725175a871a851a85187a0879183708387a1)) = box17503_0_gram236_run8 := by decide +kernel

private def box17503_0_gram236_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram236_run8.bind (run row17503Orientation.signs 8 0xa21021a991a892769785a974957475a174a154a197817451a2517251))).map Grid.toRows)
private def box17503_0_gram236_run16 : Option (Grid 11) := box17503_0_gram236_run16Rows.map Grid.ofRows
private theorem box17503_0_gram236_run16_eq : (box17503_0_gram236_run8.bind (run row17503Orientation.signs 8 0xa21021a991a892769785a974957475a174a154a197817451a2517251)) = box17503_0_gram236_run16 := by decide +kernel

private def box17503_0_gram236_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram236_run16.bind (run row17503Orientation.signs 6 0xa21021a991a892769785a974))).map Grid.toRows)
private def box17503_0_gram236_run24 : Option (Grid 11) := box17503_0_gram236_run24Rows.map Grid.ofRows
private theorem box17503_0_gram236_run24_eq : (box17503_0_gram236_run16.bind (run row17503Orientation.signs 6 0xa21021a991a892769785a974)) = box17503_0_gram236_run24 := by decide +kernel

private theorem box17503_0_gram236_run : box17503_0_gram234_right.bind (run row17503Orientation.signs 30 0xa21021a991a892769785a974957475a174a154a197817451a251725175a871a851a85187a0879183708387a175a154a1938151a4918487a384a1a371) = box17503_0_gram236_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa21021a991a892769785a974957475a174a154a197817451a251725175a871a851a85187a0879183708387a175a154a1938151a4918487a384a1a371 box17503_0_gram236_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa21021a991a892769785a974957475a174a154a197817451a251725175a871a851a85187a0879183708387a1 box17503_0_gram236_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa21021a991a892769785a974957475a174a154a197817451a2517251 box17503_0_gram236_run16_eq (box17503_0_gram236_run24_eq)))

def box17503_0_gram236 : Tree 11 := .close 30 0xa21021a991a892769785a974957475a174a154a197817451a251725175a871a851a85187a0879183708387a175a154a1938151a4918487a384a1a371
private theorem box17503_0_gram236_checked : box17503_0_gram236.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram234_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram236_run (by decide +kernel)

def box17503_0_gram234 : Tree 11 := .split 11 0x91835183938175a853a8918487a3918384a1a3818431 1 10 (77590166124592) box17503_0_gram235 box17503_0_gram236
private theorem box17503_0_gram234_checked : box17503_0_gram234.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram232_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram234_run box17503_0_gram234_left_eq box17503_0_gram234_right_eq box17503_0_gram235_checked box17503_0_gram236_checked

def box17503_0_gram232 : Tree 11 := .split 2 0x53a8a381 1 8 (169508286910362) box17503_0_gram233 box17503_0_gram234
private theorem box17503_0_gram232_checked : box17503_0_gram232.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram224_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram232_run box17503_0_gram232_left_eq box17503_0_gram232_right_eq box17503_0_gram233_checked box17503_0_gram234_checked

def box17503_0_gram224 : Tree 11 := .split 0 0x0 8 10 (-64583784694398) box17503_0_gram225 box17503_0_gram232
private theorem box17503_0_gram224_checked : box17503_0_gram224.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram218_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram224_run box17503_0_gram224_left_eq box17503_0_gram224_right_eq box17503_0_gram225_checked box17503_0_gram232_checked

def box17503_0_gram218 : Tree 11 := .split 1 0x8431 1 10 (64583784694397) box17503_0_gram219 box17503_0_gram224
private theorem box17503_0_gram218_checked : box17503_0_gram218.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram212_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram218_run box17503_0_gram218_left_eq box17503_0_gram218_right_eq box17503_0_gram219_checked box17503_0_gram224_checked

def box17503_0_gram212 : Tree 11 := .split 0 0x0 1 8 (144368974824377) box17503_0_gram213 box17503_0_gram218
private theorem box17503_0_gram212_checked : box17503_0_gram212.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram206_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram212_run box17503_0_gram212_left_eq box17503_0_gram212_right_eq box17503_0_gram213_checked box17503_0_gram218_checked

def box17503_0_gram206 : Tree 11 := .split 0 0x0 1 10 (38571021834007) box17503_0_gram207 box17503_0_gram212
private theorem box17503_0_gram206_checked : box17503_0_gram206.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram205_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram206_run box17503_0_gram206_left_eq box17503_0_gram206_right_eq box17503_0_gram207_checked box17503_0_gram212_checked

private theorem box17503_0_gram237_run : box17503_0_gram205_right.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram205_right :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram205_right

private def box17503_0_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram205_right 0 0 1 10 (38571021834007) false).map Grid.toRows)
private def box17503_0_gram237_left : Option (Grid 11) := box17503_0_gram237_leftRows.map Grid.ofRows
private theorem box17503_0_gram237_left_eq : splitChild? row17503Orientation.signs box17503_0_gram205_right 0 0 1 10 (38571021834007) false = box17503_0_gram237_left := by decide +kernel

private def box17503_0_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram205_right 0 0 1 10 (38571021834007) true).map Grid.toRows)
private def box17503_0_gram237_right : Option (Grid 11) := box17503_0_gram237_rightRows.map Grid.ofRows
private theorem box17503_0_gram237_right_eq : splitChild? row17503Orientation.signs box17503_0_gram205_right 0 0 1 10 (38571021834007) true = box17503_0_gram237_right := by decide +kernel

private def box17503_0_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram237_left.bind (run row17503Orientation.signs 4 0xa87387a1a381a371))).map Grid.toRows)
private def box17503_0_gram238_run0 : Option (Grid 11) := box17503_0_gram238_run0Rows.map Grid.ofRows
private theorem box17503_0_gram238_run0_eq : (box17503_0_gram237_left.bind (run row17503Orientation.signs 4 0xa87387a1a381a371)) = box17503_0_gram238_run0 := by decide +kernel

private theorem box17503_0_gram238_run : box17503_0_gram237_left.bind (run row17503Orientation.signs 4 0xa87387a1a381a371) = box17503_0_gram238_run0 :=
  box17503_0_gram238_run0_eq

def box17503_0_gram238 : Tree 11 := .close 4 0xa87387a1a381a371
private theorem box17503_0_gram238_checked : box17503_0_gram238.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram237_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram238_run (by decide +kernel)

private theorem box17503_0_gram239_run : box17503_0_gram237_right.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram237_right :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram237_right

private def box17503_0_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram237_right 0 0 1 8 (144368974824377) false).map Grid.toRows)
private def box17503_0_gram239_left : Option (Grid 11) := box17503_0_gram239_leftRows.map Grid.ofRows
private theorem box17503_0_gram239_left_eq : splitChild? row17503Orientation.signs box17503_0_gram237_right 0 0 1 8 (144368974824377) false = box17503_0_gram239_left := by decide +kernel

private def box17503_0_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram237_right 0 0 1 8 (144368974824377) true).map Grid.toRows)
private def box17503_0_gram239_right : Option (Grid 11) := box17503_0_gram239_rightRows.map Grid.ofRows
private theorem box17503_0_gram239_right_eq : splitChild? row17503Orientation.signs box17503_0_gram237_right 0 0 1 8 (144368974824377) true = box17503_0_gram239_right := by decide +kernel

private def box17503_0_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram239_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_0_gram240_run0 : Option (Grid 11) := box17503_0_gram240_run0Rows.map Grid.ofRows
private theorem box17503_0_gram240_run0_eq : (box17503_0_gram239_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_0_gram240_run0 := by decide +kernel

private theorem box17503_0_gram240_run : box17503_0_gram239_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_0_gram240_run0 :=
  box17503_0_gram240_run0_eq

def box17503_0_gram240 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_0_gram240_checked : box17503_0_gram240.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram239_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram240_run (by decide +kernel)

private def box17503_0_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram239_right.bind (run row17503Orientation.signs 1 0x51a8))).map Grid.toRows)
private def box17503_0_gram241_run0 : Option (Grid 11) := box17503_0_gram241_run0Rows.map Grid.ofRows
private theorem box17503_0_gram241_run0_eq : (box17503_0_gram239_right.bind (run row17503Orientation.signs 1 0x51a8)) = box17503_0_gram241_run0 := by decide +kernel

private theorem box17503_0_gram241_run : box17503_0_gram239_right.bind (run row17503Orientation.signs 1 0x51a8) = box17503_0_gram241_run0 :=
  box17503_0_gram241_run0_eq

private def box17503_0_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram241_run0 0 0 1 10 (64583784694397) false).map Grid.toRows)
private def box17503_0_gram241_left : Option (Grid 11) := box17503_0_gram241_leftRows.map Grid.ofRows
private theorem box17503_0_gram241_left_eq : splitChild? row17503Orientation.signs box17503_0_gram241_run0 0 0 1 10 (64583784694397) false = box17503_0_gram241_left := by decide +kernel

private def box17503_0_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram241_run0 0 0 1 10 (64583784694397) true).map Grid.toRows)
private def box17503_0_gram241_right : Option (Grid 11) := box17503_0_gram241_rightRows.map Grid.ofRows
private theorem box17503_0_gram241_right_eq : splitChild? row17503Orientation.signs box17503_0_gram241_run0 0 0 1 10 (64583784694397) true = box17503_0_gram241_right := by decide +kernel

private def box17503_0_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram241_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_0_gram242_run0 : Option (Grid 11) := box17503_0_gram242_run0Rows.map Grid.ofRows
private theorem box17503_0_gram242_run0_eq : (box17503_0_gram241_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_0_gram242_run0 := by decide +kernel

private theorem box17503_0_gram242_run : box17503_0_gram241_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_0_gram242_run0 :=
  box17503_0_gram242_run0_eq

def box17503_0_gram242 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_0_gram242_checked : box17503_0_gram242.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram241_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram242_run (by decide +kernel)

private def box17503_0_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram241_right.bind (run row17503Orientation.signs 7 0x51a7518375a853a8a38787a3a381))).map Grid.toRows)
private def box17503_0_gram243_run0 : Option (Grid 11) := box17503_0_gram243_run0Rows.map Grid.ofRows
private theorem box17503_0_gram243_run0_eq : (box17503_0_gram241_right.bind (run row17503Orientation.signs 7 0x51a7518375a853a8a38787a3a381)) = box17503_0_gram243_run0 := by decide +kernel

private theorem box17503_0_gram243_run : box17503_0_gram241_right.bind (run row17503Orientation.signs 7 0x51a7518375a853a8a38787a3a381) = box17503_0_gram243_run0 :=
  box17503_0_gram243_run0_eq

private def box17503_0_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram243_run0 0 0 8 10 (-12558258973618) false).map Grid.toRows)
private def box17503_0_gram243_left : Option (Grid 11) := box17503_0_gram243_leftRows.map Grid.ofRows
private theorem box17503_0_gram243_left_eq : splitChild? row17503Orientation.signs box17503_0_gram243_run0 0 0 8 10 (-12558258973618) false = box17503_0_gram243_left := by decide +kernel

private def box17503_0_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram243_run0 0 0 8 10 (-12558258973618) true).map Grid.toRows)
private def box17503_0_gram243_right : Option (Grid 11) := box17503_0_gram243_rightRows.map Grid.ofRows
private theorem box17503_0_gram243_right_eq : splitChild? row17503Orientation.signs box17503_0_gram243_run0 0 0 8 10 (-12558258973618) true = box17503_0_gram243_right := by decide +kernel

private def box17503_0_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram243_left.bind (run row17503Orientation.signs 8 0x92859574976274a154a192a197817481a2517251a94184a082a021a0a25075a871a851a850a881a7a187a087918370838173807387a1a871873171a887a575a175a871a887a3a381))).map Grid.toRows)
private def box17503_0_gram244_run0 : Option (Grid 11) := box17503_0_gram244_run0Rows.map Grid.ofRows
private theorem box17503_0_gram244_run0_eq : (box17503_0_gram243_left.bind (run row17503Orientation.signs 8 0x92859574976274a154a192a197817481a2517251a94184a082a021a0a25075a871a851a850a881a7a187a087918370838173807387a1a871873171a887a575a175a871a887a3a381)) = box17503_0_gram244_run0 := by decide +kernel

private def box17503_0_gram244_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram244_run0.bind (run row17503Orientation.signs 8 0x92859574976274a154a192a197817481a2517251a94184a082a021a0a25075a871a851a850a881a7a187a087918370838173807387a1a871))).map Grid.toRows)
private def box17503_0_gram244_run8 : Option (Grid 11) := box17503_0_gram244_run8Rows.map Grid.ofRows
private theorem box17503_0_gram244_run8_eq : (box17503_0_gram244_run0.bind (run row17503Orientation.signs 8 0x92859574976274a154a192a197817481a2517251a94184a082a021a0a25075a871a851a850a881a7a187a087918370838173807387a1a871)) = box17503_0_gram244_run8 := by decide +kernel

private def box17503_0_gram244_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram244_run8.bind (run row17503Orientation.signs 8 0x92859574976274a154a192a197817481a2517251a94184a082a021a0a25075a871a851a850a881a7))).map Grid.toRows)
private def box17503_0_gram244_run16 : Option (Grid 11) := box17503_0_gram244_run16Rows.map Grid.ofRows
private theorem box17503_0_gram244_run16_eq : (box17503_0_gram244_run8.bind (run row17503Orientation.signs 8 0x92859574976274a154a192a197817481a2517251a94184a082a021a0a25075a871a851a850a881a7)) = box17503_0_gram244_run16 := by decide +kernel

private def box17503_0_gram244_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram244_run16.bind (run row17503Orientation.signs 8 0x92859574976274a154a192a197817481a2517251a94184a0))).map Grid.toRows)
private def box17503_0_gram244_run24 : Option (Grid 11) := box17503_0_gram244_run24Rows.map Grid.ofRows
private theorem box17503_0_gram244_run24_eq : (box17503_0_gram244_run16.bind (run row17503Orientation.signs 8 0x92859574976274a154a192a197817481a2517251a94184a0)) = box17503_0_gram244_run24 := by decide +kernel

private def box17503_0_gram244_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram244_run24.bind (run row17503Orientation.signs 4 0x92859574976274a1))).map Grid.toRows)
private def box17503_0_gram244_run32 : Option (Grid 11) := box17503_0_gram244_run32Rows.map Grid.ofRows
private theorem box17503_0_gram244_run32_eq : (box17503_0_gram244_run24.bind (run row17503Orientation.signs 4 0x92859574976274a1)) = box17503_0_gram244_run32 := by decide +kernel

private theorem box17503_0_gram244_run : box17503_0_gram243_left.bind (run row17503Orientation.signs 36 0x92859574976274a154a192a197817481a2517251a94184a082a021a0a25075a871a851a850a881a7a187a087918370838173807387a1a871873171a887a575a175a871a887a3a381) = box17503_0_gram244_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x92859574976274a154a192a197817481a2517251a94184a082a021a0a25075a871a851a850a881a7a187a087918370838173807387a1a871873171a887a575a175a871a887a3a381 box17503_0_gram244_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x92859574976274a154a192a197817481a2517251a94184a082a021a0a25075a871a851a850a881a7a187a087918370838173807387a1a871 box17503_0_gram244_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x92859574976274a154a192a197817481a2517251a94184a082a021a0a25075a871a851a850a881a7 box17503_0_gram244_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x92859574976274a154a192a197817481a2517251a94184a0 box17503_0_gram244_run24_eq (box17503_0_gram244_run32_eq))))

def box17503_0_gram244 : Tree 11 := .close 36 0x92859574976274a154a192a197817481a2517251a94184a082a021a0a25075a871a851a850a881a7a187a087918370838173807387a1a871873171a887a575a175a871a887a3a381
private theorem box17503_0_gram244_checked : box17503_0_gram244.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram243_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram244_run (by decide +kernel)

private def box17503_0_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram243_right.bind (run row17503Orientation.signs 2 0xa87387a1))).map Grid.toRows)
private def box17503_0_gram245_run0 : Option (Grid 11) := box17503_0_gram245_run0Rows.map Grid.ofRows
private theorem box17503_0_gram245_run0_eq : (box17503_0_gram243_right.bind (run row17503Orientation.signs 2 0xa87387a1)) = box17503_0_gram245_run0 := by decide +kernel

private theorem box17503_0_gram245_run : box17503_0_gram243_right.bind (run row17503Orientation.signs 2 0xa87387a1) = box17503_0_gram245_run0 :=
  box17503_0_gram245_run0_eq

def box17503_0_gram245 : Tree 11 := .close 2 0xa87387a1
private theorem box17503_0_gram245_checked : box17503_0_gram245.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram243_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram245_run (by decide +kernel)

def box17503_0_gram243 : Tree 11 := .split 7 0x51a7518375a853a8a38787a3a381 8 10 (-12558258973618) box17503_0_gram244 box17503_0_gram245
private theorem box17503_0_gram243_checked : box17503_0_gram243.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram241_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram243_run box17503_0_gram243_left_eq box17503_0_gram243_right_eq box17503_0_gram244_checked box17503_0_gram245_checked

def box17503_0_gram241 : Tree 11 := .split 1 0x51a8 1 10 (64583784694397) box17503_0_gram242 box17503_0_gram243
private theorem box17503_0_gram241_checked : box17503_0_gram241.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram239_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram241_run box17503_0_gram241_left_eq box17503_0_gram241_right_eq box17503_0_gram242_checked box17503_0_gram243_checked

def box17503_0_gram239 : Tree 11 := .split 0 0x0 1 8 (144368974824377) box17503_0_gram240 box17503_0_gram241
private theorem box17503_0_gram239_checked : box17503_0_gram239.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram237_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram239_run box17503_0_gram239_left_eq box17503_0_gram239_right_eq box17503_0_gram240_checked box17503_0_gram241_checked

def box17503_0_gram237 : Tree 11 := .split 0 0x0 1 10 (38571021834007) box17503_0_gram238 box17503_0_gram239
private theorem box17503_0_gram237_checked : box17503_0_gram237.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram205_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram237_run box17503_0_gram237_left_eq box17503_0_gram237_right_eq box17503_0_gram238_checked box17503_0_gram239_checked

def box17503_0_gram205 : Tree 11 := .split 0 0x0 8 10 (-38571021834008) box17503_0_gram206 box17503_0_gram237
private theorem box17503_0_gram205_checked : box17503_0_gram205.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram203_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram205_run box17503_0_gram205_left_eq box17503_0_gram205_right_eq box17503_0_gram206_checked box17503_0_gram237_checked

def box17503_0_gram203 : Tree 11 := .split 0 0x0 1 8 (94090350652408) box17503_0_gram204 box17503_0_gram205
theorem box17503_0_gram203_checked : box17503_0_gram203.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram203_run box17503_0_gram203_left_eq box17503_0_gram203_right_eq box17503_0_gram204_checked box17503_0_gram205_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
