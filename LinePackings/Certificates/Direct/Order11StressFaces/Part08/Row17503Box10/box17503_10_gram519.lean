module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_10_gram519_run : box17503_10_gram441_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram441_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram441_right

private def box17503_10_gram519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram441_right 0 0 1 8 (150338341237739) false).map Grid.toRows)
private def box17503_10_gram519_left : Option (Grid 11) := box17503_10_gram519_leftRows.map Grid.ofRows
private theorem box17503_10_gram519_left_eq : splitChild? row17503Orientation.signs box17503_10_gram441_right 0 0 1 8 (150338341237739) false = box17503_10_gram519_left := by decide +kernel

private def box17503_10_gram519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram441_right 0 0 1 8 (150338341237739) true).map Grid.toRows)
private def box17503_10_gram519_right : Option (Grid 11) := box17503_10_gram519_rightRows.map Grid.ofRows
private theorem box17503_10_gram519_right_eq : splitChild? row17503Orientation.signs box17503_10_gram441_right 0 0 1 8 (150338341237739) true = box17503_10_gram519_right := by decide +kernel

private def box17503_10_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram519_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_10_gram520_run0 : Option (Grid 11) := box17503_10_gram520_run0Rows.map Grid.ofRows
private theorem box17503_10_gram520_run0_eq : (box17503_10_gram519_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_10_gram520_run0 := by decide +kernel

private theorem box17503_10_gram520_run : box17503_10_gram519_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_10_gram520_run0 :=
  box17503_10_gram520_run0_eq

def box17503_10_gram520 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_10_gram520_checked : box17503_10_gram520.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram519_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram520_run (by decide +kernel)

private theorem box17503_10_gram521_run : box17503_10_gram519_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram519_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram519_right

private def box17503_10_gram521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram519_right 0 0 1 10 (73693011649733) false).map Grid.toRows)
private def box17503_10_gram521_left : Option (Grid 11) := box17503_10_gram521_leftRows.map Grid.ofRows
private theorem box17503_10_gram521_left_eq : splitChild? row17503Orientation.signs box17503_10_gram519_right 0 0 1 10 (73693011649733) false = box17503_10_gram521_left := by decide +kernel

private def box17503_10_gram521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram519_right 0 0 1 10 (73693011649733) true).map Grid.toRows)
private def box17503_10_gram521_right : Option (Grid 11) := box17503_10_gram521_rightRows.map Grid.ofRows
private theorem box17503_10_gram521_right_eq : splitChild? row17503Orientation.signs box17503_10_gram519_right 0 0 1 10 (73693011649733) true = box17503_10_gram521_right := by decide +kernel

private def box17503_10_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram521_left.bind (run row17503Orientation.signs 1 0x51a8))).map Grid.toRows)
private def box17503_10_gram522_run0 : Option (Grid 11) := box17503_10_gram522_run0Rows.map Grid.ofRows
private theorem box17503_10_gram522_run0_eq : (box17503_10_gram521_left.bind (run row17503Orientation.signs 1 0x51a8)) = box17503_10_gram522_run0 := by decide +kernel

private theorem box17503_10_gram522_run : box17503_10_gram521_left.bind (run row17503Orientation.signs 1 0x51a8) = box17503_10_gram522_run0 :=
  box17503_10_gram522_run0_eq

private def box17503_10_gram522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram522_run0 0 0 8 10 (-23591716447108) false).map Grid.toRows)
private def box17503_10_gram522_left : Option (Grid 11) := box17503_10_gram522_leftRows.map Grid.ofRows
private theorem box17503_10_gram522_left_eq : splitChild? row17503Orientation.signs box17503_10_gram522_run0 0 0 8 10 (-23591716447108) false = box17503_10_gram522_left := by decide +kernel

private def box17503_10_gram522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram522_run0 0 0 8 10 (-23591716447108) true).map Grid.toRows)
private def box17503_10_gram522_right : Option (Grid 11) := box17503_10_gram522_rightRows.map Grid.ofRows
private theorem box17503_10_gram522_right_eq : splitChild? row17503Orientation.signs box17503_10_gram522_run0 0 0 8 10 (-23591716447108) true = box17503_10_gram522_right := by decide +kernel

private def box17503_10_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram522_left.bind (run row17503Orientation.signs 8 0x9276978592857285957475a174a154a19781748184a08270723075a871a851a8a187a08791837083817387a1a871873171a887a575a151a7518375a853a887a3a381))).map Grid.toRows)
private def box17503_10_gram523_run0 : Option (Grid 11) := box17503_10_gram523_run0Rows.map Grid.ofRows
private theorem box17503_10_gram523_run0_eq : (box17503_10_gram522_left.bind (run row17503Orientation.signs 8 0x9276978592857285957475a174a154a19781748184a08270723075a871a851a8a187a08791837083817387a1a871873171a887a575a151a7518375a853a887a3a381)) = box17503_10_gram523_run0 := by decide +kernel

private def box17503_10_gram523_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram523_run0.bind (run row17503Orientation.signs 8 0x9276978592857285957475a174a154a19781748184a08270723075a871a851a8a187a08791837083817387a1a871873171a8))).map Grid.toRows)
private def box17503_10_gram523_run8 : Option (Grid 11) := box17503_10_gram523_run8Rows.map Grid.ofRows
private theorem box17503_10_gram523_run8_eq : (box17503_10_gram523_run0.bind (run row17503Orientation.signs 8 0x9276978592857285957475a174a154a19781748184a08270723075a871a851a8a187a08791837083817387a1a871873171a8)) = box17503_10_gram523_run8 := by decide +kernel

private def box17503_10_gram523_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram523_run8.bind (run row17503Orientation.signs 8 0x9276978592857285957475a174a154a19781748184a08270723075a871a851a8a187))).map Grid.toRows)
private def box17503_10_gram523_run16 : Option (Grid 11) := box17503_10_gram523_run16Rows.map Grid.ofRows
private theorem box17503_10_gram523_run16_eq : (box17503_10_gram523_run8.bind (run row17503Orientation.signs 8 0x9276978592857285957475a174a154a19781748184a08270723075a871a851a8a187)) = box17503_10_gram523_run16 := by decide +kernel

private def box17503_10_gram523_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram523_run16.bind (run row17503Orientation.signs 8 0x9276978592857285957475a174a154a19781))).map Grid.toRows)
private def box17503_10_gram523_run24 : Option (Grid 11) := box17503_10_gram523_run24Rows.map Grid.ofRows
private theorem box17503_10_gram523_run24_eq : (box17503_10_gram523_run16.bind (run row17503Orientation.signs 8 0x9276978592857285957475a174a154a19781)) = box17503_10_gram523_run24 := by decide +kernel

private def box17503_10_gram523_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram523_run24.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_10_gram523_run32 : Option (Grid 11) := box17503_10_gram523_run32Rows.map Grid.ofRows
private theorem box17503_10_gram523_run32_eq : (box17503_10_gram523_run24.bind (run row17503Orientation.signs 1 0x9276)) = box17503_10_gram523_run32 := by decide +kernel

private theorem box17503_10_gram523_run : box17503_10_gram522_left.bind (run row17503Orientation.signs 33 0x9276978592857285957475a174a154a19781748184a08270723075a871a851a8a187a08791837083817387a1a871873171a887a575a151a7518375a853a887a3a381) = box17503_10_gram523_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x9276978592857285957475a174a154a19781748184a08270723075a871a851a8a187a08791837083817387a1a871873171a887a575a151a7518375a853a887a3a381 box17503_10_gram523_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x9276978592857285957475a174a154a19781748184a08270723075a871a851a8a187a08791837083817387a1a871873171a8 box17503_10_gram523_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x9276978592857285957475a174a154a19781748184a08270723075a871a851a8a187 box17503_10_gram523_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x9276978592857285957475a174a154a19781 box17503_10_gram523_run24_eq (box17503_10_gram523_run32_eq))))

def box17503_10_gram523 : Tree 11 := .close 33 0x9276978592857285957475a174a154a19781748184a08270723075a871a851a8a187a08791837083817387a1a871873171a887a575a151a7518375a853a887a3a381
private theorem box17503_10_gram523_checked : box17503_10_gram523.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram522_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram523_run (by decide +kernel)

private def box17503_10_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram522_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_10_gram524_run0 : Option (Grid 11) := box17503_10_gram524_run0Rows.map Grid.ofRows
private theorem box17503_10_gram524_run0_eq : (box17503_10_gram522_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_10_gram524_run0 := by decide +kernel

private theorem box17503_10_gram524_run : box17503_10_gram522_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_10_gram524_run0 :=
  box17503_10_gram524_run0_eq

def box17503_10_gram524 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_10_gram524_checked : box17503_10_gram524.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram522_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram524_run (by decide +kernel)

def box17503_10_gram522 : Tree 11 := .split 1 0x51a8 8 10 (-23591716447108) box17503_10_gram523 box17503_10_gram524
private theorem box17503_10_gram522_checked : box17503_10_gram522.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram521_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram522_run box17503_10_gram522_left_eq box17503_10_gram522_right_eq box17503_10_gram523_checked box17503_10_gram524_checked

private theorem box17503_10_gram525_run : box17503_10_gram521_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram521_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram521_right

private def box17503_10_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram521_right 0 0 8 10 (-23591716447108) false).map Grid.toRows)
private def box17503_10_gram525_left : Option (Grid 11) := box17503_10_gram525_leftRows.map Grid.ofRows
private theorem box17503_10_gram525_left_eq : splitChild? row17503Orientation.signs box17503_10_gram521_right 0 0 8 10 (-23591716447108) false = box17503_10_gram525_left := by decide +kernel

private def box17503_10_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram521_right 0 0 8 10 (-23591716447108) true).map Grid.toRows)
private def box17503_10_gram525_right : Option (Grid 11) := box17503_10_gram525_rightRows.map Grid.ofRows
private theorem box17503_10_gram525_right_eq : splitChild? row17503Orientation.signs box17503_10_gram521_right 0 0 8 10 (-23591716447108) true = box17503_10_gram525_right := by decide +kernel

private theorem box17503_10_gram526_run : box17503_10_gram525_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram525_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram525_left

private def box17503_10_gram526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram525_left 0 0 1 8 (174642295447019) false).map Grid.toRows)
private def box17503_10_gram526_left : Option (Grid 11) := box17503_10_gram526_leftRows.map Grid.ofRows
private theorem box17503_10_gram526_left_eq : splitChild? row17503Orientation.signs box17503_10_gram525_left 0 0 1 8 (174642295447019) false = box17503_10_gram526_left := by decide +kernel

private def box17503_10_gram526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram525_left 0 0 1 8 (174642295447019) true).map Grid.toRows)
private def box17503_10_gram526_right : Option (Grid 11) := box17503_10_gram526_rightRows.map Grid.ofRows
private theorem box17503_10_gram526_right_eq : splitChild? row17503Orientation.signs box17503_10_gram525_left 0 0 1 8 (174642295447019) true = box17503_10_gram526_right := by decide +kernel

private def box17503_10_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram526_left.bind (run row17503Orientation.signs 8 0x512021a950a85187a0879276a28572859184a97475a184a174a197817481a081a87180318270723075a871a851a884a781a7a1879183718351837083817387a1938153a871a887a39183a083a3818031))).map Grid.toRows)
private def box17503_10_gram527_run0 : Option (Grid 11) := box17503_10_gram527_run0Rows.map Grid.ofRows
private theorem box17503_10_gram527_run0_eq : (box17503_10_gram526_left.bind (run row17503Orientation.signs 8 0x512021a950a85187a0879276a28572859184a97475a184a174a197817481a081a87180318270723075a871a851a884a781a7a1879183718351837083817387a1938153a871a887a39183a083a3818031)) = box17503_10_gram527_run0 := by decide +kernel

private def box17503_10_gram527_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram527_run0.bind (run row17503Orientation.signs 8 0x512021a950a85187a0879276a28572859184a97475a184a174a197817481a081a87180318270723075a871a851a884a781a7a1879183718351837083817387a1))).map Grid.toRows)
private def box17503_10_gram527_run8 : Option (Grid 11) := box17503_10_gram527_run8Rows.map Grid.ofRows
private theorem box17503_10_gram527_run8_eq : (box17503_10_gram527_run0.bind (run row17503Orientation.signs 8 0x512021a950a85187a0879276a28572859184a97475a184a174a197817481a081a87180318270723075a871a851a884a781a7a1879183718351837083817387a1)) = box17503_10_gram527_run8 := by decide +kernel

private def box17503_10_gram527_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram527_run8.bind (run row17503Orientation.signs 8 0x512021a950a85187a0879276a28572859184a97475a184a174a197817481a081a87180318270723075a871a851a884a7))).map Grid.toRows)
private def box17503_10_gram527_run16 : Option (Grid 11) := box17503_10_gram527_run16Rows.map Grid.ofRows
private theorem box17503_10_gram527_run16_eq : (box17503_10_gram527_run8.bind (run row17503Orientation.signs 8 0x512021a950a85187a0879276a28572859184a97475a184a174a197817481a081a87180318270723075a871a851a884a7)) = box17503_10_gram527_run16 := by decide +kernel

private def box17503_10_gram527_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram527_run16.bind (run row17503Orientation.signs 8 0x512021a950a85187a0879276a28572859184a97475a184a174a197817481a081))).map Grid.toRows)
private def box17503_10_gram527_run24 : Option (Grid 11) := box17503_10_gram527_run24Rows.map Grid.ofRows
private theorem box17503_10_gram527_run24_eq : (box17503_10_gram527_run16.bind (run row17503Orientation.signs 8 0x512021a950a85187a0879276a28572859184a97475a184a174a197817481a081)) = box17503_10_gram527_run24 := by decide +kernel

private def box17503_10_gram527_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram527_run24.bind (run row17503Orientation.signs 8 0x512021a950a85187a0879276a2857285))).map Grid.toRows)
private def box17503_10_gram527_run32 : Option (Grid 11) := box17503_10_gram527_run32Rows.map Grid.ofRows
private theorem box17503_10_gram527_run32_eq : (box17503_10_gram527_run24.bind (run row17503Orientation.signs 8 0x512021a950a85187a0879276a2857285)) = box17503_10_gram527_run32 := by decide +kernel

private theorem box17503_10_gram527_run : box17503_10_gram526_left.bind (run row17503Orientation.signs 40 0x512021a950a85187a0879276a28572859184a97475a184a174a197817481a081a87180318270723075a871a851a884a781a7a1879183718351837083817387a1938153a871a887a39183a083a3818031) = box17503_10_gram527_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x512021a950a85187a0879276a28572859184a97475a184a174a197817481a081a87180318270723075a871a851a884a781a7a1879183718351837083817387a1938153a871a887a39183a083a3818031 box17503_10_gram527_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x512021a950a85187a0879276a28572859184a97475a184a174a197817481a081a87180318270723075a871a851a884a781a7a1879183718351837083817387a1 box17503_10_gram527_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x512021a950a85187a0879276a28572859184a97475a184a174a197817481a081a87180318270723075a871a851a884a7 box17503_10_gram527_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x512021a950a85187a0879276a28572859184a97475a184a174a197817481a081 box17503_10_gram527_run24_eq (box17503_10_gram527_run32_eq))))

def box17503_10_gram527 : Tree 11 := .close 40 0x512021a950a85187a0879276a28572859184a97475a184a174a197817481a081a87180318270723075a871a851a884a781a7a1879183718351837083817387a1938153a871a887a39183a083a3818031
private theorem box17503_10_gram527_checked : box17503_10_gram527.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram526_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram527_run (by decide +kernel)

private def box17503_10_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram526_right.bind (run row17503Orientation.signs 6 0x518353a8a083a38184318031))).map Grid.toRows)
private def box17503_10_gram528_run0 : Option (Grid 11) := box17503_10_gram528_run0Rows.map Grid.ofRows
private theorem box17503_10_gram528_run0_eq : (box17503_10_gram526_right.bind (run row17503Orientation.signs 6 0x518353a8a083a38184318031)) = box17503_10_gram528_run0 := by decide +kernel

private theorem box17503_10_gram528_run : box17503_10_gram526_right.bind (run row17503Orientation.signs 6 0x518353a8a083a38184318031) = box17503_10_gram528_run0 :=
  box17503_10_gram528_run0_eq

private def box17503_10_gram528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram528_run0 0 0 1 10 (86218335450390) false).map Grid.toRows)
private def box17503_10_gram528_left : Option (Grid 11) := box17503_10_gram528_leftRows.map Grid.ofRows
private theorem box17503_10_gram528_left_eq : splitChild? row17503Orientation.signs box17503_10_gram528_run0 0 0 1 10 (86218335450390) false = box17503_10_gram528_left := by decide +kernel

private def box17503_10_gram528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram528_run0 0 0 1 10 (86218335450390) true).map Grid.toRows)
private def box17503_10_gram528_right : Option (Grid 11) := box17503_10_gram528_rightRows.map Grid.ofRows
private theorem box17503_10_gram528_right_eq : splitChild? row17503Orientation.signs box17503_10_gram528_run0 0 0 1 10 (86218335450390) true = box17503_10_gram528_right := by decide +kernel

private def box17503_10_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram528_left.bind (run row17503Orientation.signs 8 0x90529542904295a154a192a142a140a1a251a92142a0958021305120a210321021a990a85187508792767285a974918397a175a19381a251703182a021a05187a0879184a9749183a08375a197819381a371a25184a751a75187918375a174a17481938175a871a851a851879183708387a175a19381904151a8918487a3918384a140a1a381a081))).map Grid.toRows)
private def box17503_10_gram529_run0 : Option (Grid 11) := box17503_10_gram529_run0Rows.map Grid.ofRows
private theorem box17503_10_gram529_run0_eq : (box17503_10_gram528_left.bind (run row17503Orientation.signs 8 0x90529542904295a154a192a142a140a1a251a92142a0958021305120a210321021a990a85187508792767285a974918397a175a19381a251703182a021a05187a0879184a9749183a08375a197819381a371a25184a751a75187918375a174a17481938175a871a851a851879183708387a175a19381904151a8918487a3918384a140a1a381a081)) = box17503_10_gram529_run0 := by decide +kernel

private def box17503_10_gram529_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram529_run0.bind (run row17503Orientation.signs 8 0x90529542904295a154a192a142a140a1a251a92142a0958021305120a210321021a990a85187508792767285a974918397a175a19381a251703182a021a05187a0879184a9749183a08375a197819381a371a25184a751a75187918375a174a17481938175a871a851a851879183708387a175a193819041))).map Grid.toRows)
private def box17503_10_gram529_run8 : Option (Grid 11) := box17503_10_gram529_run8Rows.map Grid.ofRows
private theorem box17503_10_gram529_run8_eq : (box17503_10_gram529_run0.bind (run row17503Orientation.signs 8 0x90529542904295a154a192a142a140a1a251a92142a0958021305120a210321021a990a85187508792767285a974918397a175a19381a251703182a021a05187a0879184a9749183a08375a197819381a371a25184a751a75187918375a174a17481938175a871a851a851879183708387a175a193819041)) = box17503_10_gram529_run8 := by decide +kernel

private def box17503_10_gram529_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram529_run8.bind (run row17503Orientation.signs 8 0x90529542904295a154a192a142a140a1a251a92142a0958021305120a210321021a990a85187508792767285a974918397a175a19381a251703182a021a05187a0879184a9749183a08375a197819381a371a25184a751a75187918375a174a17481938175a871a8))).map Grid.toRows)
private def box17503_10_gram529_run16 : Option (Grid 11) := box17503_10_gram529_run16Rows.map Grid.ofRows
private theorem box17503_10_gram529_run16_eq : (box17503_10_gram529_run8.bind (run row17503Orientation.signs 8 0x90529542904295a154a192a142a140a1a251a92142a0958021305120a210321021a990a85187508792767285a974918397a175a19381a251703182a021a05187a0879184a9749183a08375a197819381a371a25184a751a75187918375a174a17481938175a871a8)) = box17503_10_gram529_run16 := by decide +kernel

private def box17503_10_gram529_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram529_run16.bind (run row17503Orientation.signs 8 0x90529542904295a154a192a142a140a1a251a92142a0958021305120a210321021a990a85187508792767285a974918397a175a19381a251703182a021a05187a0879184a9749183a08375a197819381a371a25184a751a7))).map Grid.toRows)
private def box17503_10_gram529_run24 : Option (Grid 11) := box17503_10_gram529_run24Rows.map Grid.ofRows
private theorem box17503_10_gram529_run24_eq : (box17503_10_gram529_run16.bind (run row17503Orientation.signs 8 0x90529542904295a154a192a142a140a1a251a92142a0958021305120a210321021a990a85187508792767285a974918397a175a19381a251703182a021a05187a0879184a9749183a08375a197819381a371a25184a751a7)) = box17503_10_gram529_run24 := by decide +kernel

private def box17503_10_gram529_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram529_run24.bind (run row17503Orientation.signs 8 0x90529542904295a154a192a142a140a1a251a92142a0958021305120a210321021a990a85187508792767285a974918397a175a19381a251703182a021a05187a0879184a9749183))).map Grid.toRows)
private def box17503_10_gram529_run32 : Option (Grid 11) := box17503_10_gram529_run32Rows.map Grid.ofRows
private theorem box17503_10_gram529_run32_eq : (box17503_10_gram529_run24.bind (run row17503Orientation.signs 8 0x90529542904295a154a192a142a140a1a251a92142a0958021305120a210321021a990a85187508792767285a974918397a175a19381a251703182a021a05187a0879184a9749183)) = box17503_10_gram529_run32 := by decide +kernel

private def box17503_10_gram529_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram529_run32.bind (run row17503Orientation.signs 8 0x90529542904295a154a192a142a140a1a251a92142a0958021305120a210321021a990a85187508792767285a974918397a175a19381a251))).map Grid.toRows)
private def box17503_10_gram529_run40 : Option (Grid 11) := box17503_10_gram529_run40Rows.map Grid.ofRows
private theorem box17503_10_gram529_run40_eq : (box17503_10_gram529_run32.bind (run row17503Orientation.signs 8 0x90529542904295a154a192a142a140a1a251a92142a0958021305120a210321021a990a85187508792767285a974918397a175a19381a251)) = box17503_10_gram529_run40 := by decide +kernel

private def box17503_10_gram529_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram529_run40.bind (run row17503Orientation.signs 8 0x90529542904295a154a192a142a140a1a251a92142a0958021305120a210321021a990a851875087))).map Grid.toRows)
private def box17503_10_gram529_run48 : Option (Grid 11) := box17503_10_gram529_run48Rows.map Grid.ofRows
private theorem box17503_10_gram529_run48_eq : (box17503_10_gram529_run40.bind (run row17503Orientation.signs 8 0x90529542904295a154a192a142a140a1a251a92142a0958021305120a210321021a990a851875087)) = box17503_10_gram529_run48 := by decide +kernel

private def box17503_10_gram529_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram529_run48.bind (run row17503Orientation.signs 8 0x90529542904295a154a192a142a140a1a251a92142a09580))).map Grid.toRows)
private def box17503_10_gram529_run56 : Option (Grid 11) := box17503_10_gram529_run56Rows.map Grid.ofRows
private theorem box17503_10_gram529_run56_eq : (box17503_10_gram529_run48.bind (run row17503Orientation.signs 8 0x90529542904295a154a192a142a140a1a251a92142a09580)) = box17503_10_gram529_run56 := by decide +kernel

private def box17503_10_gram529_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram529_run56.bind (run row17503Orientation.signs 4 0x90529542904295a1))).map Grid.toRows)
private def box17503_10_gram529_run64 : Option (Grid 11) := box17503_10_gram529_run64Rows.map Grid.ofRows
private theorem box17503_10_gram529_run64_eq : (box17503_10_gram529_run56.bind (run row17503Orientation.signs 4 0x90529542904295a1)) = box17503_10_gram529_run64 := by decide +kernel

private theorem box17503_10_gram529_run : box17503_10_gram528_left.bind (run row17503Orientation.signs 68 0x90529542904295a154a192a142a140a1a251a92142a0958021305120a210321021a990a85187508792767285a974918397a175a19381a251703182a021a05187a0879184a9749183a08375a197819381a371a25184a751a75187918375a174a17481938175a871a851a851879183708387a175a19381904151a8918487a3918384a140a1a381a081) = box17503_10_gram529_run64 :=
  run_from_eq row17503Orientation.signs 8 60 0x90529542904295a154a192a142a140a1a251a92142a0958021305120a210321021a990a85187508792767285a974918397a175a19381a251703182a021a05187a0879184a9749183a08375a197819381a371a25184a751a75187918375a174a17481938175a871a851a851879183708387a175a19381904151a8918487a3918384a140a1a381a081 box17503_10_gram529_run0_eq (run_from_eq row17503Orientation.signs 8 52 0x90529542904295a154a192a142a140a1a251a92142a0958021305120a210321021a990a85187508792767285a974918397a175a19381a251703182a021a05187a0879184a9749183a08375a197819381a371a25184a751a75187918375a174a17481938175a871a851a851879183708387a175a193819041 box17503_10_gram529_run8_eq (run_from_eq row17503Orientation.signs 8 44 0x90529542904295a154a192a142a140a1a251a92142a0958021305120a210321021a990a85187508792767285a974918397a175a19381a251703182a021a05187a0879184a9749183a08375a197819381a371a25184a751a75187918375a174a17481938175a871a8 box17503_10_gram529_run16_eq (run_from_eq row17503Orientation.signs 8 36 0x90529542904295a154a192a142a140a1a251a92142a0958021305120a210321021a990a85187508792767285a974918397a175a19381a251703182a021a05187a0879184a9749183a08375a197819381a371a25184a751a7 box17503_10_gram529_run24_eq (run_from_eq row17503Orientation.signs 8 28 0x90529542904295a154a192a142a140a1a251a92142a0958021305120a210321021a990a85187508792767285a974918397a175a19381a251703182a021a05187a0879184a9749183 box17503_10_gram529_run32_eq (run_from_eq row17503Orientation.signs 8 20 0x90529542904295a154a192a142a140a1a251a92142a0958021305120a210321021a990a85187508792767285a974918397a175a19381a251 box17503_10_gram529_run40_eq (run_from_eq row17503Orientation.signs 8 12 0x90529542904295a154a192a142a140a1a251a92142a0958021305120a210321021a990a851875087 box17503_10_gram529_run48_eq (run_from_eq row17503Orientation.signs 8 4 0x90529542904295a154a192a142a140a1a251a92142a09580 box17503_10_gram529_run56_eq (box17503_10_gram529_run64_eq))))))))

def box17503_10_gram529 : Tree 11 := .close 68 0x90529542904295a154a192a142a140a1a251a92142a0958021305120a210321021a990a85187508792767285a974918397a175a19381a251703182a021a05187a0879184a9749183a08375a197819381a371a25184a751a75187918375a174a17481938175a871a851a851879183708387a175a19381904151a8918487a3918384a140a1a381a081
private theorem box17503_10_gram529_checked : box17503_10_gram529.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram528_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram529_run (by decide +kernel)

private def box17503_10_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram528_right.bind (run row17503Orientation.signs 7 0x918351a4918487a384a1a381a371))).map Grid.toRows)
private def box17503_10_gram530_run0 : Option (Grid 11) := box17503_10_gram530_run0Rows.map Grid.ofRows
private theorem box17503_10_gram530_run0_eq : (box17503_10_gram528_right.bind (run row17503Orientation.signs 7 0x918351a4918487a384a1a381a371)) = box17503_10_gram530_run0 := by decide +kernel

private theorem box17503_10_gram530_run : box17503_10_gram528_right.bind (run row17503Orientation.signs 7 0x918351a4918487a384a1a381a371) = box17503_10_gram530_run0 :=
  box17503_10_gram530_run0_eq

private def box17503_10_gram530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram530_run0 0 0 8 10 (-36117040247765) false).map Grid.toRows)
private def box17503_10_gram530_left : Option (Grid 11) := box17503_10_gram530_leftRows.map Grid.ofRows
private theorem box17503_10_gram530_left_eq : splitChild? row17503Orientation.signs box17503_10_gram530_run0 0 0 8 10 (-36117040247765) false = box17503_10_gram530_left := by decide +kernel

private def box17503_10_gram530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram530_run0 0 0 8 10 (-36117040247765) true).map Grid.toRows)
private def box17503_10_gram530_right : Option (Grid 11) := box17503_10_gram530_rightRows.map Grid.ofRows
private theorem box17503_10_gram530_right_eq : splitChild? row17503Orientation.signs box17503_10_gram530_run0 0 0 8 10 (-36117040247765) true = box17503_10_gram530_right := by decide +kernel

private def box17503_10_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram530_left.bind (run row17503Orientation.signs 8 0x91839381a08775a151a89183708387a19381))).map Grid.toRows)
private def box17503_10_gram531_run0 : Option (Grid 11) := box17503_10_gram531_run0Rows.map Grid.ofRows
private theorem box17503_10_gram531_run0_eq : (box17503_10_gram530_left.bind (run row17503Orientation.signs 8 0x91839381a08775a151a89183708387a19381)) = box17503_10_gram531_run0 := by decide +kernel

private def box17503_10_gram531_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram531_run0.bind (run row17503Orientation.signs 1 0x9183))).map Grid.toRows)
private def box17503_10_gram531_run8 : Option (Grid 11) := box17503_10_gram531_run8Rows.map Grid.ofRows
private theorem box17503_10_gram531_run8_eq : (box17503_10_gram531_run0.bind (run row17503Orientation.signs 1 0x9183)) = box17503_10_gram531_run8 := by decide +kernel

private theorem box17503_10_gram531_run : box17503_10_gram530_left.bind (run row17503Orientation.signs 9 0x91839381a08775a151a89183708387a19381) = box17503_10_gram531_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x91839381a08775a151a89183708387a19381 box17503_10_gram531_run0_eq (box17503_10_gram531_run8_eq)

private def box17503_10_gram531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram531_run8 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram531_left : Option (Grid 11) := box17503_10_gram531_leftRows.map Grid.ofRows
private theorem box17503_10_gram531_left_eq : splitChild? row17503Orientation.signs box17503_10_gram531_run8 0 0 1 8 (186794272551659) false = box17503_10_gram531_left := by decide +kernel

private def box17503_10_gram531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram531_run8 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram531_right : Option (Grid 11) := box17503_10_gram531_rightRows.map Grid.ofRows
private theorem box17503_10_gram531_right_eq : splitChild? row17503Orientation.signs box17503_10_gram531_run8 0 0 1 8 (186794272551659) true = box17503_10_gram531_right := by decide +kernel

private def box17503_10_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram531_left.bind (run row17503Orientation.signs 8 0x927692a19781a2517251a941215071a851a850a89184918387a184a19381a0818031))).map Grid.toRows)
private def box17503_10_gram532_run0 : Option (Grid 11) := box17503_10_gram532_run0Rows.map Grid.ofRows
private theorem box17503_10_gram532_run0_eq : (box17503_10_gram531_left.bind (run row17503Orientation.signs 8 0x927692a19781a2517251a941215071a851a850a89184918387a184a19381a0818031)) = box17503_10_gram532_run0 := by decide +kernel

private def box17503_10_gram532_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram532_run0.bind (run row17503Orientation.signs 8 0x927692a19781a2517251a941215071a851a8))).map Grid.toRows)
private def box17503_10_gram532_run8 : Option (Grid 11) := box17503_10_gram532_run8Rows.map Grid.ofRows
private theorem box17503_10_gram532_run8_eq : (box17503_10_gram532_run0.bind (run row17503Orientation.signs 8 0x927692a19781a2517251a941215071a851a8)) = box17503_10_gram532_run8 := by decide +kernel

private def box17503_10_gram532_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram532_run8.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_10_gram532_run16 : Option (Grid 11) := box17503_10_gram532_run16Rows.map Grid.ofRows
private theorem box17503_10_gram532_run16_eq : (box17503_10_gram532_run8.bind (run row17503Orientation.signs 1 0x9276)) = box17503_10_gram532_run16 := by decide +kernel

private theorem box17503_10_gram532_run : box17503_10_gram531_left.bind (run row17503Orientation.signs 17 0x927692a19781a2517251a941215071a851a850a89184918387a184a19381a0818031) = box17503_10_gram532_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x927692a19781a2517251a941215071a851a850a89184918387a184a19381a0818031 box17503_10_gram532_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x927692a19781a2517251a941215071a851a8 box17503_10_gram532_run8_eq (box17503_10_gram532_run16_eq))

def box17503_10_gram532 : Tree 11 := .close 17 0x927692a19781a2517251a941215071a851a850a89184918387a184a19381a0818031
private theorem box17503_10_gram532_checked : box17503_10_gram532.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram531_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram532_run (by decide +kernel)

private def box17503_10_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram531_right.bind (run row17503Orientation.signs 8 0x7192976297a192a1a291a2517251a941a9212130321021a972969276918397a175a192a197819381a2517251a941215071a851a850a89184918384a19381a0818031))).map Grid.toRows)
private def box17503_10_gram533_run0 : Option (Grid 11) := box17503_10_gram533_run0Rows.map Grid.ofRows
private theorem box17503_10_gram533_run0_eq : (box17503_10_gram531_right.bind (run row17503Orientation.signs 8 0x7192976297a192a1a291a2517251a941a9212130321021a972969276918397a175a192a197819381a2517251a941215071a851a850a89184918384a19381a0818031)) = box17503_10_gram533_run0 := by decide +kernel

private def box17503_10_gram533_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram533_run0.bind (run row17503Orientation.signs 8 0x7192976297a192a1a291a2517251a941a9212130321021a972969276918397a175a192a197819381a2517251a941215071a8))).map Grid.toRows)
private def box17503_10_gram533_run8 : Option (Grid 11) := box17503_10_gram533_run8Rows.map Grid.ofRows
private theorem box17503_10_gram533_run8_eq : (box17503_10_gram533_run0.bind (run row17503Orientation.signs 8 0x7192976297a192a1a291a2517251a941a9212130321021a972969276918397a175a192a197819381a2517251a941215071a8)) = box17503_10_gram533_run8 := by decide +kernel

private def box17503_10_gram533_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram533_run8.bind (run row17503Orientation.signs 8 0x7192976297a192a1a291a2517251a941a9212130321021a972969276918397a175a1))).map Grid.toRows)
private def box17503_10_gram533_run16 : Option (Grid 11) := box17503_10_gram533_run16Rows.map Grid.ofRows
private theorem box17503_10_gram533_run16_eq : (box17503_10_gram533_run8.bind (run row17503Orientation.signs 8 0x7192976297a192a1a291a2517251a941a9212130321021a972969276918397a175a1)) = box17503_10_gram533_run16 := by decide +kernel

private def box17503_10_gram533_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram533_run16.bind (run row17503Orientation.signs 8 0x7192976297a192a1a291a2517251a941a921))).map Grid.toRows)
private def box17503_10_gram533_run24 : Option (Grid 11) := box17503_10_gram533_run24Rows.map Grid.ofRows
private theorem box17503_10_gram533_run24_eq : (box17503_10_gram533_run16.bind (run row17503Orientation.signs 8 0x7192976297a192a1a291a2517251a941a921)) = box17503_10_gram533_run24 := by decide +kernel

private def box17503_10_gram533_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram533_run24.bind (run row17503Orientation.signs 1 0x7192))).map Grid.toRows)
private def box17503_10_gram533_run32 : Option (Grid 11) := box17503_10_gram533_run32Rows.map Grid.ofRows
private theorem box17503_10_gram533_run32_eq : (box17503_10_gram533_run24.bind (run row17503Orientation.signs 1 0x7192)) = box17503_10_gram533_run32 := by decide +kernel

private theorem box17503_10_gram533_run : box17503_10_gram531_right.bind (run row17503Orientation.signs 33 0x7192976297a192a1a291a2517251a941a9212130321021a972969276918397a175a192a197819381a2517251a941215071a851a850a89184918384a19381a0818031) = box17503_10_gram533_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x7192976297a192a1a291a2517251a941a9212130321021a972969276918397a175a192a197819381a2517251a941215071a851a850a89184918384a19381a0818031 box17503_10_gram533_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x7192976297a192a1a291a2517251a941a9212130321021a972969276918397a175a192a197819381a2517251a941215071a8 box17503_10_gram533_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x7192976297a192a1a291a2517251a941a9212130321021a972969276918397a175a1 box17503_10_gram533_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x7192976297a192a1a291a2517251a941a921 box17503_10_gram533_run24_eq (box17503_10_gram533_run32_eq))))

def box17503_10_gram533 : Tree 11 := .close 33 0x7192976297a192a1a291a2517251a941a9212130321021a972969276918397a175a192a197819381a2517251a941215071a851a850a89184918384a19381a0818031
private theorem box17503_10_gram533_checked : box17503_10_gram533.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram531_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram533_run (by decide +kernel)

def box17503_10_gram531 : Tree 11 := .split 9 0x91839381a08775a151a89183708387a19381 1 8 (186794272551659) box17503_10_gram532 box17503_10_gram533
private theorem box17503_10_gram531_checked : box17503_10_gram531.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram530_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram531_run box17503_10_gram531_left_eq box17503_10_gram531_right_eq box17503_10_gram532_checked box17503_10_gram533_checked

private def box17503_10_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram530_right.bind (run row17503Orientation.signs 8 0xa192913292a121a0a290a940a920321021a99276a2857285905292a182a021a09276a2857285978182a0958090a8a285a97491839781938182a0a285918340a1938182a050a8a087918374a19381703171a8708387a175a17451a251903154a851a8918487a3918384a19381))).map Grid.toRows)
private def box17503_10_gram534_run0 : Option (Grid 11) := box17503_10_gram534_run0Rows.map Grid.ofRows
private theorem box17503_10_gram534_run0_eq : (box17503_10_gram530_right.bind (run row17503Orientation.signs 8 0xa192913292a121a0a290a940a920321021a99276a2857285905292a182a021a09276a2857285978182a0958090a8a285a97491839781938182a0a285918340a1938182a050a8a087918374a19381703171a8708387a175a17451a251903154a851a8918487a3918384a19381)) = box17503_10_gram534_run0 := by decide +kernel

private def box17503_10_gram534_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram534_run0.bind (run row17503Orientation.signs 8 0xa192913292a121a0a290a940a920321021a99276a2857285905292a182a021a09276a2857285978182a0958090a8a285a97491839781938182a0a285918340a1938182a050a8a087918374a19381703171a8708387a175a17451a251))).map Grid.toRows)
private def box17503_10_gram534_run8 : Option (Grid 11) := box17503_10_gram534_run8Rows.map Grid.ofRows
private theorem box17503_10_gram534_run8_eq : (box17503_10_gram534_run0.bind (run row17503Orientation.signs 8 0xa192913292a121a0a290a940a920321021a99276a2857285905292a182a021a09276a2857285978182a0958090a8a285a97491839781938182a0a285918340a1938182a050a8a087918374a19381703171a8708387a175a17451a251)) = box17503_10_gram534_run8 := by decide +kernel

private def box17503_10_gram534_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram534_run8.bind (run row17503Orientation.signs 8 0xa192913292a121a0a290a940a920321021a99276a2857285905292a182a021a09276a2857285978182a0958090a8a285a97491839781938182a0a285918340a1938182a050a8a087918374a1))).map Grid.toRows)
private def box17503_10_gram534_run16 : Option (Grid 11) := box17503_10_gram534_run16Rows.map Grid.ofRows
private theorem box17503_10_gram534_run16_eq : (box17503_10_gram534_run8.bind (run row17503Orientation.signs 8 0xa192913292a121a0a290a940a920321021a99276a2857285905292a182a021a09276a2857285978182a0958090a8a285a97491839781938182a0a285918340a1938182a050a8a087918374a1)) = box17503_10_gram534_run16 := by decide +kernel

private def box17503_10_gram534_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram534_run16.bind (run row17503Orientation.signs 8 0xa192913292a121a0a290a940a920321021a99276a2857285905292a182a021a09276a2857285978182a0958090a8a285a97491839781938182a0a285))).map Grid.toRows)
private def box17503_10_gram534_run24 : Option (Grid 11) := box17503_10_gram534_run24Rows.map Grid.ofRows
private theorem box17503_10_gram534_run24_eq : (box17503_10_gram534_run16.bind (run row17503Orientation.signs 8 0xa192913292a121a0a290a940a920321021a99276a2857285905292a182a021a09276a2857285978182a0958090a8a285a97491839781938182a0a285)) = box17503_10_gram534_run24 := by decide +kernel

private def box17503_10_gram534_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram534_run24.bind (run row17503Orientation.signs 8 0xa192913292a121a0a290a940a920321021a99276a2857285905292a182a021a09276a2857285978182a09580))).map Grid.toRows)
private def box17503_10_gram534_run32 : Option (Grid 11) := box17503_10_gram534_run32Rows.map Grid.ofRows
private theorem box17503_10_gram534_run32_eq : (box17503_10_gram534_run24.bind (run row17503Orientation.signs 8 0xa192913292a121a0a290a940a920321021a99276a2857285905292a182a021a09276a2857285978182a09580)) = box17503_10_gram534_run32 := by decide +kernel

private def box17503_10_gram534_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram534_run32.bind (run row17503Orientation.signs 8 0xa192913292a121a0a290a940a920321021a99276a2857285905292a1))).map Grid.toRows)
private def box17503_10_gram534_run40 : Option (Grid 11) := box17503_10_gram534_run40Rows.map Grid.ofRows
private theorem box17503_10_gram534_run40_eq : (box17503_10_gram534_run32.bind (run row17503Orientation.signs 8 0xa192913292a121a0a290a940a920321021a99276a2857285905292a1)) = box17503_10_gram534_run40 := by decide +kernel

private def box17503_10_gram534_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram534_run40.bind (run row17503Orientation.signs 6 0xa192913292a121a0a290a940))).map Grid.toRows)
private def box17503_10_gram534_run48 : Option (Grid 11) := box17503_10_gram534_run48Rows.map Grid.ofRows
private theorem box17503_10_gram534_run48_eq : (box17503_10_gram534_run40.bind (run row17503Orientation.signs 6 0xa192913292a121a0a290a940)) = box17503_10_gram534_run48 := by decide +kernel

private theorem box17503_10_gram534_run : box17503_10_gram530_right.bind (run row17503Orientation.signs 54 0xa192913292a121a0a290a940a920321021a99276a2857285905292a182a021a09276a2857285978182a0958090a8a285a97491839781938182a0a285918340a1938182a050a8a087918374a19381703171a8708387a175a17451a251903154a851a8918487a3918384a19381) = box17503_10_gram534_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0xa192913292a121a0a290a940a920321021a99276a2857285905292a182a021a09276a2857285978182a0958090a8a285a97491839781938182a0a285918340a1938182a050a8a087918374a19381703171a8708387a175a17451a251903154a851a8918487a3918384a19381 box17503_10_gram534_run0_eq (run_from_eq row17503Orientation.signs 8 38 0xa192913292a121a0a290a940a920321021a99276a2857285905292a182a021a09276a2857285978182a0958090a8a285a97491839781938182a0a285918340a1938182a050a8a087918374a19381703171a8708387a175a17451a251 box17503_10_gram534_run8_eq (run_from_eq row17503Orientation.signs 8 30 0xa192913292a121a0a290a940a920321021a99276a2857285905292a182a021a09276a2857285978182a0958090a8a285a97491839781938182a0a285918340a1938182a050a8a087918374a1 box17503_10_gram534_run16_eq (run_from_eq row17503Orientation.signs 8 22 0xa192913292a121a0a290a940a920321021a99276a2857285905292a182a021a09276a2857285978182a0958090a8a285a97491839781938182a0a285 box17503_10_gram534_run24_eq (run_from_eq row17503Orientation.signs 8 14 0xa192913292a121a0a290a940a920321021a99276a2857285905292a182a021a09276a2857285978182a09580 box17503_10_gram534_run32_eq (run_from_eq row17503Orientation.signs 8 6 0xa192913292a121a0a290a940a920321021a99276a2857285905292a1 box17503_10_gram534_run40_eq (box17503_10_gram534_run48_eq))))))

def box17503_10_gram534 : Tree 11 := .close 54 0xa192913292a121a0a290a940a920321021a99276a2857285905292a182a021a09276a2857285978182a0958090a8a285a97491839781938182a0a285918340a1938182a050a8a087918374a19381703171a8708387a175a17451a251903154a851a8918487a3918384a19381
private theorem box17503_10_gram534_checked : box17503_10_gram534.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram530_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram534_run (by decide +kernel)

def box17503_10_gram530 : Tree 11 := .split 7 0x918351a4918487a384a1a381a371 8 10 (-36117040247765) box17503_10_gram531 box17503_10_gram534
private theorem box17503_10_gram530_checked : box17503_10_gram530.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram528_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram530_run box17503_10_gram530_left_eq box17503_10_gram530_right_eq box17503_10_gram531_checked box17503_10_gram534_checked

def box17503_10_gram528 : Tree 11 := .split 6 0x518353a8a083a38184318031 1 10 (86218335450390) box17503_10_gram529 box17503_10_gram530
private theorem box17503_10_gram528_checked : box17503_10_gram528.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram526_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram528_run box17503_10_gram528_left_eq box17503_10_gram528_right_eq box17503_10_gram529_checked box17503_10_gram530_checked

def box17503_10_gram526 : Tree 11 := .split 0 0x0 1 8 (174642295447019) box17503_10_gram527 box17503_10_gram528
private theorem box17503_10_gram526_checked : box17503_10_gram526.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram525_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram526_run box17503_10_gram526_left_eq box17503_10_gram526_right_eq box17503_10_gram527_checked box17503_10_gram528_checked

private def box17503_10_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram525_right.bind (run row17503Orientation.signs 8 0x934232914251932154a021a0a290928082707230213093a890a843a75187a0874296927690769184a97491835083607387a175a174a197819381a2518031703184a03270723053a871a851a8728590a49184918375a184a140a17481a871a371a071703184a075a871a881a7a3876387a1875187a0877083817387a187a575a151a7518375a853a887a3a381))).map Grid.toRows)
private def box17503_10_gram535_run0 : Option (Grid 11) := box17503_10_gram535_run0Rows.map Grid.ofRows
private theorem box17503_10_gram535_run0_eq : (box17503_10_gram525_right.bind (run row17503Orientation.signs 8 0x934232914251932154a021a0a290928082707230213093a890a843a75187a0874296927690769184a97491835083607387a175a174a197819381a2518031703184a03270723053a871a851a8728590a49184918375a184a140a17481a871a371a071703184a075a871a881a7a3876387a1875187a0877083817387a187a575a151a7518375a853a887a3a381)) = box17503_10_gram535_run0 := by decide +kernel

private def box17503_10_gram535_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram535_run0.bind (run row17503Orientation.signs 8 0x934232914251932154a021a0a290928082707230213093a890a843a75187a0874296927690769184a97491835083607387a175a174a197819381a2518031703184a03270723053a871a851a8728590a49184918375a184a140a17481a871a371a071703184a075a871a881a7a3876387a1875187a0877083817387a1))).map Grid.toRows)
private def box17503_10_gram535_run8 : Option (Grid 11) := box17503_10_gram535_run8Rows.map Grid.ofRows
private theorem box17503_10_gram535_run8_eq : (box17503_10_gram535_run0.bind (run row17503Orientation.signs 8 0x934232914251932154a021a0a290928082707230213093a890a843a75187a0874296927690769184a97491835083607387a175a174a197819381a2518031703184a03270723053a871a851a8728590a49184918375a184a140a17481a871a371a071703184a075a871a881a7a3876387a1875187a0877083817387a1)) = box17503_10_gram535_run8 := by decide +kernel

private def box17503_10_gram535_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram535_run8.bind (run row17503Orientation.signs 8 0x934232914251932154a021a0a290928082707230213093a890a843a75187a0874296927690769184a97491835083607387a175a174a197819381a2518031703184a03270723053a871a851a8728590a49184918375a184a140a17481a871a371a071703184a075a871a881a7))).map Grid.toRows)
private def box17503_10_gram535_run16 : Option (Grid 11) := box17503_10_gram535_run16Rows.map Grid.ofRows
private theorem box17503_10_gram535_run16_eq : (box17503_10_gram535_run8.bind (run row17503Orientation.signs 8 0x934232914251932154a021a0a290928082707230213093a890a843a75187a0874296927690769184a97491835083607387a175a174a197819381a2518031703184a03270723053a871a851a8728590a49184918375a184a140a17481a871a371a071703184a075a871a881a7)) = box17503_10_gram535_run16 := by decide +kernel

private def box17503_10_gram535_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram535_run16.bind (run row17503Orientation.signs 8 0x934232914251932154a021a0a290928082707230213093a890a843a75187a0874296927690769184a97491835083607387a175a174a197819381a2518031703184a03270723053a871a851a8728590a49184918375a184a140a17481))).map Grid.toRows)
private def box17503_10_gram535_run24 : Option (Grid 11) := box17503_10_gram535_run24Rows.map Grid.ofRows
private theorem box17503_10_gram535_run24_eq : (box17503_10_gram535_run16.bind (run row17503Orientation.signs 8 0x934232914251932154a021a0a290928082707230213093a890a843a75187a0874296927690769184a97491835083607387a175a174a197819381a2518031703184a03270723053a871a851a8728590a49184918375a184a140a17481)) = box17503_10_gram535_run24 := by decide +kernel

private def box17503_10_gram535_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram535_run24.bind (run row17503Orientation.signs 8 0x934232914251932154a021a0a290928082707230213093a890a843a75187a0874296927690769184a97491835083607387a175a174a197819381a2518031703184a03270723053a871a851a8))).map Grid.toRows)
private def box17503_10_gram535_run32 : Option (Grid 11) := box17503_10_gram535_run32Rows.map Grid.ofRows
private theorem box17503_10_gram535_run32_eq : (box17503_10_gram535_run24.bind (run row17503Orientation.signs 8 0x934232914251932154a021a0a290928082707230213093a890a843a75187a0874296927690769184a97491835083607387a175a174a197819381a2518031703184a03270723053a871a851a8)) = box17503_10_gram535_run32 := by decide +kernel

private def box17503_10_gram535_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram535_run32.bind (run row17503Orientation.signs 8 0x934232914251932154a021a0a290928082707230213093a890a843a75187a0874296927690769184a97491835083607387a175a174a197819381a251))).map Grid.toRows)
private def box17503_10_gram535_run40 : Option (Grid 11) := box17503_10_gram535_run40Rows.map Grid.ofRows
private theorem box17503_10_gram535_run40_eq : (box17503_10_gram535_run32.bind (run row17503Orientation.signs 8 0x934232914251932154a021a0a290928082707230213093a890a843a75187a0874296927690769184a97491835083607387a175a174a197819381a251)) = box17503_10_gram535_run40 := by decide +kernel

private def box17503_10_gram535_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram535_run40.bind (run row17503Orientation.signs 8 0x934232914251932154a021a0a290928082707230213093a890a843a75187a0874296927690769184a9749183))).map Grid.toRows)
private def box17503_10_gram535_run48 : Option (Grid 11) := box17503_10_gram535_run48Rows.map Grid.ofRows
private theorem box17503_10_gram535_run48_eq : (box17503_10_gram535_run40.bind (run row17503Orientation.signs 8 0x934232914251932154a021a0a290928082707230213093a890a843a75187a0874296927690769184a9749183)) = box17503_10_gram535_run48 := by decide +kernel

private def box17503_10_gram535_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram535_run48.bind (run row17503Orientation.signs 8 0x934232914251932154a021a0a290928082707230213093a890a843a7))).map Grid.toRows)
private def box17503_10_gram535_run56 : Option (Grid 11) := box17503_10_gram535_run56Rows.map Grid.ofRows
private theorem box17503_10_gram535_run56_eq : (box17503_10_gram535_run48.bind (run row17503Orientation.signs 8 0x934232914251932154a021a0a290928082707230213093a890a843a7)) = box17503_10_gram535_run56 := by decide +kernel

private def box17503_10_gram535_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram535_run56.bind (run row17503Orientation.signs 6 0x934232914251932154a021a0))).map Grid.toRows)
private def box17503_10_gram535_run64 : Option (Grid 11) := box17503_10_gram535_run64Rows.map Grid.ofRows
private theorem box17503_10_gram535_run64_eq : (box17503_10_gram535_run56.bind (run row17503Orientation.signs 6 0x934232914251932154a021a0)) = box17503_10_gram535_run64 := by decide +kernel

private theorem box17503_10_gram535_run : box17503_10_gram525_right.bind (run row17503Orientation.signs 70 0x934232914251932154a021a0a290928082707230213093a890a843a75187a0874296927690769184a97491835083607387a175a174a197819381a2518031703184a03270723053a871a851a8728590a49184918375a184a140a17481a871a371a071703184a075a871a881a7a3876387a1875187a0877083817387a187a575a151a7518375a853a887a3a381) = box17503_10_gram535_run64 :=
  run_from_eq row17503Orientation.signs 8 62 0x934232914251932154a021a0a290928082707230213093a890a843a75187a0874296927690769184a97491835083607387a175a174a197819381a2518031703184a03270723053a871a851a8728590a49184918375a184a140a17481a871a371a071703184a075a871a881a7a3876387a1875187a0877083817387a187a575a151a7518375a853a887a3a381 box17503_10_gram535_run0_eq (run_from_eq row17503Orientation.signs 8 54 0x934232914251932154a021a0a290928082707230213093a890a843a75187a0874296927690769184a97491835083607387a175a174a197819381a2518031703184a03270723053a871a851a8728590a49184918375a184a140a17481a871a371a071703184a075a871a881a7a3876387a1875187a0877083817387a1 box17503_10_gram535_run8_eq (run_from_eq row17503Orientation.signs 8 46 0x934232914251932154a021a0a290928082707230213093a890a843a75187a0874296927690769184a97491835083607387a175a174a197819381a2518031703184a03270723053a871a851a8728590a49184918375a184a140a17481a871a371a071703184a075a871a881a7 box17503_10_gram535_run16_eq (run_from_eq row17503Orientation.signs 8 38 0x934232914251932154a021a0a290928082707230213093a890a843a75187a0874296927690769184a97491835083607387a175a174a197819381a2518031703184a03270723053a871a851a8728590a49184918375a184a140a17481 box17503_10_gram535_run24_eq (run_from_eq row17503Orientation.signs 8 30 0x934232914251932154a021a0a290928082707230213093a890a843a75187a0874296927690769184a97491835083607387a175a174a197819381a2518031703184a03270723053a871a851a8 box17503_10_gram535_run32_eq (run_from_eq row17503Orientation.signs 8 22 0x934232914251932154a021a0a290928082707230213093a890a843a75187a0874296927690769184a97491835083607387a175a174a197819381a251 box17503_10_gram535_run40_eq (run_from_eq row17503Orientation.signs 8 14 0x934232914251932154a021a0a290928082707230213093a890a843a75187a0874296927690769184a9749183 box17503_10_gram535_run48_eq (run_from_eq row17503Orientation.signs 8 6 0x934232914251932154a021a0a290928082707230213093a890a843a7 box17503_10_gram535_run56_eq (box17503_10_gram535_run64_eq))))))))

def box17503_10_gram535 : Tree 11 := .close 70 0x934232914251932154a021a0a290928082707230213093a890a843a75187a0874296927690769184a97491835083607387a175a174a197819381a2518031703184a03270723053a871a851a8728590a49184918375a184a140a17481a871a371a071703184a075a871a881a7a3876387a1875187a0877083817387a187a575a151a7518375a853a887a3a381
private theorem box17503_10_gram535_checked : box17503_10_gram535.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram525_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram535_run (by decide +kernel)

def box17503_10_gram525 : Tree 11 := .split 0 0x0 8 10 (-23591716447108) box17503_10_gram526 box17503_10_gram535
private theorem box17503_10_gram525_checked : box17503_10_gram525.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram521_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram525_run box17503_10_gram525_left_eq box17503_10_gram525_right_eq box17503_10_gram526_checked box17503_10_gram535_checked

def box17503_10_gram521 : Tree 11 := .split 0 0x0 1 10 (73693011649733) box17503_10_gram522 box17503_10_gram525
private theorem box17503_10_gram521_checked : box17503_10_gram521.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram519_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram521_run box17503_10_gram521_left_eq box17503_10_gram521_right_eq box17503_10_gram522_checked box17503_10_gram525_checked

def box17503_10_gram519 : Tree 11 := .split 0 0x0 1 8 (150338341237739) box17503_10_gram520 box17503_10_gram521
theorem box17503_10_gram519_checked : box17503_10_gram519.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram441_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram519_run box17503_10_gram519_left_eq box17503_10_gram519_right_eq box17503_10_gram520_checked box17503_10_gram521_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
