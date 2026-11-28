module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box08.Bounds

/-! # Gram checks for row 36653 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_8_gram450_run : box36653_8_gram449_left.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram449_left :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram449_left

private def box36653_8_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram449_left 0 0 0 5 (172840822932959) false).map Grid.toRows)
private def box36653_8_gram450_left : Option (Grid 11) := box36653_8_gram450_leftRows.map Grid.ofRows
private theorem box36653_8_gram450_left_eq : splitChild? row36653Orientation.signs box36653_8_gram449_left 0 0 0 5 (172840822932959) false = box36653_8_gram450_left := by decide +kernel

private def box36653_8_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram449_left 0 0 0 5 (172840822932959) true).map Grid.toRows)
private def box36653_8_gram450_right : Option (Grid 11) := box36653_8_gram450_rightRows.map Grid.ofRows
private theorem box36653_8_gram450_right_eq : splitChild? row36653Orientation.signs box36653_8_gram449_left 0 0 0 5 (172840822932959) true = box36653_8_gram450_right := by decide +kernel

private def box36653_8_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram450_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_8_gram451_run0 : Option (Grid 11) := box36653_8_gram451_run0Rows.map Grid.ofRows
private theorem box36653_8_gram451_run0_eq : (box36653_8_gram450_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_8_gram451_run0 := by decide +kernel

private theorem box36653_8_gram451_run : box36653_8_gram450_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_8_gram451_run0 :=
  box36653_8_gram451_run0_eq

private def box36653_8_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram451_run0 0 0 0 8 (122349429750258) false).map Grid.toRows)
private def box36653_8_gram451_left : Option (Grid 11) := box36653_8_gram451_leftRows.map Grid.ofRows
private theorem box36653_8_gram451_left_eq : splitChild? row36653Orientation.signs box36653_8_gram451_run0 0 0 0 8 (122349429750258) false = box36653_8_gram451_left := by decide +kernel

private def box36653_8_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram451_run0 0 0 0 8 (122349429750258) true).map Grid.toRows)
private def box36653_8_gram451_right : Option (Grid 11) := box36653_8_gram451_rightRows.map Grid.ofRows
private theorem box36653_8_gram451_right_eq : splitChild? row36653Orientation.signs box36653_8_gram451_run0 0 0 0 8 (122349429750258) true = box36653_8_gram451_right := by decide +kernel

private theorem box36653_8_gram452_run : box36653_8_gram451_left.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram451_left :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram451_left

private def box36653_8_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram451_left 0 0 5 8 (-71858036567558) false).map Grid.toRows)
private def box36653_8_gram452_left : Option (Grid 11) := box36653_8_gram452_leftRows.map Grid.ofRows
private theorem box36653_8_gram452_left_eq : splitChild? row36653Orientation.signs box36653_8_gram451_left 0 0 5 8 (-71858036567558) false = box36653_8_gram452_left := by decide +kernel

private def box36653_8_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram451_left 0 0 5 8 (-71858036567558) true).map Grid.toRows)
private def box36653_8_gram452_right : Option (Grid 11) := box36653_8_gram452_rightRows.map Grid.ofRows
private theorem box36653_8_gram452_right_eq : splitChild? row36653Orientation.signs box36653_8_gram451_left 0 0 5 8 (-71858036567558) true = box36653_8_gram452_right := by decide +kernel

private def box36653_8_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram452_left.bind (run row36653Orientation.signs 2 0x42104051))).map Grid.toRows)
private def box36653_8_gram453_run0 : Option (Grid 11) := box36653_8_gram453_run0Rows.map Grid.ofRows
private theorem box36653_8_gram453_run0_eq : (box36653_8_gram452_left.bind (run row36653Orientation.signs 2 0x42104051)) = box36653_8_gram453_run0 := by decide +kernel

private theorem box36653_8_gram453_run : box36653_8_gram452_left.bind (run row36653Orientation.signs 2 0x42104051) = box36653_8_gram453_run0 :=
  box36653_8_gram453_run0_eq

private def box36653_8_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram453_run0 0 0 0 5 (160217974637284) false).map Grid.toRows)
private def box36653_8_gram453_left : Option (Grid 11) := box36653_8_gram453_leftRows.map Grid.ofRows
private theorem box36653_8_gram453_left_eq : splitChild? row36653Orientation.signs box36653_8_gram453_run0 0 0 0 5 (160217974637284) false = box36653_8_gram453_left := by decide +kernel

private def box36653_8_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram453_run0 0 0 0 5 (160217974637284) true).map Grid.toRows)
private def box36653_8_gram453_right : Option (Grid 11) := box36653_8_gram453_rightRows.map Grid.ofRows
private theorem box36653_8_gram453_right_eq : splitChild? row36653Orientation.signs box36653_8_gram453_run0 0 0 0 5 (160217974637284) true = box36653_8_gram453_right := by decide +kernel

private def box36653_8_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram453_left.bind (run row36653Orientation.signs 8 0x53a8a340a083a384a05243805310a285318082508150))).map Grid.toRows)
private def box36653_8_gram454_run0 : Option (Grid 11) := box36653_8_gram454_run0Rows.map Grid.ofRows
private theorem box36653_8_gram454_run0_eq : (box36653_8_gram453_left.bind (run row36653Orientation.signs 8 0x53a8a340a083a384a05243805310a285318082508150)) = box36653_8_gram454_run0 := by decide +kernel

private def box36653_8_gram454_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram454_run0.bind (run row36653Orientation.signs 3 0x53a8a340a083))).map Grid.toRows)
private def box36653_8_gram454_run8 : Option (Grid 11) := box36653_8_gram454_run8Rows.map Grid.ofRows
private theorem box36653_8_gram454_run8_eq : (box36653_8_gram454_run0.bind (run row36653Orientation.signs 3 0x53a8a340a083)) = box36653_8_gram454_run8 := by decide +kernel

private theorem box36653_8_gram454_run : box36653_8_gram453_left.bind (run row36653Orientation.signs 11 0x53a8a340a083a384a05243805310a285318082508150) = box36653_8_gram454_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x53a8a340a083a384a05243805310a285318082508150 box36653_8_gram454_run0_eq (box36653_8_gram454_run8_eq)

private def box36653_8_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram454_run8 0 0 0 8 (109726581454583) false).map Grid.toRows)
private def box36653_8_gram454_left : Option (Grid 11) := box36653_8_gram454_leftRows.map Grid.ofRows
private theorem box36653_8_gram454_left_eq : splitChild? row36653Orientation.signs box36653_8_gram454_run8 0 0 0 8 (109726581454583) false = box36653_8_gram454_left := by decide +kernel

private def box36653_8_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram454_run8 0 0 0 8 (109726581454583) true).map Grid.toRows)
private def box36653_8_gram454_right : Option (Grid 11) := box36653_8_gram454_rightRows.map Grid.ofRows
private theorem box36653_8_gram454_right_eq : splitChild? row36653Orientation.signs box36653_8_gram454_run8 0 0 0 8 (109726581454583) true = box36653_8_gram454_right := by decide +kernel

private def box36653_8_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram454_left.bind (run row36653Orientation.signs 7 0x83a5a385a3545431538031808150))).map Grid.toRows)
private def box36653_8_gram455_run0 : Option (Grid 11) := box36653_8_gram455_run0Rows.map Grid.ofRows
private theorem box36653_8_gram455_run0_eq : (box36653_8_gram454_left.bind (run row36653Orientation.signs 7 0x83a5a385a3545431538031808150)) = box36653_8_gram455_run0 := by decide +kernel

private theorem box36653_8_gram455_run : box36653_8_gram454_left.bind (run row36653Orientation.signs 7 0x83a5a385a3545431538031808150) = box36653_8_gram455_run0 :=
  box36653_8_gram455_run0_eq

def box36653_8_gram455 : Tree 11 := .close 7 0x83a5a385a3545431538031808150
private theorem box36653_8_gram455_checked : box36653_8_gram455.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram454_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram455_run (by decide +kernel)

private def box36653_8_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram454_right.bind (run row36653Orientation.signs 6 0x53a8a3545431538043803180))).map Grid.toRows)
private def box36653_8_gram456_run0 : Option (Grid 11) := box36653_8_gram456_run0Rows.map Grid.ofRows
private theorem box36653_8_gram456_run0_eq : (box36653_8_gram454_right.bind (run row36653Orientation.signs 6 0x53a8a3545431538043803180)) = box36653_8_gram456_run0 := by decide +kernel

private theorem box36653_8_gram456_run : box36653_8_gram454_right.bind (run row36653Orientation.signs 6 0x53a8a3545431538043803180) = box36653_8_gram456_run0 :=
  box36653_8_gram456_run0_eq

def box36653_8_gram456 : Tree 11 := .close 6 0x53a8a3545431538043803180
private theorem box36653_8_gram456_checked : box36653_8_gram456.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram454_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram456_run (by decide +kernel)

def box36653_8_gram454 : Tree 11 := .split 11 0x53a8a340a083a384a05243805310a285318082508150 0 8 (109726581454583) box36653_8_gram455 box36653_8_gram456
private theorem box36653_8_gram454_checked : box36653_8_gram454.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram453_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram454_run box36653_8_gram454_left_eq box36653_8_gram454_right_eq box36653_8_gram455_checked box36653_8_gram456_checked

private def box36653_8_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram453_right.bind (run row36653Orientation.signs 8 0x53a8a3846184648343806120603253203210318081502150))).map Grid.toRows)
private def box36653_8_gram457_run0 : Option (Grid 11) := box36653_8_gram457_run0Rows.map Grid.ofRows
private theorem box36653_8_gram457_run0_eq : (box36653_8_gram453_right.bind (run row36653Orientation.signs 8 0x53a8a3846184648343806120603253203210318081502150)) = box36653_8_gram457_run0 := by decide +kernel

private def box36653_8_gram457_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram457_run0.bind (run row36653Orientation.signs 4 0x53a8a38461846483))).map Grid.toRows)
private def box36653_8_gram457_run8 : Option (Grid 11) := box36653_8_gram457_run8Rows.map Grid.ofRows
private theorem box36653_8_gram457_run8_eq : (box36653_8_gram457_run0.bind (run row36653Orientation.signs 4 0x53a8a38461846483)) = box36653_8_gram457_run8 := by decide +kernel

private theorem box36653_8_gram457_run : box36653_8_gram453_right.bind (run row36653Orientation.signs 12 0x53a8a3846184648343806120603253203210318081502150) = box36653_8_gram457_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x53a8a3846184648343806120603253203210318081502150 box36653_8_gram457_run0_eq (box36653_8_gram457_run8_eq)

private def box36653_8_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram457_run8 0 0 0 8 (109726581454583) false).map Grid.toRows)
private def box36653_8_gram457_left : Option (Grid 11) := box36653_8_gram457_leftRows.map Grid.ofRows
private theorem box36653_8_gram457_left_eq : splitChild? row36653Orientation.signs box36653_8_gram457_run8 0 0 0 8 (109726581454583) false = box36653_8_gram457_left := by decide +kernel

private def box36653_8_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram457_run8 0 0 0 8 (109726581454583) true).map Grid.toRows)
private def box36653_8_gram457_right : Option (Grid 11) := box36653_8_gram457_rightRows.map Grid.ofRows
private theorem box36653_8_gram457_right_eq : splitChild? row36653Orientation.signs box36653_8_gram457_run8 0 0 0 8 (109726581454583) true = box36653_8_gram457_right := by decide +kernel

private def box36653_8_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram457_left.bind (run row36653Orientation.signs 8 0x3082824132414231432143804286408164314380318082508150))).map Grid.toRows)
private def box36653_8_gram458_run0 : Option (Grid 11) := box36653_8_gram458_run0Rows.map Grid.ofRows
private theorem box36653_8_gram458_run0_eq : (box36653_8_gram457_left.bind (run row36653Orientation.signs 8 0x3082824132414231432143804286408164314380318082508150)) = box36653_8_gram458_run0 := by decide +kernel

private def box36653_8_gram458_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram458_run0.bind (run row36653Orientation.signs 5 0x30828241324142314321))).map Grid.toRows)
private def box36653_8_gram458_run8 : Option (Grid 11) := box36653_8_gram458_run8Rows.map Grid.ofRows
private theorem box36653_8_gram458_run8_eq : (box36653_8_gram458_run0.bind (run row36653Orientation.signs 5 0x30828241324142314321)) = box36653_8_gram458_run8 := by decide +kernel

private theorem box36653_8_gram458_run : box36653_8_gram457_left.bind (run row36653Orientation.signs 13 0x3082824132414231432143804286408164314380318082508150) = box36653_8_gram458_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x3082824132414231432143804286408164314380318082508150 box36653_8_gram458_run0_eq (box36653_8_gram458_run8_eq)

def box36653_8_gram458 : Tree 11 := .close 13 0x3082824132414231432143804286408164314380318082508150
private theorem box36653_8_gram458_checked : box36653_8_gram458.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram457_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram458_run (by decide +kernel)

private def box36653_8_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram457_right.bind (run row36653Orientation.signs 8 0x8350853053a8a35454315480538031808150))).map Grid.toRows)
private def box36653_8_gram459_run0 : Option (Grid 11) := box36653_8_gram459_run0Rows.map Grid.ofRows
private theorem box36653_8_gram459_run0_eq : (box36653_8_gram457_right.bind (run row36653Orientation.signs 8 0x8350853053a8a35454315480538031808150)) = box36653_8_gram459_run0 := by decide +kernel

private def box36653_8_gram459_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram459_run0.bind (run row36653Orientation.signs 1 0x8350))).map Grid.toRows)
private def box36653_8_gram459_run8 : Option (Grid 11) := box36653_8_gram459_run8Rows.map Grid.ofRows
private theorem box36653_8_gram459_run8_eq : (box36653_8_gram459_run0.bind (run row36653Orientation.signs 1 0x8350)) = box36653_8_gram459_run8 := by decide +kernel

private theorem box36653_8_gram459_run : box36653_8_gram457_right.bind (run row36653Orientation.signs 9 0x8350853053a8a35454315480538031808150) = box36653_8_gram459_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x8350853053a8a35454315480538031808150 box36653_8_gram459_run0_eq (box36653_8_gram459_run8_eq)

def box36653_8_gram459 : Tree 11 := .close 9 0x8350853053a8a35454315480538031808150
private theorem box36653_8_gram459_checked : box36653_8_gram459.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram457_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram459_run (by decide +kernel)

def box36653_8_gram457 : Tree 11 := .split 12 0x53a8a3846184648343806120603253203210318081502150 0 8 (109726581454583) box36653_8_gram458 box36653_8_gram459
private theorem box36653_8_gram457_checked : box36653_8_gram457.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram453_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram457_run box36653_8_gram457_left_eq box36653_8_gram457_right_eq box36653_8_gram458_checked box36653_8_gram459_checked

def box36653_8_gram453 : Tree 11 := .split 2 0x42104051 0 5 (160217974637284) box36653_8_gram454 box36653_8_gram457
private theorem box36653_8_gram453_checked : box36653_8_gram453.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram452_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram453_run box36653_8_gram453_left_eq box36653_8_gram453_right_eq box36653_8_gram454_checked box36653_8_gram457_checked

private def box36653_8_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram452_right.bind (run row36653Orientation.signs 6 0xa38443804051531031808150))).map Grid.toRows)
private def box36653_8_gram460_run0 : Option (Grid 11) := box36653_8_gram460_run0Rows.map Grid.ofRows
private theorem box36653_8_gram460_run0_eq : (box36653_8_gram452_right.bind (run row36653Orientation.signs 6 0xa38443804051531031808150)) = box36653_8_gram460_run0 := by decide +kernel

private theorem box36653_8_gram460_run : box36653_8_gram452_right.bind (run row36653Orientation.signs 6 0xa38443804051531031808150) = box36653_8_gram460_run0 :=
  box36653_8_gram460_run0_eq

private def box36653_8_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram460_run0 0 0 5 8 (-59235188271883) false).map Grid.toRows)
private def box36653_8_gram460_left : Option (Grid 11) := box36653_8_gram460_leftRows.map Grid.ofRows
private theorem box36653_8_gram460_left_eq : splitChild? row36653Orientation.signs box36653_8_gram460_run0 0 0 5 8 (-59235188271883) false = box36653_8_gram460_left := by decide +kernel

private def box36653_8_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram460_run0 0 0 5 8 (-59235188271883) true).map Grid.toRows)
private def box36653_8_gram460_right : Option (Grid 11) := box36653_8_gram460_rightRows.map Grid.ofRows
private theorem box36653_8_gram460_right_eq : splitChild? row36653Orientation.signs box36653_8_gram460_run0 0 0 5 8 (-59235188271883) true = box36653_8_gram460_right := by decide +kernel

private def box36653_8_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram460_left.bind (run row36653Orientation.signs 8 0x53a8a3404210a083a05254a1a285a1858250))).map Grid.toRows)
private def box36653_8_gram461_run0 : Option (Grid 11) := box36653_8_gram461_run0Rows.map Grid.ofRows
private theorem box36653_8_gram461_run0_eq : (box36653_8_gram460_left.bind (run row36653Orientation.signs 8 0x53a8a3404210a083a05254a1a285a1858250)) = box36653_8_gram461_run0 := by decide +kernel

private def box36653_8_gram461_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram461_run0.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_8_gram461_run8 : Option (Grid 11) := box36653_8_gram461_run8Rows.map Grid.ofRows
private theorem box36653_8_gram461_run8_eq : (box36653_8_gram461_run0.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_8_gram461_run8 := by decide +kernel

private theorem box36653_8_gram461_run : box36653_8_gram460_left.bind (run row36653Orientation.signs 9 0x53a8a3404210a083a05254a1a285a1858250) = box36653_8_gram461_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x53a8a3404210a083a05254a1a285a1858250 box36653_8_gram461_run0_eq (box36653_8_gram461_run8_eq)

private def box36653_8_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram461_run8 0 0 0 5 (160217974637284) false).map Grid.toRows)
private def box36653_8_gram461_left : Option (Grid 11) := box36653_8_gram461_leftRows.map Grid.ofRows
private theorem box36653_8_gram461_left_eq : splitChild? row36653Orientation.signs box36653_8_gram461_run8 0 0 0 5 (160217974637284) false = box36653_8_gram461_left := by decide +kernel

private def box36653_8_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram461_run8 0 0 0 5 (160217974637284) true).map Grid.toRows)
private def box36653_8_gram461_right : Option (Grid 11) := box36653_8_gram461_rightRows.map Grid.ofRows
private theorem box36653_8_gram461_right_eq : splitChild? row36653Orientation.signs box36653_8_gram461_run8 0 0 0 5 (160217974637284) true = box36653_8_gram461_right := by decide +kernel

private def box36653_8_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram461_left.bind (run row36653Orientation.signs 8 0x403232414231432140214380321043a64286a685645365824081423153803180825081502150))).map Grid.toRows)
private def box36653_8_gram462_run0 : Option (Grid 11) := box36653_8_gram462_run0Rows.map Grid.ofRows
private theorem box36653_8_gram462_run0_eq : (box36653_8_gram461_left.bind (run row36653Orientation.signs 8 0x403232414231432140214380321043a64286a685645365824081423153803180825081502150)) = box36653_8_gram462_run0 := by decide +kernel

private def box36653_8_gram462_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram462_run0.bind (run row36653Orientation.signs 8 0x403232414231432140214380321043a64286a6856453))).map Grid.toRows)
private def box36653_8_gram462_run8 : Option (Grid 11) := box36653_8_gram462_run8Rows.map Grid.ofRows
private theorem box36653_8_gram462_run8_eq : (box36653_8_gram462_run0.bind (run row36653Orientation.signs 8 0x403232414231432140214380321043a64286a6856453)) = box36653_8_gram462_run8 := by decide +kernel

private def box36653_8_gram462_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram462_run8.bind (run row36653Orientation.signs 3 0x403232414231))).map Grid.toRows)
private def box36653_8_gram462_run16 : Option (Grid 11) := box36653_8_gram462_run16Rows.map Grid.ofRows
private theorem box36653_8_gram462_run16_eq : (box36653_8_gram462_run8.bind (run row36653Orientation.signs 3 0x403232414231)) = box36653_8_gram462_run16 := by decide +kernel

private theorem box36653_8_gram462_run : box36653_8_gram461_left.bind (run row36653Orientation.signs 19 0x403232414231432140214380321043a64286a685645365824081423153803180825081502150) = box36653_8_gram462_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x403232414231432140214380321043a64286a685645365824081423153803180825081502150 box36653_8_gram462_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x403232414231432140214380321043a64286a6856453 box36653_8_gram462_run8_eq (box36653_8_gram462_run16_eq))

def box36653_8_gram462 : Tree 11 := .close 19 0x403232414231432140214380321043a64286a685645365824081423153803180825081502150
private theorem box36653_8_gram462_checked : box36653_8_gram462.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram461_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram462_run (by decide +kernel)

private def box36653_8_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram461_right.bind (run row36653Orientation.signs 8 0xa152a142a24142314286a285a1856453658253803180825081502150))).map Grid.toRows)
private def box36653_8_gram463_run0 : Option (Grid 11) := box36653_8_gram463_run0Rows.map Grid.ofRows
private theorem box36653_8_gram463_run0_eq : (box36653_8_gram461_right.bind (run row36653Orientation.signs 8 0xa152a142a24142314286a285a1856453658253803180825081502150)) = box36653_8_gram463_run0 := by decide +kernel

private def box36653_8_gram463_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram463_run0.bind (run row36653Orientation.signs 6 0xa152a142a24142314286a285))).map Grid.toRows)
private def box36653_8_gram463_run8 : Option (Grid 11) := box36653_8_gram463_run8Rows.map Grid.ofRows
private theorem box36653_8_gram463_run8_eq : (box36653_8_gram463_run0.bind (run row36653Orientation.signs 6 0xa152a142a24142314286a285)) = box36653_8_gram463_run8 := by decide +kernel

private theorem box36653_8_gram463_run : box36653_8_gram461_right.bind (run row36653Orientation.signs 14 0xa152a142a24142314286a285a1856453658253803180825081502150) = box36653_8_gram463_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0xa152a142a24142314286a285a1856453658253803180825081502150 box36653_8_gram463_run0_eq (box36653_8_gram463_run8_eq)

def box36653_8_gram463 : Tree 11 := .close 14 0xa152a142a24142314286a285a1856453658253803180825081502150
private theorem box36653_8_gram463_checked : box36653_8_gram463.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram461_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram463_run (by decide +kernel)

def box36653_8_gram461 : Tree 11 := .split 9 0x53a8a3404210a083a05254a1a285a1858250 0 5 (160217974637284) box36653_8_gram462 box36653_8_gram463
private theorem box36653_8_gram461_checked : box36653_8_gram461.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram460_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram461_run box36653_8_gram461_left_eq box36653_8_gram461_right_eq box36653_8_gram462_checked box36653_8_gram463_checked

private def box36653_8_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram460_right.bind (run row36653Orientation.signs 7 0x80a5a083a340a085a052a2858250))).map Grid.toRows)
private def box36653_8_gram464_run0 : Option (Grid 11) := box36653_8_gram464_run0Rows.map Grid.ofRows
private theorem box36653_8_gram464_run0_eq : (box36653_8_gram460_right.bind (run row36653Orientation.signs 7 0x80a5a083a340a085a052a2858250)) = box36653_8_gram464_run0 := by decide +kernel

private theorem box36653_8_gram464_run : box36653_8_gram460_right.bind (run row36653Orientation.signs 7 0x80a5a083a340a085a052a2858250) = box36653_8_gram464_run0 :=
  box36653_8_gram464_run0_eq

def box36653_8_gram464 : Tree 11 := .close 7 0x80a5a083a340a085a052a2858250
private theorem box36653_8_gram464_checked : box36653_8_gram464.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram460_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram464_run (by decide +kernel)

def box36653_8_gram460 : Tree 11 := .split 6 0xa38443804051531031808150 5 8 (-59235188271883) box36653_8_gram461 box36653_8_gram464
private theorem box36653_8_gram460_checked : box36653_8_gram460.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram452_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram460_run box36653_8_gram460_left_eq box36653_8_gram460_right_eq box36653_8_gram461_checked box36653_8_gram464_checked

def box36653_8_gram452 : Tree 11 := .split 0 0x0 5 8 (-71858036567558) box36653_8_gram453 box36653_8_gram460
private theorem box36653_8_gram452_checked : box36653_8_gram452.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram451_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram452_run box36653_8_gram452_left_eq box36653_8_gram452_right_eq box36653_8_gram453_checked box36653_8_gram460_checked

private def box36653_8_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram451_right.bind (run row36653Orientation.signs 8 0xa384a643438040515410405154104051541040515320321040833180))).map Grid.toRows)
private def box36653_8_gram465_run0 : Option (Grid 11) := box36653_8_gram465_run0Rows.map Grid.ofRows
private theorem box36653_8_gram465_run0_eq : (box36653_8_gram451_right.bind (run row36653Orientation.signs 8 0xa384a643438040515410405154104051541040515320321040833180)) = box36653_8_gram465_run0 := by decide +kernel

private def box36653_8_gram465_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram465_run0.bind (run row36653Orientation.signs 6 0xa384a6434380405154104051))).map Grid.toRows)
private def box36653_8_gram465_run8 : Option (Grid 11) := box36653_8_gram465_run8Rows.map Grid.ofRows
private theorem box36653_8_gram465_run8_eq : (box36653_8_gram465_run0.bind (run row36653Orientation.signs 6 0xa384a6434380405154104051)) = box36653_8_gram465_run8 := by decide +kernel

private theorem box36653_8_gram465_run : box36653_8_gram451_right.bind (run row36653Orientation.signs 14 0xa384a643438040515410405154104051541040515320321040833180) = box36653_8_gram465_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0xa384a643438040515410405154104051541040515320321040833180 box36653_8_gram465_run0_eq (box36653_8_gram465_run8_eq)

private def box36653_8_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram465_run8 0 0 5 8 (-71858036567558) false).map Grid.toRows)
private def box36653_8_gram465_left : Option (Grid 11) := box36653_8_gram465_leftRows.map Grid.ofRows
private theorem box36653_8_gram465_left_eq : splitChild? row36653Orientation.signs box36653_8_gram465_run8 0 0 5 8 (-71858036567558) false = box36653_8_gram465_left := by decide +kernel

private def box36653_8_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram465_run8 0 0 5 8 (-71858036567558) true).map Grid.toRows)
private def box36653_8_gram465_right : Option (Grid 11) := box36653_8_gram465_rightRows.map Grid.ofRows
private theorem box36653_8_gram465_right_eq : splitChild? row36653Orientation.signs box36653_8_gram465_run8 0 0 5 8 (-71858036567558) true = box36653_8_gram465_right := by decide +kernel

private def box36653_8_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram465_left.bind (run row36653Orientation.signs 8 0x4086406360524051543165306430652053a8a35465436052543143805360652065a853a8a3544063a6436052543143805360652053a8a35440636052405154315320321065a853a831808150))).map Grid.toRows)
private def box36653_8_gram466_run0 : Option (Grid 11) := box36653_8_gram466_run0Rows.map Grid.ofRows
private theorem box36653_8_gram466_run0_eq : (box36653_8_gram465_left.bind (run row36653Orientation.signs 8 0x4086406360524051543165306430652053a8a35465436052543143805360652065a853a8a3544063a6436052543143805360652053a8a35440636052405154315320321065a853a831808150)) = box36653_8_gram466_run0 := by decide +kernel

private def box36653_8_gram466_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram466_run0.bind (run row36653Orientation.signs 8 0x4086406360524051543165306430652053a8a35465436052543143805360652065a853a8a3544063a6436052543143805360652053a8a35440636052))).map Grid.toRows)
private def box36653_8_gram466_run8 : Option (Grid 11) := box36653_8_gram466_run8Rows.map Grid.ofRows
private theorem box36653_8_gram466_run8_eq : (box36653_8_gram466_run0.bind (run row36653Orientation.signs 8 0x4086406360524051543165306430652053a8a35465436052543143805360652065a853a8a3544063a6436052543143805360652053a8a35440636052)) = box36653_8_gram466_run8 := by decide +kernel

private def box36653_8_gram466_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram466_run8.bind (run row36653Orientation.signs 8 0x4086406360524051543165306430652053a8a35465436052543143805360652065a853a8a3544063a6436052))).map Grid.toRows)
private def box36653_8_gram466_run16 : Option (Grid 11) := box36653_8_gram466_run16Rows.map Grid.ofRows
private theorem box36653_8_gram466_run16_eq : (box36653_8_gram466_run8.bind (run row36653Orientation.signs 8 0x4086406360524051543165306430652053a8a35465436052543143805360652065a853a8a3544063a6436052)) = box36653_8_gram466_run16 := by decide +kernel

private def box36653_8_gram466_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram466_run16.bind (run row36653Orientation.signs 8 0x4086406360524051543165306430652053a8a3546543605254314380))).map Grid.toRows)
private def box36653_8_gram466_run24 : Option (Grid 11) := box36653_8_gram466_run24Rows.map Grid.ofRows
private theorem box36653_8_gram466_run24_eq : (box36653_8_gram466_run16.bind (run row36653Orientation.signs 8 0x4086406360524051543165306430652053a8a3546543605254314380)) = box36653_8_gram466_run24 := by decide +kernel

private def box36653_8_gram466_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram466_run24.bind (run row36653Orientation.signs 6 0x408640636052405154316530))).map Grid.toRows)
private def box36653_8_gram466_run32 : Option (Grid 11) := box36653_8_gram466_run32Rows.map Grid.ofRows
private theorem box36653_8_gram466_run32_eq : (box36653_8_gram466_run24.bind (run row36653Orientation.signs 6 0x408640636052405154316530)) = box36653_8_gram466_run32 := by decide +kernel

private theorem box36653_8_gram466_run : box36653_8_gram465_left.bind (run row36653Orientation.signs 38 0x4086406360524051543165306430652053a8a35465436052543143805360652065a853a8a3544063a6436052543143805360652053a8a35440636052405154315320321065a853a831808150) = box36653_8_gram466_run32 :=
  run_from_eq row36653Orientation.signs 8 30 0x4086406360524051543165306430652053a8a35465436052543143805360652065a853a8a3544063a6436052543143805360652053a8a35440636052405154315320321065a853a831808150 box36653_8_gram466_run0_eq (run_from_eq row36653Orientation.signs 8 22 0x4086406360524051543165306430652053a8a35465436052543143805360652065a853a8a3544063a6436052543143805360652053a8a35440636052 box36653_8_gram466_run8_eq (run_from_eq row36653Orientation.signs 8 14 0x4086406360524051543165306430652053a8a35465436052543143805360652065a853a8a3544063a6436052 box36653_8_gram466_run16_eq (run_from_eq row36653Orientation.signs 8 6 0x4086406360524051543165306430652053a8a3546543605254314380 box36653_8_gram466_run24_eq (box36653_8_gram466_run32_eq))))

def box36653_8_gram466 : Tree 11 := .close 38 0x4086406360524051543165306430652053a8a35465436052543143805360652065a853a8a3544063a6436052543143805360652053a8a35440636052405154315320321065a853a831808150
private theorem box36653_8_gram466_checked : box36653_8_gram466.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram465_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram466_run (by decide +kernel)

private def box36653_8_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram465_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_8_gram467_run0 : Option (Grid 11) := box36653_8_gram467_run0Rows.map Grid.ofRows
private theorem box36653_8_gram467_run0_eq : (box36653_8_gram465_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_8_gram467_run0 := by decide +kernel

private theorem box36653_8_gram467_run : box36653_8_gram465_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_8_gram467_run0 :=
  box36653_8_gram467_run0_eq

private def box36653_8_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram467_run0 0 0 0 8 (134972278045933) false).map Grid.toRows)
private def box36653_8_gram467_left : Option (Grid 11) := box36653_8_gram467_leftRows.map Grid.ofRows
private theorem box36653_8_gram467_left_eq : splitChild? row36653Orientation.signs box36653_8_gram467_run0 0 0 0 8 (134972278045933) false = box36653_8_gram467_left := by decide +kernel

private def box36653_8_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram467_run0 0 0 0 8 (134972278045933) true).map Grid.toRows)
private def box36653_8_gram467_right : Option (Grid 11) := box36653_8_gram467_rightRows.map Grid.ofRows
private theorem box36653_8_gram467_right_eq : splitChild? row36653Orientation.signs box36653_8_gram467_run0 0 0 0 8 (134972278045933) true = box36653_8_gram467_right := by decide +kernel

private def box36653_8_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram467_left.bind (run row36653Orientation.signs 8 0x80535380853053a8a354543153804380))).map Grid.toRows)
private def box36653_8_gram468_run0 : Option (Grid 11) := box36653_8_gram468_run0Rows.map Grid.ofRows
private theorem box36653_8_gram468_run0_eq : (box36653_8_gram467_left.bind (run row36653Orientation.signs 8 0x80535380853053a8a354543153804380)) = box36653_8_gram468_run0 := by decide +kernel

private theorem box36653_8_gram468_run : box36653_8_gram467_left.bind (run row36653Orientation.signs 8 0x80535380853053a8a354543153804380) = box36653_8_gram468_run0 :=
  box36653_8_gram468_run0_eq

def box36653_8_gram468 : Tree 11 := .close 8 0x80535380853053a8a354543153804380
private theorem box36653_8_gram468_checked : box36653_8_gram468.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram467_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram468_run (by decide +kernel)

private def box36653_8_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram467_right.bind (run row36653Orientation.signs 8 0x5420541042104286408640a5408582656584a0835083645360525431315053a84385a354654354315380438031808250))).map Grid.toRows)
private def box36653_8_gram469_run0 : Option (Grid 11) := box36653_8_gram469_run0Rows.map Grid.ofRows
private theorem box36653_8_gram469_run0_eq : (box36653_8_gram467_right.bind (run row36653Orientation.signs 8 0x5420541042104286408640a5408582656584a0835083645360525431315053a84385a354654354315380438031808250)) = box36653_8_gram469_run0 := by decide +kernel

private def box36653_8_gram469_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram469_run0.bind (run row36653Orientation.signs 8 0x5420541042104286408640a5408582656584a0835083645360525431315053a8))).map Grid.toRows)
private def box36653_8_gram469_run8 : Option (Grid 11) := box36653_8_gram469_run8Rows.map Grid.ofRows
private theorem box36653_8_gram469_run8_eq : (box36653_8_gram469_run0.bind (run row36653Orientation.signs 8 0x5420541042104286408640a5408582656584a0835083645360525431315053a8)) = box36653_8_gram469_run8 := by decide +kernel

private def box36653_8_gram469_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram469_run8.bind (run row36653Orientation.signs 8 0x5420541042104286408640a540858265))).map Grid.toRows)
private def box36653_8_gram469_run16 : Option (Grid 11) := box36653_8_gram469_run16Rows.map Grid.ofRows
private theorem box36653_8_gram469_run16_eq : (box36653_8_gram469_run8.bind (run row36653Orientation.signs 8 0x5420541042104286408640a540858265)) = box36653_8_gram469_run16 := by decide +kernel

private theorem box36653_8_gram469_run : box36653_8_gram467_right.bind (run row36653Orientation.signs 24 0x5420541042104286408640a5408582656584a0835083645360525431315053a84385a354654354315380438031808250) = box36653_8_gram469_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x5420541042104286408640a5408582656584a0835083645360525431315053a84385a354654354315380438031808250 box36653_8_gram469_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x5420541042104286408640a5408582656584a0835083645360525431315053a8 box36653_8_gram469_run8_eq (box36653_8_gram469_run16_eq))

def box36653_8_gram469 : Tree 11 := .close 24 0x5420541042104286408640a5408582656584a0835083645360525431315053a84385a354654354315380438031808250
private theorem box36653_8_gram469_checked : box36653_8_gram469.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram467_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram469_run (by decide +kernel)

def box36653_8_gram467 : Tree 11 := .split 1 0x53a8 0 8 (134972278045933) box36653_8_gram468 box36653_8_gram469
private theorem box36653_8_gram467_checked : box36653_8_gram467.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram465_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram467_run box36653_8_gram467_left_eq box36653_8_gram467_right_eq box36653_8_gram468_checked box36653_8_gram469_checked

def box36653_8_gram465 : Tree 11 := .split 14 0xa384a643438040515410405154104051541040515320321040833180 5 8 (-71858036567558) box36653_8_gram466 box36653_8_gram467
private theorem box36653_8_gram465_checked : box36653_8_gram465.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram451_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram465_run box36653_8_gram465_left_eq box36653_8_gram465_right_eq box36653_8_gram466_checked box36653_8_gram467_checked

def box36653_8_gram451 : Tree 11 := .split 1 0x2150 0 8 (122349429750258) box36653_8_gram452 box36653_8_gram465
private theorem box36653_8_gram451_checked : box36653_8_gram451.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram450_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram451_run box36653_8_gram451_left_eq box36653_8_gram451_right_eq box36653_8_gram452_checked box36653_8_gram465_checked

private def box36653_8_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram450_right.bind (run row36653Orientation.signs 2 0x42512150))).map Grid.toRows)
private def box36653_8_gram470_run0 : Option (Grid 11) := box36653_8_gram470_run0Rows.map Grid.ofRows
private theorem box36653_8_gram470_run0_eq : (box36653_8_gram450_right.bind (run row36653Orientation.signs 2 0x42512150)) = box36653_8_gram470_run0 := by decide +kernel

private theorem box36653_8_gram470_run : box36653_8_gram450_right.bind (run row36653Orientation.signs 2 0x42512150) = box36653_8_gram470_run0 :=
  box36653_8_gram470_run0_eq

private def box36653_8_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram470_run0 0 0 0 8 (122349429750258) false).map Grid.toRows)
private def box36653_8_gram470_left : Option (Grid 11) := box36653_8_gram470_leftRows.map Grid.ofRows
private theorem box36653_8_gram470_left_eq : splitChild? row36653Orientation.signs box36653_8_gram470_run0 0 0 0 8 (122349429750258) false = box36653_8_gram470_left := by decide +kernel

private def box36653_8_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram470_run0 0 0 0 8 (122349429750258) true).map Grid.toRows)
private def box36653_8_gram470_right : Option (Grid 11) := box36653_8_gram470_rightRows.map Grid.ofRows
private theorem box36653_8_gram470_right_eq : splitChild? row36653Orientation.signs box36653_8_gram470_run0 0 0 0 8 (122349429750258) true = box36653_8_gram470_right := by decide +kernel

private theorem box36653_8_gram471_run : box36653_8_gram470_left.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram470_left :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram470_left

private def box36653_8_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram470_left 0 0 5 8 (-71858036567558) false).map Grid.toRows)
private def box36653_8_gram471_left : Option (Grid 11) := box36653_8_gram471_leftRows.map Grid.ofRows
private theorem box36653_8_gram471_left_eq : splitChild? row36653Orientation.signs box36653_8_gram470_left 0 0 5 8 (-71858036567558) false = box36653_8_gram471_left := by decide +kernel

private def box36653_8_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram470_left 0 0 5 8 (-71858036567558) true).map Grid.toRows)
private def box36653_8_gram471_right : Option (Grid 11) := box36653_8_gram471_rightRows.map Grid.ofRows
private theorem box36653_8_gram471_right_eq : splitChild? row36653Orientation.signs box36653_8_gram470_left 0 0 5 8 (-71858036567558) true = box36653_8_gram471_right := by decide +kernel

private theorem box36653_8_gram472_run : box36653_8_gram471_left.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram471_left :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram471_left

private def box36653_8_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram471_left 0 0 0 5 (185463671228634) false).map Grid.toRows)
private def box36653_8_gram472_left : Option (Grid 11) := box36653_8_gram472_leftRows.map Grid.ofRows
private theorem box36653_8_gram472_left_eq : splitChild? row36653Orientation.signs box36653_8_gram471_left 0 0 0 5 (185463671228634) false = box36653_8_gram472_left := by decide +kernel

private def box36653_8_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram471_left 0 0 0 5 (185463671228634) true).map Grid.toRows)
private def box36653_8_gram472_right : Option (Grid 11) := box36653_8_gram472_rightRows.map Grid.ofRows
private theorem box36653_8_gram472_right_eq : splitChild? row36653Orientation.signs box36653_8_gram471_left 0 0 0 5 (185463671228634) true = box36653_8_gram472_right := by decide +kernel

private def box36653_8_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram472_left.bind (run row36653Orientation.signs 8 0x53206120618464836032438032104051318081502150))).map Grid.toRows)
private def box36653_8_gram473_run0 : Option (Grid 11) := box36653_8_gram473_run0Rows.map Grid.ofRows
private theorem box36653_8_gram473_run0_eq : (box36653_8_gram472_left.bind (run row36653Orientation.signs 8 0x53206120618464836032438032104051318081502150)) = box36653_8_gram473_run0 := by decide +kernel

private def box36653_8_gram473_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram473_run0.bind (run row36653Orientation.signs 3 0x532061206184))).map Grid.toRows)
private def box36653_8_gram473_run8 : Option (Grid 11) := box36653_8_gram473_run8Rows.map Grid.ofRows
private theorem box36653_8_gram473_run8_eq : (box36653_8_gram473_run0.bind (run row36653Orientation.signs 3 0x532061206184)) = box36653_8_gram473_run8 := by decide +kernel

private theorem box36653_8_gram473_run : box36653_8_gram472_left.bind (run row36653Orientation.signs 11 0x53206120618464836032438032104051318081502150) = box36653_8_gram473_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x53206120618464836032438032104051318081502150 box36653_8_gram473_run0_eq (box36653_8_gram473_run8_eq)

private def box36653_8_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram473_run8 0 0 0 8 (109726581454583) false).map Grid.toRows)
private def box36653_8_gram473_left : Option (Grid 11) := box36653_8_gram473_leftRows.map Grid.ofRows
private theorem box36653_8_gram473_left_eq : splitChild? row36653Orientation.signs box36653_8_gram473_run8 0 0 0 8 (109726581454583) false = box36653_8_gram473_left := by decide +kernel

private def box36653_8_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram473_run8 0 0 0 8 (109726581454583) true).map Grid.toRows)
private def box36653_8_gram473_right : Option (Grid 11) := box36653_8_gram473_rightRows.map Grid.ofRows
private theorem box36653_8_gram473_right_eq : splitChild? row36653Orientation.signs box36653_8_gram473_run8 0 0 0 8 (109726581454583) true = box36653_8_gram473_right := by decide +kernel

private def box36653_8_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram473_left.bind (run row36653Orientation.signs 8 0x6153614365823142824142314321438042866184405164315431548053804380318082508150))).map Grid.toRows)
private def box36653_8_gram474_run0 : Option (Grid 11) := box36653_8_gram474_run0Rows.map Grid.ofRows
private theorem box36653_8_gram474_run0_eq : (box36653_8_gram473_left.bind (run row36653Orientation.signs 8 0x6153614365823142824142314321438042866184405164315431548053804380318082508150)) = box36653_8_gram474_run0 := by decide +kernel

private def box36653_8_gram474_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram474_run0.bind (run row36653Orientation.signs 8 0x61536143658231428241423143214380428661844051))).map Grid.toRows)
private def box36653_8_gram474_run8 : Option (Grid 11) := box36653_8_gram474_run8Rows.map Grid.ofRows
private theorem box36653_8_gram474_run8_eq : (box36653_8_gram474_run0.bind (run row36653Orientation.signs 8 0x61536143658231428241423143214380428661844051)) = box36653_8_gram474_run8 := by decide +kernel

private def box36653_8_gram474_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram474_run8.bind (run row36653Orientation.signs 3 0x615361436582))).map Grid.toRows)
private def box36653_8_gram474_run16 : Option (Grid 11) := box36653_8_gram474_run16Rows.map Grid.ofRows
private theorem box36653_8_gram474_run16_eq : (box36653_8_gram474_run8.bind (run row36653Orientation.signs 3 0x615361436582)) = box36653_8_gram474_run16 := by decide +kernel

private theorem box36653_8_gram474_run : box36653_8_gram473_left.bind (run row36653Orientation.signs 19 0x6153614365823142824142314321438042866184405164315431548053804380318082508150) = box36653_8_gram474_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x6153614365823142824142314321438042866184405164315431548053804380318082508150 box36653_8_gram474_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x61536143658231428241423143214380428661844051 box36653_8_gram474_run8_eq (box36653_8_gram474_run16_eq))

def box36653_8_gram474 : Tree 11 := .close 19 0x6153614365823142824142314321438042866184405164315431548053804380318082508150
private theorem box36653_8_gram474_checked : box36653_8_gram474.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram473_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram474_run (by decide +kernel)

private def box36653_8_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram473_right.bind (run row36653Orientation.signs 8 0x60844063645360526532326165315431432143803260652053a8428640856184a3546052405164315431658053804380318082508150))).map Grid.toRows)
private def box36653_8_gram475_run0 : Option (Grid 11) := box36653_8_gram475_run0Rows.map Grid.ofRows
private theorem box36653_8_gram475_run0_eq : (box36653_8_gram473_right.bind (run row36653Orientation.signs 8 0x60844063645360526532326165315431432143803260652053a8428640856184a3546052405164315431658053804380318082508150)) = box36653_8_gram475_run0 := by decide +kernel

private def box36653_8_gram475_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram475_run0.bind (run row36653Orientation.signs 8 0x60844063645360526532326165315431432143803260652053a8428640856184a35460524051))).map Grid.toRows)
private def box36653_8_gram475_run8 : Option (Grid 11) := box36653_8_gram475_run8Rows.map Grid.ofRows
private theorem box36653_8_gram475_run8_eq : (box36653_8_gram475_run0.bind (run row36653Orientation.signs 8 0x60844063645360526532326165315431432143803260652053a8428640856184a35460524051)) = box36653_8_gram475_run8 := by decide +kernel

private def box36653_8_gram475_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram475_run8.bind (run row36653Orientation.signs 8 0x60844063645360526532326165315431432143803260))).map Grid.toRows)
private def box36653_8_gram475_run16 : Option (Grid 11) := box36653_8_gram475_run16Rows.map Grid.ofRows
private theorem box36653_8_gram475_run16_eq : (box36653_8_gram475_run8.bind (run row36653Orientation.signs 8 0x60844063645360526532326165315431432143803260)) = box36653_8_gram475_run16 := by decide +kernel

private def box36653_8_gram475_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram475_run16.bind (run row36653Orientation.signs 3 0x608440636453))).map Grid.toRows)
private def box36653_8_gram475_run24 : Option (Grid 11) := box36653_8_gram475_run24Rows.map Grid.ofRows
private theorem box36653_8_gram475_run24_eq : (box36653_8_gram475_run16.bind (run row36653Orientation.signs 3 0x608440636453)) = box36653_8_gram475_run24 := by decide +kernel

private theorem box36653_8_gram475_run : box36653_8_gram473_right.bind (run row36653Orientation.signs 27 0x60844063645360526532326165315431432143803260652053a8428640856184a3546052405164315431658053804380318082508150) = box36653_8_gram475_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x60844063645360526532326165315431432143803260652053a8428640856184a3546052405164315431658053804380318082508150 box36653_8_gram475_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x60844063645360526532326165315431432143803260652053a8428640856184a35460524051 box36653_8_gram475_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x60844063645360526532326165315431432143803260 box36653_8_gram475_run16_eq (box36653_8_gram475_run24_eq)))

def box36653_8_gram475 : Tree 11 := .close 27 0x60844063645360526532326165315431432143803260652053a8428640856184a3546052405164315431658053804380318082508150
private theorem box36653_8_gram475_checked : box36653_8_gram475.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram473_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram475_run (by decide +kernel)

def box36653_8_gram473 : Tree 11 := .split 11 0x53206120618464836032438032104051318081502150 0 8 (109726581454583) box36653_8_gram474 box36653_8_gram475
private theorem box36653_8_gram473_checked : box36653_8_gram473.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram472_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram473_run box36653_8_gram473_left_eq box36653_8_gram473_right_eq box36653_8_gram474_checked box36653_8_gram475_checked

private def box36653_8_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram472_right.bind (run row36653Orientation.signs 8 0x60524051548065205320312032104085605240516580318081502150))).map Grid.toRows)
private def box36653_8_gram476_run0 : Option (Grid 11) := box36653_8_gram476_run0Rows.map Grid.ofRows
private theorem box36653_8_gram476_run0_eq : (box36653_8_gram472_right.bind (run row36653Orientation.signs 8 0x60524051548065205320312032104085605240516580318081502150)) = box36653_8_gram476_run0 := by decide +kernel

private def box36653_8_gram476_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram476_run0.bind (run row36653Orientation.signs 6 0x605240515480652053203120))).map Grid.toRows)
private def box36653_8_gram476_run8 : Option (Grid 11) := box36653_8_gram476_run8Rows.map Grid.ofRows
private theorem box36653_8_gram476_run8_eq : (box36653_8_gram476_run0.bind (run row36653Orientation.signs 6 0x605240515480652053203120)) = box36653_8_gram476_run8 := by decide +kernel

private theorem box36653_8_gram476_run : box36653_8_gram472_right.bind (run row36653Orientation.signs 14 0x60524051548065205320312032104085605240516580318081502150) = box36653_8_gram476_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x60524051548065205320312032104085605240516580318081502150 box36653_8_gram476_run0_eq (box36653_8_gram476_run8_eq)

private def box36653_8_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram476_run8 0 0 0 8 (109726581454583) false).map Grid.toRows)
private def box36653_8_gram476_left : Option (Grid 11) := box36653_8_gram476_leftRows.map Grid.ofRows
private theorem box36653_8_gram476_left_eq : splitChild? row36653Orientation.signs box36653_8_gram476_run8 0 0 0 8 (109726581454583) false = box36653_8_gram476_left := by decide +kernel

private def box36653_8_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram476_run8 0 0 0 8 (109726581454583) true).map Grid.toRows)
private def box36653_8_gram476_right : Option (Grid 11) := box36653_8_gram476_rightRows.map Grid.ofRows
private theorem box36653_8_gram476_right_eq : splitChild? row36653Orientation.signs box36653_8_gram476_run8 0 0 0 8 (109726581454583) true = box36653_8_gram476_right := by decide +kernel

private def box36653_8_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram476_left.bind (run row36653Orientation.signs 8 0x4086608440636453605240516531543143215380438053206120321053a842866184a3546453405154314231538043803180825081506520))).map Grid.toRows)
private def box36653_8_gram477_run0 : Option (Grid 11) := box36653_8_gram477_run0Rows.map Grid.ofRows
private theorem box36653_8_gram477_run0_eq : (box36653_8_gram476_left.bind (run row36653Orientation.signs 8 0x4086608440636453605240516531543143215380438053206120321053a842866184a3546453405154314231538043803180825081506520)) = box36653_8_gram477_run0 := by decide +kernel

private def box36653_8_gram477_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram477_run0.bind (run row36653Orientation.signs 8 0x4086608440636453605240516531543143215380438053206120321053a842866184a35464534051))).map Grid.toRows)
private def box36653_8_gram477_run8 : Option (Grid 11) := box36653_8_gram477_run8Rows.map Grid.ofRows
private theorem box36653_8_gram477_run8_eq : (box36653_8_gram477_run0.bind (run row36653Orientation.signs 8 0x4086608440636453605240516531543143215380438053206120321053a842866184a35464534051)) = box36653_8_gram477_run8 := by decide +kernel

private def box36653_8_gram477_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram477_run8.bind (run row36653Orientation.signs 8 0x408660844063645360524051653154314321538043805320))).map Grid.toRows)
private def box36653_8_gram477_run16 : Option (Grid 11) := box36653_8_gram477_run16Rows.map Grid.ofRows
private theorem box36653_8_gram477_run16_eq : (box36653_8_gram477_run8.bind (run row36653Orientation.signs 8 0x408660844063645360524051653154314321538043805320)) = box36653_8_gram477_run16 := by decide +kernel

private def box36653_8_gram477_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram477_run16.bind (run row36653Orientation.signs 4 0x4086608440636453))).map Grid.toRows)
private def box36653_8_gram477_run24 : Option (Grid 11) := box36653_8_gram477_run24Rows.map Grid.ofRows
private theorem box36653_8_gram477_run24_eq : (box36653_8_gram477_run16.bind (run row36653Orientation.signs 4 0x4086608440636453)) = box36653_8_gram477_run24 := by decide +kernel

private theorem box36653_8_gram477_run : box36653_8_gram476_left.bind (run row36653Orientation.signs 28 0x4086608440636453605240516531543143215380438053206120321053a842866184a3546453405154314231538043803180825081506520) = box36653_8_gram477_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x4086608440636453605240516531543143215380438053206120321053a842866184a3546453405154314231538043803180825081506520 box36653_8_gram477_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x4086608440636453605240516531543143215380438053206120321053a842866184a35464534051 box36653_8_gram477_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x408660844063645360524051653154314321538043805320 box36653_8_gram477_run16_eq (box36653_8_gram477_run24_eq)))

def box36653_8_gram477 : Tree 11 := .close 28 0x4086608440636453605240516531543143215380438053206120321053a842866184a3546453405154314231538043803180825081506520
private theorem box36653_8_gram477_checked : box36653_8_gram477.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram476_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram477_run (by decide +kernel)

private def box36653_8_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram476_right.bind (run row36653Orientation.signs 8 0x60844063645360524051653154314380652053206120321053a86184a3544063645360524051543165804380318081508130))).map Grid.toRows)
private def box36653_8_gram478_run0 : Option (Grid 11) := box36653_8_gram478_run0Rows.map Grid.ofRows
private theorem box36653_8_gram478_run0_eq : (box36653_8_gram476_right.bind (run row36653Orientation.signs 8 0x60844063645360524051653154314380652053206120321053a86184a3544063645360524051543165804380318081508130)) = box36653_8_gram478_run0 := by decide +kernel

private def box36653_8_gram478_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram478_run0.bind (run row36653Orientation.signs 8 0x60844063645360524051653154314380652053206120321053a86184a35440636453))).map Grid.toRows)
private def box36653_8_gram478_run8 : Option (Grid 11) := box36653_8_gram478_run8Rows.map Grid.ofRows
private theorem box36653_8_gram478_run8_eq : (box36653_8_gram478_run0.bind (run row36653Orientation.signs 8 0x60844063645360524051653154314380652053206120321053a86184a35440636453)) = box36653_8_gram478_run8 := by decide +kernel

private def box36653_8_gram478_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram478_run8.bind (run row36653Orientation.signs 8 0x608440636453605240516531543143806520))).map Grid.toRows)
private def box36653_8_gram478_run16 : Option (Grid 11) := box36653_8_gram478_run16Rows.map Grid.ofRows
private theorem box36653_8_gram478_run16_eq : (box36653_8_gram478_run8.bind (run row36653Orientation.signs 8 0x608440636453605240516531543143806520)) = box36653_8_gram478_run16 := by decide +kernel

private def box36653_8_gram478_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram478_run16.bind (run row36653Orientation.signs 1 0x6084))).map Grid.toRows)
private def box36653_8_gram478_run24 : Option (Grid 11) := box36653_8_gram478_run24Rows.map Grid.ofRows
private theorem box36653_8_gram478_run24_eq : (box36653_8_gram478_run16.bind (run row36653Orientation.signs 1 0x6084)) = box36653_8_gram478_run24 := by decide +kernel

private theorem box36653_8_gram478_run : box36653_8_gram476_right.bind (run row36653Orientation.signs 25 0x60844063645360524051653154314380652053206120321053a86184a3544063645360524051543165804380318081508130) = box36653_8_gram478_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x60844063645360524051653154314380652053206120321053a86184a3544063645360524051543165804380318081508130 box36653_8_gram478_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x60844063645360524051653154314380652053206120321053a86184a35440636453 box36653_8_gram478_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x608440636453605240516531543143806520 box36653_8_gram478_run16_eq (box36653_8_gram478_run24_eq)))

def box36653_8_gram478 : Tree 11 := .close 25 0x60844063645360524051653154314380652053206120321053a86184a3544063645360524051543165804380318081508130
private theorem box36653_8_gram478_checked : box36653_8_gram478.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram476_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram478_run (by decide +kernel)

def box36653_8_gram476 : Tree 11 := .split 14 0x60524051548065205320312032104085605240516580318081502150 0 8 (109726581454583) box36653_8_gram477 box36653_8_gram478
private theorem box36653_8_gram476_checked : box36653_8_gram476.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram472_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram476_run box36653_8_gram476_left_eq box36653_8_gram476_right_eq box36653_8_gram477_checked box36653_8_gram478_checked

def box36653_8_gram472 : Tree 11 := .split 0 0x0 0 5 (185463671228634) box36653_8_gram473 box36653_8_gram476
private theorem box36653_8_gram472_checked : box36653_8_gram472.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram471_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram472_run box36653_8_gram472_left_eq box36653_8_gram472_right_eq box36653_8_gram473_checked box36653_8_gram476_checked

private theorem box36653_8_gram479_run : box36653_8_gram471_right.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram471_right :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram471_right

private def box36653_8_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram471_right 0 0 0 5 (185463671228634) false).map Grid.toRows)
private def box36653_8_gram479_left : Option (Grid 11) := box36653_8_gram479_leftRows.map Grid.ofRows
private theorem box36653_8_gram479_left_eq : splitChild? row36653Orientation.signs box36653_8_gram471_right 0 0 0 5 (185463671228634) false = box36653_8_gram479_left := by decide +kernel

private def box36653_8_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram471_right 0 0 0 5 (185463671228634) true).map Grid.toRows)
private def box36653_8_gram479_right : Option (Grid 11) := box36653_8_gram479_rightRows.map Grid.ofRows
private theorem box36653_8_gram479_right_eq : splitChild? row36653Orientation.signs box36653_8_gram471_right 0 0 0 5 (185463671228634) true = box36653_8_gram479_right := by decide +kernel

private def box36653_8_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram479_left.bind (run row36653Orientation.signs 8 0x53a8a3844380405154a153104210a1854051318081502150))).map Grid.toRows)
private def box36653_8_gram480_run0 : Option (Grid 11) := box36653_8_gram480_run0Rows.map Grid.ofRows
private theorem box36653_8_gram480_run0_eq : (box36653_8_gram479_left.bind (run row36653Orientation.signs 8 0x53a8a3844380405154a153104210a1854051318081502150)) = box36653_8_gram480_run0 := by decide +kernel

private def box36653_8_gram480_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram480_run0.bind (run row36653Orientation.signs 4 0x53a8a38443804051))).map Grid.toRows)
private def box36653_8_gram480_run8 : Option (Grid 11) := box36653_8_gram480_run8Rows.map Grid.ofRows
private theorem box36653_8_gram480_run8_eq : (box36653_8_gram480_run0.bind (run row36653Orientation.signs 4 0x53a8a38443804051)) = box36653_8_gram480_run8 := by decide +kernel

private theorem box36653_8_gram480_run : box36653_8_gram479_left.bind (run row36653Orientation.signs 12 0x53a8a3844380405154a153104210a1854051318081502150) = box36653_8_gram480_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x53a8a3844380405154a153104210a1854051318081502150 box36653_8_gram480_run0_eq (box36653_8_gram480_run8_eq)

private def box36653_8_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram480_run8 0 0 5 8 (-59235188271883) false).map Grid.toRows)
private def box36653_8_gram480_left : Option (Grid 11) := box36653_8_gram480_leftRows.map Grid.ofRows
private theorem box36653_8_gram480_left_eq : splitChild? row36653Orientation.signs box36653_8_gram480_run8 0 0 5 8 (-59235188271883) false = box36653_8_gram480_left := by decide +kernel

private def box36653_8_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram480_run8 0 0 5 8 (-59235188271883) true).map Grid.toRows)
private def box36653_8_gram480_right : Option (Grid 11) := box36653_8_gram480_rightRows.map Grid.ofRows
private theorem box36653_8_gram480_right_eq : splitChild? row36653Orientation.signs box36653_8_gram480_run8 0 0 5 8 (-59235188271883) true = box36653_8_gram480_right := by decide +kernel

private def box36653_8_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram480_left.bind (run row36653Orientation.signs 8 0x835053a880a5a085a0838053a380538053a8a083a340a085a052a2858250))).map Grid.toRows)
private def box36653_8_gram481_run0 : Option (Grid 11) := box36653_8_gram481_run0Rows.map Grid.ofRows
private theorem box36653_8_gram481_run0_eq : (box36653_8_gram480_left.bind (run row36653Orientation.signs 8 0x835053a880a5a085a0838053a380538053a8a083a340a085a052a2858250)) = box36653_8_gram481_run0 := by decide +kernel

private def box36653_8_gram481_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram481_run0.bind (run row36653Orientation.signs 7 0x835053a880a5a085a0838053a380))).map Grid.toRows)
private def box36653_8_gram481_run8 : Option (Grid 11) := box36653_8_gram481_run8Rows.map Grid.ofRows
private theorem box36653_8_gram481_run8_eq : (box36653_8_gram481_run0.bind (run row36653Orientation.signs 7 0x835053a880a5a085a0838053a380)) = box36653_8_gram481_run8 := by decide +kernel

private theorem box36653_8_gram481_run : box36653_8_gram480_left.bind (run row36653Orientation.signs 15 0x835053a880a5a085a0838053a380538053a8a083a340a085a052a2858250) = box36653_8_gram481_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x835053a880a5a085a0838053a380538053a8a083a340a085a052a2858250 box36653_8_gram481_run0_eq (box36653_8_gram481_run8_eq)

def box36653_8_gram481 : Tree 11 := .close 15 0x835053a880a5a085a0838053a380538053a8a083a340a085a052a2858250
private theorem box36653_8_gram481_checked : box36653_8_gram481.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram480_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram481_run (by decide +kernel)

private def box36653_8_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram480_right.bind (run row36653Orientation.signs 8 0x218681a561a521a5a685a285a18561846453a6436582a142814254a142a182414231a42143804286a285a18564536582408142315380318082508150))).map Grid.toRows)
private def box36653_8_gram482_run0 : Option (Grid 11) := box36653_8_gram482_run0Rows.map Grid.ofRows
private theorem box36653_8_gram482_run0_eq : (box36653_8_gram480_right.bind (run row36653Orientation.signs 8 0x218681a561a521a5a685a285a18561846453a6436582a142814254a142a182414231a42143804286a285a18564536582408142315380318082508150)) = box36653_8_gram482_run0 := by decide +kernel

private def box36653_8_gram482_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram482_run0.bind (run row36653Orientation.signs 8 0x218681a561a521a5a685a285a18561846453a6436582a142814254a142a182414231a42143804286a285a185))).map Grid.toRows)
private def box36653_8_gram482_run8 : Option (Grid 11) := box36653_8_gram482_run8Rows.map Grid.ofRows
private theorem box36653_8_gram482_run8_eq : (box36653_8_gram482_run0.bind (run row36653Orientation.signs 8 0x218681a561a521a5a685a285a18561846453a6436582a142814254a142a182414231a42143804286a285a185)) = box36653_8_gram482_run8 := by decide +kernel

private def box36653_8_gram482_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram482_run8.bind (run row36653Orientation.signs 8 0x218681a561a521a5a685a285a18561846453a6436582a142814254a1))).map Grid.toRows)
private def box36653_8_gram482_run16 : Option (Grid 11) := box36653_8_gram482_run16Rows.map Grid.ofRows
private theorem box36653_8_gram482_run16_eq : (box36653_8_gram482_run8.bind (run row36653Orientation.signs 8 0x218681a561a521a5a685a285a18561846453a6436582a142814254a1)) = box36653_8_gram482_run16 := by decide +kernel

private def box36653_8_gram482_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram482_run16.bind (run row36653Orientation.signs 6 0x218681a561a521a5a685a285))).map Grid.toRows)
private def box36653_8_gram482_run24 : Option (Grid 11) := box36653_8_gram482_run24Rows.map Grid.ofRows
private theorem box36653_8_gram482_run24_eq : (box36653_8_gram482_run16.bind (run row36653Orientation.signs 6 0x218681a561a521a5a685a285)) = box36653_8_gram482_run24 := by decide +kernel

private theorem box36653_8_gram482_run : box36653_8_gram480_right.bind (run row36653Orientation.signs 30 0x218681a561a521a5a685a285a18561846453a6436582a142814254a142a182414231a42143804286a285a18564536582408142315380318082508150) = box36653_8_gram482_run24 :=
  run_from_eq row36653Orientation.signs 8 22 0x218681a561a521a5a685a285a18561846453a6436582a142814254a142a182414231a42143804286a285a18564536582408142315380318082508150 box36653_8_gram482_run0_eq (run_from_eq row36653Orientation.signs 8 14 0x218681a561a521a5a685a285a18561846453a6436582a142814254a142a182414231a42143804286a285a185 box36653_8_gram482_run8_eq (run_from_eq row36653Orientation.signs 8 6 0x218681a561a521a5a685a285a18561846453a6436582a142814254a1 box36653_8_gram482_run16_eq (box36653_8_gram482_run24_eq)))

def box36653_8_gram482 : Tree 11 := .close 30 0x218681a561a521a5a685a285a18561846453a6436582a142814254a142a182414231a42143804286a285a18564536582408142315380318082508150
private theorem box36653_8_gram482_checked : box36653_8_gram482.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram480_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram482_run (by decide +kernel)

def box36653_8_gram480 : Tree 11 := .split 12 0x53a8a3844380405154a153104210a1854051318081502150 5 8 (-59235188271883) box36653_8_gram481 box36653_8_gram482
private theorem box36653_8_gram480_checked : box36653_8_gram480.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram479_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram480_run box36653_8_gram480_left_eq box36653_8_gram480_right_eq box36653_8_gram481_checked box36653_8_gram482_checked

private def box36653_8_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram479_right.bind (run row36653Orientation.signs 4 0x5310318081502150))).map Grid.toRows)
private def box36653_8_gram483_run0 : Option (Grid 11) := box36653_8_gram483_run0Rows.map Grid.ofRows
private theorem box36653_8_gram483_run0_eq : (box36653_8_gram479_right.bind (run row36653Orientation.signs 4 0x5310318081502150)) = box36653_8_gram483_run0 := by decide +kernel

private theorem box36653_8_gram483_run : box36653_8_gram479_right.bind (run row36653Orientation.signs 4 0x5310318081502150) = box36653_8_gram483_run0 :=
  box36653_8_gram483_run0_eq

private def box36653_8_gram483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram483_run0 0 0 5 8 (-59235188271883) false).map Grid.toRows)
private def box36653_8_gram483_left : Option (Grid 11) := box36653_8_gram483_leftRows.map Grid.ofRows
private theorem box36653_8_gram483_left_eq : splitChild? row36653Orientation.signs box36653_8_gram483_run0 0 0 5 8 (-59235188271883) false = box36653_8_gram483_left := by decide +kernel

private def box36653_8_gram483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram483_run0 0 0 5 8 (-59235188271883) true).map Grid.toRows)
private def box36653_8_gram483_right : Option (Grid 11) := box36653_8_gram483_rightRows.map Grid.ofRows
private theorem box36653_8_gram483_right_eq : splitChild? row36653Orientation.signs box36653_8_gram483_run0 0 0 5 8 (-59235188271883) true = box36653_8_gram483_right := by decide +kernel

private def box36653_8_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram483_left.bind (run row36653Orientation.signs 3 0x405153203210))).map Grid.toRows)
private def box36653_8_gram484_run0 : Option (Grid 11) := box36653_8_gram484_run0Rows.map Grid.ofRows
private theorem box36653_8_gram484_run0_eq : (box36653_8_gram483_left.bind (run row36653Orientation.signs 3 0x405153203210)) = box36653_8_gram484_run0 := by decide +kernel

private theorem box36653_8_gram484_run : box36653_8_gram483_left.bind (run row36653Orientation.signs 3 0x405153203210) = box36653_8_gram484_run0 :=
  box36653_8_gram484_run0_eq

private def box36653_8_gram484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram484_run0 0 0 0 8 (109726581454583) false).map Grid.toRows)
private def box36653_8_gram484_left : Option (Grid 11) := box36653_8_gram484_leftRows.map Grid.ofRows
private theorem box36653_8_gram484_left_eq : splitChild? row36653Orientation.signs box36653_8_gram484_run0 0 0 0 8 (109726581454583) false = box36653_8_gram484_left := by decide +kernel

private def box36653_8_gram484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram484_run0 0 0 0 8 (109726581454583) true).map Grid.toRows)
private def box36653_8_gram484_right : Option (Grid 11) := box36653_8_gram484_rightRows.map Grid.ofRows
private theorem box36653_8_gram484_right_eq : splitChild? row36653Orientation.signs box36653_8_gram484_run0 0 0 0 8 (109726581454583) true = box36653_8_gram484_right := by decide +kernel

private def box36653_8_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram484_left.bind (run row36653Orientation.signs 8 0x4321438032404286438540855463645365824081543153804380318082508150))).map Grid.toRows)
private def box36653_8_gram485_run0 : Option (Grid 11) := box36653_8_gram485_run0Rows.map Grid.ofRows
private theorem box36653_8_gram485_run0_eq : (box36653_8_gram484_left.bind (run row36653Orientation.signs 8 0x4321438032404286438540855463645365824081543153804380318082508150)) = box36653_8_gram485_run0 := by decide +kernel

private def box36653_8_gram485_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram485_run0.bind (run row36653Orientation.signs 8 0x43214380324042864385408554636453))).map Grid.toRows)
private def box36653_8_gram485_run8 : Option (Grid 11) := box36653_8_gram485_run8Rows.map Grid.ofRows
private theorem box36653_8_gram485_run8_eq : (box36653_8_gram485_run0.bind (run row36653Orientation.signs 8 0x43214380324042864385408554636453)) = box36653_8_gram485_run8 := by decide +kernel

private theorem box36653_8_gram485_run : box36653_8_gram484_left.bind (run row36653Orientation.signs 16 0x4321438032404286438540855463645365824081543153804380318082508150) = box36653_8_gram485_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x4321438032404286438540855463645365824081543153804380318082508150 box36653_8_gram485_run0_eq (box36653_8_gram485_run8_eq)

def box36653_8_gram485 : Tree 11 := .close 16 0x4321438032404286438540855463645365824081543153804380318082508150
private theorem box36653_8_gram485_checked : box36653_8_gram485.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram484_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram485_run (by decide +kernel)

private def box36653_8_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram484_right.bind (run row36653Orientation.signs 8 0x504140314321324054204286438540856453658240515431423153804380318082508150))).map Grid.toRows)
private def box36653_8_gram486_run0 : Option (Grid 11) := box36653_8_gram486_run0Rows.map Grid.ofRows
private theorem box36653_8_gram486_run0_eq : (box36653_8_gram484_right.bind (run row36653Orientation.signs 8 0x504140314321324054204286438540856453658240515431423153804380318082508150)) = box36653_8_gram486_run0 := by decide +kernel

private def box36653_8_gram486_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram486_run0.bind (run row36653Orientation.signs 8 0x5041403143213240542042864385408564536582))).map Grid.toRows)
private def box36653_8_gram486_run8 : Option (Grid 11) := box36653_8_gram486_run8Rows.map Grid.ofRows
private theorem box36653_8_gram486_run8_eq : (box36653_8_gram486_run0.bind (run row36653Orientation.signs 8 0x5041403143213240542042864385408564536582)) = box36653_8_gram486_run8 := by decide +kernel

private def box36653_8_gram486_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram486_run8.bind (run row36653Orientation.signs 2 0x50414031))).map Grid.toRows)
private def box36653_8_gram486_run16 : Option (Grid 11) := box36653_8_gram486_run16Rows.map Grid.ofRows
private theorem box36653_8_gram486_run16_eq : (box36653_8_gram486_run8.bind (run row36653Orientation.signs 2 0x50414031)) = box36653_8_gram486_run16 := by decide +kernel

private theorem box36653_8_gram486_run : box36653_8_gram484_right.bind (run row36653Orientation.signs 18 0x504140314321324054204286438540856453658240515431423153804380318082508150) = box36653_8_gram486_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x504140314321324054204286438540856453658240515431423153804380318082508150 box36653_8_gram486_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x5041403143213240542042864385408564536582 box36653_8_gram486_run8_eq (box36653_8_gram486_run16_eq))

def box36653_8_gram486 : Tree 11 := .close 18 0x504140314321324054204286438540856453658240515431423153804380318082508150
private theorem box36653_8_gram486_checked : box36653_8_gram486.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram484_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram486_run (by decide +kernel)

def box36653_8_gram484 : Tree 11 := .split 3 0x405153203210 0 8 (109726581454583) box36653_8_gram485 box36653_8_gram486
private theorem box36653_8_gram484_checked : box36653_8_gram484.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram483_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram484_run box36653_8_gram484_left_eq box36653_8_gram484_right_eq box36653_8_gram485_checked box36653_8_gram486_checked

private def box36653_8_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram483_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_8_gram487_run0 : Option (Grid 11) := box36653_8_gram487_run0Rows.map Grid.ofRows
private theorem box36653_8_gram487_run0_eq : (box36653_8_gram483_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_8_gram487_run0 := by decide +kernel

private theorem box36653_8_gram487_run : box36653_8_gram483_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_8_gram487_run0 :=
  box36653_8_gram487_run0_eq

private def box36653_8_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram487_run0 0 0 0 8 (109726581454583) false).map Grid.toRows)
private def box36653_8_gram487_left : Option (Grid 11) := box36653_8_gram487_leftRows.map Grid.ofRows
private theorem box36653_8_gram487_left_eq : splitChild? row36653Orientation.signs box36653_8_gram487_run0 0 0 0 8 (109726581454583) false = box36653_8_gram487_left := by decide +kernel

private def box36653_8_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram487_run0 0 0 0 8 (109726581454583) true).map Grid.toRows)
private def box36653_8_gram487_right : Option (Grid 11) := box36653_8_gram487_rightRows.map Grid.ofRows
private theorem box36653_8_gram487_right_eq : splitChild? row36653Orientation.signs box36653_8_gram487_run0 0 0 0 8 (109726581454583) true = box36653_8_gram487_right := by decide +kernel

private def box36653_8_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram487_left.bind (run row36653Orientation.signs 8 0x432132404286645365824081543153804380318082508150))).map Grid.toRows)
private def box36653_8_gram488_run0 : Option (Grid 11) := box36653_8_gram488_run0Rows.map Grid.ofRows
private theorem box36653_8_gram488_run0_eq : (box36653_8_gram487_left.bind (run row36653Orientation.signs 8 0x432132404286645365824081543153804380318082508150)) = box36653_8_gram488_run0 := by decide +kernel

private def box36653_8_gram488_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram488_run0.bind (run row36653Orientation.signs 4 0x4321324042866453))).map Grid.toRows)
private def box36653_8_gram488_run8 : Option (Grid 11) := box36653_8_gram488_run8Rows.map Grid.ofRows
private theorem box36653_8_gram488_run8_eq : (box36653_8_gram488_run0.bind (run row36653Orientation.signs 4 0x4321324042866453)) = box36653_8_gram488_run8 := by decide +kernel

private theorem box36653_8_gram488_run : box36653_8_gram487_left.bind (run row36653Orientation.signs 12 0x432132404286645365824081543153804380318082508150) = box36653_8_gram488_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x432132404286645365824081543153804380318082508150 box36653_8_gram488_run0_eq (box36653_8_gram488_run8_eq)

def box36653_8_gram488 : Tree 11 := .close 12 0x432132404286645365824081543153804380318082508150
private theorem box36653_8_gram488_checked : box36653_8_gram488.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram487_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram488_run (by decide +kernel)

private def box36653_8_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram487_right.bind (run row36653Orientation.signs 8 0x4321324042864385645365824081543153804380318082508150))).map Grid.toRows)
private def box36653_8_gram489_run0 : Option (Grid 11) := box36653_8_gram489_run0Rows.map Grid.ofRows
private theorem box36653_8_gram489_run0_eq : (box36653_8_gram487_right.bind (run row36653Orientation.signs 8 0x4321324042864385645365824081543153804380318082508150)) = box36653_8_gram489_run0 := by decide +kernel

private def box36653_8_gram489_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram489_run0.bind (run row36653Orientation.signs 5 0x43213240428643856453))).map Grid.toRows)
private def box36653_8_gram489_run8 : Option (Grid 11) := box36653_8_gram489_run8Rows.map Grid.ofRows
private theorem box36653_8_gram489_run8_eq : (box36653_8_gram489_run0.bind (run row36653Orientation.signs 5 0x43213240428643856453)) = box36653_8_gram489_run8 := by decide +kernel

private theorem box36653_8_gram489_run : box36653_8_gram487_right.bind (run row36653Orientation.signs 13 0x4321324042864385645365824081543153804380318082508150) = box36653_8_gram489_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x4321324042864385645365824081543153804380318082508150 box36653_8_gram489_run0_eq (box36653_8_gram489_run8_eq)

def box36653_8_gram489 : Tree 11 := .close 13 0x4321324042864385645365824081543153804380318082508150
private theorem box36653_8_gram489_checked : box36653_8_gram489.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram487_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram489_run (by decide +kernel)

def box36653_8_gram487 : Tree 11 := .split 1 0x4051 0 8 (109726581454583) box36653_8_gram488 box36653_8_gram489
private theorem box36653_8_gram487_checked : box36653_8_gram487.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram483_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram487_run box36653_8_gram487_left_eq box36653_8_gram487_right_eq box36653_8_gram488_checked box36653_8_gram489_checked

def box36653_8_gram483 : Tree 11 := .split 4 0x5310318081502150 5 8 (-59235188271883) box36653_8_gram484 box36653_8_gram487
private theorem box36653_8_gram483_checked : box36653_8_gram483.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram479_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram483_run box36653_8_gram483_left_eq box36653_8_gram483_right_eq box36653_8_gram484_checked box36653_8_gram487_checked

def box36653_8_gram479 : Tree 11 := .split 0 0x0 0 5 (185463671228634) box36653_8_gram480 box36653_8_gram483
private theorem box36653_8_gram479_checked : box36653_8_gram479.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram471_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram479_run box36653_8_gram479_left_eq box36653_8_gram479_right_eq box36653_8_gram480_checked box36653_8_gram483_checked

def box36653_8_gram471 : Tree 11 := .split 0 0x0 5 8 (-71858036567558) box36653_8_gram472 box36653_8_gram479
private theorem box36653_8_gram471_checked : box36653_8_gram471.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram470_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram471_run box36653_8_gram471_left_eq box36653_8_gram471_right_eq box36653_8_gram472_checked box36653_8_gram479_checked

private def box36653_8_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram470_right.bind (run row36653Orientation.signs 8 0x53a8a384438040515410405154104051326053203210608340833180))).map Grid.toRows)
private def box36653_8_gram490_run0 : Option (Grid 11) := box36653_8_gram490_run0Rows.map Grid.ofRows
private theorem box36653_8_gram490_run0_eq : (box36653_8_gram470_right.bind (run row36653Orientation.signs 8 0x53a8a384438040515410405154104051326053203210608340833180)) = box36653_8_gram490_run0 := by decide +kernel

private def box36653_8_gram490_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram490_run0.bind (run row36653Orientation.signs 6 0x53a8a3844380405154104051))).map Grid.toRows)
private def box36653_8_gram490_run8 : Option (Grid 11) := box36653_8_gram490_run8Rows.map Grid.ofRows
private theorem box36653_8_gram490_run8_eq : (box36653_8_gram490_run0.bind (run row36653Orientation.signs 6 0x53a8a3844380405154104051)) = box36653_8_gram490_run8 := by decide +kernel

private theorem box36653_8_gram490_run : box36653_8_gram470_right.bind (run row36653Orientation.signs 14 0x53a8a384438040515410405154104051326053203210608340833180) = box36653_8_gram490_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x53a8a384438040515410405154104051326053203210608340833180 box36653_8_gram490_run0_eq (box36653_8_gram490_run8_eq)

private def box36653_8_gram490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram490_run8 0 0 5 8 (-71858036567558) false).map Grid.toRows)
private def box36653_8_gram490_left : Option (Grid 11) := box36653_8_gram490_leftRows.map Grid.ofRows
private theorem box36653_8_gram490_left_eq : splitChild? row36653Orientation.signs box36653_8_gram490_run8 0 0 5 8 (-71858036567558) false = box36653_8_gram490_left := by decide +kernel

private def box36653_8_gram490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram490_run8 0 0 5 8 (-71858036567558) true).map Grid.toRows)
private def box36653_8_gram490_right : Option (Grid 11) := box36653_8_gram490_rightRows.map Grid.ofRows
private theorem box36653_8_gram490_right_eq : splitChild? row36653Orientation.signs box36653_8_gram490_run8 0 0 5 8 (-71858036567558) true = box36653_8_gram490_right := by decide +kernel

private def box36653_8_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram490_left.bind (run row36653Orientation.signs 8 0x546065205410408660a4a054a08354634063645360524051543143803180a36053608140652053a8a685a354a054a08340636543605240515431438053606520312065a853a8a3544063a6436052405154314380326065205320321053a840856052405154316580548031808150))).map Grid.toRows)
private def box36653_8_gram491_run0 : Option (Grid 11) := box36653_8_gram491_run0Rows.map Grid.ofRows
private theorem box36653_8_gram491_run0_eq : (box36653_8_gram490_left.bind (run row36653Orientation.signs 8 0x546065205410408660a4a054a08354634063645360524051543143803180a36053608140652053a8a685a354a054a08340636543605240515431438053606520312065a853a8a3544063a6436052405154314380326065205320321053a840856052405154316580548031808150)) = box36653_8_gram491_run0 := by decide +kernel

private def box36653_8_gram491_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram491_run0.bind (run row36653Orientation.signs 8 0x546065205410408660a4a054a08354634063645360524051543143803180a36053608140652053a8a685a354a054a08340636543605240515431438053606520312065a853a8a3544063a6436052405154314380326065205320321053a8))).map Grid.toRows)
private def box36653_8_gram491_run8 : Option (Grid 11) := box36653_8_gram491_run8Rows.map Grid.ofRows
private theorem box36653_8_gram491_run8_eq : (box36653_8_gram491_run0.bind (run row36653Orientation.signs 8 0x546065205410408660a4a054a08354634063645360524051543143803180a36053608140652053a8a685a354a054a08340636543605240515431438053606520312065a853a8a3544063a6436052405154314380326065205320321053a8)) = box36653_8_gram491_run8 := by decide +kernel

private def box36653_8_gram491_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram491_run8.bind (run row36653Orientation.signs 8 0x546065205410408660a4a054a08354634063645360524051543143803180a36053608140652053a8a685a354a054a08340636543605240515431438053606520312065a853a8a3544063a6436052))).map Grid.toRows)
private def box36653_8_gram491_run16 : Option (Grid 11) := box36653_8_gram491_run16Rows.map Grid.ofRows
private theorem box36653_8_gram491_run16_eq : (box36653_8_gram491_run8.bind (run row36653Orientation.signs 8 0x546065205410408660a4a054a08354634063645360524051543143803180a36053608140652053a8a685a354a054a08340636543605240515431438053606520312065a853a8a3544063a6436052)) = box36653_8_gram491_run16 := by decide +kernel

private def box36653_8_gram491_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram491_run16.bind (run row36653Orientation.signs 8 0x546065205410408660a4a054a08354634063645360524051543143803180a36053608140652053a8a685a354a054a0834063654360524051543143805360))).map Grid.toRows)
private def box36653_8_gram491_run24 : Option (Grid 11) := box36653_8_gram491_run24Rows.map Grid.ofRows
private theorem box36653_8_gram491_run24_eq : (box36653_8_gram491_run16.bind (run row36653Orientation.signs 8 0x546065205410408660a4a054a08354634063645360524051543143803180a36053608140652053a8a685a354a054a0834063654360524051543143805360)) = box36653_8_gram491_run24 := by decide +kernel

private def box36653_8_gram491_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram491_run24.bind (run row36653Orientation.signs 8 0x546065205410408660a4a054a08354634063645360524051543143803180a36053608140652053a8a685a354a054))).map Grid.toRows)
private def box36653_8_gram491_run32 : Option (Grid 11) := box36653_8_gram491_run32Rows.map Grid.ofRows
private theorem box36653_8_gram491_run32_eq : (box36653_8_gram491_run24.bind (run row36653Orientation.signs 8 0x546065205410408660a4a054a08354634063645360524051543143803180a36053608140652053a8a685a354a054)) = box36653_8_gram491_run32 := by decide +kernel

private def box36653_8_gram491_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram491_run32.bind (run row36653Orientation.signs 8 0x546065205410408660a4a054a08354634063645360524051543143803180))).map Grid.toRows)
private def box36653_8_gram491_run40 : Option (Grid 11) := box36653_8_gram491_run40Rows.map Grid.ofRows
private theorem box36653_8_gram491_run40_eq : (box36653_8_gram491_run32.bind (run row36653Orientation.signs 8 0x546065205410408660a4a054a08354634063645360524051543143803180)) = box36653_8_gram491_run40 := by decide +kernel

private def box36653_8_gram491_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram491_run40.bind (run row36653Orientation.signs 7 0x546065205410408660a4a054a083))).map Grid.toRows)
private def box36653_8_gram491_run48 : Option (Grid 11) := box36653_8_gram491_run48Rows.map Grid.ofRows
private theorem box36653_8_gram491_run48_eq : (box36653_8_gram491_run40.bind (run row36653Orientation.signs 7 0x546065205410408660a4a054a083)) = box36653_8_gram491_run48 := by decide +kernel

private theorem box36653_8_gram491_run : box36653_8_gram490_left.bind (run row36653Orientation.signs 55 0x546065205410408660a4a054a08354634063645360524051543143803180a36053608140652053a8a685a354a054a08340636543605240515431438053606520312065a853a8a3544063a6436052405154314380326065205320321053a840856052405154316580548031808150) = box36653_8_gram491_run48 :=
  run_from_eq row36653Orientation.signs 8 47 0x546065205410408660a4a054a08354634063645360524051543143803180a36053608140652053a8a685a354a054a08340636543605240515431438053606520312065a853a8a3544063a6436052405154314380326065205320321053a840856052405154316580548031808150 box36653_8_gram491_run0_eq (run_from_eq row36653Orientation.signs 8 39 0x546065205410408660a4a054a08354634063645360524051543143803180a36053608140652053a8a685a354a054a08340636543605240515431438053606520312065a853a8a3544063a6436052405154314380326065205320321053a8 box36653_8_gram491_run8_eq (run_from_eq row36653Orientation.signs 8 31 0x546065205410408660a4a054a08354634063645360524051543143803180a36053608140652053a8a685a354a054a08340636543605240515431438053606520312065a853a8a3544063a6436052 box36653_8_gram491_run16_eq (run_from_eq row36653Orientation.signs 8 23 0x546065205410408660a4a054a08354634063645360524051543143803180a36053608140652053a8a685a354a054a0834063654360524051543143805360 box36653_8_gram491_run24_eq (run_from_eq row36653Orientation.signs 8 15 0x546065205410408660a4a054a08354634063645360524051543143803180a36053608140652053a8a685a354a054 box36653_8_gram491_run32_eq (run_from_eq row36653Orientation.signs 8 7 0x546065205410408660a4a054a08354634063645360524051543143803180 box36653_8_gram491_run40_eq (box36653_8_gram491_run48_eq))))))

def box36653_8_gram491 : Tree 11 := .close 55 0x546065205410408660a4a054a08354634063645360524051543143803180a36053608140652053a8a685a354a054a08340636543605240515431438053606520312065a853a8a3544063a6436052405154314380326065205320321053a840856052405154316580548031808150
private theorem box36653_8_gram491_checked : box36653_8_gram491.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram490_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram491_run (by decide +kernel)

private def box36653_8_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram490_right.bind (run row36653Orientation.signs 8 0x53a8a3846543605240515431438032606520532053a8a3846543605240515431438053a8a384654340515431438040515431312053a8))).map Grid.toRows)
private def box36653_8_gram492_run0 : Option (Grid 11) := box36653_8_gram492_run0Rows.map Grid.ofRows
private theorem box36653_8_gram492_run0_eq : (box36653_8_gram490_right.bind (run row36653Orientation.signs 8 0x53a8a3846543605240515431438032606520532053a8a3846543605240515431438053a8a384654340515431438040515431312053a8)) = box36653_8_gram492_run0 := by decide +kernel

private def box36653_8_gram492_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram492_run0.bind (run row36653Orientation.signs 8 0x53a8a3846543605240515431438032606520532053a8a3846543605240515431438053a8a384))).map Grid.toRows)
private def box36653_8_gram492_run8 : Option (Grid 11) := box36653_8_gram492_run8Rows.map Grid.ofRows
private theorem box36653_8_gram492_run8_eq : (box36653_8_gram492_run0.bind (run row36653Orientation.signs 8 0x53a8a3846543605240515431438032606520532053a8a3846543605240515431438053a8a384)) = box36653_8_gram492_run8 := by decide +kernel

private def box36653_8_gram492_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram492_run8.bind (run row36653Orientation.signs 8 0x53a8a3846543605240515431438032606520532053a8))).map Grid.toRows)
private def box36653_8_gram492_run16 : Option (Grid 11) := box36653_8_gram492_run16Rows.map Grid.ofRows
private theorem box36653_8_gram492_run16_eq : (box36653_8_gram492_run8.bind (run row36653Orientation.signs 8 0x53a8a3846543605240515431438032606520532053a8)) = box36653_8_gram492_run16 := by decide +kernel

private def box36653_8_gram492_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram492_run16.bind (run row36653Orientation.signs 3 0x53a8a3846543))).map Grid.toRows)
private def box36653_8_gram492_run24 : Option (Grid 11) := box36653_8_gram492_run24Rows.map Grid.ofRows
private theorem box36653_8_gram492_run24_eq : (box36653_8_gram492_run16.bind (run row36653Orientation.signs 3 0x53a8a3846543)) = box36653_8_gram492_run24 := by decide +kernel

private theorem box36653_8_gram492_run : box36653_8_gram490_right.bind (run row36653Orientation.signs 27 0x53a8a3846543605240515431438032606520532053a8a3846543605240515431438053a8a384654340515431438040515431312053a8) = box36653_8_gram492_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x53a8a3846543605240515431438032606520532053a8a3846543605240515431438053a8a384654340515431438040515431312053a8 box36653_8_gram492_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x53a8a3846543605240515431438032606520532053a8a3846543605240515431438053a8a384 box36653_8_gram492_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x53a8a3846543605240515431438032606520532053a8 box36653_8_gram492_run16_eq (box36653_8_gram492_run24_eq)))

private def box36653_8_gram492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram492_run24 0 0 0 5 (185463671228634) false).map Grid.toRows)
private def box36653_8_gram492_left : Option (Grid 11) := box36653_8_gram492_leftRows.map Grid.ofRows
private theorem box36653_8_gram492_left_eq : splitChild? row36653Orientation.signs box36653_8_gram492_run24 0 0 0 5 (185463671228634) false = box36653_8_gram492_left := by decide +kernel

private def box36653_8_gram492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram492_run24 0 0 0 5 (185463671228634) true).map Grid.toRows)
private def box36653_8_gram492_right : Option (Grid 11) := box36653_8_gram492_rightRows.map Grid.ofRows
private theorem box36653_8_gram492_right_eq : splitChild? row36653Orientation.signs box36653_8_gram492_run24 0 0 0 5 (185463671228634) true = box36653_8_gram492_right := by decide +kernel

private def box36653_8_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram492_left.bind (run row36653Orientation.signs 8 0x5041548664856584546340636052653154314380316065206120312053a86184a3544063645360524051543153804380326081508130652053203120321053a8a354654360524051543143803180326081502150652053203120))).map Grid.toRows)
private def box36653_8_gram493_run0 : Option (Grid 11) := box36653_8_gram493_run0Rows.map Grid.ofRows
private theorem box36653_8_gram493_run0_eq : (box36653_8_gram492_left.bind (run row36653Orientation.signs 8 0x5041548664856584546340636052653154314380316065206120312053a86184a3544063645360524051543153804380326081508130652053203120321053a8a354654360524051543143803180326081502150652053203120)) = box36653_8_gram493_run0 := by decide +kernel

private def box36653_8_gram493_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram493_run0.bind (run row36653Orientation.signs 8 0x5041548664856584546340636052653154314380316065206120312053a86184a3544063645360524051543153804380326081508130652053203120321053a8a3546543605240515431))).map Grid.toRows)
private def box36653_8_gram493_run8 : Option (Grid 11) := box36653_8_gram493_run8Rows.map Grid.ofRows
private theorem box36653_8_gram493_run8_eq : (box36653_8_gram493_run0.bind (run row36653Orientation.signs 8 0x5041548664856584546340636052653154314380316065206120312053a86184a3544063645360524051543153804380326081508130652053203120321053a8a3546543605240515431)) = box36653_8_gram493_run8 := by decide +kernel

private def box36653_8_gram493_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram493_run8.bind (run row36653Orientation.signs 8 0x5041548664856584546340636052653154314380316065206120312053a86184a354406364536052405154315380438032608150813065205320))).map Grid.toRows)
private def box36653_8_gram493_run16 : Option (Grid 11) := box36653_8_gram493_run16Rows.map Grid.ofRows
private theorem box36653_8_gram493_run16_eq : (box36653_8_gram493_run8.bind (run row36653Orientation.signs 8 0x5041548664856584546340636052653154314380316065206120312053a86184a354406364536052405154315380438032608150813065205320)) = box36653_8_gram493_run16 := by decide +kernel

private def box36653_8_gram493_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram493_run16.bind (run row36653Orientation.signs 8 0x5041548664856584546340636052653154314380316065206120312053a86184a3544063645360524051))).map Grid.toRows)
private def box36653_8_gram493_run24 : Option (Grid 11) := box36653_8_gram493_run24Rows.map Grid.ofRows
private theorem box36653_8_gram493_run24_eq : (box36653_8_gram493_run16.bind (run row36653Orientation.signs 8 0x5041548664856584546340636052653154314380316065206120312053a86184a3544063645360524051)) = box36653_8_gram493_run24 := by decide +kernel

private def box36653_8_gram493_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram493_run24.bind (run row36653Orientation.signs 8 0x5041548664856584546340636052653154314380316065206120))).map Grid.toRows)
private def box36653_8_gram493_run32 : Option (Grid 11) := box36653_8_gram493_run32Rows.map Grid.ofRows
private theorem box36653_8_gram493_run32_eq : (box36653_8_gram493_run24.bind (run row36653Orientation.signs 8 0x5041548664856584546340636052653154314380316065206120)) = box36653_8_gram493_run32 := by decide +kernel

private def box36653_8_gram493_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram493_run32.bind (run row36653Orientation.signs 5 0x50415486648565845463))).map Grid.toRows)
private def box36653_8_gram493_run40 : Option (Grid 11) := box36653_8_gram493_run40Rows.map Grid.ofRows
private theorem box36653_8_gram493_run40_eq : (box36653_8_gram493_run32.bind (run row36653Orientation.signs 5 0x50415486648565845463)) = box36653_8_gram493_run40 := by decide +kernel

private theorem box36653_8_gram493_run : box36653_8_gram492_left.bind (run row36653Orientation.signs 45 0x5041548664856584546340636052653154314380316065206120312053a86184a3544063645360524051543153804380326081508130652053203120321053a8a354654360524051543143803180326081502150652053203120) = box36653_8_gram493_run40 :=
  run_from_eq row36653Orientation.signs 8 37 0x5041548664856584546340636052653154314380316065206120312053a86184a3544063645360524051543153804380326081508130652053203120321053a8a354654360524051543143803180326081502150652053203120 box36653_8_gram493_run0_eq (run_from_eq row36653Orientation.signs 8 29 0x5041548664856584546340636052653154314380316065206120312053a86184a3544063645360524051543153804380326081508130652053203120321053a8a3546543605240515431 box36653_8_gram493_run8_eq (run_from_eq row36653Orientation.signs 8 21 0x5041548664856584546340636052653154314380316065206120312053a86184a354406364536052405154315380438032608150813065205320 box36653_8_gram493_run16_eq (run_from_eq row36653Orientation.signs 8 13 0x5041548664856584546340636052653154314380316065206120312053a86184a3544063645360524051 box36653_8_gram493_run24_eq (run_from_eq row36653Orientation.signs 8 5 0x5041548664856584546340636052653154314380316065206120 box36653_8_gram493_run32_eq (box36653_8_gram493_run40_eq)))))

def box36653_8_gram493 : Tree 11 := .close 45 0x5041548664856584546340636052653154314380316065206120312053a86184a3544063645360524051543153804380326081508130652053203120321053a8a354654360524051543143803180326081502150652053203120
private theorem box36653_8_gram493_checked : box36653_8_gram493.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram492_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram493_run (by decide +kernel)

private def box36653_8_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram492_right.bind (run row36653Orientation.signs 8 0x504154864063654360526431543143806520532053a86184a35440636453654360524051543143803180326081306520532061203120321065436052405154314380318081502150))).map Grid.toRows)
private def box36653_8_gram494_run0 : Option (Grid 11) := box36653_8_gram494_run0Rows.map Grid.ofRows
private theorem box36653_8_gram494_run0_eq : (box36653_8_gram492_right.bind (run row36653Orientation.signs 8 0x504154864063654360526431543143806520532053a86184a35440636453654360524051543143803180326081306520532061203120321065436052405154314380318081502150)) = box36653_8_gram494_run0 := by decide +kernel

private def box36653_8_gram494_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram494_run0.bind (run row36653Orientation.signs 8 0x504154864063654360526431543143806520532053a86184a354406364536543605240515431438031803260813065205320612031203210))).map Grid.toRows)
private def box36653_8_gram494_run8 : Option (Grid 11) := box36653_8_gram494_run8Rows.map Grid.ofRows
private theorem box36653_8_gram494_run8_eq : (box36653_8_gram494_run0.bind (run row36653Orientation.signs 8 0x504154864063654360526431543143806520532053a86184a354406364536543605240515431438031803260813065205320612031203210)) = box36653_8_gram494_run8 := by decide +kernel

private def box36653_8_gram494_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram494_run8.bind (run row36653Orientation.signs 8 0x504154864063654360526431543143806520532053a86184a3544063645365436052405154314380))).map Grid.toRows)
private def box36653_8_gram494_run16 : Option (Grid 11) := box36653_8_gram494_run16Rows.map Grid.ofRows
private theorem box36653_8_gram494_run16_eq : (box36653_8_gram494_run8.bind (run row36653Orientation.signs 8 0x504154864063654360526431543143806520532053a86184a3544063645365436052405154314380)) = box36653_8_gram494_run16 := by decide +kernel

private def box36653_8_gram494_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram494_run16.bind (run row36653Orientation.signs 8 0x504154864063654360526431543143806520532053a86184))).map Grid.toRows)
private def box36653_8_gram494_run24 : Option (Grid 11) := box36653_8_gram494_run24Rows.map Grid.ofRows
private theorem box36653_8_gram494_run24_eq : (box36653_8_gram494_run16.bind (run row36653Orientation.signs 8 0x504154864063654360526431543143806520532053a86184)) = box36653_8_gram494_run24 := by decide +kernel

private def box36653_8_gram494_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram494_run24.bind (run row36653Orientation.signs 4 0x5041548640636543))).map Grid.toRows)
private def box36653_8_gram494_run32 : Option (Grid 11) := box36653_8_gram494_run32Rows.map Grid.ofRows
private theorem box36653_8_gram494_run32_eq : (box36653_8_gram494_run24.bind (run row36653Orientation.signs 4 0x5041548640636543)) = box36653_8_gram494_run32 := by decide +kernel

private theorem box36653_8_gram494_run : box36653_8_gram492_right.bind (run row36653Orientation.signs 36 0x504154864063654360526431543143806520532053a86184a35440636453654360524051543143803180326081306520532061203120321065436052405154314380318081502150) = box36653_8_gram494_run32 :=
  run_from_eq row36653Orientation.signs 8 28 0x504154864063654360526431543143806520532053a86184a35440636453654360524051543143803180326081306520532061203120321065436052405154314380318081502150 box36653_8_gram494_run0_eq (run_from_eq row36653Orientation.signs 8 20 0x504154864063654360526431543143806520532053a86184a354406364536543605240515431438031803260813065205320612031203210 box36653_8_gram494_run8_eq (run_from_eq row36653Orientation.signs 8 12 0x504154864063654360526431543143806520532053a86184a3544063645365436052405154314380 box36653_8_gram494_run16_eq (run_from_eq row36653Orientation.signs 8 4 0x504154864063654360526431543143806520532053a86184 box36653_8_gram494_run24_eq (box36653_8_gram494_run32_eq))))

def box36653_8_gram494 : Tree 11 := .close 36 0x504154864063654360526431543143806520532053a86184a35440636453654360524051543143803180326081306520532061203120321065436052405154314380318081502150
private theorem box36653_8_gram494_checked : box36653_8_gram494.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram492_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram494_run (by decide +kernel)

def box36653_8_gram492 : Tree 11 := .split 27 0x53a8a3846543605240515431438032606520532053a8a3846543605240515431438053a8a384654340515431438040515431312053a8 0 5 (185463671228634) box36653_8_gram493 box36653_8_gram494
private theorem box36653_8_gram492_checked : box36653_8_gram492.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram490_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram492_run box36653_8_gram492_left_eq box36653_8_gram492_right_eq box36653_8_gram493_checked box36653_8_gram494_checked

def box36653_8_gram490 : Tree 11 := .split 14 0x53a8a384438040515410405154104051326053203210608340833180 5 8 (-71858036567558) box36653_8_gram491 box36653_8_gram492
private theorem box36653_8_gram490_checked : box36653_8_gram490.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram470_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram490_run box36653_8_gram490_left_eq box36653_8_gram490_right_eq box36653_8_gram491_checked box36653_8_gram492_checked

def box36653_8_gram470 : Tree 11 := .split 2 0x42512150 0 8 (122349429750258) box36653_8_gram471 box36653_8_gram490
private theorem box36653_8_gram470_checked : box36653_8_gram470.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram450_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram470_run box36653_8_gram470_left_eq box36653_8_gram470_right_eq box36653_8_gram471_checked box36653_8_gram490_checked

def box36653_8_gram450 : Tree 11 := .split 0 0x0 0 5 (172840822932959) box36653_8_gram451 box36653_8_gram470
theorem box36653_8_gram450_checked : box36653_8_gram450.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram449_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram450_run box36653_8_gram450_left_eq box36653_8_gram450_right_eq box36653_8_gram451_checked box36653_8_gram470_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
