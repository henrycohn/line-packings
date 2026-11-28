module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

/-! # Gram checks for row 17503 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_3_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram447_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_3_gram448_run0 : Option (Grid 11) := box17503_3_gram448_run0Rows.map Grid.ofRows
private theorem box17503_3_gram448_run0_eq : (box17503_3_gram447_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_3_gram448_run0 := by decide +kernel

private theorem box17503_3_gram448_run : box17503_3_gram447_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_3_gram448_run0 :=
  box17503_3_gram448_run0_eq

private def box17503_3_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram448_run0 0 0 8 10 (-118754469714583) false).map Grid.toRows)
private def box17503_3_gram448_left : Option (Grid 11) := box17503_3_gram448_leftRows.map Grid.ofRows
private theorem box17503_3_gram448_left_eq : splitChild? row17503Orientation.signs box17503_3_gram448_run0 0 0 8 10 (-118754469714583) false = box17503_3_gram448_left := by decide +kernel

private def box17503_3_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram448_run0 0 0 8 10 (-118754469714583) true).map Grid.toRows)
private def box17503_3_gram448_right : Option (Grid 11) := box17503_3_gram448_rightRows.map Grid.ofRows
private theorem box17503_3_gram448_right_eq : splitChild? row17503Orientation.signs box17503_3_gram448_run0 0 0 8 10 (-118754469714583) true = box17503_3_gram448_right := by decide +kernel

private def box17503_3_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram448_left.bind (run row17503Orientation.signs 1 0x82a5))).map Grid.toRows)
private def box17503_3_gram449_run0 : Option (Grid 11) := box17503_3_gram449_run0Rows.map Grid.ofRows
private theorem box17503_3_gram449_run0_eq : (box17503_3_gram448_left.bind (run row17503Orientation.signs 1 0x82a5)) = box17503_3_gram449_run0 := by decide +kernel

private theorem box17503_3_gram449_run : box17503_3_gram448_left.bind (run row17503Orientation.signs 1 0x82a5) = box17503_3_gram449_run0 :=
  box17503_3_gram449_run0_eq

private def box17503_3_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram449_run0 0 0 1 8 (121256414159129) false).map Grid.toRows)
private def box17503_3_gram449_left : Option (Grid 11) := box17503_3_gram449_leftRows.map Grid.ofRows
private theorem box17503_3_gram449_left_eq : splitChild? row17503Orientation.signs box17503_3_gram449_run0 0 0 1 8 (121256414159129) false = box17503_3_gram449_left := by decide +kernel

private def box17503_3_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram449_run0 0 0 1 8 (121256414159129) true).map Grid.toRows)
private def box17503_3_gram449_right : Option (Grid 11) := box17503_3_gram449_rightRows.map Grid.ofRows
private theorem box17503_3_gram449_right_eq : splitChild? row17503Orientation.signs box17503_3_gram449_run0 0 0 1 8 (121256414159129) true = box17503_3_gram449_right := by decide +kernel

private def box17503_3_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram449_left.bind (run row17503Orientation.signs 6 0x518353a8a083a38187318031))).map Grid.toRows)
private def box17503_3_gram450_run0 : Option (Grid 11) := box17503_3_gram450_run0Rows.map Grid.ofRows
private theorem box17503_3_gram450_run0_eq : (box17503_3_gram449_left.bind (run row17503Orientation.signs 6 0x518353a8a083a38187318031)) = box17503_3_gram450_run0 := by decide +kernel

private theorem box17503_3_gram450_run : box17503_3_gram449_left.bind (run row17503Orientation.signs 6 0x518353a8a083a38187318031) = box17503_3_gram450_run0 :=
  box17503_3_gram450_run0_eq

private def box17503_3_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram450_run0 0 0 1 10 (105890682301289) false).map Grid.toRows)
private def box17503_3_gram450_left : Option (Grid 11) := box17503_3_gram450_leftRows.map Grid.ofRows
private theorem box17503_3_gram450_left_eq : splitChild? row17503Orientation.signs box17503_3_gram450_run0 0 0 1 10 (105890682301289) false = box17503_3_gram450_left := by decide +kernel

private def box17503_3_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram450_run0 0 0 1 10 (105890682301289) true).map Grid.toRows)
private def box17503_3_gram450_right : Option (Grid 11) := box17503_3_gram450_rightRows.map Grid.ofRows
private theorem box17503_3_gram450_right_eq : splitChild? row17503Orientation.signs box17503_3_gram450_run0 0 0 1 10 (105890682301289) true = box17503_3_gram450_right := by decide +kernel

private def box17503_3_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram450_left.bind (run row17503Orientation.signs 8 0x321032a921a99276a28572859781938182a08240a08742969276a2859184a97475a174a19781a37182717251873184a04210518771a49184708387a175a174a17481408184a075a851a887a384a1a381a0814081))).map Grid.toRows)
private def box17503_3_gram451_run0 : Option (Grid 11) := box17503_3_gram451_run0Rows.map Grid.ofRows
private theorem box17503_3_gram451_run0_eq : (box17503_3_gram450_left.bind (run row17503Orientation.signs 8 0x321032a921a99276a28572859781938182a08240a08742969276a2859184a97475a174a19781a37182717251873184a04210518771a49184708387a175a174a17481408184a075a851a887a384a1a381a0814081)) = box17503_3_gram451_run0 := by decide +kernel

private def box17503_3_gram451_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram451_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a28572859781938182a08240a08742969276a2859184a97475a174a19781a37182717251873184a04210518771a49184708387a175a174a174814081))).map Grid.toRows)
private def box17503_3_gram451_run8 : Option (Grid 11) := box17503_3_gram451_run8Rows.map Grid.ofRows
private theorem box17503_3_gram451_run8_eq : (box17503_3_gram451_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a28572859781938182a08240a08742969276a2859184a97475a174a19781a37182717251873184a04210518771a49184708387a175a174a174814081)) = box17503_3_gram451_run8 := by decide +kernel

private def box17503_3_gram451_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram451_run8.bind (run row17503Orientation.signs 8 0x321032a921a99276a28572859781938182a08240a08742969276a2859184a97475a174a19781a37182717251873184a042105187))).map Grid.toRows)
private def box17503_3_gram451_run16 : Option (Grid 11) := box17503_3_gram451_run16Rows.map Grid.ofRows
private theorem box17503_3_gram451_run16_eq : (box17503_3_gram451_run8.bind (run row17503Orientation.signs 8 0x321032a921a99276a28572859781938182a08240a08742969276a2859184a97475a174a19781a37182717251873184a042105187)) = box17503_3_gram451_run16 := by decide +kernel

private def box17503_3_gram451_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram451_run16.bind (run row17503Orientation.signs 8 0x321032a921a99276a28572859781938182a08240a08742969276a2859184a97475a174a1))).map Grid.toRows)
private def box17503_3_gram451_run24 : Option (Grid 11) := box17503_3_gram451_run24Rows.map Grid.ofRows
private theorem box17503_3_gram451_run24_eq : (box17503_3_gram451_run16.bind (run row17503Orientation.signs 8 0x321032a921a99276a28572859781938182a08240a08742969276a2859184a97475a174a1)) = box17503_3_gram451_run24 := by decide +kernel

private def box17503_3_gram451_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram451_run24.bind (run row17503Orientation.signs 8 0x321032a921a99276a28572859781938182a08240))).map Grid.toRows)
private def box17503_3_gram451_run32 : Option (Grid 11) := box17503_3_gram451_run32Rows.map Grid.ofRows
private theorem box17503_3_gram451_run32_eq : (box17503_3_gram451_run24.bind (run row17503Orientation.signs 8 0x321032a921a99276a28572859781938182a08240)) = box17503_3_gram451_run32 := by decide +kernel

private def box17503_3_gram451_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram451_run32.bind (run row17503Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box17503_3_gram451_run40 : Option (Grid 11) := box17503_3_gram451_run40Rows.map Grid.ofRows
private theorem box17503_3_gram451_run40_eq : (box17503_3_gram451_run32.bind (run row17503Orientation.signs 2 0x321032a9)) = box17503_3_gram451_run40 := by decide +kernel

private theorem box17503_3_gram451_run : box17503_3_gram450_left.bind (run row17503Orientation.signs 42 0x321032a921a99276a28572859781938182a08240a08742969276a2859184a97475a174a19781a37182717251873184a04210518771a49184708387a175a174a17481408184a075a851a887a384a1a381a0814081) = box17503_3_gram451_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x321032a921a99276a28572859781938182a08240a08742969276a2859184a97475a174a19781a37182717251873184a04210518771a49184708387a175a174a17481408184a075a851a887a384a1a381a0814081 box17503_3_gram451_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x321032a921a99276a28572859781938182a08240a08742969276a2859184a97475a174a19781a37182717251873184a04210518771a49184708387a175a174a174814081 box17503_3_gram451_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x321032a921a99276a28572859781938182a08240a08742969276a2859184a97475a174a19781a37182717251873184a042105187 box17503_3_gram451_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x321032a921a99276a28572859781938182a08240a08742969276a2859184a97475a174a1 box17503_3_gram451_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a921a99276a28572859781938182a08240 box17503_3_gram451_run32_eq (box17503_3_gram451_run40_eq)))))

def box17503_3_gram451 : Tree 11 := .close 42 0x321032a921a99276a28572859781938182a08240a08742969276a2859184a97475a174a19781a37182717251873184a04210518771a49184708387a175a174a17481408184a075a851a887a384a1a381a0814081
private theorem box17503_3_gram451_checked : box17503_3_gram451.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram450_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram451_run (by decide +kernel)

private def box17503_3_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram450_right.bind (run row17503Orientation.signs 6 0x4081904184a0408184a1a081))).map Grid.toRows)
private def box17503_3_gram452_run0 : Option (Grid 11) := box17503_3_gram452_run0Rows.map Grid.ofRows
private theorem box17503_3_gram452_run0_eq : (box17503_3_gram450_right.bind (run row17503Orientation.signs 6 0x4081904184a0408184a1a081)) = box17503_3_gram452_run0 := by decide +kernel

private theorem box17503_3_gram452_run : box17503_3_gram450_right.bind (run row17503Orientation.signs 6 0x4081904184a0408184a1a081) = box17503_3_gram452_run0 :=
  box17503_3_gram452_run0_eq

private def box17503_3_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram452_run0 0 0 8 10 (-131618257127875) false).map Grid.toRows)
private def box17503_3_gram452_left : Option (Grid 11) := box17503_3_gram452_leftRows.map Grid.ofRows
private theorem box17503_3_gram452_left_eq : splitChild? row17503Orientation.signs box17503_3_gram452_run0 0 0 8 10 (-131618257127875) false = box17503_3_gram452_left := by decide +kernel

private def box17503_3_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram452_run0 0 0 8 10 (-131618257127875) true).map Grid.toRows)
private def box17503_3_gram452_right : Option (Grid 11) := box17503_3_gram452_rightRows.map Grid.ofRows
private theorem box17503_3_gram452_right_eq : splitChild? row17503Orientation.signs box17503_3_gram452_run0 0 0 8 10 (-131618257127875) true = box17503_3_gram452_right := by decide +kernel

private def box17503_3_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram452_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a197818271a251218051a882a5918487a184a0a980))).map Grid.toRows)
private def box17503_3_gram453_run0 : Option (Grid 11) := box17503_3_gram453_run0Rows.map Grid.ofRows
private theorem box17503_3_gram453_run0_eq : (box17503_3_gram452_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a197818271a251218051a882a5918487a184a0a980)) = box17503_3_gram453_run0 := by decide +kernel

private def box17503_3_gram453_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram453_run0.bind (run row17503Orientation.signs 7 0x21a77296a28592a182a197818271))).map Grid.toRows)
private def box17503_3_gram453_run8 : Option (Grid 11) := box17503_3_gram453_run8Rows.map Grid.ofRows
private theorem box17503_3_gram453_run8_eq : (box17503_3_gram453_run0.bind (run row17503Orientation.signs 7 0x21a77296a28592a182a197818271)) = box17503_3_gram453_run8 := by decide +kernel

private theorem box17503_3_gram453_run : box17503_3_gram452_left.bind (run row17503Orientation.signs 15 0x21a77296a28592a182a197818271a251218051a882a5918487a184a0a980) = box17503_3_gram453_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x21a77296a28592a182a197818271a251218051a882a5918487a184a0a980 box17503_3_gram453_run0_eq (box17503_3_gram453_run8_eq)

def box17503_3_gram453 : Tree 11 := .close 15 0x21a77296a28592a182a197818271a251218051a882a5918487a184a0a980
private theorem box17503_3_gram453_checked : box17503_3_gram453.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram452_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram453_run (by decide +kernel)

private def box17503_3_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram452_right.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a2859184a98197818271725184a0215075a851a850a89184718387a184a1a081408184a0))).map Grid.toRows)
private def box17503_3_gram454_run0 : Option (Grid 11) := box17503_3_gram454_run0Rows.map Grid.ofRows
private theorem box17503_3_gram454_run0_eq : (box17503_3_gram452_right.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a2859184a98197818271725184a0215075a851a850a89184718387a184a1a081408184a0)) = box17503_3_gram454_run0 := by decide +kernel

private def box17503_3_gram454_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram454_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a2859184a98197818271725184a0215075a851a8))).map Grid.toRows)
private def box17503_3_gram454_run8 : Option (Grid 11) := box17503_3_gram454_run8Rows.map Grid.ofRows
private theorem box17503_3_gram454_run8_eq : (box17503_3_gram454_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a2859184a98197818271725184a0215075a851a8)) = box17503_3_gram454_run8 := by decide +kernel

private def box17503_3_gram454_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram454_run8.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a2859184))).map Grid.toRows)
private def box17503_3_gram454_run16 : Option (Grid 11) := box17503_3_gram454_run16Rows.map Grid.ofRows
private theorem box17503_3_gram454_run16_eq : (box17503_3_gram454_run8.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a2859184)) = box17503_3_gram454_run16 := by decide +kernel

private theorem box17503_3_gram454_run : box17503_3_gram452_right.bind (run row17503Orientation.signs 24 0x218021308210321021a99276a2859184a98197818271725184a0215075a851a850a89184718387a184a1a081408184a0) = box17503_3_gram454_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x218021308210321021a99276a2859184a98197818271725184a0215075a851a850a89184718387a184a1a081408184a0 box17503_3_gram454_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x218021308210321021a99276a2859184a98197818271725184a0215075a851a8 box17503_3_gram454_run8_eq (box17503_3_gram454_run16_eq))

def box17503_3_gram454 : Tree 11 := .close 24 0x218021308210321021a99276a2859184a98197818271725184a0215075a851a850a89184718387a184a1a081408184a0
private theorem box17503_3_gram454_checked : box17503_3_gram454.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram452_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram454_run (by decide +kernel)

def box17503_3_gram452 : Tree 11 := .split 6 0x4081904184a0408184a1a081 8 10 (-131618257127875) box17503_3_gram453 box17503_3_gram454
private theorem box17503_3_gram452_checked : box17503_3_gram452.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram450_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram452_run box17503_3_gram452_left_eq box17503_3_gram452_right_eq box17503_3_gram453_checked box17503_3_gram454_checked

def box17503_3_gram450 : Tree 11 := .split 6 0x518353a8a083a38187318031 1 10 (105890682301289) box17503_3_gram451 box17503_3_gram452
private theorem box17503_3_gram450_checked : box17503_3_gram450.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram449_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram450_run box17503_3_gram450_left_eq box17503_3_gram450_right_eq box17503_3_gram451_checked box17503_3_gram452_checked

private def box17503_3_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram449_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_3_gram455_run0 : Option (Grid 11) := box17503_3_gram455_run0Rows.map Grid.ofRows
private theorem box17503_3_gram455_run0_eq : (box17503_3_gram449_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_3_gram455_run0 := by decide +kernel

private theorem box17503_3_gram455_run : box17503_3_gram449_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_3_gram455_run0 :=
  box17503_3_gram455_run0_eq

private def box17503_3_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram455_run0 0 0 1 10 (105890682301289) false).map Grid.toRows)
private def box17503_3_gram455_left : Option (Grid 11) := box17503_3_gram455_leftRows.map Grid.ofRows
private theorem box17503_3_gram455_left_eq : splitChild? row17503Orientation.signs box17503_3_gram455_run0 0 0 1 10 (105890682301289) false = box17503_3_gram455_left := by decide +kernel

private def box17503_3_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram455_run0 0 0 1 10 (105890682301289) true).map Grid.toRows)
private def box17503_3_gram455_right : Option (Grid 11) := box17503_3_gram455_rightRows.map Grid.ofRows
private theorem box17503_3_gram455_right_eq : splitChild? row17503Orientation.signs box17503_3_gram455_run0 0 0 1 10 (105890682301289) true = box17503_3_gram455_right := by decide +kernel

private def box17503_3_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram455_left.bind (run row17503Orientation.signs 2 0xa031a381))).map Grid.toRows)
private def box17503_3_gram456_run0 : Option (Grid 11) := box17503_3_gram456_run0Rows.map Grid.ofRows
private theorem box17503_3_gram456_run0_eq : (box17503_3_gram455_left.bind (run row17503Orientation.signs 2 0xa031a381)) = box17503_3_gram456_run0 := by decide +kernel

private theorem box17503_3_gram456_run : box17503_3_gram455_left.bind (run row17503Orientation.signs 2 0xa031a381) = box17503_3_gram456_run0 :=
  box17503_3_gram456_run0_eq

private def box17503_3_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram456_run0 0 0 8 10 (-131618257127875) false).map Grid.toRows)
private def box17503_3_gram456_left : Option (Grid 11) := box17503_3_gram456_leftRows.map Grid.ofRows
private theorem box17503_3_gram456_left_eq : splitChild? row17503Orientation.signs box17503_3_gram456_run0 0 0 8 10 (-131618257127875) false = box17503_3_gram456_left := by decide +kernel

private def box17503_3_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram456_run0 0 0 8 10 (-131618257127875) true).map Grid.toRows)
private def box17503_3_gram456_right : Option (Grid 11) := box17503_3_gram456_rightRows.map Grid.ofRows
private theorem box17503_3_gram456_right_eq : splitChild? row17503Orientation.signs box17503_3_gram456_run0 0 0 8 10 (-131618257127875) true = box17503_3_gram456_right := by decide +kernel

private def box17503_3_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram456_left.bind (run row17503Orientation.signs 8 0x92819241823142a02130321021a932a842989276a985a285954397817251873182a021a053a887a175a1a371a25121a071a4875375a174a154a1a251215051a8745375a154a193814381512075a853a851a850a882a5918484a140a1a081))).map Grid.toRows)
private def box17503_3_gram457_run0 : Option (Grid 11) := box17503_3_gram457_run0Rows.map Grid.ofRows
private theorem box17503_3_gram457_run0_eq : (box17503_3_gram456_left.bind (run row17503Orientation.signs 8 0x92819241823142a02130321021a932a842989276a985a285954397817251873182a021a053a887a175a1a371a25121a071a4875375a174a154a1a251215051a8745375a154a193814381512075a853a851a850a882a5918484a140a1a081)) = box17503_3_gram457_run0 := by decide +kernel

private def box17503_3_gram457_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram457_run0.bind (run row17503Orientation.signs 8 0x92819241823142a02130321021a932a842989276a985a285954397817251873182a021a053a887a175a1a371a25121a071a4875375a174a154a1a251215051a8745375a154a193814381512075a8))).map Grid.toRows)
private def box17503_3_gram457_run8 : Option (Grid 11) := box17503_3_gram457_run8Rows.map Grid.ofRows
private theorem box17503_3_gram457_run8_eq : (box17503_3_gram457_run0.bind (run row17503Orientation.signs 8 0x92819241823142a02130321021a932a842989276a985a285954397817251873182a021a053a887a175a1a371a25121a071a4875375a174a154a1a251215051a8745375a154a193814381512075a8)) = box17503_3_gram457_run8 := by decide +kernel

private def box17503_3_gram457_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram457_run8.bind (run row17503Orientation.signs 8 0x92819241823142a02130321021a932a842989276a985a285954397817251873182a021a053a887a175a1a371a25121a071a4875375a174a154a1a2512150))).map Grid.toRows)
private def box17503_3_gram457_run16 : Option (Grid 11) := box17503_3_gram457_run16Rows.map Grid.ofRows
private theorem box17503_3_gram457_run16_eq : (box17503_3_gram457_run8.bind (run row17503Orientation.signs 8 0x92819241823142a02130321021a932a842989276a985a285954397817251873182a021a053a887a175a1a371a25121a071a4875375a174a154a1a2512150)) = box17503_3_gram457_run16 := by decide +kernel

private def box17503_3_gram457_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram457_run16.bind (run row17503Orientation.signs 8 0x92819241823142a02130321021a932a842989276a985a285954397817251873182a021a053a887a175a1a371a251))).map Grid.toRows)
private def box17503_3_gram457_run24 : Option (Grid 11) := box17503_3_gram457_run24Rows.map Grid.ofRows
private theorem box17503_3_gram457_run24_eq : (box17503_3_gram457_run16.bind (run row17503Orientation.signs 8 0x92819241823142a02130321021a932a842989276a985a285954397817251873182a021a053a887a175a1a371a251)) = box17503_3_gram457_run24 := by decide +kernel

private def box17503_3_gram457_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram457_run24.bind (run row17503Orientation.signs 8 0x92819241823142a02130321021a932a842989276a985a285954397817251))).map Grid.toRows)
private def box17503_3_gram457_run32 : Option (Grid 11) := box17503_3_gram457_run32Rows.map Grid.ofRows
private theorem box17503_3_gram457_run32_eq : (box17503_3_gram457_run24.bind (run row17503Orientation.signs 8 0x92819241823142a02130321021a932a842989276a985a285954397817251)) = box17503_3_gram457_run32 := by decide +kernel

private def box17503_3_gram457_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram457_run32.bind (run row17503Orientation.signs 7 0x92819241823142a02130321021a9))).map Grid.toRows)
private def box17503_3_gram457_run40 : Option (Grid 11) := box17503_3_gram457_run40Rows.map Grid.ofRows
private theorem box17503_3_gram457_run40_eq : (box17503_3_gram457_run32.bind (run row17503Orientation.signs 7 0x92819241823142a02130321021a9)) = box17503_3_gram457_run40 := by decide +kernel

private theorem box17503_3_gram457_run : box17503_3_gram456_left.bind (run row17503Orientation.signs 47 0x92819241823142a02130321021a932a842989276a985a285954397817251873182a021a053a887a175a1a371a25121a071a4875375a174a154a1a251215051a8745375a154a193814381512075a853a851a850a882a5918484a140a1a081) = box17503_3_gram457_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x92819241823142a02130321021a932a842989276a985a285954397817251873182a021a053a887a175a1a371a25121a071a4875375a174a154a1a251215051a8745375a154a193814381512075a853a851a850a882a5918484a140a1a081 box17503_3_gram457_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x92819241823142a02130321021a932a842989276a985a285954397817251873182a021a053a887a175a1a371a25121a071a4875375a174a154a1a251215051a8745375a154a193814381512075a8 box17503_3_gram457_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x92819241823142a02130321021a932a842989276a985a285954397817251873182a021a053a887a175a1a371a25121a071a4875375a174a154a1a2512150 box17503_3_gram457_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x92819241823142a02130321021a932a842989276a985a285954397817251873182a021a053a887a175a1a371a251 box17503_3_gram457_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x92819241823142a02130321021a932a842989276a985a285954397817251 box17503_3_gram457_run32_eq (box17503_3_gram457_run40_eq)))))

def box17503_3_gram457 : Tree 11 := .close 47 0x92819241823142a02130321021a932a842989276a985a285954397817251873182a021a053a887a175a1a371a25121a071a4875375a174a154a1a251215051a8745375a154a193814381512075a853a851a850a882a5918484a140a1a081
private theorem box17503_3_gram457_checked : box17503_3_gram457.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram456_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram457_run (by decide +kernel)

private def box17503_3_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram456_right.bind (run row17503Orientation.signs 8 0x312021a932a8927672a5a28575a1978182a0a98087a1a251904151a8918487a384a140a1a381a081))).map Grid.toRows)
private def box17503_3_gram458_run0 : Option (Grid 11) := box17503_3_gram458_run0Rows.map Grid.ofRows
private theorem box17503_3_gram458_run0_eq : (box17503_3_gram456_right.bind (run row17503Orientation.signs 8 0x312021a932a8927672a5a28575a1978182a0a98087a1a251904151a8918487a384a140a1a381a081)) = box17503_3_gram458_run0 := by decide +kernel

private def box17503_3_gram458_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram458_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927672a5a28575a1978182a0a98087a1a251))).map Grid.toRows)
private def box17503_3_gram458_run8 : Option (Grid 11) := box17503_3_gram458_run8Rows.map Grid.ofRows
private theorem box17503_3_gram458_run8_eq : (box17503_3_gram458_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927672a5a28575a1978182a0a98087a1a251)) = box17503_3_gram458_run8 := by decide +kernel

private def box17503_3_gram458_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram458_run8.bind (run row17503Orientation.signs 4 0x312021a932a89276))).map Grid.toRows)
private def box17503_3_gram458_run16 : Option (Grid 11) := box17503_3_gram458_run16Rows.map Grid.ofRows
private theorem box17503_3_gram458_run16_eq : (box17503_3_gram458_run8.bind (run row17503Orientation.signs 4 0x312021a932a89276)) = box17503_3_gram458_run16 := by decide +kernel

private theorem box17503_3_gram458_run : box17503_3_gram456_right.bind (run row17503Orientation.signs 20 0x312021a932a8927672a5a28575a1978182a0a98087a1a251904151a8918487a384a140a1a381a081) = box17503_3_gram458_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x312021a932a8927672a5a28575a1978182a0a98087a1a251904151a8918487a384a140a1a381a081 box17503_3_gram458_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x312021a932a8927672a5a28575a1978182a0a98087a1a251 box17503_3_gram458_run8_eq (box17503_3_gram458_run16_eq))

def box17503_3_gram458 : Tree 11 := .close 20 0x312021a932a8927672a5a28575a1978182a0a98087a1a251904151a8918487a384a140a1a381a081
private theorem box17503_3_gram458_checked : box17503_3_gram458.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram456_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram458_run (by decide +kernel)

def box17503_3_gram456 : Tree 11 := .split 2 0xa031a381 8 10 (-131618257127875) box17503_3_gram457 box17503_3_gram458
private theorem box17503_3_gram456_checked : box17503_3_gram456.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram455_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram456_run box17503_3_gram456_left_eq box17503_3_gram456_right_eq box17503_3_gram457_checked box17503_3_gram458_checked

private def box17503_3_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram455_right.bind (run row17503Orientation.signs 5 0xa981438191a451a484a1))).map Grid.toRows)
private def box17503_3_gram459_run0 : Option (Grid 11) := box17503_3_gram459_run0Rows.map Grid.ofRows
private theorem box17503_3_gram459_run0_eq : (box17503_3_gram455_right.bind (run row17503Orientation.signs 5 0xa981438191a451a484a1)) = box17503_3_gram459_run0 := by decide +kernel

private theorem box17503_3_gram459_run : box17503_3_gram455_right.bind (run row17503Orientation.signs 5 0xa981438191a451a484a1) = box17503_3_gram459_run0 :=
  box17503_3_gram459_run0_eq

private def box17503_3_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram459_run0 0 0 8 10 (-131618257127875) false).map Grid.toRows)
private def box17503_3_gram459_left : Option (Grid 11) := box17503_3_gram459_leftRows.map Grid.ofRows
private theorem box17503_3_gram459_left_eq : splitChild? row17503Orientation.signs box17503_3_gram459_run0 0 0 8 10 (-131618257127875) false = box17503_3_gram459_left := by decide +kernel

private def box17503_3_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram459_run0 0 0 8 10 (-131618257127875) true).map Grid.toRows)
private def box17503_3_gram459_right : Option (Grid 11) := box17503_3_gram459_rightRows.map Grid.ofRows
private theorem box17503_3_gram459_right_eq : splitChild? row17503Orientation.signs box17503_3_gram459_run0 0 0 8 10 (-131618257127875) true = box17503_3_gram459_right := by decide +kernel

private def box17503_3_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram459_left.bind (run row17503Orientation.signs 5 0x82a5a285748387a184a1))).map Grid.toRows)
private def box17503_3_gram460_run0 : Option (Grid 11) := box17503_3_gram460_run0Rows.map Grid.ofRows
private theorem box17503_3_gram460_run0_eq : (box17503_3_gram459_left.bind (run row17503Orientation.signs 5 0x82a5a285748387a184a1)) = box17503_3_gram460_run0 := by decide +kernel

private theorem box17503_3_gram460_run : box17503_3_gram459_left.bind (run row17503Orientation.signs 5 0x82a5a285748387a184a1) = box17503_3_gram460_run0 :=
  box17503_3_gram460_run0_eq

private def box17503_3_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram460_run0 0 0 1 8 (133703210831663) false).map Grid.toRows)
private def box17503_3_gram460_left : Option (Grid 11) := box17503_3_gram460_leftRows.map Grid.ofRows
private theorem box17503_3_gram460_left_eq : splitChild? row17503Orientation.signs box17503_3_gram460_run0 0 0 1 8 (133703210831663) false = box17503_3_gram460_left := by decide +kernel

private def box17503_3_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram460_run0 0 0 1 8 (133703210831663) true).map Grid.toRows)
private def box17503_3_gram460_right : Option (Grid 11) := box17503_3_gram460_rightRows.map Grid.ofRows
private theorem box17503_3_gram460_right_eq : splitChild? row17503Orientation.signs box17503_3_gram460_run0 0 0 1 8 (133703210831663) true = box17503_3_gram460_right := by decide +kernel

private def box17503_3_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram460_left.bind (run row17503Orientation.signs 8 0x927672a5a28575a192a19781a251873182a02180215051a850a871a4918487a384a174a1a9817481a381a0818031))).map Grid.toRows)
private def box17503_3_gram461_run0 : Option (Grid 11) := box17503_3_gram461_run0Rows.map Grid.ofRows
private theorem box17503_3_gram461_run0_eq : (box17503_3_gram460_left.bind (run row17503Orientation.signs 8 0x927672a5a28575a192a19781a251873182a02180215051a850a871a4918487a384a174a1a9817481a381a0818031)) = box17503_3_gram461_run0 := by decide +kernel

private def box17503_3_gram461_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram461_run0.bind (run row17503Orientation.signs 8 0x927672a5a28575a192a19781a251873182a02180215051a850a871a49184))).map Grid.toRows)
private def box17503_3_gram461_run8 : Option (Grid 11) := box17503_3_gram461_run8Rows.map Grid.ofRows
private theorem box17503_3_gram461_run8_eq : (box17503_3_gram461_run0.bind (run row17503Orientation.signs 8 0x927672a5a28575a192a19781a251873182a02180215051a850a871a49184)) = box17503_3_gram461_run8 := by decide +kernel

private def box17503_3_gram461_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram461_run8.bind (run row17503Orientation.signs 7 0x927672a5a28575a192a19781a251))).map Grid.toRows)
private def box17503_3_gram461_run16 : Option (Grid 11) := box17503_3_gram461_run16Rows.map Grid.ofRows
private theorem box17503_3_gram461_run16_eq : (box17503_3_gram461_run8.bind (run row17503Orientation.signs 7 0x927672a5a28575a192a19781a251)) = box17503_3_gram461_run16 := by decide +kernel

private theorem box17503_3_gram461_run : box17503_3_gram460_left.bind (run row17503Orientation.signs 23 0x927672a5a28575a192a19781a251873182a02180215051a850a871a4918487a384a174a1a9817481a381a0818031) = box17503_3_gram461_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x927672a5a28575a192a19781a251873182a02180215051a850a871a4918487a384a174a1a9817481a381a0818031 box17503_3_gram461_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x927672a5a28575a192a19781a251873182a02180215051a850a871a49184 box17503_3_gram461_run8_eq (box17503_3_gram461_run16_eq))

def box17503_3_gram461 : Tree 11 := .close 23 0x927672a5a28575a192a19781a251873182a02180215051a850a871a4918487a384a174a1a9817481a381a0818031
private theorem box17503_3_gram461_checked : box17503_3_gram461.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram460_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram461_run (by decide +kernel)

private def box17503_3_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram460_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a2512180215051a850a851987183954387a154a1a081a941a03153a891a851a871a487a374a17481a381938143818031))).map Grid.toRows)
private def box17503_3_gram462_run0 : Option (Grid 11) := box17503_3_gram462_run0Rows.map Grid.ofRows
private theorem box17503_3_gram462_run0_eq : (box17503_3_gram460_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a2512180215051a850a851987183954387a154a1a081a941a03153a891a851a871a487a374a17481a381938143818031)) = box17503_3_gram462_run0 := by decide +kernel

private def box17503_3_gram462_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram462_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a2512180215051a850a851987183954387a154a1a081a941a03153a891a851a8))).map Grid.toRows)
private def box17503_3_gram462_run8 : Option (Grid 11) := box17503_3_gram462_run8Rows.map Grid.ofRows
private theorem box17503_3_gram462_run8_eq : (box17503_3_gram462_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a2512180215051a850a851987183954387a154a1a081a941a03153a891a851a8)) = box17503_3_gram462_run8 := by decide +kernel

private def box17503_3_gram462_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram462_run8.bind (run row17503Orientation.signs 8 0x927697a192a172a1a2512180215051a850a8519871839543))).map Grid.toRows)
private def box17503_3_gram462_run16 : Option (Grid 11) := box17503_3_gram462_run16Rows.map Grid.ofRows
private theorem box17503_3_gram462_run16_eq : (box17503_3_gram462_run8.bind (run row17503Orientation.signs 8 0x927697a192a172a1a2512180215051a850a8519871839543)) = box17503_3_gram462_run16 := by decide +kernel

private def box17503_3_gram462_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram462_run16.bind (run row17503Orientation.signs 4 0x927697a192a172a1))).map Grid.toRows)
private def box17503_3_gram462_run24 : Option (Grid 11) := box17503_3_gram462_run24Rows.map Grid.ofRows
private theorem box17503_3_gram462_run24_eq : (box17503_3_gram462_run16.bind (run row17503Orientation.signs 4 0x927697a192a172a1)) = box17503_3_gram462_run24 := by decide +kernel

private theorem box17503_3_gram462_run : box17503_3_gram460_right.bind (run row17503Orientation.signs 28 0x927697a192a172a1a2512180215051a850a851987183954387a154a1a081a941a03153a891a851a871a487a374a17481a381938143818031) = box17503_3_gram462_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x927697a192a172a1a2512180215051a850a851987183954387a154a1a081a941a03153a891a851a871a487a374a17481a381938143818031 box17503_3_gram462_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x927697a192a172a1a2512180215051a850a851987183954387a154a1a081a941a03153a891a851a8 box17503_3_gram462_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x927697a192a172a1a2512180215051a850a8519871839543 box17503_3_gram462_run16_eq (box17503_3_gram462_run24_eq)))

def box17503_3_gram462 : Tree 11 := .close 28 0x927697a192a172a1a2512180215051a850a851987183954387a154a1a081a941a03153a891a851a871a487a374a17481a381938143818031
private theorem box17503_3_gram462_checked : box17503_3_gram462.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram460_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram462_run (by decide +kernel)

def box17503_3_gram460 : Tree 11 := .split 5 0x82a5a285748387a184a1 1 8 (133703210831663) box17503_3_gram461 box17503_3_gram462
private theorem box17503_3_gram460_checked : box17503_3_gram460.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram459_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram460_run box17503_3_gram460_left_eq box17503_3_gram460_right_eq box17503_3_gram461_checked box17503_3_gram462_checked

private def box17503_3_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram459_right.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592a172a142a19781873182a0213032a8a28587a174a1a371425182a087a571a4745375a154a1a081a251a03175a853a891a851a884a1a381))).map Grid.toRows)
private def box17503_3_gram463_run0 : Option (Grid 11) := box17503_3_gram463_run0Rows.map Grid.ofRows
private theorem box17503_3_gram463_run0_eq : (box17503_3_gram459_right.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592a172a142a19781873182a0213032a8a28587a174a1a371425182a087a571a4745375a154a1a081a251a03175a853a891a851a884a1a381)) = box17503_3_gram463_run0 := by decide +kernel

private def box17503_3_gram463_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram463_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592a172a142a19781873182a0213032a8a28587a174a1a371425182a087a571a4745375a154a1a081))).map Grid.toRows)
private def box17503_3_gram463_run8 : Option (Grid 11) := box17503_3_gram463_run8Rows.map Grid.ofRows
private theorem box17503_3_gram463_run8_eq : (box17503_3_gram463_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592a172a142a19781873182a0213032a8a28587a174a1a371425182a087a571a4745375a154a1a081)) = box17503_3_gram463_run8 := by decide +kernel

private def box17503_3_gram463_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram463_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592a172a142a19781873182a0213032a8a28587a174a1a371))).map Grid.toRows)
private def box17503_3_gram463_run16 : Option (Grid 11) := box17503_3_gram463_run16Rows.map Grid.ofRows
private theorem box17503_3_gram463_run16_eq : (box17503_3_gram463_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592a172a142a19781873182a0213032a8a28587a174a1a371)) = box17503_3_gram463_run16 := by decide +kernel

private def box17503_3_gram463_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram463_run16.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592a172a142a19781))).map Grid.toRows)
private def box17503_3_gram463_run24 : Option (Grid 11) := box17503_3_gram463_run24Rows.map Grid.ofRows
private theorem box17503_3_gram463_run24_eq : (box17503_3_gram463_run16.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592a172a142a19781)) = box17503_3_gram463_run24 := by decide +kernel

private def box17503_3_gram463_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram463_run24.bind (run row17503Orientation.signs 2 0x429882a7))).map Grid.toRows)
private def box17503_3_gram463_run32 : Option (Grid 11) := box17503_3_gram463_run32Rows.map Grid.ofRows
private theorem box17503_3_gram463_run32_eq : (box17503_3_gram463_run24.bind (run row17503Orientation.signs 2 0x429882a7)) = box17503_3_gram463_run32 := by decide +kernel

private theorem box17503_3_gram463_run : box17503_3_gram459_right.bind (run row17503Orientation.signs 34 0x429882a742a772969276a28592a172a142a19781873182a0213032a8a28587a174a1a371425182a087a571a4745375a154a1a081a251a03175a853a891a851a884a1a381) = box17503_3_gram463_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x429882a742a772969276a28592a172a142a19781873182a0213032a8a28587a174a1a371425182a087a571a4745375a154a1a081a251a03175a853a891a851a884a1a381 box17503_3_gram463_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x429882a742a772969276a28592a172a142a19781873182a0213032a8a28587a174a1a371425182a087a571a4745375a154a1a081 box17503_3_gram463_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x429882a742a772969276a28592a172a142a19781873182a0213032a8a28587a174a1a371 box17503_3_gram463_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x429882a742a772969276a28592a172a142a19781 box17503_3_gram463_run24_eq (box17503_3_gram463_run32_eq))))

def box17503_3_gram463 : Tree 11 := .close 34 0x429882a742a772969276a28592a172a142a19781873182a0213032a8a28587a174a1a371425182a087a571a4745375a154a1a081a251a03175a853a891a851a884a1a381
private theorem box17503_3_gram463_checked : box17503_3_gram463.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram459_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram463_run (by decide +kernel)

def box17503_3_gram459 : Tree 11 := .split 5 0xa981438191a451a484a1 8 10 (-131618257127875) box17503_3_gram460 box17503_3_gram463
private theorem box17503_3_gram459_checked : box17503_3_gram459.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram455_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram459_run box17503_3_gram459_left_eq box17503_3_gram459_right_eq box17503_3_gram460_checked box17503_3_gram463_checked

def box17503_3_gram455 : Tree 11 := .split 1 0x8031 1 10 (105890682301289) box17503_3_gram456 box17503_3_gram459
private theorem box17503_3_gram455_checked : box17503_3_gram455.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram449_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram455_run box17503_3_gram455_left_eq box17503_3_gram455_right_eq box17503_3_gram456_checked box17503_3_gram459_checked

def box17503_3_gram449 : Tree 11 := .split 1 0x82a5 1 8 (121256414159129) box17503_3_gram450 box17503_3_gram455
private theorem box17503_3_gram449_checked : box17503_3_gram449.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram448_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram449_run box17503_3_gram449_left_eq box17503_3_gram449_right_eq box17503_3_gram450_checked box17503_3_gram455_checked

private theorem box17503_3_gram464_run : box17503_3_gram448_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram448_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram448_right

private def box17503_3_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram448_right 0 0 1 8 (121256414159129) false).map Grid.toRows)
private def box17503_3_gram464_left : Option (Grid 11) := box17503_3_gram464_leftRows.map Grid.ofRows
private theorem box17503_3_gram464_left_eq : splitChild? row17503Orientation.signs box17503_3_gram448_right 0 0 1 8 (121256414159129) false = box17503_3_gram464_left := by decide +kernel

private def box17503_3_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram448_right 0 0 1 8 (121256414159129) true).map Grid.toRows)
private def box17503_3_gram464_right : Option (Grid 11) := box17503_3_gram464_rightRows.map Grid.ofRows
private theorem box17503_3_gram464_right_eq : splitChild? row17503Orientation.signs box17503_3_gram448_right 0 0 1 8 (121256414159129) true = box17503_3_gram464_right := by decide +kernel

private def box17503_3_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram464_left.bind (run row17503Orientation.signs 8 0x408184a04081904184a09184408184a0a081408187a3a08384a1a38187318031))).map Grid.toRows)
private def box17503_3_gram465_run0 : Option (Grid 11) := box17503_3_gram465_run0Rows.map Grid.ofRows
private theorem box17503_3_gram465_run0_eq : (box17503_3_gram464_left.bind (run row17503Orientation.signs 8 0x408184a04081904184a09184408184a0a081408187a3a08384a1a38187318031)) = box17503_3_gram465_run0 := by decide +kernel

private def box17503_3_gram465_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram465_run0.bind (run row17503Orientation.signs 8 0x408184a04081904184a09184408184a0))).map Grid.toRows)
private def box17503_3_gram465_run8 : Option (Grid 11) := box17503_3_gram465_run8Rows.map Grid.ofRows
private theorem box17503_3_gram465_run8_eq : (box17503_3_gram465_run0.bind (run row17503Orientation.signs 8 0x408184a04081904184a09184408184a0)) = box17503_3_gram465_run8 := by decide +kernel

private theorem box17503_3_gram465_run : box17503_3_gram464_left.bind (run row17503Orientation.signs 16 0x408184a04081904184a09184408184a0a081408187a3a08384a1a38187318031) = box17503_3_gram465_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x408184a04081904184a09184408184a0a081408187a3a08384a1a38187318031 box17503_3_gram465_run0_eq (box17503_3_gram465_run8_eq)

private def box17503_3_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram465_run8 0 0 8 10 (-105890682301291) false).map Grid.toRows)
private def box17503_3_gram465_left : Option (Grid 11) := box17503_3_gram465_leftRows.map Grid.ofRows
private theorem box17503_3_gram465_left_eq : splitChild? row17503Orientation.signs box17503_3_gram465_run8 0 0 8 10 (-105890682301291) false = box17503_3_gram465_left := by decide +kernel

private def box17503_3_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram465_run8 0 0 8 10 (-105890682301291) true).map Grid.toRows)
private def box17503_3_gram465_right : Option (Grid 11) := box17503_3_gram465_rightRows.map Grid.ofRows
private theorem box17503_3_gram465_right_eq : splitChild? row17503Orientation.signs box17503_3_gram465_run8 0 0 8 10 (-105890682301291) true = box17503_3_gram465_right := by decide +kernel

private def box17503_3_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram465_left.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285a9849184978182717251873184a0215075a851a870a850a8a08782a591847183708387a1408184a0))).map Grid.toRows)
private def box17503_3_gram466_run0 : Option (Grid 11) := box17503_3_gram466_run0Rows.map Grid.ofRows
private theorem box17503_3_gram466_run0_eq : (box17503_3_gram465_left.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285a9849184978182717251873184a0215075a851a870a850a8a08782a591847183708387a1408184a0)) = box17503_3_gram466_run0 := by decide +kernel

private def box17503_3_gram466_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram466_run0.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285a9849184978182717251873184a0215075a851a870a850a8))).map Grid.toRows)
private def box17503_3_gram466_run8 : Option (Grid 11) := box17503_3_gram466_run8Rows.map Grid.ofRows
private theorem box17503_3_gram466_run8_eq : (box17503_3_gram466_run0.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285a9849184978182717251873184a0215075a851a870a850a8)) = box17503_3_gram466_run8 := by decide +kernel

private def box17503_3_gram466_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram466_run8.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285a984918497818271))).map Grid.toRows)
private def box17503_3_gram466_run16 : Option (Grid 11) := box17503_3_gram466_run16Rows.map Grid.ofRows
private theorem box17503_3_gram466_run16_eq : (box17503_3_gram466_run8.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285a984918497818271)) = box17503_3_gram466_run16 := by decide +kernel

private def box17503_3_gram466_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram466_run16.bind (run row17503Orientation.signs 2 0xa21021a9))).map Grid.toRows)
private def box17503_3_gram466_run24 : Option (Grid 11) := box17503_3_gram466_run24Rows.map Grid.ofRows
private theorem box17503_3_gram466_run24_eq : (box17503_3_gram466_run16.bind (run row17503Orientation.signs 2 0xa21021a9)) = box17503_3_gram466_run24 := by decide +kernel

private theorem box17503_3_gram466_run : box17503_3_gram465_left.bind (run row17503Orientation.signs 26 0xa21021a9a0879276a2857285a9849184978182717251873184a0215075a851a870a850a8a08782a591847183708387a1408184a0) = box17503_3_gram466_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa21021a9a0879276a2857285a9849184978182717251873184a0215075a851a870a850a8a08782a591847183708387a1408184a0 box17503_3_gram466_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa21021a9a0879276a2857285a9849184978182717251873184a0215075a851a870a850a8 box17503_3_gram466_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa21021a9a0879276a2857285a984918497818271 box17503_3_gram466_run16_eq (box17503_3_gram466_run24_eq)))

def box17503_3_gram466 : Tree 11 := .close 26 0xa21021a9a0879276a2857285a9849184978182717251873184a0215075a851a870a850a8a08782a591847183708387a1408184a0
private theorem box17503_3_gram466_checked : box17503_3_gram466.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram465_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram466_run (by decide +kernel)

private def box17503_3_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram465_right.bind (run row17503Orientation.signs 8 0x7296728592a197818271a2517251a980215075a851a850a85187a087918490847183708387a1a08184a0))).map Grid.toRows)
private def box17503_3_gram467_run0 : Option (Grid 11) := box17503_3_gram467_run0Rows.map Grid.ofRows
private theorem box17503_3_gram467_run0_eq : (box17503_3_gram465_right.bind (run row17503Orientation.signs 8 0x7296728592a197818271a2517251a980215075a851a850a85187a087918490847183708387a1a08184a0)) = box17503_3_gram467_run0 := by decide +kernel

private def box17503_3_gram467_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram467_run0.bind (run row17503Orientation.signs 8 0x7296728592a197818271a2517251a980215075a851a850a85187))).map Grid.toRows)
private def box17503_3_gram467_run8 : Option (Grid 11) := box17503_3_gram467_run8Rows.map Grid.ofRows
private theorem box17503_3_gram467_run8_eq : (box17503_3_gram467_run0.bind (run row17503Orientation.signs 8 0x7296728592a197818271a2517251a980215075a851a850a85187)) = box17503_3_gram467_run8 := by decide +kernel

private def box17503_3_gram467_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram467_run8.bind (run row17503Orientation.signs 5 0x7296728592a197818271))).map Grid.toRows)
private def box17503_3_gram467_run16 : Option (Grid 11) := box17503_3_gram467_run16Rows.map Grid.ofRows
private theorem box17503_3_gram467_run16_eq : (box17503_3_gram467_run8.bind (run row17503Orientation.signs 5 0x7296728592a197818271)) = box17503_3_gram467_run16 := by decide +kernel

private theorem box17503_3_gram467_run : box17503_3_gram465_right.bind (run row17503Orientation.signs 21 0x7296728592a197818271a2517251a980215075a851a850a85187a087918490847183708387a1a08184a0) = box17503_3_gram467_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x7296728592a197818271a2517251a980215075a851a850a85187a087918490847183708387a1a08184a0 box17503_3_gram467_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x7296728592a197818271a2517251a980215075a851a850a85187 box17503_3_gram467_run8_eq (box17503_3_gram467_run16_eq))

def box17503_3_gram467 : Tree 11 := .close 21 0x7296728592a197818271a2517251a980215075a851a850a85187a087918490847183708387a1a08184a0
private theorem box17503_3_gram467_checked : box17503_3_gram467.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram465_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram467_run (by decide +kernel)

def box17503_3_gram465 : Tree 11 := .split 16 0x408184a04081904184a09184408184a0a081408187a3a08384a1a38187318031 8 10 (-105890682301291) box17503_3_gram466 box17503_3_gram467
private theorem box17503_3_gram465_checked : box17503_3_gram465.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram464_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram465_run box17503_3_gram465_left_eq box17503_3_gram465_right_eq box17503_3_gram466_checked box17503_3_gram467_checked

private def box17503_3_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram464_right.bind (run row17503Orientation.signs 3 0xa083a3818031))).map Grid.toRows)
private def box17503_3_gram468_run0 : Option (Grid 11) := box17503_3_gram468_run0Rows.map Grid.ofRows
private theorem box17503_3_gram468_run0_eq : (box17503_3_gram464_right.bind (run row17503Orientation.signs 3 0xa083a3818031)) = box17503_3_gram468_run0 := by decide +kernel

private theorem box17503_3_gram468_run : box17503_3_gram464_right.bind (run row17503Orientation.signs 3 0xa083a3818031) = box17503_3_gram468_run0 :=
  box17503_3_gram468_run0_eq

private def box17503_3_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram468_run0 0 0 8 10 (-105890682301291) false).map Grid.toRows)
private def box17503_3_gram468_left : Option (Grid 11) := box17503_3_gram468_leftRows.map Grid.ofRows
private theorem box17503_3_gram468_left_eq : splitChild? row17503Orientation.signs box17503_3_gram468_run0 0 0 8 10 (-105890682301291) false = box17503_3_gram468_left := by decide +kernel

private def box17503_3_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram468_run0 0 0 8 10 (-105890682301291) true).map Grid.toRows)
private def box17503_3_gram468_right : Option (Grid 11) := box17503_3_gram468_rightRows.map Grid.ofRows
private theorem box17503_3_gram468_right_eq : splitChild? row17503Orientation.signs box17503_3_gram468_run0 0 0 8 10 (-105890682301291) true = box17503_3_gram468_right := by decide +kernel

private def box17503_3_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram468_left.bind (run row17503Orientation.signs 8 0x745187a575a154a151a8518375a853a8))).map Grid.toRows)
private def box17503_3_gram469_run0 : Option (Grid 11) := box17503_3_gram469_run0Rows.map Grid.ofRows
private theorem box17503_3_gram469_run0_eq : (box17503_3_gram468_left.bind (run row17503Orientation.signs 8 0x745187a575a154a151a8518375a853a8)) = box17503_3_gram469_run0 := by decide +kernel

private theorem box17503_3_gram469_run : box17503_3_gram468_left.bind (run row17503Orientation.signs 8 0x745187a575a154a151a8518375a853a8) = box17503_3_gram469_run0 :=
  box17503_3_gram469_run0_eq

private def box17503_3_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram469_run0 0 0 1 10 (105890682301289) false).map Grid.toRows)
private def box17503_3_gram469_left : Option (Grid 11) := box17503_3_gram469_leftRows.map Grid.ofRows
private theorem box17503_3_gram469_left_eq : splitChild? row17503Orientation.signs box17503_3_gram469_run0 0 0 1 10 (105890682301289) false = box17503_3_gram469_left := by decide +kernel

private def box17503_3_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram469_run0 0 0 1 10 (105890682301289) true).map Grid.toRows)
private def box17503_3_gram469_right : Option (Grid 11) := box17503_3_gram469_rightRows.map Grid.ofRows
private theorem box17503_3_gram469_right_eq : splitChild? row17503Orientation.signs box17503_3_gram469_run0 0 0 1 10 (105890682301289) true = box17503_3_gram469_right := by decide +kernel

private def box17503_3_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram469_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97474a1978182a087a175a184a1a081a251))).map Grid.toRows)
private def box17503_3_gram470_run0 : Option (Grid 11) := box17503_3_gram470_run0Rows.map Grid.ofRows
private theorem box17503_3_gram470_run0_eq : (box17503_3_gram469_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97474a1978182a087a175a184a1a081a251)) = box17503_3_gram470_run0 := by decide +kernel

private def box17503_3_gram470_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram470_run0.bind (run row17503Orientation.signs 7 0xa21021a99276a28572859184a974))).map Grid.toRows)
private def box17503_3_gram470_run8 : Option (Grid 11) := box17503_3_gram470_run8Rows.map Grid.ofRows
private theorem box17503_3_gram470_run8_eq : (box17503_3_gram470_run0.bind (run row17503Orientation.signs 7 0xa21021a99276a28572859184a974)) = box17503_3_gram470_run8 := by decide +kernel

private theorem box17503_3_gram470_run : box17503_3_gram469_left.bind (run row17503Orientation.signs 15 0xa21021a99276a28572859184a97474a1978182a087a175a184a1a081a251) = box17503_3_gram470_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa21021a99276a28572859184a97474a1978182a087a175a184a1a081a251 box17503_3_gram470_run0_eq (box17503_3_gram470_run8_eq)

def box17503_3_gram470 : Tree 11 := .close 15 0xa21021a99276a28572859184a97474a1978182a087a175a184a1a081a251
private theorem box17503_3_gram470_checked : box17503_3_gram470.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram469_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram470_run (by decide +kernel)

private def box17503_3_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram469_right.bind (run row17503Orientation.signs 8 0x429842a772969276a2859285954372a182a042a0213053a832a8a28597a474a154a1938143814081a37182a051a882a571a4918484a174a1a081a251))).map Grid.toRows)
private def box17503_3_gram471_run0 : Option (Grid 11) := box17503_3_gram471_run0Rows.map Grid.ofRows
private theorem box17503_3_gram471_run0_eq : (box17503_3_gram469_right.bind (run row17503Orientation.signs 8 0x429842a772969276a2859285954372a182a042a0213053a832a8a28597a474a154a1938143814081a37182a051a882a571a4918484a174a1a081a251)) = box17503_3_gram471_run0 := by decide +kernel

private def box17503_3_gram471_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram471_run0.bind (run row17503Orientation.signs 8 0x429842a772969276a2859285954372a182a042a0213053a832a8a28597a474a154a1938143814081a37182a0))).map Grid.toRows)
private def box17503_3_gram471_run8 : Option (Grid 11) := box17503_3_gram471_run8Rows.map Grid.ofRows
private theorem box17503_3_gram471_run8_eq : (box17503_3_gram471_run0.bind (run row17503Orientation.signs 8 0x429842a772969276a2859285954372a182a042a0213053a832a8a28597a474a154a1938143814081a37182a0)) = box17503_3_gram471_run8 := by decide +kernel

private def box17503_3_gram471_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram471_run8.bind (run row17503Orientation.signs 8 0x429842a772969276a2859285954372a182a042a0213053a832a8a285))).map Grid.toRows)
private def box17503_3_gram471_run16 : Option (Grid 11) := box17503_3_gram471_run16Rows.map Grid.ofRows
private theorem box17503_3_gram471_run16_eq : (box17503_3_gram471_run8.bind (run row17503Orientation.signs 8 0x429842a772969276a2859285954372a182a042a0213053a832a8a285)) = box17503_3_gram471_run16 := by decide +kernel

private def box17503_3_gram471_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram471_run16.bind (run row17503Orientation.signs 6 0x429842a772969276a2859285))).map Grid.toRows)
private def box17503_3_gram471_run24 : Option (Grid 11) := box17503_3_gram471_run24Rows.map Grid.ofRows
private theorem box17503_3_gram471_run24_eq : (box17503_3_gram471_run16.bind (run row17503Orientation.signs 6 0x429842a772969276a2859285)) = box17503_3_gram471_run24 := by decide +kernel

private theorem box17503_3_gram471_run : box17503_3_gram469_right.bind (run row17503Orientation.signs 30 0x429842a772969276a2859285954372a182a042a0213053a832a8a28597a474a154a1938143814081a37182a051a882a571a4918484a174a1a081a251) = box17503_3_gram471_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x429842a772969276a2859285954372a182a042a0213053a832a8a28597a474a154a1938143814081a37182a051a882a571a4918484a174a1a081a251 box17503_3_gram471_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x429842a772969276a2859285954372a182a042a0213053a832a8a28597a474a154a1938143814081a37182a0 box17503_3_gram471_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x429842a772969276a2859285954372a182a042a0213053a832a8a285 box17503_3_gram471_run16_eq (box17503_3_gram471_run24_eq)))

def box17503_3_gram471 : Tree 11 := .close 30 0x429842a772969276a2859285954372a182a042a0213053a832a8a28597a474a154a1938143814081a37182a051a882a571a4918484a174a1a081a251
private theorem box17503_3_gram471_checked : box17503_3_gram471.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram469_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram471_run (by decide +kernel)

def box17503_3_gram469 : Tree 11 := .split 8 0x745187a575a154a151a8518375a853a8 1 10 (105890682301289) box17503_3_gram470 box17503_3_gram471
private theorem box17503_3_gram469_checked : box17503_3_gram469.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram468_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram469_run box17503_3_gram469_left_eq box17503_3_gram469_right_eq box17503_3_gram470_checked box17503_3_gram471_checked

private def box17503_3_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram468_right.bind (run row17503Orientation.signs 8 0x542042989276928572859543978193814381408182a042a050a8a087a28571a4918487a174a1745184a082a087a582a575a154a14081a25151a8518375a853a884a1a081))).map Grid.toRows)
private def box17503_3_gram472_run0 : Option (Grid 11) := box17503_3_gram472_run0Rows.map Grid.ofRows
private theorem box17503_3_gram472_run0_eq : (box17503_3_gram468_right.bind (run row17503Orientation.signs 8 0x542042989276928572859543978193814381408182a042a050a8a087a28571a4918487a174a1745184a082a087a582a575a154a14081a25151a8518375a853a884a1a081)) = box17503_3_gram472_run0 := by decide +kernel

private def box17503_3_gram472_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram472_run0.bind (run row17503Orientation.signs 8 0x542042989276928572859543978193814381408182a042a050a8a087a28571a4918487a174a1745184a082a087a582a575a154a1))).map Grid.toRows)
private def box17503_3_gram472_run8 : Option (Grid 11) := box17503_3_gram472_run8Rows.map Grid.ofRows
private theorem box17503_3_gram472_run8_eq : (box17503_3_gram472_run0.bind (run row17503Orientation.signs 8 0x542042989276928572859543978193814381408182a042a050a8a087a28571a4918487a174a1745184a082a087a582a575a154a1)) = box17503_3_gram472_run8 := by decide +kernel

private def box17503_3_gram472_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram472_run8.bind (run row17503Orientation.signs 8 0x542042989276928572859543978193814381408182a042a050a8a087a28571a4918487a1))).map Grid.toRows)
private def box17503_3_gram472_run16 : Option (Grid 11) := box17503_3_gram472_run16Rows.map Grid.ofRows
private theorem box17503_3_gram472_run16_eq : (box17503_3_gram472_run8.bind (run row17503Orientation.signs 8 0x542042989276928572859543978193814381408182a042a050a8a087a28571a4918487a1)) = box17503_3_gram472_run16 := by decide +kernel

private def box17503_3_gram472_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram472_run16.bind (run row17503Orientation.signs 8 0x5420429892769285728595439781938143814081))).map Grid.toRows)
private def box17503_3_gram472_run24 : Option (Grid 11) := box17503_3_gram472_run24Rows.map Grid.ofRows
private theorem box17503_3_gram472_run24_eq : (box17503_3_gram472_run16.bind (run row17503Orientation.signs 8 0x5420429892769285728595439781938143814081)) = box17503_3_gram472_run24 := by decide +kernel

private def box17503_3_gram472_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram472_run24.bind (run row17503Orientation.signs 2 0x54204298))).map Grid.toRows)
private def box17503_3_gram472_run32 : Option (Grid 11) := box17503_3_gram472_run32Rows.map Grid.ofRows
private theorem box17503_3_gram472_run32_eq : (box17503_3_gram472_run24.bind (run row17503Orientation.signs 2 0x54204298)) = box17503_3_gram472_run32 := by decide +kernel

private theorem box17503_3_gram472_run : box17503_3_gram468_right.bind (run row17503Orientation.signs 34 0x542042989276928572859543978193814381408182a042a050a8a087a28571a4918487a174a1745184a082a087a582a575a154a14081a25151a8518375a853a884a1a081) = box17503_3_gram472_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x542042989276928572859543978193814381408182a042a050a8a087a28571a4918487a174a1745184a082a087a582a575a154a14081a25151a8518375a853a884a1a081 box17503_3_gram472_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x542042989276928572859543978193814381408182a042a050a8a087a28571a4918487a174a1745184a082a087a582a575a154a1 box17503_3_gram472_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x542042989276928572859543978193814381408182a042a050a8a087a28571a4918487a1 box17503_3_gram472_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x5420429892769285728595439781938143814081 box17503_3_gram472_run24_eq (box17503_3_gram472_run32_eq))))

def box17503_3_gram472 : Tree 11 := .close 34 0x542042989276928572859543978193814381408182a042a050a8a087a28571a4918487a174a1745184a082a087a582a575a154a14081a25151a8518375a853a884a1a081
private theorem box17503_3_gram472_checked : box17503_3_gram472.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram468_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram472_run (by decide +kernel)

def box17503_3_gram468 : Tree 11 := .split 3 0xa083a3818031 8 10 (-105890682301291) box17503_3_gram469 box17503_3_gram472
private theorem box17503_3_gram468_checked : box17503_3_gram468.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram464_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram468_run box17503_3_gram468_left_eq box17503_3_gram468_right_eq box17503_3_gram469_checked box17503_3_gram472_checked

def box17503_3_gram464 : Tree 11 := .split 0 0x0 1 8 (121256414159129) box17503_3_gram465 box17503_3_gram468
private theorem box17503_3_gram464_checked : box17503_3_gram464.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram448_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram464_run box17503_3_gram464_left_eq box17503_3_gram464_right_eq box17503_3_gram465_checked box17503_3_gram468_checked

def box17503_3_gram448 : Tree 11 := .split 1 0xa371 8 10 (-118754469714583) box17503_3_gram449 box17503_3_gram464
theorem box17503_3_gram448_checked : box17503_3_gram448.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram447_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram448_run box17503_3_gram448_left_eq box17503_3_gram448_right_eq box17503_3_gram449_checked box17503_3_gram464_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
