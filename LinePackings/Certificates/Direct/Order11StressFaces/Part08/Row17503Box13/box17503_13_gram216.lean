module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram200_right.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_13_gram216_run0 : Option (Grid 11) := box17503_13_gram216_run0Rows.map Grid.ofRows
private theorem box17503_13_gram216_run0_eq : (box17503_13_gram200_right.bind (run row17503Orientation.signs 1 0xa285)) = box17503_13_gram216_run0 := by decide +kernel

private theorem box17503_13_gram216_run : box17503_13_gram200_right.bind (run row17503Orientation.signs 1 0xa285) = box17503_13_gram216_run0 :=
  box17503_13_gram216_run0_eq

private def box17503_13_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram216_run0 0 0 1 8 (128102879811978) false).map Grid.toRows)
private def box17503_13_gram216_left : Option (Grid 11) := box17503_13_gram216_leftRows.map Grid.ofRows
private theorem box17503_13_gram216_left_eq : splitChild? row17503Orientation.signs box17503_13_gram216_run0 0 0 1 8 (128102879811978) false = box17503_13_gram216_left := by decide +kernel

private def box17503_13_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram216_run0 0 0 1 8 (128102879811978) true).map Grid.toRows)
private def box17503_13_gram216_right : Option (Grid 11) := box17503_13_gram216_rightRows.map Grid.ofRows
private theorem box17503_13_gram216_right_eq : splitChild? row17503Orientation.signs box17503_13_gram216_run0 0 0 1 8 (128102879811978) true = box17503_13_gram216_right := by decide +kernel

private def box17503_13_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram216_left.bind (run row17503Orientation.signs 5 0xa041904175a840818031))).map Grid.toRows)
private def box17503_13_gram217_run0 : Option (Grid 11) := box17503_13_gram217_run0Rows.map Grid.ofRows
private theorem box17503_13_gram217_run0_eq : (box17503_13_gram216_left.bind (run row17503Orientation.signs 5 0xa041904175a840818031)) = box17503_13_gram217_run0 := by decide +kernel

private theorem box17503_13_gram217_run : box17503_13_gram216_left.bind (run row17503Orientation.signs 5 0xa041904175a840818031) = box17503_13_gram217_run0 :=
  box17503_13_gram217_run0_eq

private def box17503_13_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram217_run0 0 0 1 10 (88835589508000) false).map Grid.toRows)
private def box17503_13_gram217_left : Option (Grid 11) := box17503_13_gram217_leftRows.map Grid.ofRows
private theorem box17503_13_gram217_left_eq : splitChild? row17503Orientation.signs box17503_13_gram217_run0 0 0 1 10 (88835589508000) false = box17503_13_gram217_left := by decide +kernel

private def box17503_13_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram217_run0 0 0 1 10 (88835589508000) true).map Grid.toRows)
private def box17503_13_gram217_right : Option (Grid 11) := box17503_13_gram217_rightRows.map Grid.ofRows
private theorem box17503_13_gram217_right_eq : splitChild? row17503Orientation.signs box17503_13_gram217_run0 0 0 1 10 (88835589508000) true = box17503_13_gram217_right := by decide +kernel

private def box17503_13_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram217_left.bind (run row17503Orientation.signs 7 0x518353a8a381a310918484a1a081))).map Grid.toRows)
private def box17503_13_gram218_run0 : Option (Grid 11) := box17503_13_gram218_run0Rows.map Grid.ofRows
private theorem box17503_13_gram218_run0_eq : (box17503_13_gram217_left.bind (run row17503Orientation.signs 7 0x518353a8a381a310918484a1a081)) = box17503_13_gram218_run0 := by decide +kernel

private theorem box17503_13_gram218_run : box17503_13_gram217_left.bind (run row17503Orientation.signs 7 0x518353a8a381a310918484a1a081) = box17503_13_gram218_run0 :=
  box17503_13_gram218_run0_eq

private def box17503_13_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram218_run0 0 0 8 10 (-163102426405526) false).map Grid.toRows)
private def box17503_13_gram218_left : Option (Grid 11) := box17503_13_gram218_leftRows.map Grid.ofRows
private theorem box17503_13_gram218_left_eq : splitChild? row17503Orientation.signs box17503_13_gram218_run0 0 0 8 10 (-163102426405526) false = box17503_13_gram218_left := by decide +kernel

private def box17503_13_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram218_run0 0 0 8 10 (-163102426405526) true).map Grid.toRows)
private def box17503_13_gram218_right : Option (Grid 11) := box17503_13_gram218_rightRows.map Grid.ofRows
private theorem box17503_13_gram218_right_eq : splitChild? row17503Orientation.signs box17503_13_gram218_run0 0 0 8 10 (-163102426405526) true = box17503_13_gram218_right := by decide +kernel

private def box17503_13_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram218_left.bind (run row17503Orientation.signs 8 0xa98082a59184908497a175a1a25184a0a98051a890a1a081a980))).map Grid.toRows)
private def box17503_13_gram219_run0 : Option (Grid 11) := box17503_13_gram219_run0Rows.map Grid.ofRows
private theorem box17503_13_gram219_run0_eq : (box17503_13_gram218_left.bind (run row17503Orientation.signs 8 0xa98082a59184908497a175a1a25184a0a98051a890a1a081a980)) = box17503_13_gram219_run0 := by decide +kernel

private def box17503_13_gram219_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram219_run0.bind (run row17503Orientation.signs 5 0xa98082a59184908497a1))).map Grid.toRows)
private def box17503_13_gram219_run8 : Option (Grid 11) := box17503_13_gram219_run8Rows.map Grid.ofRows
private theorem box17503_13_gram219_run8_eq : (box17503_13_gram219_run0.bind (run row17503Orientation.signs 5 0xa98082a59184908497a1)) = box17503_13_gram219_run8 := by decide +kernel

private theorem box17503_13_gram219_run : box17503_13_gram218_left.bind (run row17503Orientation.signs 13 0xa98082a59184908497a175a1a25184a0a98051a890a1a081a980) = box17503_13_gram219_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa98082a59184908497a175a1a25184a0a98051a890a1a081a980 box17503_13_gram219_run0_eq (box17503_13_gram219_run8_eq)

private def box17503_13_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram219_run8 0 0 1 8 (116080718971593) false).map Grid.toRows)
private def box17503_13_gram219_left : Option (Grid 11) := box17503_13_gram219_leftRows.map Grid.ofRows
private theorem box17503_13_gram219_left_eq : splitChild? row17503Orientation.signs box17503_13_gram219_run8 0 0 1 8 (116080718971593) false = box17503_13_gram219_left := by decide +kernel

private def box17503_13_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram219_run8 0 0 1 8 (116080718971593) true).map Grid.toRows)
private def box17503_13_gram219_right : Option (Grid 11) := box17503_13_gram219_rightRows.map Grid.ofRows
private theorem box17503_13_gram219_right_eq : splitChild? row17503Orientation.signs box17503_13_gram219_run8 0 0 1 8 (116080718971593) true = box17503_13_gram219_right := by decide +kernel

private def box17503_13_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram219_left.bind (run row17503Orientation.signs 8 0x8120821021a921a77296927682a572a5a28592a182a1a25180312180))).map Grid.toRows)
private def box17503_13_gram220_run0 : Option (Grid 11) := box17503_13_gram220_run0Rows.map Grid.ofRows
private theorem box17503_13_gram220_run0_eq : (box17503_13_gram219_left.bind (run row17503Orientation.signs 8 0x8120821021a921a77296927682a572a5a28592a182a1a25180312180)) = box17503_13_gram220_run0 := by decide +kernel

private def box17503_13_gram220_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram220_run0.bind (run row17503Orientation.signs 6 0x8120821021a921a772969276))).map Grid.toRows)
private def box17503_13_gram220_run8 : Option (Grid 11) := box17503_13_gram220_run8Rows.map Grid.ofRows
private theorem box17503_13_gram220_run8_eq : (box17503_13_gram220_run0.bind (run row17503Orientation.signs 6 0x8120821021a921a772969276)) = box17503_13_gram220_run8 := by decide +kernel

private theorem box17503_13_gram220_run : box17503_13_gram219_left.bind (run row17503Orientation.signs 14 0x8120821021a921a77296927682a572a5a28592a182a1a25180312180) = box17503_13_gram220_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x8120821021a921a77296927682a572a5a28592a182a1a25180312180 box17503_13_gram220_run0_eq (box17503_13_gram220_run8_eq)

def box17503_13_gram220 : Tree 11 := .close 14 0x8120821021a921a77296927682a572a5a28592a182a1a25180312180
private theorem box17503_13_gram220_checked : box17503_13_gram220.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram219_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram220_run (by decide +kernel)

private def box17503_13_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram219_right.bind (run row17503Orientation.signs 8 0x821021a982a721a77296927682a5a28592a182a172a1a251a9802180215051a850a887a1a08190818031))).map Grid.toRows)
private def box17503_13_gram221_run0 : Option (Grid 11) := box17503_13_gram221_run0Rows.map Grid.ofRows
private theorem box17503_13_gram221_run0_eq : (box17503_13_gram219_right.bind (run row17503Orientation.signs 8 0x821021a982a721a77296927682a5a28592a182a172a1a251a9802180215051a850a887a1a08190818031)) = box17503_13_gram221_run0 := by decide +kernel

private def box17503_13_gram221_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram221_run0.bind (run row17503Orientation.signs 8 0x821021a982a721a77296927682a5a28592a182a172a1a251a980))).map Grid.toRows)
private def box17503_13_gram221_run8 : Option (Grid 11) := box17503_13_gram221_run8Rows.map Grid.ofRows
private theorem box17503_13_gram221_run8_eq : (box17503_13_gram221_run0.bind (run row17503Orientation.signs 8 0x821021a982a721a77296927682a5a28592a182a172a1a251a980)) = box17503_13_gram221_run8 := by decide +kernel

private def box17503_13_gram221_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram221_run8.bind (run row17503Orientation.signs 5 0x821021a982a721a77296))).map Grid.toRows)
private def box17503_13_gram221_run16 : Option (Grid 11) := box17503_13_gram221_run16Rows.map Grid.ofRows
private theorem box17503_13_gram221_run16_eq : (box17503_13_gram221_run8.bind (run row17503Orientation.signs 5 0x821021a982a721a77296)) = box17503_13_gram221_run16 := by decide +kernel

private theorem box17503_13_gram221_run : box17503_13_gram219_right.bind (run row17503Orientation.signs 21 0x821021a982a721a77296927682a5a28592a182a172a1a251a9802180215051a850a887a1a08190818031) = box17503_13_gram221_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x821021a982a721a77296927682a5a28592a182a172a1a251a9802180215051a850a887a1a08190818031 box17503_13_gram221_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x821021a982a721a77296927682a5a28592a182a172a1a251a980 box17503_13_gram221_run8_eq (box17503_13_gram221_run16_eq))

def box17503_13_gram221 : Tree 11 := .close 21 0x821021a982a721a77296927682a5a28592a182a172a1a251a9802180215051a850a887a1a08190818031
private theorem box17503_13_gram221_checked : box17503_13_gram221.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram219_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram221_run (by decide +kernel)

def box17503_13_gram219 : Tree 11 := .split 13 0xa98082a59184908497a175a1a25184a0a98051a890a1a081a980 1 8 (116080718971593) box17503_13_gram220 box17503_13_gram221
private theorem box17503_13_gram219_checked : box17503_13_gram219.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram218_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram219_run box17503_13_gram219_left_eq box17503_13_gram219_right_eq box17503_13_gram220_checked box17503_13_gram221_checked

private def box17503_13_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram218_right.bind (run row17503Orientation.signs 8 0x97a1a98090a1a98091849084904184a082a54081a25151a884a1a081))).map Grid.toRows)
private def box17503_13_gram222_run0 : Option (Grid 11) := box17503_13_gram222_run0Rows.map Grid.ofRows
private theorem box17503_13_gram222_run0_eq : (box17503_13_gram218_right.bind (run row17503Orientation.signs 8 0x97a1a98090a1a98091849084904184a082a54081a25151a884a1a081)) = box17503_13_gram222_run0 := by decide +kernel

private def box17503_13_gram222_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram222_run0.bind (run row17503Orientation.signs 6 0x97a1a98090a1a98091849084))).map Grid.toRows)
private def box17503_13_gram222_run8 : Option (Grid 11) := box17503_13_gram222_run8Rows.map Grid.ofRows
private theorem box17503_13_gram222_run8_eq : (box17503_13_gram222_run0.bind (run row17503Orientation.signs 6 0x97a1a98090a1a98091849084)) = box17503_13_gram222_run8 := by decide +kernel

private theorem box17503_13_gram222_run : box17503_13_gram218_right.bind (run row17503Orientation.signs 14 0x97a1a98090a1a98091849084904184a082a54081a25151a884a1a081) = box17503_13_gram222_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x97a1a98090a1a98091849084904184a082a54081a25151a884a1a081 box17503_13_gram222_run0_eq (box17503_13_gram222_run8_eq)

private def box17503_13_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram222_run8 0 0 1 8 (116080718971593) false).map Grid.toRows)
private def box17503_13_gram222_left : Option (Grid 11) := box17503_13_gram222_leftRows.map Grid.ofRows
private theorem box17503_13_gram222_left_eq : splitChild? row17503Orientation.signs box17503_13_gram222_run8 0 0 1 8 (116080718971593) false = box17503_13_gram222_left := by decide +kernel

private def box17503_13_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram222_run8 0 0 1 8 (116080718971593) true).map Grid.toRows)
private def box17503_13_gram222_right : Option (Grid 11) := box17503_13_gram222_rightRows.map Grid.ofRows
private theorem box17503_13_gram222_right_eq : splitChild? row17503Orientation.signs box17503_13_gram222_run8 0 0 1 8 (116080718971593) true = box17503_13_gram222_right := by decide +kernel

private def box17503_13_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram222_left.bind (run row17503Orientation.signs 8 0x21a721877296927682a5a285718387a192a182a172a1a281a2512180))).map Grid.toRows)
private def box17503_13_gram223_run0 : Option (Grid 11) := box17503_13_gram223_run0Rows.map Grid.ofRows
private theorem box17503_13_gram223_run0_eq : (box17503_13_gram222_left.bind (run row17503Orientation.signs 8 0x21a721877296927682a5a285718387a192a182a172a1a281a2512180)) = box17503_13_gram223_run0 := by decide +kernel

private def box17503_13_gram223_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram223_run0.bind (run row17503Orientation.signs 6 0x21a721877296927682a5a285))).map Grid.toRows)
private def box17503_13_gram223_run8 : Option (Grid 11) := box17503_13_gram223_run8Rows.map Grid.ofRows
private theorem box17503_13_gram223_run8_eq : (box17503_13_gram223_run0.bind (run row17503Orientation.signs 6 0x21a721877296927682a5a285)) = box17503_13_gram223_run8 := by decide +kernel

private theorem box17503_13_gram223_run : box17503_13_gram222_left.bind (run row17503Orientation.signs 14 0x21a721877296927682a5a285718387a192a182a172a1a281a2512180) = box17503_13_gram223_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x21a721877296927682a5a285718387a192a182a172a1a281a2512180 box17503_13_gram223_run0_eq (box17503_13_gram223_run8_eq)

def box17503_13_gram223 : Tree 11 := .close 14 0x21a721877296927682a5a285718387a192a182a172a1a281a2512180
private theorem box17503_13_gram223_checked : box17503_13_gram223.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram222_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram223_run (by decide +kernel)

private def box17503_13_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram222_right.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a0a9802180215051a850a8918450a284a1a081))).map Grid.toRows)
private def box17503_13_gram224_run0 : Option (Grid 11) := box17503_13_gram224_run0Rows.map Grid.ofRows
private theorem box17503_13_gram224_run0_eq : (box17503_13_gram222_right.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a0a9802180215051a850a8918450a284a1a081)) = box17503_13_gram224_run0 := by decide +kernel

private def box17503_13_gram224_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram224_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a0a980))).map Grid.toRows)
private def box17503_13_gram224_run8 : Option (Grid 11) := box17503_13_gram224_run8Rows.map Grid.ofRows
private theorem box17503_13_gram224_run8_eq : (box17503_13_gram224_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a0a980)) = box17503_13_gram224_run8 := by decide +kernel

private theorem box17503_13_gram224_run : box17503_13_gram222_right.bind (run row17503Orientation.signs 16 0x21a77296a28597a192a1a25182a0a9802180215051a850a8918450a284a1a081) = box17503_13_gram224_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x21a77296a28597a192a1a25182a0a9802180215051a850a8918450a284a1a081 box17503_13_gram224_run0_eq (box17503_13_gram224_run8_eq)

def box17503_13_gram224 : Tree 11 := .close 16 0x21a77296a28597a192a1a25182a0a9802180215051a850a8918450a284a1a081
private theorem box17503_13_gram224_checked : box17503_13_gram224.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram222_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram224_run (by decide +kernel)

def box17503_13_gram222 : Tree 11 := .split 14 0x97a1a98090a1a98091849084904184a082a54081a25151a884a1a081 1 8 (116080718971593) box17503_13_gram223 box17503_13_gram224
private theorem box17503_13_gram222_checked : box17503_13_gram222.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram218_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram222_run box17503_13_gram222_left_eq box17503_13_gram222_right_eq box17503_13_gram223_checked box17503_13_gram224_checked

def box17503_13_gram218 : Tree 11 := .split 7 0x518353a8a381a310918484a1a081 8 10 (-163102426405526) box17503_13_gram219 box17503_13_gram222
private theorem box17503_13_gram218_checked : box17503_13_gram218.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram217_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram218_run box17503_13_gram218_left_eq box17503_13_gram218_right_eq box17503_13_gram219_checked box17503_13_gram222_checked

private def box17503_13_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram217_right.bind (run row17503Orientation.signs 5 0x518375a853a891a487a1))).map Grid.toRows)
private def box17503_13_gram225_run0 : Option (Grid 11) := box17503_13_gram225_run0Rows.map Grid.ofRows
private theorem box17503_13_gram225_run0_eq : (box17503_13_gram217_right.bind (run row17503Orientation.signs 5 0x518375a853a891a487a1)) = box17503_13_gram225_run0 := by decide +kernel

private theorem box17503_13_gram225_run : box17503_13_gram217_right.bind (run row17503Orientation.signs 5 0x518375a853a891a487a1) = box17503_13_gram225_run0 :=
  box17503_13_gram225_run0_eq

private def box17503_13_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram225_run0 0 0 8 10 (-163102426405526) false).map Grid.toRows)
private def box17503_13_gram225_left : Option (Grid 11) := box17503_13_gram225_leftRows.map Grid.ofRows
private theorem box17503_13_gram225_left_eq : splitChild? row17503Orientation.signs box17503_13_gram225_run0 0 0 8 10 (-163102426405526) false = box17503_13_gram225_left := by decide +kernel

private def box17503_13_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram225_run0 0 0 8 10 (-163102426405526) true).map Grid.toRows)
private def box17503_13_gram225_right : Option (Grid 11) := box17503_13_gram225_rightRows.map Grid.ofRows
private theorem box17503_13_gram225_right_eq : splitChild? row17503Orientation.signs box17503_13_gram225_run0 0 0 8 10 (-163102426405526) true = box17503_13_gram225_right := by decide +kernel

private def box17503_13_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram225_left.bind (run row17503Orientation.signs 8 0x54a151a8518390a1a98053a87481a381a310918484a1a081))).map Grid.toRows)
private def box17503_13_gram226_run0 : Option (Grid 11) := box17503_13_gram226_run0Rows.map Grid.ofRows
private theorem box17503_13_gram226_run0_eq : (box17503_13_gram225_left.bind (run row17503Orientation.signs 8 0x54a151a8518390a1a98053a87481a381a310918484a1a081)) = box17503_13_gram226_run0 := by decide +kernel

private def box17503_13_gram226_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram226_run0.bind (run row17503Orientation.signs 4 0x54a151a8518390a1))).map Grid.toRows)
private def box17503_13_gram226_run8 : Option (Grid 11) := box17503_13_gram226_run8Rows.map Grid.ofRows
private theorem box17503_13_gram226_run8_eq : (box17503_13_gram226_run0.bind (run row17503Orientation.signs 4 0x54a151a8518390a1)) = box17503_13_gram226_run8 := by decide +kernel

private theorem box17503_13_gram226_run : box17503_13_gram225_left.bind (run row17503Orientation.signs 12 0x54a151a8518390a1a98053a87481a381a310918484a1a081) = box17503_13_gram226_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x54a151a8518390a1a98053a87481a381a310918484a1a081 box17503_13_gram226_run0_eq (box17503_13_gram226_run8_eq)

private def box17503_13_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram226_run8 0 0 1 8 (116080718971593) false).map Grid.toRows)
private def box17503_13_gram226_left : Option (Grid 11) := box17503_13_gram226_leftRows.map Grid.ofRows
private theorem box17503_13_gram226_left_eq : splitChild? row17503Orientation.signs box17503_13_gram226_run8 0 0 1 8 (116080718971593) false = box17503_13_gram226_left := by decide +kernel

private def box17503_13_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram226_run8 0 0 1 8 (116080718971593) true).map Grid.toRows)
private def box17503_13_gram226_right : Option (Grid 11) := box17503_13_gram226_rightRows.map Grid.ofRows
private theorem box17503_13_gram226_right_eq : splitChild? row17503Orientation.signs box17503_13_gram226_run8 0 0 1 8 (116080718971593) true = box17503_13_gram226_right := by decide +kernel

private def box17503_13_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram226_left.bind (run row17503Orientation.signs 8 0x21766194648242a1728182a06480218082a5a2858692605292a1a25182a0a980218051a850a882a5918487a184a1a08190814081a251425180312180))).map Grid.toRows)
private def box17503_13_gram227_run0 : Option (Grid 11) := box17503_13_gram227_run0Rows.map Grid.ofRows
private theorem box17503_13_gram227_run0_eq : (box17503_13_gram226_left.bind (run row17503Orientation.signs 8 0x21766194648242a1728182a06480218082a5a2858692605292a1a25182a0a980218051a850a882a5918487a184a1a08190814081a251425180312180)) = box17503_13_gram227_run0 := by decide +kernel

private def box17503_13_gram227_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram227_run0.bind (run row17503Orientation.signs 8 0x21766194648242a1728182a06480218082a5a2858692605292a1a25182a0a980218051a850a882a5918487a1))).map Grid.toRows)
private def box17503_13_gram227_run8 : Option (Grid 11) := box17503_13_gram227_run8Rows.map Grid.ofRows
private theorem box17503_13_gram227_run8_eq : (box17503_13_gram227_run0.bind (run row17503Orientation.signs 8 0x21766194648242a1728182a06480218082a5a2858692605292a1a25182a0a980218051a850a882a5918487a1)) = box17503_13_gram227_run8 := by decide +kernel

private def box17503_13_gram227_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram227_run8.bind (run row17503Orientation.signs 8 0x21766194648242a1728182a06480218082a5a2858692605292a1a251))).map Grid.toRows)
private def box17503_13_gram227_run16 : Option (Grid 11) := box17503_13_gram227_run16Rows.map Grid.ofRows
private theorem box17503_13_gram227_run16_eq : (box17503_13_gram227_run8.bind (run row17503Orientation.signs 8 0x21766194648242a1728182a06480218082a5a2858692605292a1a251)) = box17503_13_gram227_run16 := by decide +kernel

private def box17503_13_gram227_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram227_run16.bind (run row17503Orientation.signs 6 0x21766194648242a1728182a0))).map Grid.toRows)
private def box17503_13_gram227_run24 : Option (Grid 11) := box17503_13_gram227_run24Rows.map Grid.ofRows
private theorem box17503_13_gram227_run24_eq : (box17503_13_gram227_run16.bind (run row17503Orientation.signs 6 0x21766194648242a1728182a0)) = box17503_13_gram227_run24 := by decide +kernel

private theorem box17503_13_gram227_run : box17503_13_gram226_left.bind (run row17503Orientation.signs 30 0x21766194648242a1728182a06480218082a5a2858692605292a1a25182a0a980218051a850a882a5918487a184a1a08190814081a251425180312180) = box17503_13_gram227_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x21766194648242a1728182a06480218082a5a2858692605292a1a25182a0a980218051a850a882a5918487a184a1a08190814081a251425180312180 box17503_13_gram227_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x21766194648242a1728182a06480218082a5a2858692605292a1a25182a0a980218051a850a882a5918487a1 box17503_13_gram227_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x21766194648242a1728182a06480218082a5a2858692605292a1a251 box17503_13_gram227_run16_eq (box17503_13_gram227_run24_eq)))

def box17503_13_gram227 : Tree 11 := .close 30 0x21766194648242a1728182a06480218082a5a2858692605292a1a25182a0a980218051a850a882a5918487a184a1a08190814081a251425180312180
private theorem box17503_13_gram227_checked : box17503_13_gram227.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram226_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram227_run (by decide +kernel)

private def box17503_13_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram226_right.bind (run row17503Orientation.signs 8 0xa241218082408420427682a5a285725182a0428064a9729682a597a175a174a192a1a25142a0a9802180215091a851a850a8718387a1a08190818031))).map Grid.toRows)
private def box17503_13_gram228_run0 : Option (Grid 11) := box17503_13_gram228_run0Rows.map Grid.ofRows
private theorem box17503_13_gram228_run0_eq : (box17503_13_gram226_right.bind (run row17503Orientation.signs 8 0xa241218082408420427682a5a285725182a0428064a9729682a597a175a174a192a1a25142a0a9802180215091a851a850a8718387a1a08190818031)) = box17503_13_gram228_run0 := by decide +kernel

private def box17503_13_gram228_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram228_run0.bind (run row17503Orientation.signs 8 0xa241218082408420427682a5a285725182a0428064a9729682a597a175a174a192a1a25142a0a98021802150))).map Grid.toRows)
private def box17503_13_gram228_run8 : Option (Grid 11) := box17503_13_gram228_run8Rows.map Grid.ofRows
private theorem box17503_13_gram228_run8_eq : (box17503_13_gram228_run0.bind (run row17503Orientation.signs 8 0xa241218082408420427682a5a285725182a0428064a9729682a597a175a174a192a1a25142a0a98021802150)) = box17503_13_gram228_run8 := by decide +kernel

private def box17503_13_gram228_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram228_run8.bind (run row17503Orientation.signs 8 0xa241218082408420427682a5a285725182a0428064a9729682a597a1))).map Grid.toRows)
private def box17503_13_gram228_run16 : Option (Grid 11) := box17503_13_gram228_run16Rows.map Grid.ofRows
private theorem box17503_13_gram228_run16_eq : (box17503_13_gram228_run8.bind (run row17503Orientation.signs 8 0xa241218082408420427682a5a285725182a0428064a9729682a597a1)) = box17503_13_gram228_run16 := by decide +kernel

private def box17503_13_gram228_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram228_run16.bind (run row17503Orientation.signs 6 0xa241218082408420427682a5))).map Grid.toRows)
private def box17503_13_gram228_run24 : Option (Grid 11) := box17503_13_gram228_run24Rows.map Grid.ofRows
private theorem box17503_13_gram228_run24_eq : (box17503_13_gram228_run16.bind (run row17503Orientation.signs 6 0xa241218082408420427682a5)) = box17503_13_gram228_run24 := by decide +kernel

private theorem box17503_13_gram228_run : box17503_13_gram226_right.bind (run row17503Orientation.signs 30 0xa241218082408420427682a5a285725182a0428064a9729682a597a175a174a192a1a25142a0a9802180215091a851a850a8718387a1a08190818031) = box17503_13_gram228_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa241218082408420427682a5a285725182a0428064a9729682a597a175a174a192a1a25142a0a9802180215091a851a850a8718387a1a08190818031 box17503_13_gram228_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa241218082408420427682a5a285725182a0428064a9729682a597a175a174a192a1a25142a0a98021802150 box17503_13_gram228_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa241218082408420427682a5a285725182a0428064a9729682a597a1 box17503_13_gram228_run16_eq (box17503_13_gram228_run24_eq)))

def box17503_13_gram228 : Tree 11 := .close 30 0xa241218082408420427682a5a285725182a0428064a9729682a597a175a174a192a1a25142a0a9802180215091a851a850a8718387a1a08190818031
private theorem box17503_13_gram228_checked : box17503_13_gram228.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram226_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram228_run (by decide +kernel)

def box17503_13_gram226 : Tree 11 := .split 12 0x54a151a8518390a1a98053a87481a381a310918484a1a081 1 8 (116080718971593) box17503_13_gram227 box17503_13_gram228
private theorem box17503_13_gram226_checked : box17503_13_gram226.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram225_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram226_run box17503_13_gram226_left_eq box17503_13_gram226_right_eq box17503_13_gram227_checked box17503_13_gram228_checked

private def box17503_13_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram225_right.bind (run row17503Orientation.signs 8 0xa251a98051a85187918487a184a1a081))).map Grid.toRows)
private def box17503_13_gram229_run0 : Option (Grid 11) := box17503_13_gram229_run0Rows.map Grid.ofRows
private theorem box17503_13_gram229_run0_eq : (box17503_13_gram225_right.bind (run row17503Orientation.signs 8 0xa251a98051a85187918487a184a1a081)) = box17503_13_gram229_run0 := by decide +kernel

private theorem box17503_13_gram229_run : box17503_13_gram225_right.bind (run row17503Orientation.signs 8 0xa251a98051a85187918487a184a1a081) = box17503_13_gram229_run0 :=
  box17503_13_gram229_run0_eq

private def box17503_13_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram229_run0 0 0 1 8 (116080718971593) false).map Grid.toRows)
private def box17503_13_gram229_left : Option (Grid 11) := box17503_13_gram229_leftRows.map Grid.ofRows
private theorem box17503_13_gram229_left_eq : splitChild? row17503Orientation.signs box17503_13_gram229_run0 0 0 1 8 (116080718971593) false = box17503_13_gram229_left := by decide +kernel

private def box17503_13_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram229_run0 0 0 1 8 (116080718971593) true).map Grid.toRows)
private def box17503_13_gram229_right : Option (Grid 11) := box17503_13_gram229_rightRows.map Grid.ofRows
private theorem box17503_13_gram229_right_eq : splitChild? row17503Orientation.signs box17503_13_gram229_run0 0 0 1 8 (116080718971593) true = box17503_13_gram229_right := by decide +kernel

private def box17503_13_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram229_left.bind (run row17503Orientation.signs 8 0x809490a292a1408184a021a0a980a28082a5a2859184a08284a182a1a0814081a25180312180))).map Grid.toRows)
private def box17503_13_gram230_run0 : Option (Grid 11) := box17503_13_gram230_run0Rows.map Grid.ofRows
private theorem box17503_13_gram230_run0_eq : (box17503_13_gram229_left.bind (run row17503Orientation.signs 8 0x809490a292a1408184a021a0a980a28082a5a2859184a08284a182a1a0814081a25180312180)) = box17503_13_gram230_run0 := by decide +kernel

private def box17503_13_gram230_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram230_run0.bind (run row17503Orientation.signs 8 0x809490a292a1408184a021a0a980a28082a5a2859184))).map Grid.toRows)
private def box17503_13_gram230_run8 : Option (Grid 11) := box17503_13_gram230_run8Rows.map Grid.ofRows
private theorem box17503_13_gram230_run8_eq : (box17503_13_gram230_run0.bind (run row17503Orientation.signs 8 0x809490a292a1408184a021a0a980a28082a5a2859184)) = box17503_13_gram230_run8 := by decide +kernel

private def box17503_13_gram230_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram230_run8.bind (run row17503Orientation.signs 3 0x809490a292a1))).map Grid.toRows)
private def box17503_13_gram230_run16 : Option (Grid 11) := box17503_13_gram230_run16Rows.map Grid.ofRows
private theorem box17503_13_gram230_run16_eq : (box17503_13_gram230_run8.bind (run row17503Orientation.signs 3 0x809490a292a1)) = box17503_13_gram230_run16 := by decide +kernel

private theorem box17503_13_gram230_run : box17503_13_gram229_left.bind (run row17503Orientation.signs 19 0x809490a292a1408184a021a0a980a28082a5a2859184a08284a182a1a0814081a25180312180) = box17503_13_gram230_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x809490a292a1408184a021a0a980a28082a5a2859184a08284a182a1a0814081a25180312180 box17503_13_gram230_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x809490a292a1408184a021a0a980a28082a5a2859184 box17503_13_gram230_run8_eq (box17503_13_gram230_run16_eq))

def box17503_13_gram230 : Tree 11 := .close 19 0x809490a292a1408184a021a0a980a28082a5a2859184a08284a182a1a0814081a25180312180
private theorem box17503_13_gram230_checked : box17503_13_gram230.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram229_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram230_run (by decide +kernel)

private def box17503_13_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram229_right.bind (run row17503Orientation.signs 8 0x643242a14381328184902180824063a732a772964296927682a5a28590a2a692976292a172a182a021a0a9806480428082a5a285a082605290814081a25182a042a0215051a850a884a190a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram231_run0 : Option (Grid 11) := box17503_13_gram231_run0Rows.map Grid.ofRows
private theorem box17503_13_gram231_run0_eq : (box17503_13_gram229_right.bind (run row17503Orientation.signs 8 0x643242a14381328184902180824063a732a772964296927682a5a28590a2a692976292a172a182a021a0a9806480428082a5a285a082605290814081a25182a042a0215051a850a884a190a1a381a0818031)) = box17503_13_gram231_run0 := by decide +kernel

private def box17503_13_gram231_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram231_run0.bind (run row17503Orientation.signs 8 0x643242a14381328184902180824063a732a772964296927682a5a28590a2a692976292a172a182a021a0a9806480428082a5a285a082605290814081a25182a042a0))).map Grid.toRows)
private def box17503_13_gram231_run8 : Option (Grid 11) := box17503_13_gram231_run8Rows.map Grid.ofRows
private theorem box17503_13_gram231_run8_eq : (box17503_13_gram231_run0.bind (run row17503Orientation.signs 8 0x643242a14381328184902180824063a732a772964296927682a5a28590a2a692976292a172a182a021a0a9806480428082a5a285a082605290814081a25182a042a0)) = box17503_13_gram231_run8 := by decide +kernel

private def box17503_13_gram231_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram231_run8.bind (run row17503Orientation.signs 8 0x643242a14381328184902180824063a732a772964296927682a5a28590a2a692976292a172a182a021a0a9806480428082a5))).map Grid.toRows)
private def box17503_13_gram231_run16 : Option (Grid 11) := box17503_13_gram231_run16Rows.map Grid.ofRows
private theorem box17503_13_gram231_run16_eq : (box17503_13_gram231_run8.bind (run row17503Orientation.signs 8 0x643242a14381328184902180824063a732a772964296927682a5a28590a2a692976292a172a182a021a0a9806480428082a5)) = box17503_13_gram231_run16 := by decide +kernel

private def box17503_13_gram231_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram231_run16.bind (run row17503Orientation.signs 8 0x643242a14381328184902180824063a732a772964296927682a5a28590a2a6929762))).map Grid.toRows)
private def box17503_13_gram231_run24 : Option (Grid 11) := box17503_13_gram231_run24Rows.map Grid.ofRows
private theorem box17503_13_gram231_run24_eq : (box17503_13_gram231_run16.bind (run row17503Orientation.signs 8 0x643242a14381328184902180824063a732a772964296927682a5a28590a2a6929762)) = box17503_13_gram231_run24 := by decide +kernel

private def box17503_13_gram231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram231_run24.bind (run row17503Orientation.signs 8 0x643242a14381328184902180824063a732a7))).map Grid.toRows)
private def box17503_13_gram231_run32 : Option (Grid 11) := box17503_13_gram231_run32Rows.map Grid.ofRows
private theorem box17503_13_gram231_run32_eq : (box17503_13_gram231_run24.bind (run row17503Orientation.signs 8 0x643242a14381328184902180824063a732a7)) = box17503_13_gram231_run32 := by decide +kernel

private def box17503_13_gram231_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram231_run32.bind (run row17503Orientation.signs 1 0x6432))).map Grid.toRows)
private def box17503_13_gram231_run40 : Option (Grid 11) := box17503_13_gram231_run40Rows.map Grid.ofRows
private theorem box17503_13_gram231_run40_eq : (box17503_13_gram231_run32.bind (run row17503Orientation.signs 1 0x6432)) = box17503_13_gram231_run40 := by decide +kernel

private theorem box17503_13_gram231_run : box17503_13_gram229_right.bind (run row17503Orientation.signs 41 0x643242a14381328184902180824063a732a772964296927682a5a28590a2a692976292a172a182a021a0a9806480428082a5a285a082605290814081a25182a042a0215051a850a884a190a1a381a0818031) = box17503_13_gram231_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x643242a14381328184902180824063a732a772964296927682a5a28590a2a692976292a172a182a021a0a9806480428082a5a285a082605290814081a25182a042a0215051a850a884a190a1a381a0818031 box17503_13_gram231_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x643242a14381328184902180824063a732a772964296927682a5a28590a2a692976292a172a182a021a0a9806480428082a5a285a082605290814081a25182a042a0 box17503_13_gram231_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x643242a14381328184902180824063a732a772964296927682a5a28590a2a692976292a172a182a021a0a9806480428082a5 box17503_13_gram231_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x643242a14381328184902180824063a732a772964296927682a5a28590a2a6929762 box17503_13_gram231_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x643242a14381328184902180824063a732a7 box17503_13_gram231_run32_eq (box17503_13_gram231_run40_eq)))))

def box17503_13_gram231 : Tree 11 := .close 41 0x643242a14381328184902180824063a732a772964296927682a5a28590a2a692976292a172a182a021a0a9806480428082a5a285a082605290814081a25182a042a0215051a850a884a190a1a381a0818031
private theorem box17503_13_gram231_checked : box17503_13_gram231.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram229_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram231_run (by decide +kernel)

def box17503_13_gram229 : Tree 11 := .split 8 0xa251a98051a85187918487a184a1a081 1 8 (116080718971593) box17503_13_gram230 box17503_13_gram231
private theorem box17503_13_gram229_checked : box17503_13_gram229.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram225_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram229_run box17503_13_gram229_left_eq box17503_13_gram229_right_eq box17503_13_gram230_checked box17503_13_gram231_checked

def box17503_13_gram225 : Tree 11 := .split 5 0x518375a853a891a487a1 8 10 (-163102426405526) box17503_13_gram226 box17503_13_gram229
private theorem box17503_13_gram225_checked : box17503_13_gram225.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram217_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram225_run box17503_13_gram225_left_eq box17503_13_gram225_right_eq box17503_13_gram226_checked box17503_13_gram229_checked

def box17503_13_gram217 : Tree 11 := .split 5 0xa041904175a840818031 1 10 (88835589508000) box17503_13_gram218 box17503_13_gram225
private theorem box17503_13_gram217_checked : box17503_13_gram217.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram216_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram217_run box17503_13_gram217_left_eq box17503_13_gram217_right_eq box17503_13_gram218_checked box17503_13_gram225_checked

private def box17503_13_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram216_right.bind (run row17503Orientation.signs 4 0x9083938191a88031))).map Grid.toRows)
private def box17503_13_gram232_run0 : Option (Grid 11) := box17503_13_gram232_run0Rows.map Grid.ofRows
private theorem box17503_13_gram232_run0_eq : (box17503_13_gram216_right.bind (run row17503Orientation.signs 4 0x9083938191a88031)) = box17503_13_gram232_run0 := by decide +kernel

private theorem box17503_13_gram232_run : box17503_13_gram216_right.bind (run row17503Orientation.signs 4 0x9083938191a88031) = box17503_13_gram232_run0 :=
  box17503_13_gram232_run0_eq

private def box17503_13_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram232_run0 0 0 1 10 (88835589508000) false).map Grid.toRows)
private def box17503_13_gram232_left : Option (Grid 11) := box17503_13_gram232_leftRows.map Grid.ofRows
private theorem box17503_13_gram232_left_eq : splitChild? row17503Orientation.signs box17503_13_gram232_run0 0 0 1 10 (88835589508000) false = box17503_13_gram232_left := by decide +kernel

private def box17503_13_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram232_run0 0 0 1 10 (88835589508000) true).map Grid.toRows)
private def box17503_13_gram232_right : Option (Grid 11) := box17503_13_gram232_rightRows.map Grid.ofRows
private theorem box17503_13_gram232_right_eq : splitChild? row17503Orientation.signs box17503_13_gram232_run0 0 0 1 10 (88835589508000) true = box17503_13_gram232_right := by decide +kernel

private theorem box17503_13_gram233_run : box17503_13_gram232_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram232_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram232_left

private def box17503_13_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram232_left 0 0 8 10 (-163102426405526) false).map Grid.toRows)
private def box17503_13_gram233_left : Option (Grid 11) := box17503_13_gram233_leftRows.map Grid.ofRows
private theorem box17503_13_gram233_left_eq : splitChild? row17503Orientation.signs box17503_13_gram232_left 0 0 8 10 (-163102426405526) false = box17503_13_gram233_left := by decide +kernel

private def box17503_13_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram232_left 0 0 8 10 (-163102426405526) true).map Grid.toRows)
private def box17503_13_gram233_right : Option (Grid 11) := box17503_13_gram233_rightRows.map Grid.ofRows
private theorem box17503_13_gram233_right_eq : splitChild? row17503Orientation.signs box17503_13_gram232_left 0 0 8 10 (-163102426405526) true = box17503_13_gram233_right := by decide +kernel

private def box17503_13_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram233_left.bind (run row17503Orientation.signs 8 0x53a8a38553a8a38590a1a041403197a14381a371a94153a891a8718387a184a1a081))).map Grid.toRows)
private def box17503_13_gram234_run0 : Option (Grid 11) := box17503_13_gram234_run0Rows.map Grid.ofRows
private theorem box17503_13_gram234_run0_eq : (box17503_13_gram233_left.bind (run row17503Orientation.signs 8 0x53a8a38553a8a38590a1a041403197a14381a371a94153a891a8718387a184a1a081)) = box17503_13_gram234_run0 := by decide +kernel

private def box17503_13_gram234_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram234_run0.bind (run row17503Orientation.signs 8 0x53a8a38553a8a38590a1a041403197a14381))).map Grid.toRows)
private def box17503_13_gram234_run8 : Option (Grid 11) := box17503_13_gram234_run8Rows.map Grid.ofRows
private theorem box17503_13_gram234_run8_eq : (box17503_13_gram234_run0.bind (run row17503Orientation.signs 8 0x53a8a38553a8a38590a1a041403197a14381)) = box17503_13_gram234_run8 := by decide +kernel

private def box17503_13_gram234_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram234_run8.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_13_gram234_run16 : Option (Grid 11) := box17503_13_gram234_run16Rows.map Grid.ofRows
private theorem box17503_13_gram234_run16_eq : (box17503_13_gram234_run8.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_13_gram234_run16 := by decide +kernel

private theorem box17503_13_gram234_run : box17503_13_gram233_left.bind (run row17503Orientation.signs 17 0x53a8a38553a8a38590a1a041403197a14381a371a94153a891a8718387a184a1a081) = box17503_13_gram234_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x53a8a38553a8a38590a1a041403197a14381a371a94153a891a8718387a184a1a081 box17503_13_gram234_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x53a8a38553a8a38590a1a041403197a14381 box17503_13_gram234_run8_eq (box17503_13_gram234_run16_eq))

private def box17503_13_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram234_run16 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram234_left : Option (Grid 11) := box17503_13_gram234_leftRows.map Grid.ofRows
private theorem box17503_13_gram234_left_eq : splitChild? row17503Orientation.signs box17503_13_gram234_run16 0 0 1 8 (140125040652363) false = box17503_13_gram234_left := by decide +kernel

private def box17503_13_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram234_run16 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram234_right : Option (Grid 11) := box17503_13_gram234_rightRows.map Grid.ofRows
private theorem box17503_13_gram234_right_eq : splitChild? row17503Orientation.signs box17503_13_gram234_run16 0 0 1 8 (140125040652363) true = box17503_13_gram234_right := by decide +kernel

private def box17503_13_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram234_left.bind (run row17503Orientation.signs 8 0x21a521755172a271725121a021a97296927675a192a172a1a25121a0a98051a85183a08190818031))).map Grid.toRows)
private def box17503_13_gram235_run0 : Option (Grid 11) := box17503_13_gram235_run0Rows.map Grid.ofRows
private theorem box17503_13_gram235_run0_eq : (box17503_13_gram234_left.bind (run row17503Orientation.signs 8 0x21a521755172a271725121a021a97296927675a192a172a1a25121a0a98051a85183a08190818031)) = box17503_13_gram235_run0 := by decide +kernel

private def box17503_13_gram235_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram235_run0.bind (run row17503Orientation.signs 8 0x21a521755172a271725121a021a97296927675a192a172a1))).map Grid.toRows)
private def box17503_13_gram235_run8 : Option (Grid 11) := box17503_13_gram235_run8Rows.map Grid.ofRows
private theorem box17503_13_gram235_run8_eq : (box17503_13_gram235_run0.bind (run row17503Orientation.signs 8 0x21a521755172a271725121a021a97296927675a192a172a1)) = box17503_13_gram235_run8 := by decide +kernel

private def box17503_13_gram235_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram235_run8.bind (run row17503Orientation.signs 4 0x21a521755172a271))).map Grid.toRows)
private def box17503_13_gram235_run16 : Option (Grid 11) := box17503_13_gram235_run16Rows.map Grid.ofRows
private theorem box17503_13_gram235_run16_eq : (box17503_13_gram235_run8.bind (run row17503Orientation.signs 4 0x21a521755172a271)) = box17503_13_gram235_run16 := by decide +kernel

private theorem box17503_13_gram235_run : box17503_13_gram234_left.bind (run row17503Orientation.signs 20 0x21a521755172a271725121a021a97296927675a192a172a1a25121a0a98051a85183a08190818031) = box17503_13_gram235_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x21a521755172a271725121a021a97296927675a192a172a1a25121a0a98051a85183a08190818031 box17503_13_gram235_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x21a521755172a271725121a021a97296927675a192a172a1 box17503_13_gram235_run8_eq (box17503_13_gram235_run16_eq))

def box17503_13_gram235 : Tree 11 := .close 20 0x21a521755172a271725121a021a97296927675a192a172a1a25121a0a98051a85183a08190818031
private theorem box17503_13_gram235_checked : box17503_13_gram235.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram234_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram235_run (by decide +kernel)

private def box17503_13_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram234_right.bind (run row17503Orientation.signs 8 0x83212130321032a821a7729682a5a28592a1a271823121803210729697a192a121a0a98091a8718387a1a08190818031))).map Grid.toRows)
private def box17503_13_gram236_run0 : Option (Grid 11) := box17503_13_gram236_run0Rows.map Grid.ofRows
private theorem box17503_13_gram236_run0_eq : (box17503_13_gram234_right.bind (run row17503Orientation.signs 8 0x83212130321032a821a7729682a5a28592a1a271823121803210729697a192a121a0a98091a8718387a1a08190818031)) = box17503_13_gram236_run0 := by decide +kernel

private def box17503_13_gram236_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram236_run0.bind (run row17503Orientation.signs 8 0x83212130321032a821a7729682a5a28592a1a271823121803210729697a192a1))).map Grid.toRows)
private def box17503_13_gram236_run8 : Option (Grid 11) := box17503_13_gram236_run8Rows.map Grid.ofRows
private theorem box17503_13_gram236_run8_eq : (box17503_13_gram236_run0.bind (run row17503Orientation.signs 8 0x83212130321032a821a7729682a5a28592a1a271823121803210729697a192a1)) = box17503_13_gram236_run8 := by decide +kernel

private def box17503_13_gram236_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram236_run8.bind (run row17503Orientation.signs 8 0x83212130321032a821a7729682a5a285))).map Grid.toRows)
private def box17503_13_gram236_run16 : Option (Grid 11) := box17503_13_gram236_run16Rows.map Grid.ofRows
private theorem box17503_13_gram236_run16_eq : (box17503_13_gram236_run8.bind (run row17503Orientation.signs 8 0x83212130321032a821a7729682a5a285)) = box17503_13_gram236_run16 := by decide +kernel

private theorem box17503_13_gram236_run : box17503_13_gram234_right.bind (run row17503Orientation.signs 24 0x83212130321032a821a7729682a5a28592a1a271823121803210729697a192a121a0a98091a8718387a1a08190818031) = box17503_13_gram236_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x83212130321032a821a7729682a5a28592a1a271823121803210729697a192a121a0a98091a8718387a1a08190818031 box17503_13_gram236_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x83212130321032a821a7729682a5a28592a1a271823121803210729697a192a1 box17503_13_gram236_run8_eq (box17503_13_gram236_run16_eq))

def box17503_13_gram236 : Tree 11 := .close 24 0x83212130321032a821a7729682a5a28592a1a271823121803210729697a192a121a0a98091a8718387a1a08190818031
private theorem box17503_13_gram236_checked : box17503_13_gram236.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram234_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram236_run (by decide +kernel)

def box17503_13_gram234 : Tree 11 := .split 17 0x53a8a38553a8a38590a1a041403197a14381a371a94153a891a8718387a184a1a081 1 8 (140125040652363) box17503_13_gram235 box17503_13_gram236
private theorem box17503_13_gram234_checked : box17503_13_gram234.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram233_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram234_run box17503_13_gram234_left_eq box17503_13_gram234_right_eq box17503_13_gram235_checked box17503_13_gram236_checked

private def box17503_13_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram233_right.bind (run row17503Orientation.signs 4 0xa041403153a84381))).map Grid.toRows)
private def box17503_13_gram237_run0 : Option (Grid 11) := box17503_13_gram237_run0Rows.map Grid.ofRows
private theorem box17503_13_gram237_run0_eq : (box17503_13_gram233_right.bind (run row17503Orientation.signs 4 0xa041403153a84381)) = box17503_13_gram237_run0 := by decide +kernel

private theorem box17503_13_gram237_run : box17503_13_gram233_right.bind (run row17503Orientation.signs 4 0xa041403153a84381) = box17503_13_gram237_run0 :=
  box17503_13_gram237_run0_eq

private def box17503_13_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram237_run0 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram237_left : Option (Grid 11) := box17503_13_gram237_leftRows.map Grid.ofRows
private theorem box17503_13_gram237_left_eq : splitChild? row17503Orientation.signs box17503_13_gram237_run0 0 0 1 8 (140125040652363) false = box17503_13_gram237_left := by decide +kernel

private def box17503_13_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram237_run0 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram237_right : Option (Grid 11) := box17503_13_gram237_rightRows.map Grid.ofRows
private theorem box17503_13_gram237_right_eq : splitChild? row17503Orientation.signs box17503_13_gram237_run0 0 0 1 8 (140125040652363) true = box17503_13_gram237_right := by decide +kernel

private def box17503_13_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram237_left.bind (run row17503Orientation.signs 8 0x927692a172a121a0a980a285a08297a19081a25182a021a0a98051a8518390a1a981a0818031))).map Grid.toRows)
private def box17503_13_gram238_run0 : Option (Grid 11) := box17503_13_gram238_run0Rows.map Grid.ofRows
private theorem box17503_13_gram238_run0_eq : (box17503_13_gram237_left.bind (run row17503Orientation.signs 8 0x927692a172a121a0a980a285a08297a19081a25182a021a0a98051a8518390a1a981a0818031)) = box17503_13_gram238_run0 := by decide +kernel

private def box17503_13_gram238_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram238_run0.bind (run row17503Orientation.signs 8 0x927692a172a121a0a980a285a08297a19081a25182a0))).map Grid.toRows)
private def box17503_13_gram238_run8 : Option (Grid 11) := box17503_13_gram238_run8Rows.map Grid.ofRows
private theorem box17503_13_gram238_run8_eq : (box17503_13_gram238_run0.bind (run row17503Orientation.signs 8 0x927692a172a121a0a980a285a08297a19081a25182a0)) = box17503_13_gram238_run8 := by decide +kernel

private def box17503_13_gram238_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram238_run8.bind (run row17503Orientation.signs 3 0x927692a172a1))).map Grid.toRows)
private def box17503_13_gram238_run16 : Option (Grid 11) := box17503_13_gram238_run16Rows.map Grid.ofRows
private theorem box17503_13_gram238_run16_eq : (box17503_13_gram238_run8.bind (run row17503Orientation.signs 3 0x927692a172a1)) = box17503_13_gram238_run16 := by decide +kernel

private theorem box17503_13_gram238_run : box17503_13_gram237_left.bind (run row17503Orientation.signs 19 0x927692a172a121a0a980a285a08297a19081a25182a021a0a98051a8518390a1a981a0818031) = box17503_13_gram238_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x927692a172a121a0a980a285a08297a19081a25182a021a0a98051a8518390a1a981a0818031 box17503_13_gram238_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x927692a172a121a0a980a285a08297a19081a25182a0 box17503_13_gram238_run8_eq (box17503_13_gram238_run16_eq))

def box17503_13_gram238 : Tree 11 := .close 19 0x927692a172a121a0a980a285a08297a19081a25182a021a0a98051a8518390a1a981a0818031
private theorem box17503_13_gram238_checked : box17503_13_gram238.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram237_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram238_run (by decide +kernel)

private def box17503_13_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram237_right.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a172a182a021a0a980a285718390a182a087a387a1a981a381a0818031))).map Grid.toRows)
private def box17503_13_gram239_run0 : Option (Grid 11) := box17503_13_gram239_run0Rows.map Grid.ofRows
private theorem box17503_13_gram239_run0_eq : (box17503_13_gram237_right.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a172a182a021a0a980a285718390a182a087a387a1a981a381a0818031)) = box17503_13_gram239_run0 := by decide +kernel

private def box17503_13_gram239_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram239_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a172a182a021a0a980a2857183))).map Grid.toRows)
private def box17503_13_gram239_run8 : Option (Grid 11) := box17503_13_gram239_run8Rows.map Grid.ofRows
private theorem box17503_13_gram239_run8_eq : (box17503_13_gram239_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a172a182a021a0a980a2857183)) = box17503_13_gram239_run8 := by decide +kernel

private def box17503_13_gram239_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram239_run8.bind (run row17503Orientation.signs 4 0x21a772969276a285))).map Grid.toRows)
private def box17503_13_gram239_run16 : Option (Grid 11) := box17503_13_gram239_run16Rows.map Grid.ofRows
private theorem box17503_13_gram239_run16_eq : (box17503_13_gram239_run8.bind (run row17503Orientation.signs 4 0x21a772969276a285)) = box17503_13_gram239_run16 := by decide +kernel

private theorem box17503_13_gram239_run : box17503_13_gram237_right.bind (run row17503Orientation.signs 20 0x21a772969276a28597a192a172a182a021a0a980a285718390a182a087a387a1a981a381a0818031) = box17503_13_gram239_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x21a772969276a28597a192a172a182a021a0a980a285718390a182a087a387a1a981a381a0818031 box17503_13_gram239_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x21a772969276a28597a192a172a182a021a0a980a2857183 box17503_13_gram239_run8_eq (box17503_13_gram239_run16_eq))

def box17503_13_gram239 : Tree 11 := .close 20 0x21a772969276a28597a192a172a182a021a0a980a285718390a182a087a387a1a981a381a0818031
private theorem box17503_13_gram239_checked : box17503_13_gram239.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram237_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram239_run (by decide +kernel)

def box17503_13_gram237 : Tree 11 := .split 4 0xa041403153a84381 1 8 (140125040652363) box17503_13_gram238 box17503_13_gram239
private theorem box17503_13_gram237_checked : box17503_13_gram237.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram233_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram237_run box17503_13_gram237_left_eq box17503_13_gram237_right_eq box17503_13_gram238_checked box17503_13_gram239_checked

def box17503_13_gram233 : Tree 11 := .split 0 0x0 8 10 (-163102426405526) box17503_13_gram234 box17503_13_gram237
private theorem box17503_13_gram233_checked : box17503_13_gram233.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram232_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram233_run box17503_13_gram233_left_eq box17503_13_gram233_right_eq box17503_13_gram234_checked box17503_13_gram237_checked

private def box17503_13_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram232_right.bind (run row17503Orientation.signs 8 0xa0414031748397a14381a94191a891a4718387a184a1a081))).map Grid.toRows)
private def box17503_13_gram240_run0 : Option (Grid 11) := box17503_13_gram240_run0Rows.map Grid.ofRows
private theorem box17503_13_gram240_run0_eq : (box17503_13_gram232_right.bind (run row17503Orientation.signs 8 0xa0414031748397a14381a94191a891a4718387a184a1a081)) = box17503_13_gram240_run0 := by decide +kernel

private def box17503_13_gram240_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram240_run0.bind (run row17503Orientation.signs 4 0xa0414031748397a1))).map Grid.toRows)
private def box17503_13_gram240_run8 : Option (Grid 11) := box17503_13_gram240_run8Rows.map Grid.ofRows
private theorem box17503_13_gram240_run8_eq : (box17503_13_gram240_run0.bind (run row17503Orientation.signs 4 0xa0414031748397a1)) = box17503_13_gram240_run8 := by decide +kernel

private theorem box17503_13_gram240_run : box17503_13_gram232_right.bind (run row17503Orientation.signs 12 0xa0414031748397a14381a94191a891a4718387a184a1a081) = box17503_13_gram240_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa0414031748397a14381a94191a891a4718387a184a1a081 box17503_13_gram240_run0_eq (box17503_13_gram240_run8_eq)

private def box17503_13_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram240_run8 0 0 8 10 (-163102426405526) false).map Grid.toRows)
private def box17503_13_gram240_left : Option (Grid 11) := box17503_13_gram240_leftRows.map Grid.ofRows
private theorem box17503_13_gram240_left_eq : splitChild? row17503Orientation.signs box17503_13_gram240_run8 0 0 8 10 (-163102426405526) false = box17503_13_gram240_left := by decide +kernel

private def box17503_13_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram240_run8 0 0 8 10 (-163102426405526) true).map Grid.toRows)
private def box17503_13_gram240_right : Option (Grid 11) := box17503_13_gram240_rightRows.map Grid.ofRows
private theorem box17503_13_gram240_right_eq : splitChild? row17503Orientation.signs box17503_13_gram240_run8 0 0 8 10 (-163102426405526) true = box17503_13_gram240_right := by decide +kernel

private def box17503_13_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram240_left.bind (run row17503Orientation.signs 8 0xa38597a174a195a853a891a8718387a184a190a1))).map Grid.toRows)
private def box17503_13_gram241_run0 : Option (Grid 11) := box17503_13_gram241_run0Rows.map Grid.ofRows
private theorem box17503_13_gram241_run0_eq : (box17503_13_gram240_left.bind (run row17503Orientation.signs 8 0xa38597a174a195a853a891a8718387a184a190a1)) = box17503_13_gram241_run0 := by decide +kernel

private def box17503_13_gram241_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram241_run0.bind (run row17503Orientation.signs 2 0xa38597a1))).map Grid.toRows)
private def box17503_13_gram241_run8 : Option (Grid 11) := box17503_13_gram241_run8Rows.map Grid.ofRows
private theorem box17503_13_gram241_run8_eq : (box17503_13_gram241_run0.bind (run row17503Orientation.signs 2 0xa38597a1)) = box17503_13_gram241_run8 := by decide +kernel

private theorem box17503_13_gram241_run : box17503_13_gram240_left.bind (run row17503Orientation.signs 10 0xa38597a174a195a853a891a8718387a184a190a1) = box17503_13_gram241_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa38597a174a195a853a891a8718387a184a190a1 box17503_13_gram241_run0_eq (box17503_13_gram241_run8_eq)

private def box17503_13_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram241_run8 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram241_left : Option (Grid 11) := box17503_13_gram241_leftRows.map Grid.ofRows
private theorem box17503_13_gram241_left_eq : splitChild? row17503Orientation.signs box17503_13_gram241_run8 0 0 1 8 (140125040652363) false = box17503_13_gram241_left := by decide +kernel

private def box17503_13_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram241_run8 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram241_right : Option (Grid 11) := box17503_13_gram241_rightRows.map Grid.ofRows
private theorem box17503_13_gram241_right_eq : splitChild? row17503Orientation.signs box17503_13_gram241_run8 0 0 1 8 (140125040652363) true = box17503_13_gram241_right := by decide +kernel

private def box17503_13_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram241_left.bind (run row17503Orientation.signs 8 0xa2858243a2714280218032107296427682a5a28592a1a271725182312180321064a97296518375a192a142a021a0a98053a8a385518343814081a04153a851a884a1a381a081908140818031))).map Grid.toRows)
private def box17503_13_gram242_run0 : Option (Grid 11) := box17503_13_gram242_run0Rows.map Grid.ofRows
private theorem box17503_13_gram242_run0_eq : (box17503_13_gram241_left.bind (run row17503Orientation.signs 8 0xa2858243a2714280218032107296427682a5a28592a1a271725182312180321064a97296518375a192a142a021a0a98053a8a385518343814081a04153a851a884a1a381a081908140818031)) = box17503_13_gram242_run0 := by decide +kernel

private def box17503_13_gram242_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram242_run0.bind (run row17503Orientation.signs 8 0xa2858243a2714280218032107296427682a5a28592a1a271725182312180321064a97296518375a192a142a021a0a98053a8a385518343814081a041))).map Grid.toRows)
private def box17503_13_gram242_run8 : Option (Grid 11) := box17503_13_gram242_run8Rows.map Grid.ofRows
private theorem box17503_13_gram242_run8_eq : (box17503_13_gram242_run0.bind (run row17503Orientation.signs 8 0xa2858243a2714280218032107296427682a5a28592a1a271725182312180321064a97296518375a192a142a021a0a98053a8a385518343814081a041)) = box17503_13_gram242_run8 := by decide +kernel

private def box17503_13_gram242_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram242_run8.bind (run row17503Orientation.signs 8 0xa2858243a2714280218032107296427682a5a28592a1a271725182312180321064a97296518375a192a142a0))).map Grid.toRows)
private def box17503_13_gram242_run16 : Option (Grid 11) := box17503_13_gram242_run16Rows.map Grid.ofRows
private theorem box17503_13_gram242_run16_eq : (box17503_13_gram242_run8.bind (run row17503Orientation.signs 8 0xa2858243a2714280218032107296427682a5a28592a1a271725182312180321064a97296518375a192a142a0)) = box17503_13_gram242_run16 := by decide +kernel

private def box17503_13_gram242_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram242_run16.bind (run row17503Orientation.signs 8 0xa2858243a2714280218032107296427682a5a28592a1a27172518231))).map Grid.toRows)
private def box17503_13_gram242_run24 : Option (Grid 11) := box17503_13_gram242_run24Rows.map Grid.ofRows
private theorem box17503_13_gram242_run24_eq : (box17503_13_gram242_run16.bind (run row17503Orientation.signs 8 0xa2858243a2714280218032107296427682a5a28592a1a27172518231)) = box17503_13_gram242_run24 := by decide +kernel

private def box17503_13_gram242_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram242_run24.bind (run row17503Orientation.signs 6 0xa2858243a271428021803210))).map Grid.toRows)
private def box17503_13_gram242_run32 : Option (Grid 11) := box17503_13_gram242_run32Rows.map Grid.ofRows
private theorem box17503_13_gram242_run32_eq : (box17503_13_gram242_run24.bind (run row17503Orientation.signs 6 0xa2858243a271428021803210)) = box17503_13_gram242_run32 := by decide +kernel

private theorem box17503_13_gram242_run : box17503_13_gram241_left.bind (run row17503Orientation.signs 38 0xa2858243a2714280218032107296427682a5a28592a1a271725182312180321064a97296518375a192a142a021a0a98053a8a385518343814081a04153a851a884a1a381a081908140818031) = box17503_13_gram242_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0xa2858243a2714280218032107296427682a5a28592a1a271725182312180321064a97296518375a192a142a021a0a98053a8a385518343814081a04153a851a884a1a381a081908140818031 box17503_13_gram242_run0_eq (run_from_eq row17503Orientation.signs 8 22 0xa2858243a2714280218032107296427682a5a28592a1a271725182312180321064a97296518375a192a142a021a0a98053a8a385518343814081a041 box17503_13_gram242_run8_eq (run_from_eq row17503Orientation.signs 8 14 0xa2858243a2714280218032107296427682a5a28592a1a271725182312180321064a97296518375a192a142a0 box17503_13_gram242_run16_eq (run_from_eq row17503Orientation.signs 8 6 0xa2858243a2714280218032107296427682a5a28592a1a27172518231 box17503_13_gram242_run24_eq (box17503_13_gram242_run32_eq))))

def box17503_13_gram242 : Tree 11 := .close 38 0xa2858243a2714280218032107296427682a5a28592a1a271725182312180321064a97296518375a192a142a021a0a98053a8a385518343814081a04153a851a884a1a381a081908140818031
private theorem box17503_13_gram242_checked : box17503_13_gram242.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram241_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram242_run (by decide +kernel)

private def box17503_13_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram241_right.bind (run row17503Orientation.signs 8 0x8420427682a5a285a27172518231403142a02180321064a95198729695a397a192a193814381a941a041403121a075a853a891a851a8a098718387a184a140a1a981a3814381a08190818031))).map Grid.toRows)
private def box17503_13_gram243_run0 : Option (Grid 11) := box17503_13_gram243_run0Rows.map Grid.ofRows
private theorem box17503_13_gram243_run0_eq : (box17503_13_gram241_right.bind (run row17503Orientation.signs 8 0x8420427682a5a285a27172518231403142a02180321064a95198729695a397a192a193814381a941a041403121a075a853a891a851a8a098718387a184a140a1a981a3814381a08190818031)) = box17503_13_gram243_run0 := by decide +kernel

private def box17503_13_gram243_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram243_run0.bind (run row17503Orientation.signs 8 0x8420427682a5a285a27172518231403142a02180321064a95198729695a397a192a193814381a941a041403121a075a853a891a851a8a098718387a1))).map Grid.toRows)
private def box17503_13_gram243_run8 : Option (Grid 11) := box17503_13_gram243_run8Rows.map Grid.ofRows
private theorem box17503_13_gram243_run8_eq : (box17503_13_gram243_run0.bind (run row17503Orientation.signs 8 0x8420427682a5a285a27172518231403142a02180321064a95198729695a397a192a193814381a941a041403121a075a853a891a851a8a098718387a1)) = box17503_13_gram243_run8 := by decide +kernel

private def box17503_13_gram243_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram243_run8.bind (run row17503Orientation.signs 8 0x8420427682a5a285a27172518231403142a02180321064a95198729695a397a192a193814381a941a0414031))).map Grid.toRows)
private def box17503_13_gram243_run16 : Option (Grid 11) := box17503_13_gram243_run16Rows.map Grid.ofRows
private theorem box17503_13_gram243_run16_eq : (box17503_13_gram243_run8.bind (run row17503Orientation.signs 8 0x8420427682a5a285a27172518231403142a02180321064a95198729695a397a192a193814381a941a0414031)) = box17503_13_gram243_run16 := by decide +kernel

private def box17503_13_gram243_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram243_run16.bind (run row17503Orientation.signs 8 0x8420427682a5a285a27172518231403142a02180321064a951987296))).map Grid.toRows)
private def box17503_13_gram243_run24 : Option (Grid 11) := box17503_13_gram243_run24Rows.map Grid.ofRows
private theorem box17503_13_gram243_run24_eq : (box17503_13_gram243_run16.bind (run row17503Orientation.signs 8 0x8420427682a5a285a27172518231403142a02180321064a951987296)) = box17503_13_gram243_run24 := by decide +kernel

private def box17503_13_gram243_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram243_run24.bind (run row17503Orientation.signs 6 0x8420427682a5a285a2717251))).map Grid.toRows)
private def box17503_13_gram243_run32 : Option (Grid 11) := box17503_13_gram243_run32Rows.map Grid.ofRows
private theorem box17503_13_gram243_run32_eq : (box17503_13_gram243_run24.bind (run row17503Orientation.signs 6 0x8420427682a5a285a2717251)) = box17503_13_gram243_run32 := by decide +kernel

private theorem box17503_13_gram243_run : box17503_13_gram241_right.bind (run row17503Orientation.signs 38 0x8420427682a5a285a27172518231403142a02180321064a95198729695a397a192a193814381a941a041403121a075a853a891a851a8a098718387a184a140a1a981a3814381a08190818031) = box17503_13_gram243_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x8420427682a5a285a27172518231403142a02180321064a95198729695a397a192a193814381a941a041403121a075a853a891a851a8a098718387a184a140a1a981a3814381a08190818031 box17503_13_gram243_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x8420427682a5a285a27172518231403142a02180321064a95198729695a397a192a193814381a941a041403121a075a853a891a851a8a098718387a1 box17503_13_gram243_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x8420427682a5a285a27172518231403142a02180321064a95198729695a397a192a193814381a941a0414031 box17503_13_gram243_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x8420427682a5a285a27172518231403142a02180321064a951987296 box17503_13_gram243_run24_eq (box17503_13_gram243_run32_eq))))

def box17503_13_gram243 : Tree 11 := .close 38 0x8420427682a5a285a27172518231403142a02180321064a95198729695a397a192a193814381a941a041403121a075a853a891a851a8a098718387a184a140a1a981a3814381a08190818031
private theorem box17503_13_gram243_checked : box17503_13_gram243.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram241_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram243_run (by decide +kernel)

def box17503_13_gram241 : Tree 11 := .split 10 0xa38597a174a195a853a891a8718387a184a190a1 1 8 (140125040652363) box17503_13_gram242 box17503_13_gram243
private theorem box17503_13_gram241_checked : box17503_13_gram241.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram240_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram241_run box17503_13_gram241_left_eq box17503_13_gram241_right_eq box17503_13_gram242_checked box17503_13_gram243_checked

private def box17503_13_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram240_right.bind (run row17503Orientation.signs 1 0x90a1))).map Grid.toRows)
private def box17503_13_gram244_run0 : Option (Grid 11) := box17503_13_gram244_run0Rows.map Grid.ofRows
private theorem box17503_13_gram244_run0_eq : (box17503_13_gram240_right.bind (run row17503Orientation.signs 1 0x90a1)) = box17503_13_gram244_run0 := by decide +kernel

private theorem box17503_13_gram244_run : box17503_13_gram240_right.bind (run row17503Orientation.signs 1 0x90a1) = box17503_13_gram244_run0 :=
  box17503_13_gram244_run0_eq

private def box17503_13_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram244_run0 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram244_left : Option (Grid 11) := box17503_13_gram244_leftRows.map Grid.ofRows
private theorem box17503_13_gram244_left_eq : splitChild? row17503Orientation.signs box17503_13_gram244_run0 0 0 1 8 (140125040652363) false = box17503_13_gram244_left := by decide +kernel

private def box17503_13_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram244_run0 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram244_right : Option (Grid 11) := box17503_13_gram244_rightRows.map Grid.ofRows
private theorem box17503_13_gram244_right_eq : splitChild? row17503Orientation.signs box17503_13_gram244_run0 0 0 1 8 (140125040652363) true = box17503_13_gram244_right := by decide +kernel

private def box17503_13_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram244_left.bind (run row17503Orientation.signs 8 0x217661947183645387a291a26592637292a172a13281a27121807296927682a5a28592a1725182a02180a285954375a154a182a021a0a98051a851834381a08153a8a08384a1a38190818031))).map Grid.toRows)
private def box17503_13_gram245_run0 : Option (Grid 11) := box17503_13_gram245_run0Rows.map Grid.ofRows
private theorem box17503_13_gram245_run0_eq : (box17503_13_gram244_left.bind (run row17503Orientation.signs 8 0x217661947183645387a291a26592637292a172a13281a27121807296927682a5a28592a1725182a02180a285954375a154a182a021a0a98051a851834381a08153a8a08384a1a38190818031)) = box17503_13_gram245_run0 := by decide +kernel

private def box17503_13_gram245_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram245_run0.bind (run row17503Orientation.signs 8 0x217661947183645387a291a26592637292a172a13281a27121807296927682a5a28592a1725182a02180a285954375a154a182a021a0a98051a85183))).map Grid.toRows)
private def box17503_13_gram245_run8 : Option (Grid 11) := box17503_13_gram245_run8Rows.map Grid.ofRows
private theorem box17503_13_gram245_run8_eq : (box17503_13_gram245_run0.bind (run row17503Orientation.signs 8 0x217661947183645387a291a26592637292a172a13281a27121807296927682a5a28592a1725182a02180a285954375a154a182a021a0a98051a85183)) = box17503_13_gram245_run8 := by decide +kernel

private def box17503_13_gram245_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram245_run8.bind (run row17503Orientation.signs 8 0x217661947183645387a291a26592637292a172a13281a27121807296927682a5a28592a1725182a02180a285))).map Grid.toRows)
private def box17503_13_gram245_run16 : Option (Grid 11) := box17503_13_gram245_run16Rows.map Grid.ofRows
private theorem box17503_13_gram245_run16_eq : (box17503_13_gram245_run8.bind (run row17503Orientation.signs 8 0x217661947183645387a291a26592637292a172a13281a27121807296927682a5a28592a1725182a02180a285)) = box17503_13_gram245_run16 := by decide +kernel

private def box17503_13_gram245_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram245_run16.bind (run row17503Orientation.signs 8 0x217661947183645387a291a26592637292a172a13281a27121807296))).map Grid.toRows)
private def box17503_13_gram245_run24 : Option (Grid 11) := box17503_13_gram245_run24Rows.map Grid.ofRows
private theorem box17503_13_gram245_run24_eq : (box17503_13_gram245_run16.bind (run row17503Orientation.signs 8 0x217661947183645387a291a26592637292a172a13281a27121807296)) = box17503_13_gram245_run24 := by decide +kernel

private def box17503_13_gram245_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram245_run24.bind (run row17503Orientation.signs 6 0x217661947183645387a291a2))).map Grid.toRows)
private def box17503_13_gram245_run32 : Option (Grid 11) := box17503_13_gram245_run32Rows.map Grid.ofRows
private theorem box17503_13_gram245_run32_eq : (box17503_13_gram245_run24.bind (run row17503Orientation.signs 6 0x217661947183645387a291a2)) = box17503_13_gram245_run32 := by decide +kernel

private theorem box17503_13_gram245_run : box17503_13_gram244_left.bind (run row17503Orientation.signs 38 0x217661947183645387a291a26592637292a172a13281a27121807296927682a5a28592a1725182a02180a285954375a154a182a021a0a98051a851834381a08153a8a08384a1a38190818031) = box17503_13_gram245_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x217661947183645387a291a26592637292a172a13281a27121807296927682a5a28592a1725182a02180a285954375a154a182a021a0a98051a851834381a08153a8a08384a1a38190818031 box17503_13_gram245_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x217661947183645387a291a26592637292a172a13281a27121807296927682a5a28592a1725182a02180a285954375a154a182a021a0a98051a85183 box17503_13_gram245_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x217661947183645387a291a26592637292a172a13281a27121807296927682a5a28592a1725182a02180a285 box17503_13_gram245_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x217661947183645387a291a26592637292a172a13281a27121807296 box17503_13_gram245_run24_eq (box17503_13_gram245_run32_eq))))

def box17503_13_gram245 : Tree 11 := .close 38 0x217661947183645387a291a26592637292a172a13281a27121807296927682a5a28592a1725182a02180a285954375a154a182a021a0a98051a851834381a08153a8a08384a1a38190818031
private theorem box17503_13_gram245_checked : box17503_13_gram245.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram244_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram245_run (by decide +kernel)

private def box17503_13_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram244_right.bind (run row17503Orientation.signs 8 0xa0414031438191a8718387a184a18031))).map Grid.toRows)
private def box17503_13_gram246_run0 : Option (Grid 11) := box17503_13_gram246_run0Rows.map Grid.ofRows
private theorem box17503_13_gram246_run0_eq : (box17503_13_gram244_right.bind (run row17503Orientation.signs 8 0xa0414031438191a8718387a184a18031)) = box17503_13_gram246_run0 := by decide +kernel

private theorem box17503_13_gram246_run : box17503_13_gram244_right.bind (run row17503Orientation.signs 8 0xa0414031438191a8718387a184a18031) = box17503_13_gram246_run0 :=
  box17503_13_gram246_run0_eq

private def box17503_13_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram246_run0 0 0 1 10 (95024492582794) false).map Grid.toRows)
private def box17503_13_gram246_left : Option (Grid 11) := box17503_13_gram246_leftRows.map Grid.ofRows
private theorem box17503_13_gram246_left_eq : splitChild? row17503Orientation.signs box17503_13_gram246_run0 0 0 1 10 (95024492582794) false = box17503_13_gram246_left := by decide +kernel

private def box17503_13_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram246_run0 0 0 1 10 (95024492582794) true).map Grid.toRows)
private def box17503_13_gram246_right : Option (Grid 11) := box17503_13_gram246_rightRows.map Grid.ofRows
private theorem box17503_13_gram246_right_eq : splitChild? row17503Orientation.signs box17503_13_gram246_run0 0 0 1 10 (95024492582794) true = box17503_13_gram246_right := by decide +kernel

private def box17503_13_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram246_left.bind (run row17503Orientation.signs 8 0x715275a172a1218051a8729692a1a25121a0512051a850a897a1a081a941))).map Grid.toRows)
private def box17503_13_gram247_run0 : Option (Grid 11) := box17503_13_gram247_run0Rows.map Grid.ofRows
private theorem box17503_13_gram247_run0_eq : (box17503_13_gram246_left.bind (run row17503Orientation.signs 8 0x715275a172a1218051a8729692a1a25121a0512051a850a897a1a081a941)) = box17503_13_gram247_run0 := by decide +kernel

private def box17503_13_gram247_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram247_run0.bind (run row17503Orientation.signs 7 0x715275a172a1218051a8729692a1))).map Grid.toRows)
private def box17503_13_gram247_run8 : Option (Grid 11) := box17503_13_gram247_run8Rows.map Grid.ofRows
private theorem box17503_13_gram247_run8_eq : (box17503_13_gram247_run0.bind (run row17503Orientation.signs 7 0x715275a172a1218051a8729692a1)) = box17503_13_gram247_run8 := by decide +kernel

private theorem box17503_13_gram247_run : box17503_13_gram246_left.bind (run row17503Orientation.signs 15 0x715275a172a1218051a8729692a1a25121a0512051a850a897a1a081a941) = box17503_13_gram247_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x715275a172a1218051a8729692a1a25121a0512051a850a897a1a081a941 box17503_13_gram247_run0_eq (box17503_13_gram247_run8_eq)

def box17503_13_gram247 : Tree 11 := .close 15 0x715275a172a1218051a8729692a1a25121a0512051a850a897a1a081a941
private theorem box17503_13_gram247_checked : box17503_13_gram247.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram246_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram247_run (by decide +kernel)

private def box17503_13_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram246_right.bind (run row17503Orientation.signs 8 0x321032a82187729682a5a28592a1a271823121803210729697a192a1a371a94121a091a891a4718387a1a081))).map Grid.toRows)
private def box17503_13_gram248_run0 : Option (Grid 11) := box17503_13_gram248_run0Rows.map Grid.ofRows
private theorem box17503_13_gram248_run0_eq : (box17503_13_gram246_right.bind (run row17503Orientation.signs 8 0x321032a82187729682a5a28592a1a271823121803210729697a192a1a371a94121a091a891a4718387a1a081)) = box17503_13_gram248_run0 := by decide +kernel

private def box17503_13_gram248_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram248_run0.bind (run row17503Orientation.signs 8 0x321032a82187729682a5a28592a1a271823121803210729697a192a1))).map Grid.toRows)
private def box17503_13_gram248_run8 : Option (Grid 11) := box17503_13_gram248_run8Rows.map Grid.ofRows
private theorem box17503_13_gram248_run8_eq : (box17503_13_gram248_run0.bind (run row17503Orientation.signs 8 0x321032a82187729682a5a28592a1a271823121803210729697a192a1)) = box17503_13_gram248_run8 := by decide +kernel

private def box17503_13_gram248_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram248_run8.bind (run row17503Orientation.signs 6 0x321032a82187729682a5a285))).map Grid.toRows)
private def box17503_13_gram248_run16 : Option (Grid 11) := box17503_13_gram248_run16Rows.map Grid.ofRows
private theorem box17503_13_gram248_run16_eq : (box17503_13_gram248_run8.bind (run row17503Orientation.signs 6 0x321032a82187729682a5a285)) = box17503_13_gram248_run16 := by decide +kernel

private theorem box17503_13_gram248_run : box17503_13_gram246_right.bind (run row17503Orientation.signs 22 0x321032a82187729682a5a28592a1a271823121803210729697a192a1a371a94121a091a891a4718387a1a081) = box17503_13_gram248_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x321032a82187729682a5a28592a1a271823121803210729697a192a1a371a94121a091a891a4718387a1a081 box17503_13_gram248_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a82187729682a5a28592a1a271823121803210729697a192a1 box17503_13_gram248_run8_eq (box17503_13_gram248_run16_eq))

def box17503_13_gram248 : Tree 11 := .close 22 0x321032a82187729682a5a28592a1a271823121803210729697a192a1a371a94121a091a891a4718387a1a081
private theorem box17503_13_gram248_checked : box17503_13_gram248.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram246_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram248_run (by decide +kernel)

def box17503_13_gram246 : Tree 11 := .split 8 0xa0414031438191a8718387a184a18031 1 10 (95024492582794) box17503_13_gram247 box17503_13_gram248
private theorem box17503_13_gram246_checked : box17503_13_gram246.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram244_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram246_run box17503_13_gram246_left_eq box17503_13_gram246_right_eq box17503_13_gram247_checked box17503_13_gram248_checked

def box17503_13_gram244 : Tree 11 := .split 1 0x90a1 1 8 (140125040652363) box17503_13_gram245 box17503_13_gram246
private theorem box17503_13_gram244_checked : box17503_13_gram244.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram240_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram244_run box17503_13_gram244_left_eq box17503_13_gram244_right_eq box17503_13_gram245_checked box17503_13_gram246_checked

def box17503_13_gram240 : Tree 11 := .split 12 0xa0414031748397a14381a94191a891a4718387a184a1a081 8 10 (-163102426405526) box17503_13_gram241 box17503_13_gram244
private theorem box17503_13_gram240_checked : box17503_13_gram240.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram232_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram240_run box17503_13_gram240_left_eq box17503_13_gram240_right_eq box17503_13_gram241_checked box17503_13_gram244_checked

def box17503_13_gram232 : Tree 11 := .split 4 0x9083938191a88031 1 10 (88835589508000) box17503_13_gram233 box17503_13_gram240
private theorem box17503_13_gram232_checked : box17503_13_gram232.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram216_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram232_run box17503_13_gram232_left_eq box17503_13_gram232_right_eq box17503_13_gram233_checked box17503_13_gram240_checked

def box17503_13_gram216 : Tree 11 := .split 1 0xa285 1 8 (128102879811978) box17503_13_gram217 box17503_13_gram232
theorem box17503_13_gram216_checked : box17503_13_gram216.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram200_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram216_run box17503_13_gram216_left_eq box17503_13_gram216_right_eq box17503_13_gram217_checked box17503_13_gram232_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
