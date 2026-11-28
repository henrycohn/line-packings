module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_8_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram877_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_8_gram895_run0 : Option (Grid 11) := box17503_8_gram895_run0Rows.map Grid.ofRows
private theorem box17503_8_gram895_run0_eq : (box17503_8_gram877_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_8_gram895_run0 := by decide +kernel

private theorem box17503_8_gram895_run : box17503_8_gram877_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_8_gram895_run0 :=
  box17503_8_gram895_run0_eq

private def box17503_8_gram895_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram895_run0 0 0 8 10 (-46612339976207) false).map Grid.toRows)
private def box17503_8_gram895_left : Option (Grid 11) := box17503_8_gram895_leftRows.map Grid.ofRows
private theorem box17503_8_gram895_left_eq : splitChild? row17503Orientation.signs box17503_8_gram895_run0 0 0 8 10 (-46612339976207) false = box17503_8_gram895_left := by decide +kernel

private def box17503_8_gram895_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram895_run0 0 0 8 10 (-46612339976207) true).map Grid.toRows)
private def box17503_8_gram895_right : Option (Grid 11) := box17503_8_gram895_rightRows.map Grid.ofRows
private theorem box17503_8_gram895_right_eq : splitChild? row17503Orientation.signs box17503_8_gram895_run0 0 0 8 10 (-46612339976207) true = box17503_8_gram895_right := by decide +kernel

private theorem box17503_8_gram896_run : box17503_8_gram895_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram895_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram895_left

private def box17503_8_gram896_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram895_left 0 0 1 8 (51238083071855) false).map Grid.toRows)
private def box17503_8_gram896_left : Option (Grid 11) := box17503_8_gram896_leftRows.map Grid.ofRows
private theorem box17503_8_gram896_left_eq : splitChild? row17503Orientation.signs box17503_8_gram895_left 0 0 1 8 (51238083071855) false = box17503_8_gram896_left := by decide +kernel

private def box17503_8_gram896_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram895_left 0 0 1 8 (51238083071855) true).map Grid.toRows)
private def box17503_8_gram896_right : Option (Grid 11) := box17503_8_gram896_rightRows.map Grid.ofRows
private theorem box17503_8_gram896_right_eq : splitChild? row17503Orientation.signs box17503_8_gram895_left 0 0 1 8 (51238083071855) true = box17503_8_gram896_right := by decide +kernel

private def box17503_8_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram896_left.bind (run row17503Orientation.signs 8 0x40314310403143104031431040314310403143104381403184a14381))).map Grid.toRows)
private def box17503_8_gram897_run0 : Option (Grid 11) := box17503_8_gram897_run0Rows.map Grid.ofRows
private theorem box17503_8_gram897_run0_eq : (box17503_8_gram896_left.bind (run row17503Orientation.signs 8 0x40314310403143104031431040314310403143104381403184a14381)) = box17503_8_gram897_run0 := by decide +kernel

private def box17503_8_gram897_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram897_run0.bind (run row17503Orientation.signs 6 0x403143104031431040314310))).map Grid.toRows)
private def box17503_8_gram897_run8 : Option (Grid 11) := box17503_8_gram897_run8Rows.map Grid.ofRows
private theorem box17503_8_gram897_run8_eq : (box17503_8_gram897_run0.bind (run row17503Orientation.signs 6 0x403143104031431040314310)) = box17503_8_gram897_run8 := by decide +kernel

private theorem box17503_8_gram897_run : box17503_8_gram896_left.bind (run row17503Orientation.signs 14 0x40314310403143104031431040314310403143104381403184a14381) = box17503_8_gram897_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x40314310403143104031431040314310403143104381403184a14381 box17503_8_gram897_run0_eq (box17503_8_gram897_run8_eq)

private def box17503_8_gram897_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram897_run8 0 0 1 10 (172840822932959) false).map Grid.toRows)
private def box17503_8_gram897_left : Option (Grid 11) := box17503_8_gram897_leftRows.map Grid.ofRows
private theorem box17503_8_gram897_left_eq : splitChild? row17503Orientation.signs box17503_8_gram897_run8 0 0 1 10 (172840822932959) false = box17503_8_gram897_left := by decide +kernel

private def box17503_8_gram897_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram897_run8 0 0 1 10 (172840822932959) true).map Grid.toRows)
private def box17503_8_gram897_right : Option (Grid 11) := box17503_8_gram897_rightRows.map Grid.ofRows
private theorem box17503_8_gram897_right_eq : splitChild? row17503Orientation.signs box17503_8_gram897_run8 0 0 1 10 (172840822932959) true = box17503_8_gram897_right := by decide +kernel

private def box17503_8_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram897_left.bind (run row17503Orientation.signs 5 0x80a480a1a08184314310))).map Grid.toRows)
private def box17503_8_gram898_run0 : Option (Grid 11) := box17503_8_gram898_run0Rows.map Grid.ofRows
private theorem box17503_8_gram898_run0_eq : (box17503_8_gram897_left.bind (run row17503Orientation.signs 5 0x80a480a1a08184314310)) = box17503_8_gram898_run0 := by decide +kernel

private theorem box17503_8_gram898_run : box17503_8_gram897_left.bind (run row17503Orientation.signs 5 0x80a480a1a08184314310) = box17503_8_gram898_run0 :=
  box17503_8_gram898_run0_eq

def box17503_8_gram898 : Tree 11 := .close 5 0x80a480a1a08184314310
private theorem box17503_8_gram898_checked : box17503_8_gram898.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram897_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram898_run (by decide +kernel)

private def box17503_8_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram897_right.bind (run row17503Orientation.signs 4 0x804184a0a081a041))).map Grid.toRows)
private def box17503_8_gram899_run0 : Option (Grid 11) := box17503_8_gram899_run0Rows.map Grid.ofRows
private theorem box17503_8_gram899_run0_eq : (box17503_8_gram897_right.bind (run row17503Orientation.signs 4 0x804184a0a081a041)) = box17503_8_gram899_run0 := by decide +kernel

private theorem box17503_8_gram899_run : box17503_8_gram897_right.bind (run row17503Orientation.signs 4 0x804184a0a081a041) = box17503_8_gram899_run0 :=
  box17503_8_gram899_run0_eq

def box17503_8_gram899 : Tree 11 := .close 4 0x804184a0a081a041
private theorem box17503_8_gram899_checked : box17503_8_gram899.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram897_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram899_run (by decide +kernel)

def box17503_8_gram897 : Tree 11 := .split 14 0x40314310403143104031431040314310403143104381403184a14381 1 10 (172840822932959) box17503_8_gram898 box17503_8_gram899
private theorem box17503_8_gram897_checked : box17503_8_gram897.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram896_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram897_run box17503_8_gram897_left_eq box17503_8_gram897_right_eq box17503_8_gram898_checked box17503_8_gram899_checked

private def box17503_8_gram900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram896_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_8_gram900_run0 : Option (Grid 11) := box17503_8_gram900_run0Rows.map Grid.ofRows
private theorem box17503_8_gram900_run0_eq : (box17503_8_gram896_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_8_gram900_run0 := by decide +kernel

private theorem box17503_8_gram900_run : box17503_8_gram896_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_8_gram900_run0 :=
  box17503_8_gram900_run0_eq

private def box17503_8_gram900_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram900_run0 0 0 1 10 (172840822932959) false).map Grid.toRows)
private def box17503_8_gram900_left : Option (Grid 11) := box17503_8_gram900_leftRows.map Grid.ofRows
private theorem box17503_8_gram900_left_eq : splitChild? row17503Orientation.signs box17503_8_gram900_run0 0 0 1 10 (172840822932959) false = box17503_8_gram900_left := by decide +kernel

private def box17503_8_gram900_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram900_run0 0 0 1 10 (172840822932959) true).map Grid.toRows)
private def box17503_8_gram900_right : Option (Grid 11) := box17503_8_gram900_rightRows.map Grid.ofRows
private theorem box17503_8_gram900_right_eq : splitChild? row17503Orientation.signs box17503_8_gram900_run0 0 0 1 10 (172840822932959) true = box17503_8_gram900_right := by decide +kernel

private theorem box17503_8_gram901_run : box17503_8_gram900_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram900_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram900_left

private def box17503_8_gram901_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram900_left 0 0 8 10 (-71858036567558) false).map Grid.toRows)
private def box17503_8_gram901_left : Option (Grid 11) := box17503_8_gram901_leftRows.map Grid.ofRows
private theorem box17503_8_gram901_left_eq : splitChild? row17503Orientation.signs box17503_8_gram900_left 0 0 8 10 (-71858036567558) false = box17503_8_gram901_left := by decide +kernel

private def box17503_8_gram901_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram900_left 0 0 8 10 (-71858036567558) true).map Grid.toRows)
private def box17503_8_gram901_right : Option (Grid 11) := box17503_8_gram901_rightRows.map Grid.ofRows
private theorem box17503_8_gram901_right_eq : splitChild? row17503Orientation.signs box17503_8_gram900_left 0 0 8 10 (-71858036567558) true = box17503_8_gram901_right := by decide +kernel

private theorem box17503_8_gram902_run : box17503_8_gram901_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram901_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram901_left

private def box17503_8_gram902_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram901_left 0 0 1 8 (75712822480597) false).map Grid.toRows)
private def box17503_8_gram902_left : Option (Grid 11) := box17503_8_gram902_leftRows.map Grid.ofRows
private theorem box17503_8_gram902_left_eq : splitChild? row17503Orientation.signs box17503_8_gram901_left 0 0 1 8 (75712822480597) false = box17503_8_gram902_left := by decide +kernel

private def box17503_8_gram902_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram901_left 0 0 1 8 (75712822480597) true).map Grid.toRows)
private def box17503_8_gram902_right : Option (Grid 11) := box17503_8_gram902_rightRows.map Grid.ofRows
private theorem box17503_8_gram902_right_eq : splitChild? row17503Orientation.signs box17503_8_gram901_left 0 0 1 8 (75712822480597) true = box17503_8_gram902_right := by decide +kernel

private def box17503_8_gram903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram902_left.bind (run row17503Orientation.signs 8 0x905292819081923182a032a021a09580a340a28593849184908450a243814081904184a082a0a250431050a891a4a08140818031))).map Grid.toRows)
private def box17503_8_gram903_run0 : Option (Grid 11) := box17503_8_gram903_run0Rows.map Grid.ofRows
private theorem box17503_8_gram903_run0_eq : (box17503_8_gram902_left.bind (run row17503Orientation.signs 8 0x905292819081923182a032a021a09580a340a28593849184908450a243814081904184a082a0a250431050a891a4a08140818031)) = box17503_8_gram903_run0 := by decide +kernel

private def box17503_8_gram903_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram903_run0.bind (run row17503Orientation.signs 8 0x905292819081923182a032a021a09580a340a28593849184908450a243814081904184a0))).map Grid.toRows)
private def box17503_8_gram903_run8 : Option (Grid 11) := box17503_8_gram903_run8Rows.map Grid.ofRows
private theorem box17503_8_gram903_run8_eq : (box17503_8_gram903_run0.bind (run row17503Orientation.signs 8 0x905292819081923182a032a021a09580a340a28593849184908450a243814081904184a0)) = box17503_8_gram903_run8 := by decide +kernel

private def box17503_8_gram903_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram903_run8.bind (run row17503Orientation.signs 8 0x905292819081923182a032a021a09580a340a285))).map Grid.toRows)
private def box17503_8_gram903_run16 : Option (Grid 11) := box17503_8_gram903_run16Rows.map Grid.ofRows
private theorem box17503_8_gram903_run16_eq : (box17503_8_gram903_run8.bind (run row17503Orientation.signs 8 0x905292819081923182a032a021a09580a340a285)) = box17503_8_gram903_run16 := by decide +kernel

private def box17503_8_gram903_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram903_run16.bind (run row17503Orientation.signs 2 0x90529281))).map Grid.toRows)
private def box17503_8_gram903_run24 : Option (Grid 11) := box17503_8_gram903_run24Rows.map Grid.ofRows
private theorem box17503_8_gram903_run24_eq : (box17503_8_gram903_run16.bind (run row17503Orientation.signs 2 0x90529281)) = box17503_8_gram903_run24 := by decide +kernel

private theorem box17503_8_gram903_run : box17503_8_gram902_left.bind (run row17503Orientation.signs 26 0x905292819081923182a032a021a09580a340a28593849184908450a243814081904184a082a0a250431050a891a4a08140818031) = box17503_8_gram903_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x905292819081923182a032a021a09580a340a28593849184908450a243814081904184a082a0a250431050a891a4a08140818031 box17503_8_gram903_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x905292819081923182a032a021a09580a340a28593849184908450a243814081904184a0 box17503_8_gram903_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x905292819081923182a032a021a09580a340a285 box17503_8_gram903_run16_eq (box17503_8_gram903_run24_eq)))

def box17503_8_gram903 : Tree 11 := .close 26 0x905292819081923182a032a021a09580a340a28593849184908450a243814081904184a082a0a250431050a891a4a08140818031
private theorem box17503_8_gram903_checked : box17503_8_gram903.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram902_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram903_run (by decide +kernel)

private def box17503_8_gram904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram902_right.bind (run row17503Orientation.signs 8 0x9381918484a0408184a090844081904184a091a440a1a0818031))).map Grid.toRows)
private def box17503_8_gram904_run0 : Option (Grid 11) := box17503_8_gram904_run0Rows.map Grid.ofRows
private theorem box17503_8_gram904_run0_eq : (box17503_8_gram902_right.bind (run row17503Orientation.signs 8 0x9381918484a0408184a090844081904184a091a440a1a0818031)) = box17503_8_gram904_run0 := by decide +kernel

private def box17503_8_gram904_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram904_run0.bind (run row17503Orientation.signs 5 0x9381918484a0408184a0))).map Grid.toRows)
private def box17503_8_gram904_run8 : Option (Grid 11) := box17503_8_gram904_run8Rows.map Grid.ofRows
private theorem box17503_8_gram904_run8_eq : (box17503_8_gram904_run0.bind (run row17503Orientation.signs 5 0x9381918484a0408184a0)) = box17503_8_gram904_run8 := by decide +kernel

private theorem box17503_8_gram904_run : box17503_8_gram902_right.bind (run row17503Orientation.signs 13 0x9381918484a0408184a090844081904184a091a440a1a0818031) = box17503_8_gram904_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x9381918484a0408184a090844081904184a091a440a1a0818031 box17503_8_gram904_run0_eq (box17503_8_gram904_run8_eq)

private def box17503_8_gram904_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram904_run8 0 0 1 10 (160217974637284) false).map Grid.toRows)
private def box17503_8_gram904_left : Option (Grid 11) := box17503_8_gram904_leftRows.map Grid.ofRows
private theorem box17503_8_gram904_left_eq : splitChild? row17503Orientation.signs box17503_8_gram904_run8 0 0 1 10 (160217974637284) false = box17503_8_gram904_left := by decide +kernel

private def box17503_8_gram904_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram904_run8 0 0 1 10 (160217974637284) true).map Grid.toRows)
private def box17503_8_gram904_right : Option (Grid 11) := box17503_8_gram904_rightRows.map Grid.ofRows
private theorem box17503_8_gram904_right_eq : splitChild? row17503Orientation.signs box17503_8_gram904_run8 0 0 1 10 (160217974637284) true = box17503_8_gram904_right := by decide +kernel

private def box17503_8_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram904_left.bind (run row17503Orientation.signs 8 0xa140409890524081923132a021a09580a285918484a082a0a250a31050a8a081))).map Grid.toRows)
private def box17503_8_gram905_run0 : Option (Grid 11) := box17503_8_gram905_run0Rows.map Grid.ofRows
private theorem box17503_8_gram905_run0_eq : (box17503_8_gram904_left.bind (run row17503Orientation.signs 8 0xa140409890524081923132a021a09580a285918484a082a0a250a31050a8a081)) = box17503_8_gram905_run0 := by decide +kernel

private def box17503_8_gram905_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram905_run0.bind (run row17503Orientation.signs 8 0xa140409890524081923132a021a09580))).map Grid.toRows)
private def box17503_8_gram905_run8 : Option (Grid 11) := box17503_8_gram905_run8Rows.map Grid.ofRows
private theorem box17503_8_gram905_run8_eq : (box17503_8_gram905_run0.bind (run row17503Orientation.signs 8 0xa140409890524081923132a021a09580)) = box17503_8_gram905_run8 := by decide +kernel

private theorem box17503_8_gram905_run : box17503_8_gram904_left.bind (run row17503Orientation.signs 16 0xa140409890524081923132a021a09580a285918484a082a0a250a31050a8a081) = box17503_8_gram905_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa140409890524081923132a021a09580a285918484a082a0a250a31050a8a081 box17503_8_gram905_run0_eq (box17503_8_gram905_run8_eq)

def box17503_8_gram905 : Tree 11 := .close 16 0xa140409890524081923132a021a09580a285918484a082a0a250a31050a8a081
private theorem box17503_8_gram905_checked : box17503_8_gram905.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram904_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram905_run (by decide +kernel)

private def box17503_8_gram906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram904_right.bind (run row17503Orientation.signs 8 0xa940a920905292a1908121a0a9809580a285918484a082a0a25050a8a041))).map Grid.toRows)
private def box17503_8_gram906_run0 : Option (Grid 11) := box17503_8_gram906_run0Rows.map Grid.ofRows
private theorem box17503_8_gram906_run0_eq : (box17503_8_gram904_right.bind (run row17503Orientation.signs 8 0xa940a920905292a1908121a0a9809580a285918484a082a0a25050a8a041)) = box17503_8_gram906_run0 := by decide +kernel

private def box17503_8_gram906_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram906_run0.bind (run row17503Orientation.signs 7 0xa940a920905292a1908121a0a980))).map Grid.toRows)
private def box17503_8_gram906_run8 : Option (Grid 11) := box17503_8_gram906_run8Rows.map Grid.ofRows
private theorem box17503_8_gram906_run8_eq : (box17503_8_gram906_run0.bind (run row17503Orientation.signs 7 0xa940a920905292a1908121a0a980)) = box17503_8_gram906_run8 := by decide +kernel

private theorem box17503_8_gram906_run : box17503_8_gram904_right.bind (run row17503Orientation.signs 15 0xa940a920905292a1908121a0a9809580a285918484a082a0a25050a8a041) = box17503_8_gram906_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa940a920905292a1908121a0a9809580a285918484a082a0a25050a8a041 box17503_8_gram906_run0_eq (box17503_8_gram906_run8_eq)

def box17503_8_gram906 : Tree 11 := .close 15 0xa940a920905292a1908121a0a9809580a285918484a082a0a25050a8a041
private theorem box17503_8_gram906_checked : box17503_8_gram906.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram904_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram906_run (by decide +kernel)

def box17503_8_gram904 : Tree 11 := .split 13 0x9381918484a0408184a090844081904184a091a440a1a0818031 1 10 (160217974637284) box17503_8_gram905 box17503_8_gram906
private theorem box17503_8_gram904_checked : box17503_8_gram904.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram902_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram904_run box17503_8_gram904_left_eq box17503_8_gram904_right_eq box17503_8_gram905_checked box17503_8_gram906_checked

def box17503_8_gram902 : Tree 11 := .split 0 0x0 1 8 (75712822480597) box17503_8_gram903 box17503_8_gram904
private theorem box17503_8_gram902_checked : box17503_8_gram902.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram901_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram902_run box17503_8_gram902_left_eq box17503_8_gram902_right_eq box17503_8_gram903_checked box17503_8_gram904_checked

private def box17503_8_gram907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram901_right.bind (run row17503Orientation.signs 8 0x80949052804184319231403184a032a021a09580431021a850a8a2859384918490844381a34180418431403184a082a04310a2858041403184a082a0a250431050a84381804184a0904180414031438184a0431040a1a081))).map Grid.toRows)
private def box17503_8_gram907_run0 : Option (Grid 11) := box17503_8_gram907_run0Rows.map Grid.ofRows
private theorem box17503_8_gram907_run0_eq : (box17503_8_gram901_right.bind (run row17503Orientation.signs 8 0x80949052804184319231403184a032a021a09580431021a850a8a2859384918490844381a34180418431403184a082a04310a2858041403184a082a0a250431050a84381804184a0904180414031438184a0431040a1a081)) = box17503_8_gram907_run0 := by decide +kernel

private def box17503_8_gram907_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram907_run0.bind (run row17503Orientation.signs 8 0x80949052804184319231403184a032a021a09580431021a850a8a2859384918490844381a34180418431403184a082a04310a2858041403184a082a0a250431050a84381804184a0))).map Grid.toRows)
private def box17503_8_gram907_run8 : Option (Grid 11) := box17503_8_gram907_run8Rows.map Grid.ofRows
private theorem box17503_8_gram907_run8_eq : (box17503_8_gram907_run0.bind (run row17503Orientation.signs 8 0x80949052804184319231403184a032a021a09580431021a850a8a2859384918490844381a34180418431403184a082a04310a2858041403184a082a0a250431050a84381804184a0)) = box17503_8_gram907_run8 := by decide +kernel

private def box17503_8_gram907_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram907_run8.bind (run row17503Orientation.signs 8 0x80949052804184319231403184a032a021a09580431021a850a8a2859384918490844381a34180418431403184a082a04310a28580414031))).map Grid.toRows)
private def box17503_8_gram907_run16 : Option (Grid 11) := box17503_8_gram907_run16Rows.map Grid.ofRows
private theorem box17503_8_gram907_run16_eq : (box17503_8_gram907_run8.bind (run row17503Orientation.signs 8 0x80949052804184319231403184a032a021a09580431021a850a8a2859384918490844381a34180418431403184a082a04310a28580414031)) = box17503_8_gram907_run16 := by decide +kernel

private def box17503_8_gram907_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram907_run16.bind (run row17503Orientation.signs 8 0x80949052804184319231403184a032a021a09580431021a850a8a2859384918490844381a3418041))).map Grid.toRows)
private def box17503_8_gram907_run24 : Option (Grid 11) := box17503_8_gram907_run24Rows.map Grid.ofRows
private theorem box17503_8_gram907_run24_eq : (box17503_8_gram907_run16.bind (run row17503Orientation.signs 8 0x80949052804184319231403184a032a021a09580431021a850a8a2859384918490844381a3418041)) = box17503_8_gram907_run24 := by decide +kernel

private def box17503_8_gram907_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram907_run24.bind (run row17503Orientation.signs 8 0x80949052804184319231403184a032a021a09580431021a8))).map Grid.toRows)
private def box17503_8_gram907_run32 : Option (Grid 11) := box17503_8_gram907_run32Rows.map Grid.ofRows
private theorem box17503_8_gram907_run32_eq : (box17503_8_gram907_run24.bind (run row17503Orientation.signs 8 0x80949052804184319231403184a032a021a09580431021a8)) = box17503_8_gram907_run32 := by decide +kernel

private def box17503_8_gram907_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram907_run32.bind (run row17503Orientation.signs 4 0x8094905280418431))).map Grid.toRows)
private def box17503_8_gram907_run40 : Option (Grid 11) := box17503_8_gram907_run40Rows.map Grid.ofRows
private theorem box17503_8_gram907_run40_eq : (box17503_8_gram907_run32.bind (run row17503Orientation.signs 4 0x8094905280418431)) = box17503_8_gram907_run40 := by decide +kernel

private theorem box17503_8_gram907_run : box17503_8_gram901_right.bind (run row17503Orientation.signs 44 0x80949052804184319231403184a032a021a09580431021a850a8a2859384918490844381a34180418431403184a082a04310a2858041403184a082a0a250431050a84381804184a0904180414031438184a0431040a1a081) = box17503_8_gram907_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x80949052804184319231403184a032a021a09580431021a850a8a2859384918490844381a34180418431403184a082a04310a2858041403184a082a0a250431050a84381804184a0904180414031438184a0431040a1a081 box17503_8_gram907_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x80949052804184319231403184a032a021a09580431021a850a8a2859384918490844381a34180418431403184a082a04310a2858041403184a082a0a250431050a84381804184a0 box17503_8_gram907_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x80949052804184319231403184a032a021a09580431021a850a8a2859384918490844381a34180418431403184a082a04310a28580414031 box17503_8_gram907_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x80949052804184319231403184a032a021a09580431021a850a8a2859384918490844381a3418041 box17503_8_gram907_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x80949052804184319231403184a032a021a09580431021a8 box17503_8_gram907_run32_eq (box17503_8_gram907_run40_eq)))))

def box17503_8_gram907 : Tree 11 := .close 44 0x80949052804184319231403184a032a021a09580431021a850a8a2859384918490844381a34180418431403184a082a04310a2858041403184a082a0a250431050a84381804184a0904180414031438184a0431040a1a081
private theorem box17503_8_gram907_checked : box17503_8_gram907.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram901_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram907_run (by decide +kernel)

def box17503_8_gram901 : Tree 11 := .split 0 0x0 8 10 (-71858036567558) box17503_8_gram902 box17503_8_gram907
private theorem box17503_8_gram901_checked : box17503_8_gram901.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram900_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram901_run box17503_8_gram901_left_eq box17503_8_gram901_right_eq box17503_8_gram902_checked box17503_8_gram907_checked

private def box17503_8_gram908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram900_right.bind (run row17503Orientation.signs 2 0xa041a031))).map Grid.toRows)
private def box17503_8_gram908_run0 : Option (Grid 11) := box17503_8_gram908_run0Rows.map Grid.ofRows
private theorem box17503_8_gram908_run0_eq : (box17503_8_gram900_right.bind (run row17503Orientation.signs 2 0xa041a031)) = box17503_8_gram908_run0 := by decide +kernel

private theorem box17503_8_gram908_run : box17503_8_gram900_right.bind (run row17503Orientation.signs 2 0xa041a031) = box17503_8_gram908_run0 :=
  box17503_8_gram908_run0_eq

private def box17503_8_gram908_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram908_run0 0 0 8 10 (-71858036567558) false).map Grid.toRows)
private def box17503_8_gram908_left : Option (Grid 11) := box17503_8_gram908_leftRows.map Grid.ofRows
private theorem box17503_8_gram908_left_eq : splitChild? row17503Orientation.signs box17503_8_gram908_run0 0 0 8 10 (-71858036567558) false = box17503_8_gram908_left := by decide +kernel

private def box17503_8_gram908_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram908_run0 0 0 8 10 (-71858036567558) true).map Grid.toRows)
private def box17503_8_gram908_right : Option (Grid 11) := box17503_8_gram908_rightRows.map Grid.ofRows
private theorem box17503_8_gram908_right_eq : splitChild? row17503Orientation.signs box17503_8_gram908_run0 0 0 8 10 (-71858036567558) true = box17503_8_gram908_right := by decide +kernel

private theorem box17503_8_gram909_run : box17503_8_gram908_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram908_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram908_left

private def box17503_8_gram909_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram908_left 0 0 1 8 (75712822480597) false).map Grid.toRows)
private def box17503_8_gram909_left : Option (Grid 11) := box17503_8_gram909_leftRows.map Grid.ofRows
private theorem box17503_8_gram909_left_eq : splitChild? row17503Orientation.signs box17503_8_gram908_left 0 0 1 8 (75712822480597) false = box17503_8_gram909_left := by decide +kernel

private def box17503_8_gram909_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram908_left 0 0 1 8 (75712822480597) true).map Grid.toRows)
private def box17503_8_gram909_right : Option (Grid 11) := box17503_8_gram909_rightRows.map Grid.ofRows
private theorem box17503_8_gram909_right_eq : splitChild? row17503Orientation.signs box17503_8_gram908_left 0 0 1 8 (75712822480597) true = box17503_8_gram909_right := by decide +kernel

private def box17503_8_gram910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram909_left.bind (run row17503Orientation.signs 8 0xa940a920907670a492a3a943a981978193819081a341903140314310a2859384918460524381408184a082a032a0a250a310431050a840a1a081708187318031))).map Grid.toRows)
private def box17503_8_gram910_run0 : Option (Grid 11) := box17503_8_gram910_run0Rows.map Grid.ofRows
private theorem box17503_8_gram910_run0_eq : (box17503_8_gram909_left.bind (run row17503Orientation.signs 8 0xa940a920907670a492a3a943a981978193819081a341903140314310a2859384918460524381408184a082a032a0a250a310431050a840a1a081708187318031)) = box17503_8_gram910_run0 := by decide +kernel

private def box17503_8_gram910_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram910_run0.bind (run row17503Orientation.signs 8 0xa940a920907670a492a3a943a981978193819081a341903140314310a2859384918460524381408184a082a032a0a250))).map Grid.toRows)
private def box17503_8_gram910_run8 : Option (Grid 11) := box17503_8_gram910_run8Rows.map Grid.ofRows
private theorem box17503_8_gram910_run8_eq : (box17503_8_gram910_run0.bind (run row17503Orientation.signs 8 0xa940a920907670a492a3a943a981978193819081a341903140314310a2859384918460524381408184a082a032a0a250)) = box17503_8_gram910_run8 := by decide +kernel

private def box17503_8_gram910_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram910_run8.bind (run row17503Orientation.signs 8 0xa940a920907670a492a3a943a981978193819081a341903140314310a2859384))).map Grid.toRows)
private def box17503_8_gram910_run16 : Option (Grid 11) := box17503_8_gram910_run16Rows.map Grid.ofRows
private theorem box17503_8_gram910_run16_eq : (box17503_8_gram910_run8.bind (run row17503Orientation.signs 8 0xa940a920907670a492a3a943a981978193819081a341903140314310a2859384)) = box17503_8_gram910_run16 := by decide +kernel

private def box17503_8_gram910_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram910_run16.bind (run row17503Orientation.signs 8 0xa940a920907670a492a3a943a9819781))).map Grid.toRows)
private def box17503_8_gram910_run24 : Option (Grid 11) := box17503_8_gram910_run24Rows.map Grid.ofRows
private theorem box17503_8_gram910_run24_eq : (box17503_8_gram910_run16.bind (run row17503Orientation.signs 8 0xa940a920907670a492a3a943a9819781)) = box17503_8_gram910_run24 := by decide +kernel

private theorem box17503_8_gram910_run : box17503_8_gram909_left.bind (run row17503Orientation.signs 32 0xa940a920907670a492a3a943a981978193819081a341903140314310a2859384918460524381408184a082a032a0a250a310431050a840a1a081708187318031) = box17503_8_gram910_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa940a920907670a492a3a943a981978193819081a341903140314310a2859384918460524381408184a082a032a0a250a310431050a840a1a081708187318031 box17503_8_gram910_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa940a920907670a492a3a943a981978193819081a341903140314310a2859384918460524381408184a082a032a0a250 box17503_8_gram910_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa940a920907670a492a3a943a981978193819081a341903140314310a2859384 box17503_8_gram910_run16_eq (box17503_8_gram910_run24_eq)))

def box17503_8_gram910 : Tree 11 := .close 32 0xa940a920907670a492a3a943a981978193819081a341903140314310a2859384918460524381408184a082a032a0a250a310431050a840a1a081708187318031
private theorem box17503_8_gram910_checked : box17503_8_gram910.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram909_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram910_run (by decide +kernel)

private def box17503_8_gram911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram909_right.bind (run row17503Orientation.signs 7 0x91a4a980904191a440a1a0818031))).map Grid.toRows)
private def box17503_8_gram911_run0 : Option (Grid 11) := box17503_8_gram911_run0Rows.map Grid.ofRows
private theorem box17503_8_gram911_run0_eq : (box17503_8_gram909_right.bind (run row17503Orientation.signs 7 0x91a4a980904191a440a1a0818031)) = box17503_8_gram911_run0 := by decide +kernel

private theorem box17503_8_gram911_run : box17503_8_gram909_right.bind (run row17503Orientation.signs 7 0x91a4a980904191a440a1a0818031) = box17503_8_gram911_run0 :=
  box17503_8_gram911_run0_eq

private def box17503_8_gram911_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram911_run0 0 0 1 10 (185463671228634) false).map Grid.toRows)
private def box17503_8_gram911_left : Option (Grid 11) := box17503_8_gram911_leftRows.map Grid.ofRows
private theorem box17503_8_gram911_left_eq : splitChild? row17503Orientation.signs box17503_8_gram911_run0 0 0 1 10 (185463671228634) false = box17503_8_gram911_left := by decide +kernel

private def box17503_8_gram911_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram911_run0 0 0 1 10 (185463671228634) true).map Grid.toRows)
private def box17503_8_gram911_right : Option (Grid 11) := box17503_8_gram911_rightRows.map Grid.ofRows
private theorem box17503_8_gram911_right_eq : splitChild? row17503Orientation.signs box17503_8_gram911_run0 0 0 1 10 (185463671228634) true = box17503_8_gram911_right := by decide +kernel

private def box17503_8_gram912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram911_left.bind (run row17503Orientation.signs 8 0xa941a921918091a4905292a1a9209285906292a121a0a9809580a2859062908182a0a28591846052904184a082a0a25050a840a1a081))).map Grid.toRows)
private def box17503_8_gram912_run0 : Option (Grid 11) := box17503_8_gram912_run0Rows.map Grid.ofRows
private theorem box17503_8_gram912_run0_eq : (box17503_8_gram911_left.bind (run row17503Orientation.signs 8 0xa941a921918091a4905292a1a9209285906292a121a0a9809580a2859062908182a0a28591846052904184a082a0a25050a840a1a081)) = box17503_8_gram912_run0 := by decide +kernel

private def box17503_8_gram912_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram912_run0.bind (run row17503Orientation.signs 8 0xa941a921918091a4905292a1a9209285906292a121a0a9809580a2859062908182a0a2859184))).map Grid.toRows)
private def box17503_8_gram912_run8 : Option (Grid 11) := box17503_8_gram912_run8Rows.map Grid.ofRows
private theorem box17503_8_gram912_run8_eq : (box17503_8_gram912_run0.bind (run row17503Orientation.signs 8 0xa941a921918091a4905292a1a9209285906292a121a0a9809580a2859062908182a0a2859184)) = box17503_8_gram912_run8 := by decide +kernel

private def box17503_8_gram912_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram912_run8.bind (run row17503Orientation.signs 8 0xa941a921918091a4905292a1a9209285906292a121a0))).map Grid.toRows)
private def box17503_8_gram912_run16 : Option (Grid 11) := box17503_8_gram912_run16Rows.map Grid.ofRows
private theorem box17503_8_gram912_run16_eq : (box17503_8_gram912_run8.bind (run row17503Orientation.signs 8 0xa941a921918091a4905292a1a9209285906292a121a0)) = box17503_8_gram912_run16 := by decide +kernel

private def box17503_8_gram912_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram912_run16.bind (run row17503Orientation.signs 3 0xa941a9219180))).map Grid.toRows)
private def box17503_8_gram912_run24 : Option (Grid 11) := box17503_8_gram912_run24Rows.map Grid.ofRows
private theorem box17503_8_gram912_run24_eq : (box17503_8_gram912_run16.bind (run row17503Orientation.signs 3 0xa941a9219180)) = box17503_8_gram912_run24 := by decide +kernel

private theorem box17503_8_gram912_run : box17503_8_gram911_left.bind (run row17503Orientation.signs 27 0xa941a921918091a4905292a1a9209285906292a121a0a9809580a2859062908182a0a28591846052904184a082a0a25050a840a1a081) = box17503_8_gram912_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa941a921918091a4905292a1a9209285906292a121a0a9809580a2859062908182a0a28591846052904184a082a0a25050a840a1a081 box17503_8_gram912_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa941a921918091a4905292a1a9209285906292a121a0a9809580a2859062908182a0a2859184 box17503_8_gram912_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa941a921918091a4905292a1a9209285906292a121a0 box17503_8_gram912_run16_eq (box17503_8_gram912_run24_eq)))

def box17503_8_gram912 : Tree 11 := .close 27 0xa941a921918091a4905292a1a9209285906292a121a0a9809580a2859062908182a0a28591846052904184a082a0a25050a840a1a081
private theorem box17503_8_gram912_checked : box17503_8_gram912.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram911_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram912_run (by decide +kernel)

private def box17503_8_gram913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram911_right.bind (run row17503Orientation.signs 8 0x9081a6716120321091a4a981904121a0a28591a451a454a3a98182a053a8a28591a46052a98154a082a0a310431050a891a440a1a981a041))).map Grid.toRows)
private def box17503_8_gram913_run0 : Option (Grid 11) := box17503_8_gram913_run0Rows.map Grid.ofRows
private theorem box17503_8_gram913_run0_eq : (box17503_8_gram911_right.bind (run row17503Orientation.signs 8 0x9081a6716120321091a4a981904121a0a28591a451a454a3a98182a053a8a28591a46052a98154a082a0a310431050a891a440a1a981a041)) = box17503_8_gram913_run0 := by decide +kernel

private def box17503_8_gram913_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram913_run0.bind (run row17503Orientation.signs 8 0x9081a6716120321091a4a981904121a0a28591a451a454a3a98182a053a8a28591a46052a98154a0))).map Grid.toRows)
private def box17503_8_gram913_run8 : Option (Grid 11) := box17503_8_gram913_run8Rows.map Grid.ofRows
private theorem box17503_8_gram913_run8_eq : (box17503_8_gram913_run0.bind (run row17503Orientation.signs 8 0x9081a6716120321091a4a981904121a0a28591a451a454a3a98182a053a8a28591a46052a98154a0)) = box17503_8_gram913_run8 := by decide +kernel

private def box17503_8_gram913_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram913_run8.bind (run row17503Orientation.signs 8 0x9081a6716120321091a4a981904121a0a28591a451a454a3))).map Grid.toRows)
private def box17503_8_gram913_run16 : Option (Grid 11) := box17503_8_gram913_run16Rows.map Grid.ofRows
private theorem box17503_8_gram913_run16_eq : (box17503_8_gram913_run8.bind (run row17503Orientation.signs 8 0x9081a6716120321091a4a981904121a0a28591a451a454a3)) = box17503_8_gram913_run16 := by decide +kernel

private def box17503_8_gram913_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram913_run16.bind (run row17503Orientation.signs 4 0x9081a67161203210))).map Grid.toRows)
private def box17503_8_gram913_run24 : Option (Grid 11) := box17503_8_gram913_run24Rows.map Grid.ofRows
private theorem box17503_8_gram913_run24_eq : (box17503_8_gram913_run16.bind (run row17503Orientation.signs 4 0x9081a67161203210)) = box17503_8_gram913_run24 := by decide +kernel

private theorem box17503_8_gram913_run : box17503_8_gram911_right.bind (run row17503Orientation.signs 28 0x9081a6716120321091a4a981904121a0a28591a451a454a3a98182a053a8a28591a46052a98154a082a0a310431050a891a440a1a981a041) = box17503_8_gram913_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x9081a6716120321091a4a981904121a0a28591a451a454a3a98182a053a8a28591a46052a98154a082a0a310431050a891a440a1a981a041 box17503_8_gram913_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x9081a6716120321091a4a981904121a0a28591a451a454a3a98182a053a8a28591a46052a98154a0 box17503_8_gram913_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x9081a6716120321091a4a981904121a0a28591a451a454a3 box17503_8_gram913_run16_eq (box17503_8_gram913_run24_eq)))

private def box17503_8_gram913_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram913_run24 0 0 8 10 (-84480884863233) false).map Grid.toRows)
private def box17503_8_gram913_left : Option (Grid 11) := box17503_8_gram913_leftRows.map Grid.ofRows
private theorem box17503_8_gram913_left_eq : splitChild? row17503Orientation.signs box17503_8_gram913_run24 0 0 8 10 (-84480884863233) false = box17503_8_gram913_left := by decide +kernel

private def box17503_8_gram913_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram913_run24 0 0 8 10 (-84480884863233) true).map Grid.toRows)
private def box17503_8_gram913_right : Option (Grid 11) := box17503_8_gram913_rightRows.map Grid.ofRows
private theorem box17503_8_gram913_right_eq : splitChild? row17503Orientation.signs box17503_8_gram913_run24 0 0 8 10 (-84480884863233) true = box17503_8_gram913_right := by decide +kernel

private def box17503_8_gram914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram913_left.bind (run row17503Orientation.signs 8 0x504242a0429692a354a19381648051a850a886a7a28591a487a184a1a980))).map Grid.toRows)
private def box17503_8_gram914_run0 : Option (Grid 11) := box17503_8_gram914_run0Rows.map Grid.ofRows
private theorem box17503_8_gram914_run0_eq : (box17503_8_gram913_left.bind (run row17503Orientation.signs 8 0x504242a0429692a354a19381648051a850a886a7a28591a487a184a1a980)) = box17503_8_gram914_run0 := by decide +kernel

private def box17503_8_gram914_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram914_run0.bind (run row17503Orientation.signs 7 0x504242a0429692a354a193816480))).map Grid.toRows)
private def box17503_8_gram914_run8 : Option (Grid 11) := box17503_8_gram914_run8Rows.map Grid.ofRows
private theorem box17503_8_gram914_run8_eq : (box17503_8_gram914_run0.bind (run row17503Orientation.signs 7 0x504242a0429692a354a193816480)) = box17503_8_gram914_run8 := by decide +kernel

private theorem box17503_8_gram914_run : box17503_8_gram913_left.bind (run row17503Orientation.signs 15 0x504242a0429692a354a19381648051a850a886a7a28591a487a184a1a980) = box17503_8_gram914_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x504242a0429692a354a19381648051a850a886a7a28591a487a184a1a980 box17503_8_gram914_run0_eq (box17503_8_gram914_run8_eq)

def box17503_8_gram914 : Tree 11 := .close 15 0x504242a0429692a354a19381648051a850a886a7a28591a487a184a1a980
private theorem box17503_8_gram914_checked : box17503_8_gram914.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram913_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram914_run (by decide +kernel)

private def box17503_8_gram915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram913_right.bind (run row17503Orientation.signs 8 0x321032a921a993a891a4a94393a221a0a92093a8a28592a3a943906293814381908184a082a032a0a3104310a28591a492a340a19381a08182a0a980))).map Grid.toRows)
private def box17503_8_gram915_run0 : Option (Grid 11) := box17503_8_gram915_run0Rows.map Grid.ofRows
private theorem box17503_8_gram915_run0_eq : (box17503_8_gram913_right.bind (run row17503Orientation.signs 8 0x321032a921a993a891a4a94393a221a0a92093a8a28592a3a943906293814381908184a082a032a0a3104310a28591a492a340a19381a08182a0a980)) = box17503_8_gram915_run0 := by decide +kernel

private def box17503_8_gram915_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram915_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a891a4a94393a221a0a92093a8a28592a3a943906293814381908184a082a032a0a3104310))).map Grid.toRows)
private def box17503_8_gram915_run8 : Option (Grid 11) := box17503_8_gram915_run8Rows.map Grid.ofRows
private theorem box17503_8_gram915_run8_eq : (box17503_8_gram915_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a891a4a94393a221a0a92093a8a28592a3a943906293814381908184a082a032a0a3104310)) = box17503_8_gram915_run8 := by decide +kernel

private def box17503_8_gram915_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram915_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a891a4a94393a221a0a92093a8a28592a3a9439062))).map Grid.toRows)
private def box17503_8_gram915_run16 : Option (Grid 11) := box17503_8_gram915_run16Rows.map Grid.ofRows
private theorem box17503_8_gram915_run16_eq : (box17503_8_gram915_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a891a4a94393a221a0a92093a8a28592a3a9439062)) = box17503_8_gram915_run16 := by decide +kernel

private def box17503_8_gram915_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram915_run16.bind (run row17503Orientation.signs 6 0x321032a921a993a891a4a943))).map Grid.toRows)
private def box17503_8_gram915_run24 : Option (Grid 11) := box17503_8_gram915_run24Rows.map Grid.ofRows
private theorem box17503_8_gram915_run24_eq : (box17503_8_gram915_run16.bind (run row17503Orientation.signs 6 0x321032a921a993a891a4a943)) = box17503_8_gram915_run24 := by decide +kernel

private theorem box17503_8_gram915_run : box17503_8_gram913_right.bind (run row17503Orientation.signs 30 0x321032a921a993a891a4a94393a221a0a92093a8a28592a3a943906293814381908184a082a032a0a3104310a28591a492a340a19381a08182a0a980) = box17503_8_gram915_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x321032a921a993a891a4a94393a221a0a92093a8a28592a3a943906293814381908184a082a032a0a3104310a28591a492a340a19381a08182a0a980 box17503_8_gram915_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x321032a921a993a891a4a94393a221a0a92093a8a28592a3a943906293814381908184a082a032a0a3104310 box17503_8_gram915_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a921a993a891a4a94393a221a0a92093a8a28592a3a9439062 box17503_8_gram915_run16_eq (box17503_8_gram915_run24_eq)))

def box17503_8_gram915 : Tree 11 := .close 30 0x321032a921a993a891a4a94393a221a0a92093a8a28592a3a943906293814381908184a082a032a0a3104310a28591a492a340a19381a08182a0a980
private theorem box17503_8_gram915_checked : box17503_8_gram915.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram913_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram915_run (by decide +kernel)

def box17503_8_gram913 : Tree 11 := .split 28 0x9081a6716120321091a4a981904121a0a28591a451a454a3a98182a053a8a28591a46052a98154a082a0a310431050a891a440a1a981a041 8 10 (-84480884863233) box17503_8_gram914 box17503_8_gram915
private theorem box17503_8_gram913_checked : box17503_8_gram913.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram911_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram913_run box17503_8_gram913_left_eq box17503_8_gram913_right_eq box17503_8_gram914_checked box17503_8_gram915_checked

def box17503_8_gram911 : Tree 11 := .split 7 0x91a4a980904191a440a1a0818031 1 10 (185463671228634) box17503_8_gram912 box17503_8_gram913
private theorem box17503_8_gram911_checked : box17503_8_gram911.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram909_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram911_run box17503_8_gram911_left_eq box17503_8_gram911_right_eq box17503_8_gram912_checked box17503_8_gram913_checked

def box17503_8_gram909 : Tree 11 := .split 0 0x0 1 8 (75712822480597) box17503_8_gram910 box17503_8_gram911
private theorem box17503_8_gram909_checked : box17503_8_gram909.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram908_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram909_run box17503_8_gram909_left_eq box17503_8_gram909_right_eq box17503_8_gram910_checked box17503_8_gram911_checked

private def box17503_8_gram916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram908_right.bind (run row17503Orientation.signs 8 0x91848431431040314310403184a04310a2859041403182a0a2859184438184a082a0431040a1a081))).map Grid.toRows)
private def box17503_8_gram916_run0 : Option (Grid 11) := box17503_8_gram916_run0Rows.map Grid.ofRows
private theorem box17503_8_gram916_run0_eq : (box17503_8_gram908_right.bind (run row17503Orientation.signs 8 0x91848431431040314310403184a04310a2859041403182a0a2859184438184a082a0431040a1a081)) = box17503_8_gram916_run0 := by decide +kernel

private def box17503_8_gram916_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram916_run0.bind (run row17503Orientation.signs 8 0x91848431431040314310403184a04310a2859041403182a0))).map Grid.toRows)
private def box17503_8_gram916_run8 : Option (Grid 11) := box17503_8_gram916_run8Rows.map Grid.ofRows
private theorem box17503_8_gram916_run8_eq : (box17503_8_gram916_run0.bind (run row17503Orientation.signs 8 0x91848431431040314310403184a04310a2859041403182a0)) = box17503_8_gram916_run8 := by decide +kernel

private def box17503_8_gram916_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram916_run8.bind (run row17503Orientation.signs 4 0x9184843143104031))).map Grid.toRows)
private def box17503_8_gram916_run16 : Option (Grid 11) := box17503_8_gram916_run16Rows.map Grid.ofRows
private theorem box17503_8_gram916_run16_eq : (box17503_8_gram916_run8.bind (run row17503Orientation.signs 4 0x9184843143104031)) = box17503_8_gram916_run16 := by decide +kernel

private theorem box17503_8_gram916_run : box17503_8_gram908_right.bind (run row17503Orientation.signs 20 0x91848431431040314310403184a04310a2859041403182a0a2859184438184a082a0431040a1a081) = box17503_8_gram916_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x91848431431040314310403184a04310a2859041403182a0a2859184438184a082a0431040a1a081 box17503_8_gram916_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x91848431431040314310403184a04310a2859041403182a0 box17503_8_gram916_run8_eq (box17503_8_gram916_run16_eq))

private def box17503_8_gram916_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram916_run16 0 0 1 8 (75712822480597) false).map Grid.toRows)
private def box17503_8_gram916_left : Option (Grid 11) := box17503_8_gram916_leftRows.map Grid.ofRows
private theorem box17503_8_gram916_left_eq : splitChild? row17503Orientation.signs box17503_8_gram916_run16 0 0 1 8 (75712822480597) false = box17503_8_gram916_left := by decide +kernel

private def box17503_8_gram916_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram916_run16 0 0 1 8 (75712822480597) true).map Grid.toRows)
private def box17503_8_gram916_right : Option (Grid 11) := box17503_8_gram916_rightRows.map Grid.ofRows
private theorem box17503_8_gram916_right_eq : splitChild? row17503Orientation.signs box17503_8_gram916_run16 0 0 1 8 (75712822480597) true = box17503_8_gram916_right := by decide +kernel

private def box17503_8_gram917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram916_left.bind (run row17503Orientation.signs 8 0x90529281908180419231403184a082a032a021a09580a140a31050a89384918490844381a081408184318031))).map Grid.toRows)
private def box17503_8_gram917_run0 : Option (Grid 11) := box17503_8_gram917_run0Rows.map Grid.ofRows
private theorem box17503_8_gram917_run0_eq : (box17503_8_gram916_left.bind (run row17503Orientation.signs 8 0x90529281908180419231403184a082a032a021a09580a140a31050a89384918490844381a081408184318031)) = box17503_8_gram917_run0 := by decide +kernel

private def box17503_8_gram917_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram917_run0.bind (run row17503Orientation.signs 8 0x90529281908180419231403184a082a032a021a09580a140a31050a8))).map Grid.toRows)
private def box17503_8_gram917_run8 : Option (Grid 11) := box17503_8_gram917_run8Rows.map Grid.ofRows
private theorem box17503_8_gram917_run8_eq : (box17503_8_gram917_run0.bind (run row17503Orientation.signs 8 0x90529281908180419231403184a082a032a021a09580a140a31050a8)) = box17503_8_gram917_run8 := by decide +kernel

private def box17503_8_gram917_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram917_run8.bind (run row17503Orientation.signs 6 0x905292819081804192314031))).map Grid.toRows)
private def box17503_8_gram917_run16 : Option (Grid 11) := box17503_8_gram917_run16Rows.map Grid.ofRows
private theorem box17503_8_gram917_run16_eq : (box17503_8_gram917_run8.bind (run row17503Orientation.signs 6 0x905292819081804192314031)) = box17503_8_gram917_run16 := by decide +kernel

private theorem box17503_8_gram917_run : box17503_8_gram916_left.bind (run row17503Orientation.signs 22 0x90529281908180419231403184a082a032a021a09580a140a31050a89384918490844381a081408184318031) = box17503_8_gram917_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x90529281908180419231403184a082a032a021a09580a140a31050a89384918490844381a081408184318031 box17503_8_gram917_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x90529281908180419231403184a082a032a021a09580a140a31050a8 box17503_8_gram917_run8_eq (box17503_8_gram917_run16_eq))

def box17503_8_gram917 : Tree 11 := .close 22 0x90529281908180419231403184a082a032a021a09580a140a31050a89384918490844381a081408184318031
private theorem box17503_8_gram917_checked : box17503_8_gram917.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram916_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram917_run (by decide +kernel)

private def box17503_8_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram916_right.bind (run row17503Orientation.signs 8 0x90629042603290819231403142a021a0a2404310321042982198a28591a482949243938143818431403184a042a0a9803240a92043104298928591849052438190818431403184a042a021a095804310a2859285918490626052438190818431403184a082a032a09580a310431050a891844381a081908180314031))).map Grid.toRows)
private def box17503_8_gram918_run0 : Option (Grid 11) := box17503_8_gram918_run0Rows.map Grid.ofRows
private theorem box17503_8_gram918_run0_eq : (box17503_8_gram916_right.bind (run row17503Orientation.signs 8 0x90629042603290819231403142a021a0a2404310321042982198a28591a482949243938143818431403184a042a0a9803240a92043104298928591849052438190818431403184a042a021a095804310a2859285918490626052438190818431403184a082a032a09580a310431050a891844381a081908180314031)) = box17503_8_gram918_run0 := by decide +kernel

private def box17503_8_gram918_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram918_run0.bind (run row17503Orientation.signs 8 0x90629042603290819231403142a021a0a2404310321042982198a28591a482949243938143818431403184a042a0a9803240a92043104298928591849052438190818431403184a042a021a095804310a2859285918490626052438190818431403184a082a032a09580a310))).map Grid.toRows)
private def box17503_8_gram918_run8 : Option (Grid 11) := box17503_8_gram918_run8Rows.map Grid.ofRows
private theorem box17503_8_gram918_run8_eq : (box17503_8_gram918_run0.bind (run row17503Orientation.signs 8 0x90629042603290819231403142a021a0a2404310321042982198a28591a482949243938143818431403184a042a0a9803240a92043104298928591849052438190818431403184a042a021a095804310a2859285918490626052438190818431403184a082a032a09580a310)) = box17503_8_gram918_run8 := by decide +kernel

private def box17503_8_gram918_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram918_run8.bind (run row17503Orientation.signs 8 0x90629042603290819231403142a021a0a2404310321042982198a28591a482949243938143818431403184a042a0a9803240a92043104298928591849052438190818431403184a042a021a095804310a28592859184906260524381))).map Grid.toRows)
private def box17503_8_gram918_run16 : Option (Grid 11) := box17503_8_gram918_run16Rows.map Grid.ofRows
private theorem box17503_8_gram918_run16_eq : (box17503_8_gram918_run8.bind (run row17503Orientation.signs 8 0x90629042603290819231403142a021a0a2404310321042982198a28591a482949243938143818431403184a042a0a9803240a92043104298928591849052438190818431403184a042a021a095804310a28592859184906260524381)) = box17503_8_gram918_run16 := by decide +kernel

private def box17503_8_gram918_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram918_run16.bind (run row17503Orientation.signs 8 0x90629042603290819231403142a021a0a2404310321042982198a28591a482949243938143818431403184a042a0a9803240a92043104298928591849052438190818431403184a042a021a0))).map Grid.toRows)
private def box17503_8_gram918_run24 : Option (Grid 11) := box17503_8_gram918_run24Rows.map Grid.ofRows
private theorem box17503_8_gram918_run24_eq : (box17503_8_gram918_run16.bind (run row17503Orientation.signs 8 0x90629042603290819231403142a021a0a2404310321042982198a28591a482949243938143818431403184a042a0a9803240a92043104298928591849052438190818431403184a042a021a0)) = box17503_8_gram918_run24 := by decide +kernel

private def box17503_8_gram918_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram918_run24.bind (run row17503Orientation.signs 8 0x90629042603290819231403142a021a0a2404310321042982198a28591a482949243938143818431403184a042a0a9803240a9204310429892859184))).map Grid.toRows)
private def box17503_8_gram918_run32 : Option (Grid 11) := box17503_8_gram918_run32Rows.map Grid.ofRows
private theorem box17503_8_gram918_run32_eq : (box17503_8_gram918_run24.bind (run row17503Orientation.signs 8 0x90629042603290819231403142a021a0a2404310321042982198a28591a482949243938143818431403184a042a0a9803240a9204310429892859184)) = box17503_8_gram918_run32 := by decide +kernel

private def box17503_8_gram918_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram918_run32.bind (run row17503Orientation.signs 8 0x90629042603290819231403142a021a0a2404310321042982198a28591a482949243938143818431403184a0))).map Grid.toRows)
private def box17503_8_gram918_run40 : Option (Grid 11) := box17503_8_gram918_run40Rows.map Grid.ofRows
private theorem box17503_8_gram918_run40_eq : (box17503_8_gram918_run32.bind (run row17503Orientation.signs 8 0x90629042603290819231403142a021a0a2404310321042982198a28591a482949243938143818431403184a0)) = box17503_8_gram918_run40 := by decide +kernel

private def box17503_8_gram918_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram918_run40.bind (run row17503Orientation.signs 8 0x90629042603290819231403142a021a0a2404310321042982198a285))).map Grid.toRows)
private def box17503_8_gram918_run48 : Option (Grid 11) := box17503_8_gram918_run48Rows.map Grid.ofRows
private theorem box17503_8_gram918_run48_eq : (box17503_8_gram918_run40.bind (run row17503Orientation.signs 8 0x90629042603290819231403142a021a0a2404310321042982198a285)) = box17503_8_gram918_run48 := by decide +kernel

private def box17503_8_gram918_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram918_run48.bind (run row17503Orientation.signs 6 0x906290426032908192314031))).map Grid.toRows)
private def box17503_8_gram918_run56 : Option (Grid 11) := box17503_8_gram918_run56Rows.map Grid.ofRows
private theorem box17503_8_gram918_run56_eq : (box17503_8_gram918_run48.bind (run row17503Orientation.signs 6 0x906290426032908192314031)) = box17503_8_gram918_run56 := by decide +kernel

private theorem box17503_8_gram918_run : box17503_8_gram916_right.bind (run row17503Orientation.signs 62 0x90629042603290819231403142a021a0a2404310321042982198a28591a482949243938143818431403184a042a0a9803240a92043104298928591849052438190818431403184a042a021a095804310a2859285918490626052438190818431403184a082a032a09580a310431050a891844381a081908180314031) = box17503_8_gram918_run56 :=
  run_from_eq row17503Orientation.signs 8 54 0x90629042603290819231403142a021a0a2404310321042982198a28591a482949243938143818431403184a042a0a9803240a92043104298928591849052438190818431403184a042a021a095804310a2859285918490626052438190818431403184a082a032a09580a310431050a891844381a081908180314031 box17503_8_gram918_run0_eq (run_from_eq row17503Orientation.signs 8 46 0x90629042603290819231403142a021a0a2404310321042982198a28591a482949243938143818431403184a042a0a9803240a92043104298928591849052438190818431403184a042a021a095804310a2859285918490626052438190818431403184a082a032a09580a310 box17503_8_gram918_run8_eq (run_from_eq row17503Orientation.signs 8 38 0x90629042603290819231403142a021a0a2404310321042982198a28591a482949243938143818431403184a042a0a9803240a92043104298928591849052438190818431403184a042a021a095804310a28592859184906260524381 box17503_8_gram918_run16_eq (run_from_eq row17503Orientation.signs 8 30 0x90629042603290819231403142a021a0a2404310321042982198a28591a482949243938143818431403184a042a0a9803240a92043104298928591849052438190818431403184a042a021a0 box17503_8_gram918_run24_eq (run_from_eq row17503Orientation.signs 8 22 0x90629042603290819231403142a021a0a2404310321042982198a28591a482949243938143818431403184a042a0a9803240a9204310429892859184 box17503_8_gram918_run32_eq (run_from_eq row17503Orientation.signs 8 14 0x90629042603290819231403142a021a0a2404310321042982198a28591a482949243938143818431403184a0 box17503_8_gram918_run40_eq (run_from_eq row17503Orientation.signs 8 6 0x90629042603290819231403142a021a0a2404310321042982198a285 box17503_8_gram918_run48_eq (box17503_8_gram918_run56_eq)))))))

def box17503_8_gram918 : Tree 11 := .close 62 0x90629042603290819231403142a021a0a2404310321042982198a28591a482949243938143818431403184a042a0a9803240a92043104298928591849052438190818431403184a042a021a095804310a2859285918490626052438190818431403184a082a032a09580a310431050a891844381a081908180314031
private theorem box17503_8_gram918_checked : box17503_8_gram918.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram916_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram918_run (by decide +kernel)

def box17503_8_gram916 : Tree 11 := .split 20 0x91848431431040314310403184a04310a2859041403182a0a2859184438184a082a0431040a1a081 1 8 (75712822480597) box17503_8_gram917 box17503_8_gram918
private theorem box17503_8_gram916_checked : box17503_8_gram916.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram908_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram916_run box17503_8_gram916_left_eq box17503_8_gram916_right_eq box17503_8_gram917_checked box17503_8_gram918_checked

def box17503_8_gram908 : Tree 11 := .split 2 0xa041a031 8 10 (-71858036567558) box17503_8_gram909 box17503_8_gram916
private theorem box17503_8_gram908_checked : box17503_8_gram908.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram900_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram908_run box17503_8_gram908_left_eq box17503_8_gram908_right_eq box17503_8_gram909_checked box17503_8_gram916_checked

def box17503_8_gram900 : Tree 11 := .split 1 0x8031 1 10 (172840822932959) box17503_8_gram901 box17503_8_gram908
private theorem box17503_8_gram900_checked : box17503_8_gram900.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram896_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram900_run box17503_8_gram900_left_eq box17503_8_gram900_right_eq box17503_8_gram901_checked box17503_8_gram908_checked

def box17503_8_gram896 : Tree 11 := .split 0 0x0 1 8 (51238083071855) box17503_8_gram897 box17503_8_gram900
private theorem box17503_8_gram896_checked : box17503_8_gram896.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram895_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram896_run box17503_8_gram896_left_eq box17503_8_gram896_right_eq box17503_8_gram897_checked box17503_8_gram900_checked

private theorem box17503_8_gram919_run : box17503_8_gram895_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram895_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram895_right

private def box17503_8_gram919_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram895_right 0 0 1 8 (51238083071855) false).map Grid.toRows)
private def box17503_8_gram919_left : Option (Grid 11) := box17503_8_gram919_leftRows.map Grid.ofRows
private theorem box17503_8_gram919_left_eq : splitChild? row17503Orientation.signs box17503_8_gram895_right 0 0 1 8 (51238083071855) false = box17503_8_gram919_left := by decide +kernel

private def box17503_8_gram919_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram895_right 0 0 1 8 (51238083071855) true).map Grid.toRows)
private def box17503_8_gram919_right : Option (Grid 11) := box17503_8_gram919_rightRows.map Grid.ofRows
private theorem box17503_8_gram919_right_eq : splitChild? row17503Orientation.signs box17503_8_gram895_right 0 0 1 8 (51238083071855) true = box17503_8_gram919_right := by decide +kernel

private def box17503_8_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram919_left.bind (run row17503Orientation.signs 4 0xa180a14040a1a081))).map Grid.toRows)
private def box17503_8_gram920_run0 : Option (Grid 11) := box17503_8_gram920_run0Rows.map Grid.ofRows
private theorem box17503_8_gram920_run0_eq : (box17503_8_gram919_left.bind (run row17503Orientation.signs 4 0xa180a14040a1a081)) = box17503_8_gram920_run0 := by decide +kernel

private theorem box17503_8_gram920_run : box17503_8_gram919_left.bind (run row17503Orientation.signs 4 0xa180a14040a1a081) = box17503_8_gram920_run0 :=
  box17503_8_gram920_run0_eq

def box17503_8_gram920 : Tree 11 := .close 4 0xa180a14040a1a081
private theorem box17503_8_gram920_checked : box17503_8_gram920.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram919_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram920_run (by decide +kernel)

private def box17503_8_gram921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram919_right.bind (run row17503Orientation.signs 8 0x905292a0958092a850a8a28592859084a9439052403184a082a09580a84050a8a2859384a0849084a3418041843184a082a0a250a840431050a8a04180418431403184a0a180a84043104381a08180418431403184a0a980431090848143438180418431403184a0431043818041403184a0431043818041403184a0431043819041403184a043104381408184a040a1a081a0838031))).map Grid.toRows)
private def box17503_8_gram921_run0 : Option (Grid 11) := box17503_8_gram921_run0Rows.map Grid.ofRows
private theorem box17503_8_gram921_run0_eq : (box17503_8_gram919_right.bind (run row17503Orientation.signs 8 0x905292a0958092a850a8a28592859084a9439052403184a082a09580a84050a8a2859384a0849084a3418041843184a082a0a250a840431050a8a04180418431403184a0a180a84043104381a08180418431403184a0a980431090848143438180418431403184a0431043818041403184a0431043818041403184a0431043819041403184a043104381408184a040a1a081a0838031)) = box17503_8_gram921_run0 := by decide +kernel

private def box17503_8_gram921_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram921_run0.bind (run row17503Orientation.signs 8 0x905292a0958092a850a8a28592859084a9439052403184a082a09580a84050a8a2859384a0849084a3418041843184a082a0a250a840431050a8a04180418431403184a0a180a84043104381a08180418431403184a0a980431090848143438180418431403184a0431043818041403184a0431043818041403184a0431043819041403184a0))).map Grid.toRows)
private def box17503_8_gram921_run8 : Option (Grid 11) := box17503_8_gram921_run8Rows.map Grid.ofRows
private theorem box17503_8_gram921_run8_eq : (box17503_8_gram921_run0.bind (run row17503Orientation.signs 8 0x905292a0958092a850a8a28592859084a9439052403184a082a09580a84050a8a2859384a0849084a3418041843184a082a0a250a840431050a8a04180418431403184a0a180a84043104381a08180418431403184a0a980431090848143438180418431403184a0431043818041403184a0431043818041403184a0431043819041403184a0)) = box17503_8_gram921_run8 := by decide +kernel

private def box17503_8_gram921_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram921_run8.bind (run row17503Orientation.signs 8 0x905292a0958092a850a8a28592859084a9439052403184a082a09580a84050a8a2859384a0849084a3418041843184a082a0a250a840431050a8a04180418431403184a0a180a84043104381a08180418431403184a0a980431090848143438180418431403184a0431043818041403184a043104381))).map Grid.toRows)
private def box17503_8_gram921_run16 : Option (Grid 11) := box17503_8_gram921_run16Rows.map Grid.ofRows
private theorem box17503_8_gram921_run16_eq : (box17503_8_gram921_run8.bind (run row17503Orientation.signs 8 0x905292a0958092a850a8a28592859084a9439052403184a082a09580a84050a8a2859384a0849084a3418041843184a082a0a250a840431050a8a04180418431403184a0a180a84043104381a08180418431403184a0a980431090848143438180418431403184a0431043818041403184a043104381)) = box17503_8_gram921_run16 := by decide +kernel

private def box17503_8_gram921_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram921_run16.bind (run row17503Orientation.signs 8 0x905292a0958092a850a8a28592859084a9439052403184a082a09580a84050a8a2859384a0849084a3418041843184a082a0a250a840431050a8a04180418431403184a0a180a84043104381a08180418431403184a0a9804310908481434381804184314031))).map Grid.toRows)
private def box17503_8_gram921_run24 : Option (Grid 11) := box17503_8_gram921_run24Rows.map Grid.ofRows
private theorem box17503_8_gram921_run24_eq : (box17503_8_gram921_run16.bind (run row17503Orientation.signs 8 0x905292a0958092a850a8a28592859084a9439052403184a082a09580a84050a8a2859384a0849084a3418041843184a082a0a250a840431050a8a04180418431403184a0a180a84043104381a08180418431403184a0a9804310908481434381804184314031)) = box17503_8_gram921_run24 := by decide +kernel

private def box17503_8_gram921_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram921_run24.bind (run row17503Orientation.signs 8 0x905292a0958092a850a8a28592859084a9439052403184a082a09580a84050a8a2859384a0849084a3418041843184a082a0a250a840431050a8a04180418431403184a0a180a84043104381a08180418431403184a0))).map Grid.toRows)
private def box17503_8_gram921_run32 : Option (Grid 11) := box17503_8_gram921_run32Rows.map Grid.ofRows
private theorem box17503_8_gram921_run32_eq : (box17503_8_gram921_run24.bind (run row17503Orientation.signs 8 0x905292a0958092a850a8a28592859084a9439052403184a082a09580a84050a8a2859384a0849084a3418041843184a082a0a250a840431050a8a04180418431403184a0a180a84043104381a08180418431403184a0)) = box17503_8_gram921_run32 := by decide +kernel

private def box17503_8_gram921_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram921_run32.bind (run row17503Orientation.signs 8 0x905292a0958092a850a8a28592859084a9439052403184a082a09580a84050a8a2859384a0849084a3418041843184a082a0a250a840431050a8a04180418431403184a0a180))).map Grid.toRows)
private def box17503_8_gram921_run40 : Option (Grid 11) := box17503_8_gram921_run40Rows.map Grid.ofRows
private theorem box17503_8_gram921_run40_eq : (box17503_8_gram921_run32.bind (run row17503Orientation.signs 8 0x905292a0958092a850a8a28592859084a9439052403184a082a09580a84050a8a2859384a0849084a3418041843184a082a0a250a840431050a8a04180418431403184a0a180)) = box17503_8_gram921_run40 := by decide +kernel

private def box17503_8_gram921_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram921_run40.bind (run row17503Orientation.signs 8 0x905292a0958092a850a8a28592859084a9439052403184a082a09580a84050a8a2859384a0849084a3418041843184a082a0a250a840))).map Grid.toRows)
private def box17503_8_gram921_run48 : Option (Grid 11) := box17503_8_gram921_run48Rows.map Grid.ofRows
private theorem box17503_8_gram921_run48_eq : (box17503_8_gram921_run40.bind (run row17503Orientation.signs 8 0x905292a0958092a850a8a28592859084a9439052403184a082a09580a84050a8a2859384a0849084a3418041843184a082a0a250a840)) = box17503_8_gram921_run48 := by decide +kernel

private def box17503_8_gram921_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram921_run48.bind (run row17503Orientation.signs 8 0x905292a0958092a850a8a28592859084a9439052403184a082a09580a84050a8a2859384a084))).map Grid.toRows)
private def box17503_8_gram921_run56 : Option (Grid 11) := box17503_8_gram921_run56Rows.map Grid.ofRows
private theorem box17503_8_gram921_run56_eq : (box17503_8_gram921_run48.bind (run row17503Orientation.signs 8 0x905292a0958092a850a8a28592859084a9439052403184a082a09580a84050a8a2859384a084)) = box17503_8_gram921_run56 := by decide +kernel

private def box17503_8_gram921_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram921_run56.bind (run row17503Orientation.signs 8 0x905292a0958092a850a8a28592859084a94390524031))).map Grid.toRows)
private def box17503_8_gram921_run64 : Option (Grid 11) := box17503_8_gram921_run64Rows.map Grid.ofRows
private theorem box17503_8_gram921_run64_eq : (box17503_8_gram921_run56.bind (run row17503Orientation.signs 8 0x905292a0958092a850a8a28592859084a94390524031)) = box17503_8_gram921_run64 := by decide +kernel

private def box17503_8_gram921_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram921_run64.bind (run row17503Orientation.signs 3 0x905292a09580))).map Grid.toRows)
private def box17503_8_gram921_run72 : Option (Grid 11) := box17503_8_gram921_run72Rows.map Grid.ofRows
private theorem box17503_8_gram921_run72_eq : (box17503_8_gram921_run64.bind (run row17503Orientation.signs 3 0x905292a09580)) = box17503_8_gram921_run72 := by decide +kernel

private theorem box17503_8_gram921_run : box17503_8_gram919_right.bind (run row17503Orientation.signs 75 0x905292a0958092a850a8a28592859084a9439052403184a082a09580a84050a8a2859384a0849084a3418041843184a082a0a250a840431050a8a04180418431403184a0a180a84043104381a08180418431403184a0a980431090848143438180418431403184a0431043818041403184a0431043818041403184a0431043819041403184a043104381408184a040a1a081a0838031) = box17503_8_gram921_run72 :=
  run_from_eq row17503Orientation.signs 8 67 0x905292a0958092a850a8a28592859084a9439052403184a082a09580a84050a8a2859384a0849084a3418041843184a082a0a250a840431050a8a04180418431403184a0a180a84043104381a08180418431403184a0a980431090848143438180418431403184a0431043818041403184a0431043818041403184a0431043819041403184a043104381408184a040a1a081a0838031 box17503_8_gram921_run0_eq (run_from_eq row17503Orientation.signs 8 59 0x905292a0958092a850a8a28592859084a9439052403184a082a09580a84050a8a2859384a0849084a3418041843184a082a0a250a840431050a8a04180418431403184a0a180a84043104381a08180418431403184a0a980431090848143438180418431403184a0431043818041403184a0431043818041403184a0431043819041403184a0 box17503_8_gram921_run8_eq (run_from_eq row17503Orientation.signs 8 51 0x905292a0958092a850a8a28592859084a9439052403184a082a09580a84050a8a2859384a0849084a3418041843184a082a0a250a840431050a8a04180418431403184a0a180a84043104381a08180418431403184a0a980431090848143438180418431403184a0431043818041403184a043104381 box17503_8_gram921_run16_eq (run_from_eq row17503Orientation.signs 8 43 0x905292a0958092a850a8a28592859084a9439052403184a082a09580a84050a8a2859384a0849084a3418041843184a082a0a250a840431050a8a04180418431403184a0a180a84043104381a08180418431403184a0a9804310908481434381804184314031 box17503_8_gram921_run24_eq (run_from_eq row17503Orientation.signs 8 35 0x905292a0958092a850a8a28592859084a9439052403184a082a09580a84050a8a2859384a0849084a3418041843184a082a0a250a840431050a8a04180418431403184a0a180a84043104381a08180418431403184a0 box17503_8_gram921_run32_eq (run_from_eq row17503Orientation.signs 8 27 0x905292a0958092a850a8a28592859084a9439052403184a082a09580a84050a8a2859384a0849084a3418041843184a082a0a250a840431050a8a04180418431403184a0a180 box17503_8_gram921_run40_eq (run_from_eq row17503Orientation.signs 8 19 0x905292a0958092a850a8a28592859084a9439052403184a082a09580a84050a8a2859384a0849084a3418041843184a082a0a250a840 box17503_8_gram921_run48_eq (run_from_eq row17503Orientation.signs 8 11 0x905292a0958092a850a8a28592859084a9439052403184a082a09580a84050a8a2859384a084 box17503_8_gram921_run56_eq (run_from_eq row17503Orientation.signs 8 3 0x905292a0958092a850a8a28592859084a94390524031 box17503_8_gram921_run64_eq (box17503_8_gram921_run72_eq)))))))))

def box17503_8_gram921 : Tree 11 := .close 75 0x905292a0958092a850a8a28592859084a9439052403184a082a09580a84050a8a2859384a0849084a3418041843184a082a0a250a840431050a8a04180418431403184a0a180a84043104381a08180418431403184a0a980431090848143438180418431403184a0431043818041403184a0431043818041403184a0431043819041403184a043104381408184a040a1a081a0838031
private theorem box17503_8_gram921_checked : box17503_8_gram921.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram919_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram921_run (by decide +kernel)

def box17503_8_gram919 : Tree 11 := .split 0 0x0 1 8 (51238083071855) box17503_8_gram920 box17503_8_gram921
private theorem box17503_8_gram919_checked : box17503_8_gram919.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram895_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram919_run box17503_8_gram919_left_eq box17503_8_gram919_right_eq box17503_8_gram920_checked box17503_8_gram921_checked

def box17503_8_gram895 : Tree 11 := .split 1 0xa041 8 10 (-46612339976207) box17503_8_gram896 box17503_8_gram919
theorem box17503_8_gram895_checked : box17503_8_gram895.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram877_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram895_run box17503_8_gram895_left_eq box17503_8_gram895_right_eq box17503_8_gram896_checked box17503_8_gram919_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
