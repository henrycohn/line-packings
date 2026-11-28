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
private theorem box17503_10_gram1013_run : box17503_10_gram1003_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1003_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1003_right

private def box17503_10_gram1013_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1003_right 0 0 1 8 (126034387028458) false).map Grid.toRows)
private def box17503_10_gram1013_left : Option (Grid 11) := box17503_10_gram1013_leftRows.map Grid.ofRows
private theorem box17503_10_gram1013_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1003_right 0 0 1 8 (126034387028458) false = box17503_10_gram1013_left := by decide +kernel

private def box17503_10_gram1013_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1003_right 0 0 1 8 (126034387028458) true).map Grid.toRows)
private def box17503_10_gram1013_right : Option (Grid 11) := box17503_10_gram1013_rightRows.map Grid.ofRows
private theorem box17503_10_gram1013_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1003_right 0 0 1 8 (126034387028458) true = box17503_10_gram1013_right := by decide +kernel

private def box17503_10_gram1014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1013_left.bind (run row17503Orientation.signs 3 0x938191a48031))).map Grid.toRows)
private def box17503_10_gram1014_run0 : Option (Grid 11) := box17503_10_gram1014_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1014_run0_eq : (box17503_10_gram1013_left.bind (run row17503Orientation.signs 3 0x938191a48031)) = box17503_10_gram1014_run0 := by decide +kernel

private theorem box17503_10_gram1014_run : box17503_10_gram1013_left.bind (run row17503Orientation.signs 3 0x938191a48031) = box17503_10_gram1014_run0 :=
  box17503_10_gram1014_run0_eq

private def box17503_10_gram1014_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1014_run0 0 0 8 10 (-111268983051704) false).map Grid.toRows)
private def box17503_10_gram1014_left : Option (Grid 11) := box17503_10_gram1014_leftRows.map Grid.ofRows
private theorem box17503_10_gram1014_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1014_run0 0 0 8 10 (-111268983051704) false = box17503_10_gram1014_left := by decide +kernel

private def box17503_10_gram1014_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1014_run0 0 0 8 10 (-111268983051704) true).map Grid.toRows)
private def box17503_10_gram1014_right : Option (Grid 11) := box17503_10_gram1014_rightRows.map Grid.ofRows
private theorem box17503_10_gram1014_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1014_run0 0 0 8 10 (-111268983051704) true = box17503_10_gram1014_right := by decide +kernel

private def box17503_10_gram1015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1014_left.bind (run row17503Orientation.signs 8 0x43814081903153a891a851a882a5a28584a1a381))).map Grid.toRows)
private def box17503_10_gram1015_run0 : Option (Grid 11) := box17503_10_gram1015_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1015_run0_eq : (box17503_10_gram1014_left.bind (run row17503Orientation.signs 8 0x43814081903153a891a851a882a5a28584a1a381)) = box17503_10_gram1015_run0 := by decide +kernel

private def box17503_10_gram1015_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1015_run0.bind (run row17503Orientation.signs 2 0x43814081))).map Grid.toRows)
private def box17503_10_gram1015_run8 : Option (Grid 11) := box17503_10_gram1015_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1015_run8_eq : (box17503_10_gram1015_run0.bind (run row17503Orientation.signs 2 0x43814081)) = box17503_10_gram1015_run8 := by decide +kernel

private theorem box17503_10_gram1015_run : box17503_10_gram1014_left.bind (run row17503Orientation.signs 10 0x43814081903153a891a851a882a5a28584a1a381) = box17503_10_gram1015_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x43814081903153a891a851a882a5a28584a1a381 box17503_10_gram1015_run0_eq (box17503_10_gram1015_run8_eq)

private def box17503_10_gram1015_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1015_run8 0 0 1 10 (161370278254329) false).map Grid.toRows)
private def box17503_10_gram1015_left : Option (Grid 11) := box17503_10_gram1015_leftRows.map Grid.ofRows
private theorem box17503_10_gram1015_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1015_run8 0 0 1 10 (161370278254329) false = box17503_10_gram1015_left := by decide +kernel

private def box17503_10_gram1015_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1015_run8 0 0 1 10 (161370278254329) true).map Grid.toRows)
private def box17503_10_gram1015_right : Option (Grid 11) := box17503_10_gram1015_rightRows.map Grid.ofRows
private theorem box17503_10_gram1015_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1015_run8 0 0 1 10 (161370278254329) true = box17503_10_gram1015_right := by decide +kernel

private def box17503_10_gram1016_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1015_left.bind (run row17503Orientation.signs 1 0xa031))).map Grid.toRows)
private def box17503_10_gram1016_run0 : Option (Grid 11) := box17503_10_gram1016_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1016_run0_eq : (box17503_10_gram1015_left.bind (run row17503Orientation.signs 1 0xa031)) = box17503_10_gram1016_run0 := by decide +kernel

private theorem box17503_10_gram1016_run : box17503_10_gram1015_left.bind (run row17503Orientation.signs 1 0xa031) = box17503_10_gram1016_run0 :=
  box17503_10_gram1016_run0_eq

private def box17503_10_gram1016_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1016_run0 0 0 1 8 (113882409923818) false).map Grid.toRows)
private def box17503_10_gram1016_left : Option (Grid 11) := box17503_10_gram1016_leftRows.map Grid.ofRows
private theorem box17503_10_gram1016_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1016_run0 0 0 1 8 (113882409923818) false = box17503_10_gram1016_left := by decide +kernel

private def box17503_10_gram1016_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1016_run0 0 0 1 8 (113882409923818) true).map Grid.toRows)
private def box17503_10_gram1016_right : Option (Grid 11) := box17503_10_gram1016_rightRows.map Grid.ofRows
private theorem box17503_10_gram1016_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1016_run0 0 0 1 8 (113882409923818) true = box17503_10_gram1016_right := by decide +kernel

private def box17503_10_gram1017_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1016_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a28591a4408182a0a98095802180a250215051a850a884a1a08190818031))).map Grid.toRows)
private def box17503_10_gram1017_run0 : Option (Grid 11) := box17503_10_gram1017_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1017_run0_eq : (box17503_10_gram1016_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a28591a4408182a0a98095802180a250215051a850a884a1a08190818031)) = box17503_10_gram1017_run0 := by decide +kernel

private def box17503_10_gram1017_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1017_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a28591a4408182a0a98095802180))).map Grid.toRows)
private def box17503_10_gram1017_run8 : Option (Grid 11) := box17503_10_gram1017_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1017_run8_eq : (box17503_10_gram1017_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a28591a4408182a0a98095802180)) = box17503_10_gram1017_run8 := by decide +kernel

private def box17503_10_gram1017_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1017_run8.bind (run row17503Orientation.signs 3 0x809490a29052))).map Grid.toRows)
private def box17503_10_gram1017_run16 : Option (Grid 11) := box17503_10_gram1017_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1017_run16_eq : (box17503_10_gram1017_run8.bind (run row17503Orientation.signs 3 0x809490a29052)) = box17503_10_gram1017_run16 := by decide +kernel

private theorem box17503_10_gram1017_run : box17503_10_gram1016_left.bind (run row17503Orientation.signs 19 0x809490a2905292a1a28591a4408182a0a98095802180a250215051a850a884a1a08190818031) = box17503_10_gram1017_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x809490a2905292a1a28591a4408182a0a98095802180a250215051a850a884a1a08190818031 box17503_10_gram1017_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x809490a2905292a1a28591a4408182a0a98095802180 box17503_10_gram1017_run8_eq (box17503_10_gram1017_run16_eq))

def box17503_10_gram1017 : Tree 11 := .close 19 0x809490a2905292a1a28591a4408182a0a98095802180a250215051a850a884a1a08190818031
private theorem box17503_10_gram1017_checked : box17503_10_gram1017.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1016_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1017_run (by decide +kernel)

private def box17503_10_gram1018_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1016_right.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a49381a94182a09180a092905292a1908121802130321032a9a28591a4a943938182a0a28591a4954354a1438182a0215091a851a850a884a1a981a381a0818031))).map Grid.toRows)
private def box17503_10_gram1018_run0 : Option (Grid 11) := box17503_10_gram1018_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1018_run0_eq : (box17503_10_gram1016_right.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a49381a94182a09180a092905292a1908121802130321032a9a28591a4a943938182a0a28591a4954354a1438182a0215091a851a850a884a1a981a381a0818031)) = box17503_10_gram1018_run0 := by decide +kernel

private def box17503_10_gram1018_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1018_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a49381a94182a09180a092905292a1908121802130321032a9a28591a4a943938182a0a28591a4954354a1438182a02150))).map Grid.toRows)
private def box17503_10_gram1018_run8 : Option (Grid 11) := box17503_10_gram1018_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1018_run8_eq : (box17503_10_gram1018_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a49381a94182a09180a092905292a1908121802130321032a9a28591a4a943938182a0a28591a4954354a1438182a02150)) = box17503_10_gram1018_run8 := by decide +kernel

private def box17503_10_gram1018_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1018_run8.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a49381a94182a09180a092905292a1908121802130321032a9a28591a4a9439381))).map Grid.toRows)
private def box17503_10_gram1018_run16 : Option (Grid 11) := box17503_10_gram1018_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1018_run16_eq : (box17503_10_gram1018_run8.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a49381a94182a09180a092905292a1908121802130321032a9a28591a4a9439381)) = box17503_10_gram1018_run16 := by decide +kernel

private def box17503_10_gram1018_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1018_run16.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a49381a94182a09180a092905292a19081))).map Grid.toRows)
private def box17503_10_gram1018_run24 : Option (Grid 11) := box17503_10_gram1018_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1018_run24_eq : (box17503_10_gram1018_run16.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a49381a94182a09180a092905292a19081)) = box17503_10_gram1018_run24 := by decide +kernel

private def box17503_10_gram1018_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1018_run24.bind (run row17503Orientation.signs 5 0x321032a921a9a28591a4))).map Grid.toRows)
private def box17503_10_gram1018_run32 : Option (Grid 11) := box17503_10_gram1018_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1018_run32_eq : (box17503_10_gram1018_run24.bind (run row17503Orientation.signs 5 0x321032a921a9a28591a4)) = box17503_10_gram1018_run32 := by decide +kernel

private theorem box17503_10_gram1018_run : box17503_10_gram1016_right.bind (run row17503Orientation.signs 37 0x321032a921a9a28591a49381a94182a09180a092905292a1908121802130321032a9a28591a4a943938182a0a28591a4954354a1438182a0215091a851a850a884a1a981a381a0818031) = box17503_10_gram1018_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x321032a921a9a28591a49381a94182a09180a092905292a1908121802130321032a9a28591a4a943938182a0a28591a4954354a1438182a0215091a851a850a884a1a981a381a0818031 box17503_10_gram1018_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x321032a921a9a28591a49381a94182a09180a092905292a1908121802130321032a9a28591a4a943938182a0a28591a4954354a1438182a02150 box17503_10_gram1018_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x321032a921a9a28591a49381a94182a09180a092905292a1908121802130321032a9a28591a4a9439381 box17503_10_gram1018_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x321032a921a9a28591a49381a94182a09180a092905292a19081 box17503_10_gram1018_run24_eq (box17503_10_gram1018_run32_eq))))

def box17503_10_gram1018 : Tree 11 := .close 37 0x321032a921a9a28591a49381a94182a09180a092905292a1908121802130321032a9a28591a4a943938182a0a28591a4954354a1438182a0215091a851a850a884a1a981a381a0818031
private theorem box17503_10_gram1018_checked : box17503_10_gram1018.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1016_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1018_run (by decide +kernel)

def box17503_10_gram1016 : Tree 11 := .split 1 0xa031 1 8 (113882409923818) box17503_10_gram1017 box17503_10_gram1018
private theorem box17503_10_gram1016_checked : box17503_10_gram1016.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1015_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1016_run box17503_10_gram1016_left_eq box17503_10_gram1016_right_eq box17503_10_gram1017_checked box17503_10_gram1018_checked

private def box17503_10_gram1019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1015_right.bind (run row17503Orientation.signs 8 0x849091a49081a94191a46052a94191a850a8504384a154a1a081a031))).map Grid.toRows)
private def box17503_10_gram1019_run0 : Option (Grid 11) := box17503_10_gram1019_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1019_run0_eq : (box17503_10_gram1015_right.bind (run row17503Orientation.signs 8 0x849091a49081a94191a46052a94191a850a8504384a154a1a081a031)) = box17503_10_gram1019_run0 := by decide +kernel

private def box17503_10_gram1019_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1019_run0.bind (run row17503Orientation.signs 6 0x849091a49081a94191a46052))).map Grid.toRows)
private def box17503_10_gram1019_run8 : Option (Grid 11) := box17503_10_gram1019_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1019_run8_eq : (box17503_10_gram1019_run0.bind (run row17503Orientation.signs 6 0x849091a49081a94191a46052)) = box17503_10_gram1019_run8 := by decide +kernel

private theorem box17503_10_gram1019_run : box17503_10_gram1015_right.bind (run row17503Orientation.signs 14 0x849091a49081a94191a46052a94191a850a8504384a154a1a081a031) = box17503_10_gram1019_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x849091a49081a94191a46052a94191a850a8504384a154a1a081a031 box17503_10_gram1019_run0_eq (box17503_10_gram1019_run8_eq)

private def box17503_10_gram1019_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1019_run8 0 0 1 8 (113882409923818) false).map Grid.toRows)
private def box17503_10_gram1019_left : Option (Grid 11) := box17503_10_gram1019_leftRows.map Grid.ofRows
private theorem box17503_10_gram1019_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1019_run8 0 0 1 8 (113882409923818) false = box17503_10_gram1019_left := by decide +kernel

private def box17503_10_gram1019_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1019_run8 0 0 1 8 (113882409923818) true).map Grid.toRows)
private def box17503_10_gram1019_right : Option (Grid 11) := box17503_10_gram1019_rightRows.map Grid.ofRows
private theorem box17503_10_gram1019_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1019_run8 0 0 1 8 (113882409923818) true = box17503_10_gram1019_right := by decide +kernel

private def box17503_10_gram1020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1019_left.bind (run row17503Orientation.signs 8 0x805250428240429654a392a143814081a251425164802180215053a851a850a886a751a454a387a184a1a981a381a08140818031))).map Grid.toRows)
private def box17503_10_gram1020_run0 : Option (Grid 11) := box17503_10_gram1020_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1020_run0_eq : (box17503_10_gram1019_left.bind (run row17503Orientation.signs 8 0x805250428240429654a392a143814081a251425164802180215053a851a850a886a751a454a387a184a1a981a381a08140818031)) = box17503_10_gram1020_run0 := by decide +kernel

private def box17503_10_gram1020_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1020_run0.bind (run row17503Orientation.signs 8 0x805250428240429654a392a143814081a251425164802180215053a851a850a886a751a4))).map Grid.toRows)
private def box17503_10_gram1020_run8 : Option (Grid 11) := box17503_10_gram1020_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1020_run8_eq : (box17503_10_gram1020_run0.bind (run row17503Orientation.signs 8 0x805250428240429654a392a143814081a251425164802180215053a851a850a886a751a4)) = box17503_10_gram1020_run8 := by decide +kernel

private def box17503_10_gram1020_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1020_run8.bind (run row17503Orientation.signs 8 0x805250428240429654a392a143814081a2514251))).map Grid.toRows)
private def box17503_10_gram1020_run16 : Option (Grid 11) := box17503_10_gram1020_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1020_run16_eq : (box17503_10_gram1020_run8.bind (run row17503Orientation.signs 8 0x805250428240429654a392a143814081a2514251)) = box17503_10_gram1020_run16 := by decide +kernel

private def box17503_10_gram1020_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1020_run16.bind (run row17503Orientation.signs 2 0x80525042))).map Grid.toRows)
private def box17503_10_gram1020_run24 : Option (Grid 11) := box17503_10_gram1020_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1020_run24_eq : (box17503_10_gram1020_run16.bind (run row17503Orientation.signs 2 0x80525042)) = box17503_10_gram1020_run24 := by decide +kernel

private theorem box17503_10_gram1020_run : box17503_10_gram1019_left.bind (run row17503Orientation.signs 26 0x805250428240429654a392a143814081a251425164802180215053a851a850a886a751a454a387a184a1a981a381a08140818031) = box17503_10_gram1020_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x805250428240429654a392a143814081a251425164802180215053a851a850a886a751a454a387a184a1a981a381a08140818031 box17503_10_gram1020_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x805250428240429654a392a143814081a251425164802180215053a851a850a886a751a4 box17503_10_gram1020_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x805250428240429654a392a143814081a2514251 box17503_10_gram1020_run16_eq (box17503_10_gram1020_run24_eq)))

def box17503_10_gram1020 : Tree 11 := .close 26 0x805250428240429654a392a143814081a251425164802180215053a851a850a886a751a454a387a184a1a981a381a08140818031
private theorem box17503_10_gram1020_checked : box17503_10_gram1020.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1019_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1020_run (by decide +kernel)

private def box17503_10_gram1021_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1019_right.bind (run row17503Orientation.signs 8 0x54324321218082403240213032a9429654a392a3a2534253938143814081a2514251a94184906480215053a891a890a850a8519886a791a495a354a387a184a1a981a38193814381a081908140818031))).map Grid.toRows)
private def box17503_10_gram1021_run0 : Option (Grid 11) := box17503_10_gram1021_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1021_run0_eq : (box17503_10_gram1019_right.bind (run row17503Orientation.signs 8 0x54324321218082403240213032a9429654a392a3a2534253938143814081a2514251a94184906480215053a891a890a850a8519886a791a495a354a387a184a1a981a38193814381a081908140818031)) = box17503_10_gram1021_run0 := by decide +kernel

private def box17503_10_gram1021_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1021_run0.bind (run row17503Orientation.signs 8 0x54324321218082403240213032a9429654a392a3a2534253938143814081a2514251a94184906480215053a891a890a850a8519886a791a495a354a387a184a1))).map Grid.toRows)
private def box17503_10_gram1021_run8 : Option (Grid 11) := box17503_10_gram1021_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1021_run8_eq : (box17503_10_gram1021_run0.bind (run row17503Orientation.signs 8 0x54324321218082403240213032a9429654a392a3a2534253938143814081a2514251a94184906480215053a891a890a850a8519886a791a495a354a387a184a1)) = box17503_10_gram1021_run8 := by decide +kernel

private def box17503_10_gram1021_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1021_run8.bind (run row17503Orientation.signs 8 0x54324321218082403240213032a9429654a392a3a2534253938143814081a2514251a94184906480215053a891a890a8))).map Grid.toRows)
private def box17503_10_gram1021_run16 : Option (Grid 11) := box17503_10_gram1021_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1021_run16_eq : (box17503_10_gram1021_run8.bind (run row17503Orientation.signs 8 0x54324321218082403240213032a9429654a392a3a2534253938143814081a2514251a94184906480215053a891a890a8)) = box17503_10_gram1021_run16 := by decide +kernel

private def box17503_10_gram1021_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1021_run16.bind (run row17503Orientation.signs 8 0x54324321218082403240213032a9429654a392a3a2534253938143814081a251))).map Grid.toRows)
private def box17503_10_gram1021_run24 : Option (Grid 11) := box17503_10_gram1021_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1021_run24_eq : (box17503_10_gram1021_run16.bind (run row17503Orientation.signs 8 0x54324321218082403240213032a9429654a392a3a2534253938143814081a251)) = box17503_10_gram1021_run24 := by decide +kernel

private def box17503_10_gram1021_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1021_run24.bind (run row17503Orientation.signs 8 0x54324321218082403240213032a94296))).map Grid.toRows)
private def box17503_10_gram1021_run32 : Option (Grid 11) := box17503_10_gram1021_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1021_run32_eq : (box17503_10_gram1021_run24.bind (run row17503Orientation.signs 8 0x54324321218082403240213032a94296)) = box17503_10_gram1021_run32 := by decide +kernel

private theorem box17503_10_gram1021_run : box17503_10_gram1019_right.bind (run row17503Orientation.signs 40 0x54324321218082403240213032a9429654a392a3a2534253938143814081a2514251a94184906480215053a891a890a850a8519886a791a495a354a387a184a1a981a38193814381a081908140818031) = box17503_10_gram1021_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x54324321218082403240213032a9429654a392a3a2534253938143814081a2514251a94184906480215053a891a890a850a8519886a791a495a354a387a184a1a981a38193814381a081908140818031 box17503_10_gram1021_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x54324321218082403240213032a9429654a392a3a2534253938143814081a2514251a94184906480215053a891a890a850a8519886a791a495a354a387a184a1 box17503_10_gram1021_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x54324321218082403240213032a9429654a392a3a2534253938143814081a2514251a94184906480215053a891a890a8 box17503_10_gram1021_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x54324321218082403240213032a9429654a392a3a2534253938143814081a251 box17503_10_gram1021_run24_eq (box17503_10_gram1021_run32_eq))))

def box17503_10_gram1021 : Tree 11 := .close 40 0x54324321218082403240213032a9429654a392a3a2534253938143814081a2514251a94184906480215053a891a890a850a8519886a791a495a354a387a184a1a981a38193814381a081908140818031
private theorem box17503_10_gram1021_checked : box17503_10_gram1021.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1019_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1021_run (by decide +kernel)

def box17503_10_gram1019 : Tree 11 := .split 14 0x849091a49081a94191a46052a94191a850a8504384a154a1a081a031 1 8 (113882409923818) box17503_10_gram1020 box17503_10_gram1021
private theorem box17503_10_gram1019_checked : box17503_10_gram1019.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1015_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1019_run box17503_10_gram1019_left_eq box17503_10_gram1019_right_eq box17503_10_gram1020_checked box17503_10_gram1021_checked

def box17503_10_gram1015 : Tree 11 := .split 10 0x43814081903153a891a851a882a5a28584a1a381 1 10 (161370278254329) box17503_10_gram1016 box17503_10_gram1019
private theorem box17503_10_gram1015_checked : box17503_10_gram1015.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1014_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1015_run box17503_10_gram1015_left_eq box17503_10_gram1015_right_eq box17503_10_gram1016_checked box17503_10_gram1019_checked

private def box17503_10_gram1022_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1014_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_10_gram1022_run0 : Option (Grid 11) := box17503_10_gram1022_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1022_run0_eq : (box17503_10_gram1014_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_10_gram1022_run0 := by decide +kernel

private theorem box17503_10_gram1022_run : box17503_10_gram1014_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_10_gram1022_run0 :=
  box17503_10_gram1022_run0_eq

private def box17503_10_gram1022_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1022_run0 0 0 1 10 (161370278254329) false).map Grid.toRows)
private def box17503_10_gram1022_left : Option (Grid 11) := box17503_10_gram1022_leftRows.map Grid.ofRows
private theorem box17503_10_gram1022_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1022_run0 0 0 1 10 (161370278254329) false = box17503_10_gram1022_left := by decide +kernel

private def box17503_10_gram1022_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1022_run0 0 0 1 10 (161370278254329) true).map Grid.toRows)
private def box17503_10_gram1022_right : Option (Grid 11) := box17503_10_gram1022_rightRows.map Grid.ofRows
private theorem box17503_10_gram1022_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1022_run0 0 0 1 10 (161370278254329) true = box17503_10_gram1022_right := by decide +kernel

private def box17503_10_gram1023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1022_left.bind (run row17503Orientation.signs 2 0x903191a4))).map Grid.toRows)
private def box17503_10_gram1023_run0 : Option (Grid 11) := box17503_10_gram1023_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1023_run0_eq : (box17503_10_gram1022_left.bind (run row17503Orientation.signs 2 0x903191a4)) = box17503_10_gram1023_run0 := by decide +kernel

private theorem box17503_10_gram1023_run : box17503_10_gram1022_left.bind (run row17503Orientation.signs 2 0x903191a4) = box17503_10_gram1023_run0 :=
  box17503_10_gram1023_run0_eq

private def box17503_10_gram1023_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1023_run0 0 0 1 8 (113882409923818) false).map Grid.toRows)
private def box17503_10_gram1023_left : Option (Grid 11) := box17503_10_gram1023_leftRows.map Grid.ofRows
private theorem box17503_10_gram1023_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1023_run0 0 0 1 8 (113882409923818) false = box17503_10_gram1023_left := by decide +kernel

private def box17503_10_gram1023_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1023_run0 0 0 1 8 (113882409923818) true).map Grid.toRows)
private def box17503_10_gram1023_right : Option (Grid 11) := box17503_10_gram1023_rightRows.map Grid.ofRows
private theorem box17503_10_gram1023_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1023_run0 0 0 1 8 (113882409923818) true = box17503_10_gram1023_right := by decide +kernel

private def box17503_10_gram1024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1023_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1408121a0a285a943954354a19381438182a0a980a25053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_10_gram1024_run0 : Option (Grid 11) := box17503_10_gram1024_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1024_run0_eq : (box17503_10_gram1023_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1408121a0a285a943954354a19381438182a0a980a25053a851a850a8918484a1a381a0818031)) = box17503_10_gram1024_run0 := by decide +kernel

private def box17503_10_gram1024_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1024_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1408121a0a285a943954354a19381438182a0a980a250))).map Grid.toRows)
private def box17503_10_gram1024_run8 : Option (Grid 11) := box17503_10_gram1024_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1024_run8_eq : (box17503_10_gram1024_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1408121a0a285a943954354a19381438182a0a980a250)) = box17503_10_gram1024_run8 := by decide +kernel

private def box17503_10_gram1024_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1024_run8.bind (run row17503Orientation.signs 7 0x809490a2905292a1408121a0a285))).map Grid.toRows)
private def box17503_10_gram1024_run16 : Option (Grid 11) := box17503_10_gram1024_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1024_run16_eq : (box17503_10_gram1024_run8.bind (run row17503Orientation.signs 7 0x809490a2905292a1408121a0a285)) = box17503_10_gram1024_run16 := by decide +kernel

private theorem box17503_10_gram1024_run : box17503_10_gram1023_left.bind (run row17503Orientation.signs 23 0x809490a2905292a1408121a0a285a943954354a19381438182a0a980a25053a851a850a8918484a1a381a0818031) = box17503_10_gram1024_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x809490a2905292a1408121a0a285a943954354a19381438182a0a980a25053a851a850a8918484a1a381a0818031 box17503_10_gram1024_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x809490a2905292a1408121a0a285a943954354a19381438182a0a980a250 box17503_10_gram1024_run8_eq (box17503_10_gram1024_run16_eq))

def box17503_10_gram1024 : Tree 11 := .close 23 0x809490a2905292a1408121a0a285a943954354a19381438182a0a980a25053a851a850a8918484a1a381a0818031
private theorem box17503_10_gram1024_checked : box17503_10_gram1024.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1023_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1024_run (by decide +kernel)

private def box17503_10_gram1025_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1023_right.bind (run row17503Orientation.signs 8 0xa092905292a19081a94191802130a920321032a921a9a28591a4a943905292a19381908182a021a0a28591a4a943954354a19381438182a0a25053a891a851a850a884a190a1a981a381a0818031))).map Grid.toRows)
private def box17503_10_gram1025_run0 : Option (Grid 11) := box17503_10_gram1025_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1025_run0_eq : (box17503_10_gram1023_right.bind (run row17503Orientation.signs 8 0xa092905292a19081a94191802130a920321032a921a9a28591a4a943905292a19381908182a021a0a28591a4a943954354a19381438182a0a25053a891a851a850a884a190a1a981a381a0818031)) = box17503_10_gram1025_run0 := by decide +kernel

private def box17503_10_gram1025_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1025_run0.bind (run row17503Orientation.signs 8 0xa092905292a19081a94191802130a920321032a921a9a28591a4a943905292a19381908182a021a0a28591a4a943954354a19381438182a0a25053a891a8))).map Grid.toRows)
private def box17503_10_gram1025_run8 : Option (Grid 11) := box17503_10_gram1025_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1025_run8_eq : (box17503_10_gram1025_run0.bind (run row17503Orientation.signs 8 0xa092905292a19081a94191802130a920321032a921a9a28591a4a943905292a19381908182a021a0a28591a4a943954354a19381438182a0a25053a891a8)) = box17503_10_gram1025_run8 := by decide +kernel

private def box17503_10_gram1025_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1025_run8.bind (run row17503Orientation.signs 8 0xa092905292a19081a94191802130a920321032a921a9a28591a4a943905292a19381908182a021a0a28591a4a943))).map Grid.toRows)
private def box17503_10_gram1025_run16 : Option (Grid 11) := box17503_10_gram1025_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1025_run16_eq : (box17503_10_gram1025_run8.bind (run row17503Orientation.signs 8 0xa092905292a19081a94191802130a920321032a921a9a28591a4a943905292a19381908182a021a0a28591a4a943)) = box17503_10_gram1025_run16 := by decide +kernel

private def box17503_10_gram1025_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1025_run16.bind (run row17503Orientation.signs 8 0xa092905292a19081a94191802130a920321032a921a9a28591a4a9439052))).map Grid.toRows)
private def box17503_10_gram1025_run24 : Option (Grid 11) := box17503_10_gram1025_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1025_run24_eq : (box17503_10_gram1025_run16.bind (run row17503Orientation.signs 8 0xa092905292a19081a94191802130a920321032a921a9a28591a4a9439052)) = box17503_10_gram1025_run24 := by decide +kernel

private def box17503_10_gram1025_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1025_run24.bind (run row17503Orientation.signs 7 0xa092905292a19081a94191802130))).map Grid.toRows)
private def box17503_10_gram1025_run32 : Option (Grid 11) := box17503_10_gram1025_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1025_run32_eq : (box17503_10_gram1025_run24.bind (run row17503Orientation.signs 7 0xa092905292a19081a94191802130)) = box17503_10_gram1025_run32 := by decide +kernel

private theorem box17503_10_gram1025_run : box17503_10_gram1023_right.bind (run row17503Orientation.signs 39 0xa092905292a19081a94191802130a920321032a921a9a28591a4a943905292a19381908182a021a0a28591a4a943954354a19381438182a0a25053a891a851a850a884a190a1a981a381a0818031) = box17503_10_gram1025_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0xa092905292a19081a94191802130a920321032a921a9a28591a4a943905292a19381908182a021a0a28591a4a943954354a19381438182a0a25053a891a851a850a884a190a1a981a381a0818031 box17503_10_gram1025_run0_eq (run_from_eq row17503Orientation.signs 8 23 0xa092905292a19081a94191802130a920321032a921a9a28591a4a943905292a19381908182a021a0a28591a4a943954354a19381438182a0a25053a891a8 box17503_10_gram1025_run8_eq (run_from_eq row17503Orientation.signs 8 15 0xa092905292a19081a94191802130a920321032a921a9a28591a4a943905292a19381908182a021a0a28591a4a943 box17503_10_gram1025_run16_eq (run_from_eq row17503Orientation.signs 8 7 0xa092905292a19081a94191802130a920321032a921a9a28591a4a9439052 box17503_10_gram1025_run24_eq (box17503_10_gram1025_run32_eq))))

def box17503_10_gram1025 : Tree 11 := .close 39 0xa092905292a19081a94191802130a920321032a921a9a28591a4a943905292a19381908182a021a0a28591a4a943954354a19381438182a0a25053a891a851a850a884a190a1a981a381a0818031
private theorem box17503_10_gram1025_checked : box17503_10_gram1025.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1023_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1025_run (by decide +kernel)

def box17503_10_gram1023 : Tree 11 := .split 2 0x903191a4 1 8 (113882409923818) box17503_10_gram1024 box17503_10_gram1025
private theorem box17503_10_gram1023_checked : box17503_10_gram1023.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1022_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1023_run box17503_10_gram1023_left_eq box17503_10_gram1023_right_eq box17503_10_gram1024_checked box17503_10_gram1025_checked

private def box17503_10_gram1026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1022_right.bind (run row17503Orientation.signs 6 0x903153a891a884a1a381a031))).map Grid.toRows)
private def box17503_10_gram1026_run0 : Option (Grid 11) := box17503_10_gram1026_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1026_run0_eq : (box17503_10_gram1022_right.bind (run row17503Orientation.signs 6 0x903153a891a884a1a381a031)) = box17503_10_gram1026_run0 := by decide +kernel

private theorem box17503_10_gram1026_run : box17503_10_gram1022_right.bind (run row17503Orientation.signs 6 0x903153a891a884a1a381a031) = box17503_10_gram1026_run0 :=
  box17503_10_gram1026_run0_eq

private def box17503_10_gram1026_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1026_run0 0 0 1 8 (113882409923818) false).map Grid.toRows)
private def box17503_10_gram1026_left : Option (Grid 11) := box17503_10_gram1026_leftRows.map Grid.ofRows
private theorem box17503_10_gram1026_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1026_run0 0 0 1 8 (113882409923818) false = box17503_10_gram1026_left := by decide +kernel

private def box17503_10_gram1026_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1026_run0 0 0 1 8 (113882409923818) true).map Grid.toRows)
private def box17503_10_gram1026_right : Option (Grid 11) := box17503_10_gram1026_rightRows.map Grid.ofRows
private theorem box17503_10_gram1026_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1026_run0 0 0 1 8 (113882409923818) true = box17503_10_gram1026_right := by decide +kernel

private def box17503_10_gram1027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1026_left.bind (run row17503Orientation.signs 8 0xa940a920a285a092905292a1908182a021a0a28591a4a943954354a193814381408182a0a25051a850a891a484a1a981a381a0818031))).map Grid.toRows)
private def box17503_10_gram1027_run0 : Option (Grid 11) := box17503_10_gram1027_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1027_run0_eq : (box17503_10_gram1026_left.bind (run row17503Orientation.signs 8 0xa940a920a285a092905292a1908182a021a0a28591a4a943954354a193814381408182a0a25051a850a891a484a1a981a381a0818031)) = box17503_10_gram1027_run0 := by decide +kernel

private def box17503_10_gram1027_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1027_run0.bind (run row17503Orientation.signs 8 0xa940a920a285a092905292a1908182a021a0a28591a4a943954354a193814381408182a0a250))).map Grid.toRows)
private def box17503_10_gram1027_run8 : Option (Grid 11) := box17503_10_gram1027_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1027_run8_eq : (box17503_10_gram1027_run0.bind (run row17503Orientation.signs 8 0xa940a920a285a092905292a1908182a021a0a28591a4a943954354a193814381408182a0a250)) = box17503_10_gram1027_run8 := by decide +kernel

private def box17503_10_gram1027_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1027_run8.bind (run row17503Orientation.signs 8 0xa940a920a285a092905292a1908182a021a0a28591a4))).map Grid.toRows)
private def box17503_10_gram1027_run16 : Option (Grid 11) := box17503_10_gram1027_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1027_run16_eq : (box17503_10_gram1027_run8.bind (run row17503Orientation.signs 8 0xa940a920a285a092905292a1908182a021a0a28591a4)) = box17503_10_gram1027_run16 := by decide +kernel

private def box17503_10_gram1027_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1027_run16.bind (run row17503Orientation.signs 3 0xa940a920a285))).map Grid.toRows)
private def box17503_10_gram1027_run24 : Option (Grid 11) := box17503_10_gram1027_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1027_run24_eq : (box17503_10_gram1027_run16.bind (run row17503Orientation.signs 3 0xa940a920a285)) = box17503_10_gram1027_run24 := by decide +kernel

private theorem box17503_10_gram1027_run : box17503_10_gram1026_left.bind (run row17503Orientation.signs 27 0xa940a920a285a092905292a1908182a021a0a28591a4a943954354a193814381408182a0a25051a850a891a484a1a981a381a0818031) = box17503_10_gram1027_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa940a920a285a092905292a1908182a021a0a28591a4a943954354a193814381408182a0a25051a850a891a484a1a981a381a0818031 box17503_10_gram1027_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa940a920a285a092905292a1908182a021a0a28591a4a943954354a193814381408182a0a250 box17503_10_gram1027_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa940a920a285a092905292a1908182a021a0a28591a4 box17503_10_gram1027_run16_eq (box17503_10_gram1027_run24_eq)))

def box17503_10_gram1027 : Tree 11 := .close 27 0xa940a920a285a092905292a1908182a021a0a28591a4a943954354a193814381408182a0a25051a850a891a484a1a981a381a0818031
private theorem box17503_10_gram1027_checked : box17503_10_gram1027.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1026_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1027_run (by decide +kernel)

private def box17503_10_gram1028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1026_right.bind (run row17503Orientation.signs 8 0x54323240429692a3a253a94364803210a28554a36052938143814081425182a0215053a891a851a850a886a791a451a454a387a184a1a981a3814381a0818031))).map Grid.toRows)
private def box17503_10_gram1028_run0 : Option (Grid 11) := box17503_10_gram1028_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1028_run0_eq : (box17503_10_gram1026_right.bind (run row17503Orientation.signs 8 0x54323240429692a3a253a94364803210a28554a36052938143814081425182a0215053a891a851a850a886a791a451a454a387a184a1a981a3814381a0818031)) = box17503_10_gram1028_run0 := by decide +kernel

private def box17503_10_gram1028_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1028_run0.bind (run row17503Orientation.signs 8 0x54323240429692a3a253a94364803210a28554a36052938143814081425182a0215053a891a851a850a886a791a451a4))).map Grid.toRows)
private def box17503_10_gram1028_run8 : Option (Grid 11) := box17503_10_gram1028_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1028_run8_eq : (box17503_10_gram1028_run0.bind (run row17503Orientation.signs 8 0x54323240429692a3a253a94364803210a28554a36052938143814081425182a0215053a891a851a850a886a791a451a4)) = box17503_10_gram1028_run8 := by decide +kernel

private def box17503_10_gram1028_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1028_run8.bind (run row17503Orientation.signs 8 0x54323240429692a3a253a94364803210a28554a36052938143814081425182a0))).map Grid.toRows)
private def box17503_10_gram1028_run16 : Option (Grid 11) := box17503_10_gram1028_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1028_run16_eq : (box17503_10_gram1028_run8.bind (run row17503Orientation.signs 8 0x54323240429692a3a253a94364803210a28554a36052938143814081425182a0)) = box17503_10_gram1028_run16 := by decide +kernel

private def box17503_10_gram1028_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1028_run16.bind (run row17503Orientation.signs 8 0x54323240429692a3a253a94364803210))).map Grid.toRows)
private def box17503_10_gram1028_run24 : Option (Grid 11) := box17503_10_gram1028_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1028_run24_eq : (box17503_10_gram1028_run16.bind (run row17503Orientation.signs 8 0x54323240429692a3a253a94364803210)) = box17503_10_gram1028_run24 := by decide +kernel

private theorem box17503_10_gram1028_run : box17503_10_gram1026_right.bind (run row17503Orientation.signs 32 0x54323240429692a3a253a94364803210a28554a36052938143814081425182a0215053a891a851a850a886a791a451a454a387a184a1a981a3814381a0818031) = box17503_10_gram1028_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x54323240429692a3a253a94364803210a28554a36052938143814081425182a0215053a891a851a850a886a791a451a454a387a184a1a981a3814381a0818031 box17503_10_gram1028_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x54323240429692a3a253a94364803210a28554a36052938143814081425182a0215053a891a851a850a886a791a451a4 box17503_10_gram1028_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x54323240429692a3a253a94364803210a28554a36052938143814081425182a0 box17503_10_gram1028_run16_eq (box17503_10_gram1028_run24_eq)))

def box17503_10_gram1028 : Tree 11 := .close 32 0x54323240429692a3a253a94364803210a28554a36052938143814081425182a0215053a891a851a850a886a791a451a454a387a184a1a981a3814381a0818031
private theorem box17503_10_gram1028_checked : box17503_10_gram1028.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1026_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1028_run (by decide +kernel)

def box17503_10_gram1026 : Tree 11 := .split 6 0x903153a891a884a1a381a031 1 8 (113882409923818) box17503_10_gram1027 box17503_10_gram1028
private theorem box17503_10_gram1026_checked : box17503_10_gram1026.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1022_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1026_run box17503_10_gram1026_left_eq box17503_10_gram1026_right_eq box17503_10_gram1027_checked box17503_10_gram1028_checked

def box17503_10_gram1022 : Tree 11 := .split 1 0x91a8 1 10 (161370278254329) box17503_10_gram1023 box17503_10_gram1026
private theorem box17503_10_gram1022_checked : box17503_10_gram1022.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1014_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1022_run box17503_10_gram1022_left_eq box17503_10_gram1022_right_eq box17503_10_gram1023_checked box17503_10_gram1026_checked

def box17503_10_gram1014 : Tree 11 := .split 3 0x938191a48031 8 10 (-111268983051704) box17503_10_gram1015 box17503_10_gram1022
private theorem box17503_10_gram1014_checked : box17503_10_gram1014.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1013_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1014_run box17503_10_gram1014_left_eq box17503_10_gram1014_right_eq box17503_10_gram1015_checked box17503_10_gram1022_checked

private def box17503_10_gram1029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1013_right.bind (run row17503Orientation.signs 8 0xa371903191a891a4718387a1a9819381a0818031))).map Grid.toRows)
private def box17503_10_gram1029_run0 : Option (Grid 11) := box17503_10_gram1029_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1029_run0_eq : (box17503_10_gram1013_right.bind (run row17503Orientation.signs 8 0xa371903191a891a4718387a1a9819381a0818031)) = box17503_10_gram1029_run0 := by decide +kernel

private def box17503_10_gram1029_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1029_run0.bind (run row17503Orientation.signs 2 0xa3719031))).map Grid.toRows)
private def box17503_10_gram1029_run8 : Option (Grid 11) := box17503_10_gram1029_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1029_run8_eq : (box17503_10_gram1029_run0.bind (run row17503Orientation.signs 2 0xa3719031)) = box17503_10_gram1029_run8 := by decide +kernel

private theorem box17503_10_gram1029_run : box17503_10_gram1013_right.bind (run row17503Orientation.signs 10 0xa371903191a891a4718387a1a9819381a0818031) = box17503_10_gram1029_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa371903191a891a4718387a1a9819381a0818031 box17503_10_gram1029_run0_eq (box17503_10_gram1029_run8_eq)

private def box17503_10_gram1029_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1029_run8 0 0 8 10 (-111268983051704) false).map Grid.toRows)
private def box17503_10_gram1029_left : Option (Grid 11) := box17503_10_gram1029_leftRows.map Grid.ofRows
private theorem box17503_10_gram1029_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1029_run8 0 0 8 10 (-111268983051704) false = box17503_10_gram1029_left := by decide +kernel

private def box17503_10_gram1029_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1029_run8 0 0 8 10 (-111268983051704) true).map Grid.toRows)
private def box17503_10_gram1029_right : Option (Grid 11) := box17503_10_gram1029_rightRows.map Grid.ofRows
private theorem box17503_10_gram1029_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1029_run8 0 0 8 10 (-111268983051704) true = box17503_10_gram1029_right := by decide +kernel

private def box17503_10_gram1030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1029_left.bind (run row17503Orientation.signs 8 0x91a495a39381a941503175a853a891a851a8718387a1a081))).map Grid.toRows)
private def box17503_10_gram1030_run0 : Option (Grid 11) := box17503_10_gram1030_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1030_run0_eq : (box17503_10_gram1029_left.bind (run row17503Orientation.signs 8 0x91a495a39381a941503175a853a891a851a8718387a1a081)) = box17503_10_gram1030_run0 := by decide +kernel

private def box17503_10_gram1030_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1030_run0.bind (run row17503Orientation.signs 4 0x91a495a39381a941))).map Grid.toRows)
private def box17503_10_gram1030_run8 : Option (Grid 11) := box17503_10_gram1030_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1030_run8_eq : (box17503_10_gram1030_run0.bind (run row17503Orientation.signs 4 0x91a495a39381a941)) = box17503_10_gram1030_run8 := by decide +kernel

private theorem box17503_10_gram1030_run : box17503_10_gram1029_left.bind (run row17503Orientation.signs 12 0x91a495a39381a941503175a853a891a851a8718387a1a081) = box17503_10_gram1030_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x91a495a39381a941503175a853a891a851a8718387a1a081 box17503_10_gram1030_run0_eq (box17503_10_gram1030_run8_eq)

private def box17503_10_gram1030_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1030_run8 0 0 1 10 (161370278254329) false).map Grid.toRows)
private def box17503_10_gram1030_left : Option (Grid 11) := box17503_10_gram1030_leftRows.map Grid.ofRows
private theorem box17503_10_gram1030_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1030_run8 0 0 1 10 (161370278254329) false = box17503_10_gram1030_left := by decide +kernel

private def box17503_10_gram1030_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1030_run8 0 0 1 10 (161370278254329) true).map Grid.toRows)
private def box17503_10_gram1030_right : Option (Grid 11) := box17503_10_gram1030_rightRows.map Grid.ofRows
private theorem box17503_10_gram1030_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1030_run8 0 0 1 10 (161370278254329) true = box17503_10_gram1030_right := by decide +kernel

private def box17503_10_gram1031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1030_left.bind (run row17503Orientation.signs 8 0x619486716480619486716480619486716480619486716480612086716194605264a995a850a884a140a1a941a031))).map Grid.toRows)
private def box17503_10_gram1031_run0 : Option (Grid 11) := box17503_10_gram1031_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1031_run0_eq : (box17503_10_gram1030_left.bind (run row17503Orientation.signs 8 0x619486716480619486716480619486716480619486716480612086716194605264a995a850a884a140a1a941a031)) = box17503_10_gram1031_run0 := by decide +kernel

private def box17503_10_gram1031_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1031_run0.bind (run row17503Orientation.signs 8 0x619486716480619486716480619486716480619486716480612086716194))).map Grid.toRows)
private def box17503_10_gram1031_run8 : Option (Grid 11) := box17503_10_gram1031_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1031_run8_eq : (box17503_10_gram1031_run0.bind (run row17503Orientation.signs 8 0x619486716480619486716480619486716480619486716480612086716194)) = box17503_10_gram1031_run8 := by decide +kernel

private def box17503_10_gram1031_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1031_run8.bind (run row17503Orientation.signs 7 0x6194867164806194867164806194))).map Grid.toRows)
private def box17503_10_gram1031_run16 : Option (Grid 11) := box17503_10_gram1031_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1031_run16_eq : (box17503_10_gram1031_run8.bind (run row17503Orientation.signs 7 0x6194867164806194867164806194)) = box17503_10_gram1031_run16 := by decide +kernel

private theorem box17503_10_gram1031_run : box17503_10_gram1030_left.bind (run row17503Orientation.signs 23 0x619486716480619486716480619486716480619486716480612086716194605264a995a850a884a140a1a941a031) = box17503_10_gram1031_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x619486716480619486716480619486716480619486716480612086716194605264a995a850a884a140a1a941a031 box17503_10_gram1031_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x619486716480619486716480619486716480619486716480612086716194 box17503_10_gram1031_run8_eq (box17503_10_gram1031_run16_eq))

private def box17503_10_gram1031_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1031_run16 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram1031_left : Option (Grid 11) := box17503_10_gram1031_leftRows.map Grid.ofRows
private theorem box17503_10_gram1031_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1031_run16 0 0 1 8 (138186364133098) false = box17503_10_gram1031_left := by decide +kernel

private def box17503_10_gram1031_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1031_run16 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram1031_right : Option (Grid 11) := box17503_10_gram1031_rightRows.map Grid.ofRows
private theorem box17503_10_gram1031_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1031_run16 0 0 1 8 (138186364133098) true = box17503_10_gram1031_right := by decide +kernel

private def box17503_10_gram1032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1031_left.bind (run row17503Orientation.signs 8 0x90626052608165718690612060849062605275a192a140818671a25184906480215050a851986194608487a184a18491a0819081867180316480))).map Grid.toRows)
private def box17503_10_gram1032_run0 : Option (Grid 11) := box17503_10_gram1032_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1032_run0_eq : (box17503_10_gram1031_left.bind (run row17503Orientation.signs 8 0x90626052608165718690612060849062605275a192a140818671a25184906480215050a851986194608487a184a18491a0819081867180316480)) = box17503_10_gram1032_run0 := by decide +kernel

private def box17503_10_gram1032_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1032_run0.bind (run row17503Orientation.signs 8 0x90626052608165718690612060849062605275a192a140818671a25184906480215050a8519861946084))).map Grid.toRows)
private def box17503_10_gram1032_run8 : Option (Grid 11) := box17503_10_gram1032_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1032_run8_eq : (box17503_10_gram1032_run0.bind (run row17503Orientation.signs 8 0x90626052608165718690612060849062605275a192a140818671a25184906480215050a8519861946084)) = box17503_10_gram1032_run8 := by decide +kernel

private def box17503_10_gram1032_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1032_run8.bind (run row17503Orientation.signs 8 0x90626052608165718690612060849062605275a192a140818671))).map Grid.toRows)
private def box17503_10_gram1032_run16 : Option (Grid 11) := box17503_10_gram1032_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1032_run16_eq : (box17503_10_gram1032_run8.bind (run row17503Orientation.signs 8 0x90626052608165718690612060849062605275a192a140818671)) = box17503_10_gram1032_run16 := by decide +kernel

private def box17503_10_gram1032_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1032_run16.bind (run row17503Orientation.signs 5 0x90626052608165718690))).map Grid.toRows)
private def box17503_10_gram1032_run24 : Option (Grid 11) := box17503_10_gram1032_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1032_run24_eq : (box17503_10_gram1032_run16.bind (run row17503Orientation.signs 5 0x90626052608165718690)) = box17503_10_gram1032_run24 := by decide +kernel

private theorem box17503_10_gram1032_run : box17503_10_gram1031_left.bind (run row17503Orientation.signs 29 0x90626052608165718690612060849062605275a192a140818671a25184906480215050a851986194608487a184a18491a0819081867180316480) = box17503_10_gram1032_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x90626052608165718690612060849062605275a192a140818671a25184906480215050a851986194608487a184a18491a0819081867180316480 box17503_10_gram1032_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x90626052608165718690612060849062605275a192a140818671a25184906480215050a8519861946084 box17503_10_gram1032_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x90626052608165718690612060849062605275a192a140818671 box17503_10_gram1032_run16_eq (box17503_10_gram1032_run24_eq)))

def box17503_10_gram1032 : Tree 11 := .close 29 0x90626052608165718690612060849062605275a192a140818671a25184906480215050a851986194608487a184a18491a0819081867180316480
private theorem box17503_10_gram1032_checked : box17503_10_gram1032.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1031_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1032_run (by decide +kernel)

private def box17503_10_gram1033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1031_right.bind (run row17503Orientation.signs 8 0x9062605292a190816571a251215075a861a851a850a8519891a461946084718387a184a140a18491a981a081867180316480))).map Grid.toRows)
private def box17503_10_gram1033_run0 : Option (Grid 11) := box17503_10_gram1033_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1033_run0_eq : (box17503_10_gram1031_right.bind (run row17503Orientation.signs 8 0x9062605292a190816571a251215075a861a851a850a8519891a461946084718387a184a140a18491a981a081867180316480)) = box17503_10_gram1033_run0 := by decide +kernel

private def box17503_10_gram1033_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1033_run0.bind (run row17503Orientation.signs 8 0x9062605292a190816571a251215075a861a851a850a8519891a461946084718387a1))).map Grid.toRows)
private def box17503_10_gram1033_run8 : Option (Grid 11) := box17503_10_gram1033_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1033_run8_eq : (box17503_10_gram1033_run0.bind (run row17503Orientation.signs 8 0x9062605292a190816571a251215075a861a851a850a8519891a461946084718387a1)) = box17503_10_gram1033_run8 := by decide +kernel

private def box17503_10_gram1033_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1033_run8.bind (run row17503Orientation.signs 8 0x9062605292a190816571a251215075a861a8))).map Grid.toRows)
private def box17503_10_gram1033_run16 : Option (Grid 11) := box17503_10_gram1033_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1033_run16_eq : (box17503_10_gram1033_run8.bind (run row17503Orientation.signs 8 0x9062605292a190816571a251215075a861a8)) = box17503_10_gram1033_run16 := by decide +kernel

private def box17503_10_gram1033_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1033_run16.bind (run row17503Orientation.signs 1 0x9062))).map Grid.toRows)
private def box17503_10_gram1033_run24 : Option (Grid 11) := box17503_10_gram1033_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1033_run24_eq : (box17503_10_gram1033_run16.bind (run row17503Orientation.signs 1 0x9062)) = box17503_10_gram1033_run24 := by decide +kernel

private theorem box17503_10_gram1033_run : box17503_10_gram1031_right.bind (run row17503Orientation.signs 25 0x9062605292a190816571a251215075a861a851a850a8519891a461946084718387a184a140a18491a981a081867180316480) = box17503_10_gram1033_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x9062605292a190816571a251215075a861a851a850a8519891a461946084718387a184a140a18491a981a081867180316480 box17503_10_gram1033_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x9062605292a190816571a251215075a861a851a850a8519891a461946084718387a1 box17503_10_gram1033_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x9062605292a190816571a251215075a861a8 box17503_10_gram1033_run16_eq (box17503_10_gram1033_run24_eq)))

def box17503_10_gram1033 : Tree 11 := .close 25 0x9062605292a190816571a251215075a861a851a850a8519891a461946084718387a184a140a18491a981a081867180316480
private theorem box17503_10_gram1033_checked : box17503_10_gram1033.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1031_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1033_run (by decide +kernel)

def box17503_10_gram1031 : Tree 11 := .split 23 0x619486716480619486716480619486716480619486716480612086716194605264a995a850a884a140a1a941a031 1 8 (138186364133098) box17503_10_gram1032 box17503_10_gram1033
private theorem box17503_10_gram1031_checked : box17503_10_gram1031.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1030_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1031_run box17503_10_gram1031_left_eq box17503_10_gram1031_right_eq box17503_10_gram1032_checked box17503_10_gram1033_checked

private def box17503_10_gram1034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1030_right.bind (run row17503Orientation.signs 8 0x90525042927172619031218082402130321061a942968295329591a4619495a354a397819381438192714251a9416480215097a893a853a891a851a850a8519886a791a487a184a154a140a1a981a081a371a031))).map Grid.toRows)
private def box17503_10_gram1034_run0 : Option (Grid 11) := box17503_10_gram1034_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1034_run0_eq : (box17503_10_gram1030_right.bind (run row17503Orientation.signs 8 0x90525042927172619031218082402130321061a942968295329591a4619495a354a397819381438192714251a9416480215097a893a853a891a851a850a8519886a791a487a184a154a140a1a981a081a371a031)) = box17503_10_gram1034_run0 := by decide +kernel

private def box17503_10_gram1034_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1034_run0.bind (run row17503Orientation.signs 8 0x90525042927172619031218082402130321061a942968295329591a4619495a354a397819381438192714251a9416480215097a893a853a891a851a850a8519886a791a4))).map Grid.toRows)
private def box17503_10_gram1034_run8 : Option (Grid 11) := box17503_10_gram1034_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1034_run8_eq : (box17503_10_gram1034_run0.bind (run row17503Orientation.signs 8 0x90525042927172619031218082402130321061a942968295329591a4619495a354a397819381438192714251a9416480215097a893a853a891a851a850a8519886a791a4)) = box17503_10_gram1034_run8 := by decide +kernel

private def box17503_10_gram1034_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1034_run8.bind (run row17503Orientation.signs 8 0x90525042927172619031218082402130321061a942968295329591a4619495a354a397819381438192714251a9416480215097a8))).map Grid.toRows)
private def box17503_10_gram1034_run16 : Option (Grid 11) := box17503_10_gram1034_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1034_run16_eq : (box17503_10_gram1034_run8.bind (run row17503Orientation.signs 8 0x90525042927172619031218082402130321061a942968295329591a4619495a354a397819381438192714251a9416480215097a8)) = box17503_10_gram1034_run16 := by decide +kernel

private def box17503_10_gram1034_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1034_run16.bind (run row17503Orientation.signs 8 0x90525042927172619031218082402130321061a942968295329591a4619495a354a39781))).map Grid.toRows)
private def box17503_10_gram1034_run24 : Option (Grid 11) := box17503_10_gram1034_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1034_run24_eq : (box17503_10_gram1034_run16.bind (run row17503Orientation.signs 8 0x90525042927172619031218082402130321061a942968295329591a4619495a354a39781)) = box17503_10_gram1034_run24 := by decide +kernel

private def box17503_10_gram1034_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1034_run24.bind (run row17503Orientation.signs 8 0x90525042927172619031218082402130321061a9))).map Grid.toRows)
private def box17503_10_gram1034_run32 : Option (Grid 11) := box17503_10_gram1034_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1034_run32_eq : (box17503_10_gram1034_run24.bind (run row17503Orientation.signs 8 0x90525042927172619031218082402130321061a9)) = box17503_10_gram1034_run32 := by decide +kernel

private def box17503_10_gram1034_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1034_run32.bind (run row17503Orientation.signs 2 0x90525042))).map Grid.toRows)
private def box17503_10_gram1034_run40 : Option (Grid 11) := box17503_10_gram1034_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1034_run40_eq : (box17503_10_gram1034_run32.bind (run row17503Orientation.signs 2 0x90525042)) = box17503_10_gram1034_run40 := by decide +kernel

private theorem box17503_10_gram1034_run : box17503_10_gram1030_right.bind (run row17503Orientation.signs 42 0x90525042927172619031218082402130321061a942968295329591a4619495a354a397819381438192714251a9416480215097a893a853a891a851a850a8519886a791a487a184a154a140a1a981a081a371a031) = box17503_10_gram1034_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x90525042927172619031218082402130321061a942968295329591a4619495a354a397819381438192714251a9416480215097a893a853a891a851a850a8519886a791a487a184a154a140a1a981a081a371a031 box17503_10_gram1034_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x90525042927172619031218082402130321061a942968295329591a4619495a354a397819381438192714251a9416480215097a893a853a891a851a850a8519886a791a4 box17503_10_gram1034_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x90525042927172619031218082402130321061a942968295329591a4619495a354a397819381438192714251a9416480215097a8 box17503_10_gram1034_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x90525042927172619031218082402130321061a942968295329591a4619495a354a39781 box17503_10_gram1034_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x90525042927172619031218082402130321061a9 box17503_10_gram1034_run32_eq (box17503_10_gram1034_run40_eq)))))

def box17503_10_gram1034 : Tree 11 := .close 42 0x90525042927172619031218082402130321061a942968295329591a4619495a354a397819381438192714251a9416480215097a893a853a891a851a850a8519886a791a487a184a154a140a1a981a081a371a031
private theorem box17503_10_gram1034_checked : box17503_10_gram1034.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1030_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1034_run (by decide +kernel)

def box17503_10_gram1030 : Tree 11 := .split 12 0x91a495a39381a941503175a853a891a851a8718387a1a081 1 10 (161370278254329) box17503_10_gram1031 box17503_10_gram1034
private theorem box17503_10_gram1030_checked : box17503_10_gram1030.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1029_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1030_run box17503_10_gram1030_left_eq box17503_10_gram1030_right_eq box17503_10_gram1031_checked box17503_10_gram1034_checked

private def box17503_10_gram1035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1029_right.bind (run row17503Orientation.signs 3 0x503153a851a8))).map Grid.toRows)
private def box17503_10_gram1035_run0 : Option (Grid 11) := box17503_10_gram1035_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1035_run0_eq : (box17503_10_gram1029_right.bind (run row17503Orientation.signs 3 0x503153a851a8)) = box17503_10_gram1035_run0 := by decide +kernel

private theorem box17503_10_gram1035_run : box17503_10_gram1029_right.bind (run row17503Orientation.signs 3 0x503153a851a8) = box17503_10_gram1035_run0 :=
  box17503_10_gram1035_run0_eq

private def box17503_10_gram1035_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1035_run0 0 0 1 10 (161370278254329) false).map Grid.toRows)
private def box17503_10_gram1035_left : Option (Grid 11) := box17503_10_gram1035_leftRows.map Grid.ofRows
private theorem box17503_10_gram1035_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1035_run0 0 0 1 10 (161370278254329) false = box17503_10_gram1035_left := by decide +kernel

private def box17503_10_gram1035_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1035_run0 0 0 1 10 (161370278254329) true).map Grid.toRows)
private def box17503_10_gram1035_right : Option (Grid 11) := box17503_10_gram1035_rightRows.map Grid.ofRows
private theorem box17503_10_gram1035_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1035_run0 0 0 1 10 (161370278254329) true = box17503_10_gram1035_right := by decide +kernel

private def box17503_10_gram1036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1035_left.bind (run row17503Orientation.signs 2 0x40a1a031))).map Grid.toRows)
private def box17503_10_gram1036_run0 : Option (Grid 11) := box17503_10_gram1036_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1036_run0_eq : (box17503_10_gram1035_left.bind (run row17503Orientation.signs 2 0x40a1a031)) = box17503_10_gram1036_run0 := by decide +kernel

private theorem box17503_10_gram1036_run : box17503_10_gram1035_left.bind (run row17503Orientation.signs 2 0x40a1a031) = box17503_10_gram1036_run0 :=
  box17503_10_gram1036_run0_eq

private def box17503_10_gram1036_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1036_run0 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram1036_left : Option (Grid 11) := box17503_10_gram1036_leftRows.map Grid.ofRows
private theorem box17503_10_gram1036_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1036_run0 0 0 1 8 (138186364133098) false = box17503_10_gram1036_left := by decide +kernel

private def box17503_10_gram1036_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1036_run0 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram1036_right : Option (Grid 11) := box17503_10_gram1036_rightRows.map Grid.ofRows
private theorem box17503_10_gram1036_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1036_run0 0 0 1 8 (138186364133098) true = box17503_10_gram1036_right := by decide +kernel

private def box17503_10_gram1037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1036_left.bind (run row17503Orientation.signs 8 0x90525042953254a192a193813240213032a995a851984296a94164809180905292a1908186714251213064a932a995a891a461949381a94191806120321064a991a4a943905292a1938121a0918095a8a285a943905292a19381908182a095a891a4a9439543605254a143814081a251215053a851a850a884a1a3819381a0818031))).map Grid.toRows)
private def box17503_10_gram1037_run0 : Option (Grid 11) := box17503_10_gram1037_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1037_run0_eq : (box17503_10_gram1036_left.bind (run row17503Orientation.signs 8 0x90525042953254a192a193813240213032a995a851984296a94164809180905292a1908186714251213064a932a995a891a461949381a94191806120321064a991a4a943905292a1938121a0918095a8a285a943905292a19381908182a095a891a4a9439543605254a143814081a251215053a851a850a884a1a3819381a0818031)) = box17503_10_gram1037_run0 := by decide +kernel

private def box17503_10_gram1037_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1037_run0.bind (run row17503Orientation.signs 8 0x90525042953254a192a193813240213032a995a851984296a94164809180905292a1908186714251213064a932a995a891a461949381a94191806120321064a991a4a943905292a1938121a0918095a8a285a943905292a19381908182a095a891a4a9439543605254a143814081a2512150))).map Grid.toRows)
private def box17503_10_gram1037_run8 : Option (Grid 11) := box17503_10_gram1037_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1037_run8_eq : (box17503_10_gram1037_run0.bind (run row17503Orientation.signs 8 0x90525042953254a192a193813240213032a995a851984296a94164809180905292a1908186714251213064a932a995a891a461949381a94191806120321064a991a4a943905292a1938121a0918095a8a285a943905292a19381908182a095a891a4a9439543605254a143814081a2512150)) = box17503_10_gram1037_run8 := by decide +kernel

private def box17503_10_gram1037_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1037_run8.bind (run row17503Orientation.signs 8 0x90525042953254a192a193813240213032a995a851984296a94164809180905292a1908186714251213064a932a995a891a461949381a94191806120321064a991a4a943905292a1938121a0918095a8a285a943905292a19381908182a095a891a4))).map Grid.toRows)
private def box17503_10_gram1037_run16 : Option (Grid 11) := box17503_10_gram1037_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1037_run16_eq : (box17503_10_gram1037_run8.bind (run row17503Orientation.signs 8 0x90525042953254a192a193813240213032a995a851984296a94164809180905292a1908186714251213064a932a995a891a461949381a94191806120321064a991a4a943905292a1938121a0918095a8a285a943905292a19381908182a095a891a4)) = box17503_10_gram1037_run16 := by decide +kernel

private def box17503_10_gram1037_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1037_run16.bind (run row17503Orientation.signs 8 0x90525042953254a192a193813240213032a995a851984296a94164809180905292a1908186714251213064a932a995a891a461949381a94191806120321064a991a4a943905292a1938121a0918095a8a285))).map Grid.toRows)
private def box17503_10_gram1037_run24 : Option (Grid 11) := box17503_10_gram1037_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1037_run24_eq : (box17503_10_gram1037_run16.bind (run row17503Orientation.signs 8 0x90525042953254a192a193813240213032a995a851984296a94164809180905292a1908186714251213064a932a995a891a461949381a94191806120321064a991a4a943905292a1938121a0918095a8a285)) = box17503_10_gram1037_run24 := by decide +kernel

private def box17503_10_gram1037_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1037_run24.bind (run row17503Orientation.signs 8 0x90525042953254a192a193813240213032a995a851984296a94164809180905292a1908186714251213064a932a995a891a461949381a94191806120321064a991a4))).map Grid.toRows)
private def box17503_10_gram1037_run32 : Option (Grid 11) := box17503_10_gram1037_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1037_run32_eq : (box17503_10_gram1037_run24.bind (run row17503Orientation.signs 8 0x90525042953254a192a193813240213032a995a851984296a94164809180905292a1908186714251213064a932a995a891a461949381a94191806120321064a991a4)) = box17503_10_gram1037_run32 := by decide +kernel

private def box17503_10_gram1037_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1037_run32.bind (run row17503Orientation.signs 8 0x90525042953254a192a193813240213032a995a851984296a94164809180905292a1908186714251213064a932a995a891a4))).map Grid.toRows)
private def box17503_10_gram1037_run40 : Option (Grid 11) := box17503_10_gram1037_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1037_run40_eq : (box17503_10_gram1037_run32.bind (run row17503Orientation.signs 8 0x90525042953254a192a193813240213032a995a851984296a94164809180905292a1908186714251213064a932a995a891a4)) = box17503_10_gram1037_run40 := by decide +kernel

private def box17503_10_gram1037_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1037_run40.bind (run row17503Orientation.signs 8 0x90525042953254a192a193813240213032a995a851984296a94164809180905292a1))).map Grid.toRows)
private def box17503_10_gram1037_run48 : Option (Grid 11) := box17503_10_gram1037_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1037_run48_eq : (box17503_10_gram1037_run40.bind (run row17503Orientation.signs 8 0x90525042953254a192a193813240213032a995a851984296a94164809180905292a1)) = box17503_10_gram1037_run48 := by decide +kernel

private def box17503_10_gram1037_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1037_run48.bind (run row17503Orientation.signs 8 0x90525042953254a192a193813240213032a9))).map Grid.toRows)
private def box17503_10_gram1037_run56 : Option (Grid 11) := box17503_10_gram1037_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1037_run56_eq : (box17503_10_gram1037_run48.bind (run row17503Orientation.signs 8 0x90525042953254a192a193813240213032a9)) = box17503_10_gram1037_run56 := by decide +kernel

private def box17503_10_gram1037_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1037_run56.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_10_gram1037_run64 : Option (Grid 11) := box17503_10_gram1037_run64Rows.map Grid.ofRows
private theorem box17503_10_gram1037_run64_eq : (box17503_10_gram1037_run56.bind (run row17503Orientation.signs 1 0x9052)) = box17503_10_gram1037_run64 := by decide +kernel

private theorem box17503_10_gram1037_run : box17503_10_gram1036_left.bind (run row17503Orientation.signs 65 0x90525042953254a192a193813240213032a995a851984296a94164809180905292a1908186714251213064a932a995a891a461949381a94191806120321064a991a4a943905292a1938121a0918095a8a285a943905292a19381908182a095a891a4a9439543605254a143814081a251215053a851a850a884a1a3819381a0818031) = box17503_10_gram1037_run64 :=
  run_from_eq row17503Orientation.signs 8 57 0x90525042953254a192a193813240213032a995a851984296a94164809180905292a1908186714251213064a932a995a891a461949381a94191806120321064a991a4a943905292a1938121a0918095a8a285a943905292a19381908182a095a891a4a9439543605254a143814081a251215053a851a850a884a1a3819381a0818031 box17503_10_gram1037_run0_eq (run_from_eq row17503Orientation.signs 8 49 0x90525042953254a192a193813240213032a995a851984296a94164809180905292a1908186714251213064a932a995a891a461949381a94191806120321064a991a4a943905292a1938121a0918095a8a285a943905292a19381908182a095a891a4a9439543605254a143814081a2512150 box17503_10_gram1037_run8_eq (run_from_eq row17503Orientation.signs 8 41 0x90525042953254a192a193813240213032a995a851984296a94164809180905292a1908186714251213064a932a995a891a461949381a94191806120321064a991a4a943905292a1938121a0918095a8a285a943905292a19381908182a095a891a4 box17503_10_gram1037_run16_eq (run_from_eq row17503Orientation.signs 8 33 0x90525042953254a192a193813240213032a995a851984296a94164809180905292a1908186714251213064a932a995a891a461949381a94191806120321064a991a4a943905292a1938121a0918095a8a285 box17503_10_gram1037_run24_eq (run_from_eq row17503Orientation.signs 8 25 0x90525042953254a192a193813240213032a995a851984296a94164809180905292a1908186714251213064a932a995a891a461949381a94191806120321064a991a4 box17503_10_gram1037_run32_eq (run_from_eq row17503Orientation.signs 8 17 0x90525042953254a192a193813240213032a995a851984296a94164809180905292a1908186714251213064a932a995a891a4 box17503_10_gram1037_run40_eq (run_from_eq row17503Orientation.signs 8 9 0x90525042953254a192a193813240213032a995a851984296a94164809180905292a1 box17503_10_gram1037_run48_eq (run_from_eq row17503Orientation.signs 8 1 0x90525042953254a192a193813240213032a9 box17503_10_gram1037_run56_eq (box17503_10_gram1037_run64_eq))))))))

def box17503_10_gram1037 : Tree 11 := .close 65 0x90525042953254a192a193813240213032a995a851984296a94164809180905292a1908186714251213064a932a995a891a461949381a94191806120321064a991a4a943905292a1938121a0918095a8a285a943905292a19381908182a095a891a4a9439543605254a143814081a251215053a851a850a884a1a3819381a0818031
private theorem box17503_10_gram1037_checked : box17503_10_gram1037.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1036_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1037_run (by decide +kernel)

private def box17503_10_gram1038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1036_right.bind (run row17503Orientation.signs 8 0x90626052608165718690612060849052605292a1908186716571a251612095a8619475a1a94164802150519891a4605295a891a850a886a795a3718387a184a1a9819381a0818031))).map Grid.toRows)
private def box17503_10_gram1038_run0 : Option (Grid 11) := box17503_10_gram1038_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1038_run0_eq : (box17503_10_gram1036_right.bind (run row17503Orientation.signs 8 0x90626052608165718690612060849052605292a1908186716571a251612095a8619475a1a94164802150519891a4605295a891a850a886a795a3718387a184a1a9819381a0818031)) = box17503_10_gram1038_run0 := by decide +kernel

private def box17503_10_gram1038_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1038_run0.bind (run row17503Orientation.signs 8 0x90626052608165718690612060849052605292a1908186716571a251612095a8619475a1a94164802150519891a4605295a891a850a886a7))).map Grid.toRows)
private def box17503_10_gram1038_run8 : Option (Grid 11) := box17503_10_gram1038_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1038_run8_eq : (box17503_10_gram1038_run0.bind (run row17503Orientation.signs 8 0x90626052608165718690612060849052605292a1908186716571a251612095a8619475a1a94164802150519891a4605295a891a850a886a7)) = box17503_10_gram1038_run8 := by decide +kernel

private def box17503_10_gram1038_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1038_run8.bind (run row17503Orientation.signs 8 0x90626052608165718690612060849052605292a1908186716571a251612095a8619475a1a9416480))).map Grid.toRows)
private def box17503_10_gram1038_run16 : Option (Grid 11) := box17503_10_gram1038_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1038_run16_eq : (box17503_10_gram1038_run8.bind (run row17503Orientation.signs 8 0x90626052608165718690612060849052605292a1908186716571a251612095a8619475a1a9416480)) = box17503_10_gram1038_run16 := by decide +kernel

private def box17503_10_gram1038_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1038_run16.bind (run row17503Orientation.signs 8 0x90626052608165718690612060849052605292a190818671))).map Grid.toRows)
private def box17503_10_gram1038_run24 : Option (Grid 11) := box17503_10_gram1038_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1038_run24_eq : (box17503_10_gram1038_run16.bind (run row17503Orientation.signs 8 0x90626052608165718690612060849052605292a190818671)) = box17503_10_gram1038_run24 := by decide +kernel

private def box17503_10_gram1038_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1038_run24.bind (run row17503Orientation.signs 4 0x9062605260816571))).map Grid.toRows)
private def box17503_10_gram1038_run32 : Option (Grid 11) := box17503_10_gram1038_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1038_run32_eq : (box17503_10_gram1038_run24.bind (run row17503Orientation.signs 4 0x9062605260816571)) = box17503_10_gram1038_run32 := by decide +kernel

private theorem box17503_10_gram1038_run : box17503_10_gram1036_right.bind (run row17503Orientation.signs 36 0x90626052608165718690612060849052605292a1908186716571a251612095a8619475a1a94164802150519891a4605295a891a850a886a795a3718387a184a1a9819381a0818031) = box17503_10_gram1038_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x90626052608165718690612060849052605292a1908186716571a251612095a8619475a1a94164802150519891a4605295a891a850a886a795a3718387a184a1a9819381a0818031 box17503_10_gram1038_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x90626052608165718690612060849052605292a1908186716571a251612095a8619475a1a94164802150519891a4605295a891a850a886a7 box17503_10_gram1038_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x90626052608165718690612060849052605292a1908186716571a251612095a8619475a1a9416480 box17503_10_gram1038_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x90626052608165718690612060849052605292a190818671 box17503_10_gram1038_run24_eq (box17503_10_gram1038_run32_eq))))

def box17503_10_gram1038 : Tree 11 := .close 36 0x90626052608165718690612060849052605292a1908186716571a251612095a8619475a1a94164802150519891a4605295a891a850a886a795a3718387a184a1a9819381a0818031
private theorem box17503_10_gram1038_checked : box17503_10_gram1038.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1036_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1038_run (by decide +kernel)

def box17503_10_gram1036 : Tree 11 := .split 2 0x40a1a031 1 8 (138186364133098) box17503_10_gram1037 box17503_10_gram1038
private theorem box17503_10_gram1036_checked : box17503_10_gram1036.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1035_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1036_run box17503_10_gram1036_left_eq box17503_10_gram1036_right_eq box17503_10_gram1037_checked box17503_10_gram1038_checked

private def box17503_10_gram1039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1035_right.bind (run row17503Orientation.signs 8 0x95a891a46194a941648091a48671619495a36052a941648091a861a850a886a7718387a184a140a1a081a371a031))).map Grid.toRows)
private def box17503_10_gram1039_run0 : Option (Grid 11) := box17503_10_gram1039_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1039_run0_eq : (box17503_10_gram1035_right.bind (run row17503Orientation.signs 8 0x95a891a46194a941648091a48671619495a36052a941648091a861a850a886a7718387a184a140a1a081a371a031)) = box17503_10_gram1039_run0 := by decide +kernel

private def box17503_10_gram1039_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1039_run0.bind (run row17503Orientation.signs 8 0x95a891a46194a941648091a48671619495a36052a941648091a861a850a8))).map Grid.toRows)
private def box17503_10_gram1039_run8 : Option (Grid 11) := box17503_10_gram1039_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1039_run8_eq : (box17503_10_gram1039_run0.bind (run row17503Orientation.signs 8 0x95a891a46194a941648091a48671619495a36052a941648091a861a850a8)) = box17503_10_gram1039_run8 := by decide +kernel

private def box17503_10_gram1039_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1039_run8.bind (run row17503Orientation.signs 7 0x95a891a46194a941648091a48671))).map Grid.toRows)
private def box17503_10_gram1039_run16 : Option (Grid 11) := box17503_10_gram1039_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1039_run16_eq : (box17503_10_gram1039_run8.bind (run row17503Orientation.signs 7 0x95a891a46194a941648091a48671)) = box17503_10_gram1039_run16 := by decide +kernel

private theorem box17503_10_gram1039_run : box17503_10_gram1035_right.bind (run row17503Orientation.signs 23 0x95a891a46194a941648091a48671619495a36052a941648091a861a850a886a7718387a184a140a1a081a371a031) = box17503_10_gram1039_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x95a891a46194a941648091a48671619495a36052a941648091a861a850a886a7718387a184a140a1a081a371a031 box17503_10_gram1039_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x95a891a46194a941648091a48671619495a36052a941648091a861a850a8 box17503_10_gram1039_run8_eq (box17503_10_gram1039_run16_eq))

private def box17503_10_gram1039_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1039_run16 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram1039_left : Option (Grid 11) := box17503_10_gram1039_leftRows.map Grid.ofRows
private theorem box17503_10_gram1039_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1039_run16 0 0 1 8 (138186364133098) false = box17503_10_gram1039_left := by decide +kernel

private def box17503_10_gram1039_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1039_run16 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram1039_right : Option (Grid 11) := box17503_10_gram1039_rightRows.map Grid.ofRows
private theorem box17503_10_gram1039_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1039_run16 0 0 1 8 (138186364133098) true = box17503_10_gram1039_right := by decide +kernel

private def box17503_10_gram1040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1039_left.bind (run row17503Orientation.signs 8 0x5420509842964096609454a392a34093a253906260524381a3719271a25164802150652053a850a851986084718384a184919781a3819381a081908186718031))).map Grid.toRows)
private def box17503_10_gram1040_run0 : Option (Grid 11) := box17503_10_gram1040_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1040_run0_eq : (box17503_10_gram1039_left.bind (run row17503Orientation.signs 8 0x5420509842964096609454a392a34093a253906260524381a3719271a25164802150652053a850a851986084718384a184919781a3819381a081908186718031)) = box17503_10_gram1040_run0 := by decide +kernel

private def box17503_10_gram1040_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1040_run0.bind (run row17503Orientation.signs 8 0x5420509842964096609454a392a34093a253906260524381a3719271a25164802150652053a850a851986084718384a1))).map Grid.toRows)
private def box17503_10_gram1040_run8 : Option (Grid 11) := box17503_10_gram1040_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1040_run8_eq : (box17503_10_gram1040_run0.bind (run row17503Orientation.signs 8 0x5420509842964096609454a392a34093a253906260524381a3719271a25164802150652053a850a851986084718384a1)) = box17503_10_gram1040_run8 := by decide +kernel

private def box17503_10_gram1040_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1040_run8.bind (run row17503Orientation.signs 8 0x5420509842964096609454a392a34093a253906260524381a3719271a2516480))).map Grid.toRows)
private def box17503_10_gram1040_run16 : Option (Grid 11) := box17503_10_gram1040_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1040_run16_eq : (box17503_10_gram1040_run8.bind (run row17503Orientation.signs 8 0x5420509842964096609454a392a34093a253906260524381a3719271a2516480)) = box17503_10_gram1040_run16 := by decide +kernel

private def box17503_10_gram1040_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1040_run16.bind (run row17503Orientation.signs 8 0x5420509842964096609454a392a34093))).map Grid.toRows)
private def box17503_10_gram1040_run24 : Option (Grid 11) := box17503_10_gram1040_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1040_run24_eq : (box17503_10_gram1040_run16.bind (run row17503Orientation.signs 8 0x5420509842964096609454a392a34093)) = box17503_10_gram1040_run24 := by decide +kernel

private theorem box17503_10_gram1040_run : box17503_10_gram1039_left.bind (run row17503Orientation.signs 32 0x5420509842964096609454a392a34093a253906260524381a3719271a25164802150652053a850a851986084718384a184919781a3819381a081908186718031) = box17503_10_gram1040_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x5420509842964096609454a392a34093a253906260524381a3719271a25164802150652053a850a851986084718384a184919781a3819381a081908186718031 box17503_10_gram1040_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x5420509842964096609454a392a34093a253906260524381a3719271a25164802150652053a850a851986084718384a1 box17503_10_gram1040_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x5420509842964096609454a392a34093a253906260524381a3719271a2516480 box17503_10_gram1040_run16_eq (box17503_10_gram1040_run24_eq)))

def box17503_10_gram1040 : Tree 11 := .close 32 0x5420509842964096609454a392a34093a253906260524381a3719271a25164802150652053a850a851986084718384a184919781a3819381a081908186718031
private theorem box17503_10_gram1040_checked : box17503_10_gram1040.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1039_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1040_run (by decide +kernel)

private def box17503_10_gram1041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1039_right.bind (run row17503Orientation.signs 8 0x90626052927172512150652097a875a851a850a85198608487a1a081908186718031))).map Grid.toRows)
private def box17503_10_gram1041_run0 : Option (Grid 11) := box17503_10_gram1041_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1041_run0_eq : (box17503_10_gram1039_right.bind (run row17503Orientation.signs 8 0x90626052927172512150652097a875a851a850a85198608487a1a081908186718031)) = box17503_10_gram1041_run0 := by decide +kernel

private def box17503_10_gram1041_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1041_run0.bind (run row17503Orientation.signs 8 0x90626052927172512150652097a875a851a8))).map Grid.toRows)
private def box17503_10_gram1041_run8 : Option (Grid 11) := box17503_10_gram1041_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1041_run8_eq : (box17503_10_gram1041_run0.bind (run row17503Orientation.signs 8 0x90626052927172512150652097a875a851a8)) = box17503_10_gram1041_run8 := by decide +kernel

private def box17503_10_gram1041_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1041_run8.bind (run row17503Orientation.signs 1 0x9062))).map Grid.toRows)
private def box17503_10_gram1041_run16 : Option (Grid 11) := box17503_10_gram1041_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1041_run16_eq : (box17503_10_gram1041_run8.bind (run row17503Orientation.signs 1 0x9062)) = box17503_10_gram1041_run16 := by decide +kernel

private theorem box17503_10_gram1041_run : box17503_10_gram1039_right.bind (run row17503Orientation.signs 17 0x90626052927172512150652097a875a851a850a85198608487a1a081908186718031) = box17503_10_gram1041_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x90626052927172512150652097a875a851a850a85198608487a1a081908186718031 box17503_10_gram1041_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x90626052927172512150652097a875a851a8 box17503_10_gram1041_run8_eq (box17503_10_gram1041_run16_eq))

def box17503_10_gram1041 : Tree 11 := .close 17 0x90626052927172512150652097a875a851a850a85198608487a1a081908186718031
private theorem box17503_10_gram1041_checked : box17503_10_gram1041.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1039_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1041_run (by decide +kernel)

def box17503_10_gram1039 : Tree 11 := .split 23 0x95a891a46194a941648091a48671619495a36052a941648091a861a850a886a7718387a184a140a1a081a371a031 1 8 (138186364133098) box17503_10_gram1040 box17503_10_gram1041
private theorem box17503_10_gram1039_checked : box17503_10_gram1039.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1035_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1039_run box17503_10_gram1039_left_eq box17503_10_gram1039_right_eq box17503_10_gram1040_checked box17503_10_gram1041_checked

def box17503_10_gram1035 : Tree 11 := .split 3 0x503153a851a8 1 10 (161370278254329) box17503_10_gram1036 box17503_10_gram1039
private theorem box17503_10_gram1035_checked : box17503_10_gram1035.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1029_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1035_run box17503_10_gram1035_left_eq box17503_10_gram1035_right_eq box17503_10_gram1036_checked box17503_10_gram1039_checked

def box17503_10_gram1029 : Tree 11 := .split 10 0xa371903191a891a4718387a1a9819381a0818031 8 10 (-111268983051704) box17503_10_gram1030 box17503_10_gram1035
private theorem box17503_10_gram1029_checked : box17503_10_gram1029.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1013_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1029_run box17503_10_gram1029_left_eq box17503_10_gram1029_right_eq box17503_10_gram1030_checked box17503_10_gram1035_checked

def box17503_10_gram1013 : Tree 11 := .split 0 0x0 1 8 (126034387028458) box17503_10_gram1014 box17503_10_gram1029
theorem box17503_10_gram1013_checked : box17503_10_gram1013.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1003_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1013_run box17503_10_gram1013_left_eq box17503_10_gram1013_right_eq box17503_10_gram1014_checked box17503_10_gram1029_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
