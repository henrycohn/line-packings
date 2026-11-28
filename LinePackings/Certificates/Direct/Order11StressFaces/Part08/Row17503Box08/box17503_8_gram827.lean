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
private theorem box17503_8_gram827_run : box17503_8_gram811_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram811_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram811_right

private def box17503_8_gram827_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram811_right 0 0 1 8 (124662301298082) false).map Grid.toRows)
private def box17503_8_gram827_left : Option (Grid 11) := box17503_8_gram827_leftRows.map Grid.ofRows
private theorem box17503_8_gram827_left_eq : splitChild? row17503Orientation.signs box17503_8_gram811_right 0 0 1 8 (124662301298082) false = box17503_8_gram827_left := by decide +kernel

private def box17503_8_gram827_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram811_right 0 0 1 8 (124662301298082) true).map Grid.toRows)
private def box17503_8_gram827_right : Option (Grid 11) := box17503_8_gram827_rightRows.map Grid.ofRows
private theorem box17503_8_gram827_right_eq : splitChild? row17503Orientation.signs box17503_8_gram811_right 0 0 1 8 (124662301298082) true = box17503_8_gram827_right := by decide +kernel

private def box17503_8_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram827_left.bind (run row17503Orientation.signs 2 0x93818031))).map Grid.toRows)
private def box17503_8_gram828_run0 : Option (Grid 11) := box17503_8_gram828_run0Rows.map Grid.ofRows
private theorem box17503_8_gram828_run0_eq : (box17503_8_gram827_left.bind (run row17503Orientation.signs 2 0x93818031)) = box17503_8_gram828_run0 := by decide +kernel

private theorem box17503_8_gram828_run : box17503_8_gram827_left.bind (run row17503Orientation.signs 2 0x93818031) = box17503_8_gram828_run0 :=
  box17503_8_gram828_run0_eq

private def box17503_8_gram828_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram828_run0 0 0 8 10 (-109726581454584) false).map Grid.toRows)
private def box17503_8_gram828_left : Option (Grid 11) := box17503_8_gram828_leftRows.map Grid.ofRows
private theorem box17503_8_gram828_left_eq : splitChild? row17503Orientation.signs box17503_8_gram828_run0 0 0 8 10 (-109726581454584) false = box17503_8_gram828_left := by decide +kernel

private def box17503_8_gram828_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram828_run0 0 0 8 10 (-109726581454584) true).map Grid.toRows)
private def box17503_8_gram828_right : Option (Grid 11) := box17503_8_gram828_rightRows.map Grid.ofRows
private theorem box17503_8_gram828_right_eq : splitChild? row17503Orientation.signs box17503_8_gram828_run0 0 0 8 10 (-109726581454584) true = box17503_8_gram828_right := by decide +kernel

private def box17503_8_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram828_left.bind (run row17503Orientation.signs 8 0x51a443814081903153a891a851a882a584a1a381))).map Grid.toRows)
private def box17503_8_gram829_run0 : Option (Grid 11) := box17503_8_gram829_run0Rows.map Grid.ofRows
private theorem box17503_8_gram829_run0_eq : (box17503_8_gram828_left.bind (run row17503Orientation.signs 8 0x51a443814081903153a891a851a882a584a1a381)) = box17503_8_gram829_run0 := by decide +kernel

private def box17503_8_gram829_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram829_run0.bind (run row17503Orientation.signs 2 0x51a44381))).map Grid.toRows)
private def box17503_8_gram829_run8 : Option (Grid 11) := box17503_8_gram829_run8Rows.map Grid.ofRows
private theorem box17503_8_gram829_run8_eq : (box17503_8_gram829_run0.bind (run row17503Orientation.signs 2 0x51a44381)) = box17503_8_gram829_run8 := by decide +kernel

private theorem box17503_8_gram829_run : box17503_8_gram828_left.bind (run row17503Orientation.signs 10 0x51a443814081903153a891a851a882a584a1a381) = box17503_8_gram829_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x51a443814081903153a891a851a882a584a1a381 box17503_8_gram829_run0_eq (box17503_8_gram829_run8_eq)

private def box17503_8_gram829_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram829_run8 0 0 1 10 (160217974637284) false).map Grid.toRows)
private def box17503_8_gram829_left : Option (Grid 11) := box17503_8_gram829_leftRows.map Grid.ofRows
private theorem box17503_8_gram829_left_eq : splitChild? row17503Orientation.signs box17503_8_gram829_run8 0 0 1 10 (160217974637284) false = box17503_8_gram829_left := by decide +kernel

private def box17503_8_gram829_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram829_run8 0 0 1 10 (160217974637284) true).map Grid.toRows)
private def box17503_8_gram829_right : Option (Grid 11) := box17503_8_gram829_rightRows.map Grid.ofRows
private theorem box17503_8_gram829_right_eq : splitChild? row17503Orientation.signs box17503_8_gram829_run8 0 0 1 10 (160217974637284) true = box17503_8_gram829_right := by decide +kernel

private theorem box17503_8_gram830_run : box17503_8_gram829_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram829_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram829_left

private def box17503_8_gram830_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram829_left 0 0 1 8 (112424931593711) false).map Grid.toRows)
private def box17503_8_gram830_left : Option (Grid 11) := box17503_8_gram830_leftRows.map Grid.ofRows
private theorem box17503_8_gram830_left_eq : splitChild? row17503Orientation.signs box17503_8_gram829_left 0 0 1 8 (112424931593711) false = box17503_8_gram830_left := by decide +kernel

private def box17503_8_gram830_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram829_left 0 0 1 8 (112424931593711) true).map Grid.toRows)
private def box17503_8_gram830_right : Option (Grid 11) := box17503_8_gram830_rightRows.map Grid.ofRows
private theorem box17503_8_gram830_right_eq : splitChild? row17503Orientation.signs box17503_8_gram829_left 0 0 1 8 (112424931593711) true = box17503_8_gram830_right := by decide +kernel

private def box17503_8_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram830_left.bind (run row17503Orientation.signs 8 0x90a2905292a1a285a943954354a193814381908182a02180a250215051a850a891a484a1a981a381a0818031))).map Grid.toRows)
private def box17503_8_gram831_run0 : Option (Grid 11) := box17503_8_gram831_run0Rows.map Grid.ofRows
private theorem box17503_8_gram831_run0_eq : (box17503_8_gram830_left.bind (run row17503Orientation.signs 8 0x90a2905292a1a285a943954354a193814381908182a02180a250215051a850a891a484a1a981a381a0818031)) = box17503_8_gram831_run0 := by decide +kernel

private def box17503_8_gram831_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram831_run0.bind (run row17503Orientation.signs 8 0x90a2905292a1a285a943954354a193814381908182a02180a2502150))).map Grid.toRows)
private def box17503_8_gram831_run8 : Option (Grid 11) := box17503_8_gram831_run8Rows.map Grid.ofRows
private theorem box17503_8_gram831_run8_eq : (box17503_8_gram831_run0.bind (run row17503Orientation.signs 8 0x90a2905292a1a285a943954354a193814381908182a02180a2502150)) = box17503_8_gram831_run8 := by decide +kernel

private def box17503_8_gram831_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram831_run8.bind (run row17503Orientation.signs 6 0x90a2905292a1a285a9439543))).map Grid.toRows)
private def box17503_8_gram831_run16 : Option (Grid 11) := box17503_8_gram831_run16Rows.map Grid.ofRows
private theorem box17503_8_gram831_run16_eq : (box17503_8_gram831_run8.bind (run row17503Orientation.signs 6 0x90a2905292a1a285a9439543)) = box17503_8_gram831_run16 := by decide +kernel

private theorem box17503_8_gram831_run : box17503_8_gram830_left.bind (run row17503Orientation.signs 22 0x90a2905292a1a285a943954354a193814381908182a02180a250215051a850a891a484a1a981a381a0818031) = box17503_8_gram831_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x90a2905292a1a285a943954354a193814381908182a02180a250215051a850a891a484a1a981a381a0818031 box17503_8_gram831_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x90a2905292a1a285a943954354a193814381908182a02180a2502150 box17503_8_gram831_run8_eq (box17503_8_gram831_run16_eq))

def box17503_8_gram831 : Tree 11 := .close 22 0x90a2905292a1a285a943954354a193814381908182a02180a250215051a850a891a484a1a981a381a0818031
private theorem box17503_8_gram831_checked : box17503_8_gram831.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram830_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram831_run (by decide +kernel)

private def box17503_8_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram830_right.bind (run row17503Orientation.signs 8 0xa920a28590a2a092905292a1908182a02180213032a9a285a943954354a19381438182a0a25091a850a891a484a1a981a381a0818031))).map Grid.toRows)
private def box17503_8_gram832_run0 : Option (Grid 11) := box17503_8_gram832_run0Rows.map Grid.ofRows
private theorem box17503_8_gram832_run0_eq : (box17503_8_gram830_right.bind (run row17503Orientation.signs 8 0xa920a28590a2a092905292a1908182a02180213032a9a285a943954354a19381438182a0a25091a850a891a484a1a981a381a0818031)) = box17503_8_gram832_run0 := by decide +kernel

private def box17503_8_gram832_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram832_run0.bind (run row17503Orientation.signs 8 0xa920a28590a2a092905292a1908182a02180213032a9a285a943954354a19381438182a0a250))).map Grid.toRows)
private def box17503_8_gram832_run8 : Option (Grid 11) := box17503_8_gram832_run8Rows.map Grid.ofRows
private theorem box17503_8_gram832_run8_eq : (box17503_8_gram832_run0.bind (run row17503Orientation.signs 8 0xa920a28590a2a092905292a1908182a02180213032a9a285a943954354a19381438182a0a250)) = box17503_8_gram832_run8 := by decide +kernel

private def box17503_8_gram832_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram832_run8.bind (run row17503Orientation.signs 8 0xa920a28590a2a092905292a1908182a02180213032a9))).map Grid.toRows)
private def box17503_8_gram832_run16 : Option (Grid 11) := box17503_8_gram832_run16Rows.map Grid.ofRows
private theorem box17503_8_gram832_run16_eq : (box17503_8_gram832_run8.bind (run row17503Orientation.signs 8 0xa920a28590a2a092905292a1908182a02180213032a9)) = box17503_8_gram832_run16 := by decide +kernel

private def box17503_8_gram832_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram832_run16.bind (run row17503Orientation.signs 3 0xa920a28590a2))).map Grid.toRows)
private def box17503_8_gram832_run24 : Option (Grid 11) := box17503_8_gram832_run24Rows.map Grid.ofRows
private theorem box17503_8_gram832_run24_eq : (box17503_8_gram832_run16.bind (run row17503Orientation.signs 3 0xa920a28590a2)) = box17503_8_gram832_run24 := by decide +kernel

private theorem box17503_8_gram832_run : box17503_8_gram830_right.bind (run row17503Orientation.signs 27 0xa920a28590a2a092905292a1908182a02180213032a9a285a943954354a19381438182a0a25091a850a891a484a1a981a381a0818031) = box17503_8_gram832_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa920a28590a2a092905292a1908182a02180213032a9a285a943954354a19381438182a0a25091a850a891a484a1a981a381a0818031 box17503_8_gram832_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa920a28590a2a092905292a1908182a02180213032a9a285a943954354a19381438182a0a250 box17503_8_gram832_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa920a28590a2a092905292a1908182a02180213032a9 box17503_8_gram832_run16_eq (box17503_8_gram832_run24_eq)))

def box17503_8_gram832 : Tree 11 := .close 27 0xa920a28590a2a092905292a1908182a02180213032a9a285a943954354a19381438182a0a25091a850a891a484a1a981a381a0818031
private theorem box17503_8_gram832_checked : box17503_8_gram832.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram830_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram832_run (by decide +kernel)

def box17503_8_gram830 : Tree 11 := .split 0 0x0 1 8 (112424931593711) box17503_8_gram831 box17503_8_gram832
private theorem box17503_8_gram830_checked : box17503_8_gram830.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram829_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram830_run box17503_8_gram830_left_eq box17503_8_gram830_right_eq box17503_8_gram831_checked box17503_8_gram832_checked

private def box17503_8_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram829_right.bind (run row17503Orientation.signs 8 0x91a46052a98153a891a850a8504384a154a1a381a081a031))).map Grid.toRows)
private def box17503_8_gram833_run0 : Option (Grid 11) := box17503_8_gram833_run0Rows.map Grid.ofRows
private theorem box17503_8_gram833_run0_eq : (box17503_8_gram829_right.bind (run row17503Orientation.signs 8 0x91a46052a98153a891a850a8504384a154a1a381a081a031)) = box17503_8_gram833_run0 := by decide +kernel

private def box17503_8_gram833_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram833_run0.bind (run row17503Orientation.signs 4 0x91a46052a98153a8))).map Grid.toRows)
private def box17503_8_gram833_run8 : Option (Grid 11) := box17503_8_gram833_run8Rows.map Grid.ofRows
private theorem box17503_8_gram833_run8_eq : (box17503_8_gram833_run0.bind (run row17503Orientation.signs 4 0x91a46052a98153a8)) = box17503_8_gram833_run8 := by decide +kernel

private theorem box17503_8_gram833_run : box17503_8_gram829_right.bind (run row17503Orientation.signs 12 0x91a46052a98153a891a850a8504384a154a1a381a081a031) = box17503_8_gram833_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x91a46052a98153a891a850a8504384a154a1a381a081a031 box17503_8_gram833_run0_eq (box17503_8_gram833_run8_eq)

private def box17503_8_gram833_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram833_run8 0 0 1 8 (112424931593711) false).map Grid.toRows)
private def box17503_8_gram833_left : Option (Grid 11) := box17503_8_gram833_leftRows.map Grid.ofRows
private theorem box17503_8_gram833_left_eq : splitChild? row17503Orientation.signs box17503_8_gram833_run8 0 0 1 8 (112424931593711) false = box17503_8_gram833_left := by decide +kernel

private def box17503_8_gram833_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram833_run8 0 0 1 8 (112424931593711) true).map Grid.toRows)
private def box17503_8_gram833_right : Option (Grid 11) := box17503_8_gram833_rightRows.map Grid.ofRows
private theorem box17503_8_gram833_right_eq : splitChild? row17503Orientation.signs box17503_8_gram833_run8 0 0 1 8 (112424931593711) true = box17503_8_gram833_right := by decide +kernel

private def box17503_8_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram833_left.bind (run row17503Orientation.signs 8 0xa932a9212130321032a921a9a28591a4a9439381438182a02180a250215093a851a850a891a451a4a94384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_8_gram834_run0 : Option (Grid 11) := box17503_8_gram834_run0Rows.map Grid.ofRows
private theorem box17503_8_gram834_run0_eq : (box17503_8_gram833_left.bind (run row17503Orientation.signs 8 0xa932a9212130321032a921a9a28591a4a9439381438182a02180a250215093a851a850a891a451a4a94384a1a38193814381a0818031)) = box17503_8_gram834_run0 := by decide +kernel

private def box17503_8_gram834_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram834_run0.bind (run row17503Orientation.signs 8 0xa932a9212130321032a921a9a28591a4a9439381438182a02180a250215093a851a850a891a4))).map Grid.toRows)
private def box17503_8_gram834_run8 : Option (Grid 11) := box17503_8_gram834_run8Rows.map Grid.ofRows
private theorem box17503_8_gram834_run8_eq : (box17503_8_gram834_run0.bind (run row17503Orientation.signs 8 0xa932a9212130321032a921a9a28591a4a9439381438182a02180a250215093a851a850a891a4)) = box17503_8_gram834_run8 := by decide +kernel

private def box17503_8_gram834_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram834_run8.bind (run row17503Orientation.signs 8 0xa932a9212130321032a921a9a28591a4a94393814381))).map Grid.toRows)
private def box17503_8_gram834_run16 : Option (Grid 11) := box17503_8_gram834_run16Rows.map Grid.ofRows
private theorem box17503_8_gram834_run16_eq : (box17503_8_gram834_run8.bind (run row17503Orientation.signs 8 0xa932a9212130321032a921a9a28591a4a94393814381)) = box17503_8_gram834_run16 := by decide +kernel

private def box17503_8_gram834_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram834_run16.bind (run row17503Orientation.signs 3 0xa932a9212130))).map Grid.toRows)
private def box17503_8_gram834_run24 : Option (Grid 11) := box17503_8_gram834_run24Rows.map Grid.ofRows
private theorem box17503_8_gram834_run24_eq : (box17503_8_gram834_run16.bind (run row17503Orientation.signs 3 0xa932a9212130)) = box17503_8_gram834_run24 := by decide +kernel

private theorem box17503_8_gram834_run : box17503_8_gram833_left.bind (run row17503Orientation.signs 27 0xa932a9212130321032a921a9a28591a4a9439381438182a02180a250215093a851a850a891a451a4a94384a1a38193814381a0818031) = box17503_8_gram834_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa932a9212130321032a921a9a28591a4a9439381438182a02180a250215093a851a850a891a451a4a94384a1a38193814381a0818031 box17503_8_gram834_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa932a9212130321032a921a9a28591a4a9439381438182a02180a250215093a851a850a891a4 box17503_8_gram834_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa932a9212130321032a921a9a28591a4a94393814381 box17503_8_gram834_run16_eq (box17503_8_gram834_run24_eq)))

def box17503_8_gram834 : Tree 11 := .close 27 0xa932a9212130321032a921a9a28591a4a9439381438182a02180a250215093a851a850a891a451a4a94384a1a38193814381a0818031
private theorem box17503_8_gram834_checked : box17503_8_gram834.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram833_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram834_run (by decide +kernel)

private def box17503_8_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram833_right.bind (run row17503Orientation.signs 8 0x905250424081927172618490218082402130612032a972964296619492a3a253a9439781938143819081a25142516480215053a891a851a850a8519886a791a495a354a3718387a184a1a981a38193814381a08140818031))).map Grid.toRows)
private def box17503_8_gram835_run0 : Option (Grid 11) := box17503_8_gram835_run0Rows.map Grid.ofRows
private theorem box17503_8_gram835_run0_eq : (box17503_8_gram833_right.bind (run row17503Orientation.signs 8 0x905250424081927172618490218082402130612032a972964296619492a3a253a9439781938143819081a25142516480215053a891a851a850a8519886a791a495a354a3718387a184a1a981a38193814381a08140818031)) = box17503_8_gram835_run0 := by decide +kernel

private def box17503_8_gram835_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram835_run0.bind (run row17503Orientation.signs 8 0x905250424081927172618490218082402130612032a972964296619492a3a253a9439781938143819081a25142516480215053a891a851a850a8519886a791a495a354a3718387a1))).map Grid.toRows)
private def box17503_8_gram835_run8 : Option (Grid 11) := box17503_8_gram835_run8Rows.map Grid.ofRows
private theorem box17503_8_gram835_run8_eq : (box17503_8_gram835_run0.bind (run row17503Orientation.signs 8 0x905250424081927172618490218082402130612032a972964296619492a3a253a9439781938143819081a25142516480215053a891a851a850a8519886a791a495a354a3718387a1)) = box17503_8_gram835_run8 := by decide +kernel

private def box17503_8_gram835_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram835_run8.bind (run row17503Orientation.signs 8 0x905250424081927172618490218082402130612032a972964296619492a3a253a9439781938143819081a25142516480215053a891a851a8))).map Grid.toRows)
private def box17503_8_gram835_run16 : Option (Grid 11) := box17503_8_gram835_run16Rows.map Grid.ofRows
private theorem box17503_8_gram835_run16_eq : (box17503_8_gram835_run8.bind (run row17503Orientation.signs 8 0x905250424081927172618490218082402130612032a972964296619492a3a253a9439781938143819081a25142516480215053a891a851a8)) = box17503_8_gram835_run16 := by decide +kernel

private def box17503_8_gram835_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram835_run16.bind (run row17503Orientation.signs 8 0x905250424081927172618490218082402130612032a972964296619492a3a253a943978193814381))).map Grid.toRows)
private def box17503_8_gram835_run24 : Option (Grid 11) := box17503_8_gram835_run24Rows.map Grid.ofRows
private theorem box17503_8_gram835_run24_eq : (box17503_8_gram835_run16.bind (run row17503Orientation.signs 8 0x905250424081927172618490218082402130612032a972964296619492a3a253a943978193814381)) = box17503_8_gram835_run24 := by decide +kernel

private def box17503_8_gram835_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram835_run24.bind (run row17503Orientation.signs 8 0x905250424081927172618490218082402130612032a97296))).map Grid.toRows)
private def box17503_8_gram835_run32 : Option (Grid 11) := box17503_8_gram835_run32Rows.map Grid.ofRows
private theorem box17503_8_gram835_run32_eq : (box17503_8_gram835_run24.bind (run row17503Orientation.signs 8 0x905250424081927172618490218082402130612032a97296)) = box17503_8_gram835_run32 := by decide +kernel

private def box17503_8_gram835_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram835_run32.bind (run row17503Orientation.signs 4 0x9052504240819271))).map Grid.toRows)
private def box17503_8_gram835_run40 : Option (Grid 11) := box17503_8_gram835_run40Rows.map Grid.ofRows
private theorem box17503_8_gram835_run40_eq : (box17503_8_gram835_run32.bind (run row17503Orientation.signs 4 0x9052504240819271)) = box17503_8_gram835_run40 := by decide +kernel

private theorem box17503_8_gram835_run : box17503_8_gram833_right.bind (run row17503Orientation.signs 44 0x905250424081927172618490218082402130612032a972964296619492a3a253a9439781938143819081a25142516480215053a891a851a850a8519886a791a495a354a3718387a184a1a981a38193814381a08140818031) = box17503_8_gram835_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x905250424081927172618490218082402130612032a972964296619492a3a253a9439781938143819081a25142516480215053a891a851a850a8519886a791a495a354a3718387a184a1a981a38193814381a08140818031 box17503_8_gram835_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x905250424081927172618490218082402130612032a972964296619492a3a253a9439781938143819081a25142516480215053a891a851a850a8519886a791a495a354a3718387a1 box17503_8_gram835_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x905250424081927172618490218082402130612032a972964296619492a3a253a9439781938143819081a25142516480215053a891a851a8 box17503_8_gram835_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x905250424081927172618490218082402130612032a972964296619492a3a253a943978193814381 box17503_8_gram835_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x905250424081927172618490218082402130612032a97296 box17503_8_gram835_run32_eq (box17503_8_gram835_run40_eq)))))

def box17503_8_gram835 : Tree 11 := .close 44 0x905250424081927172618490218082402130612032a972964296619492a3a253a9439781938143819081a25142516480215053a891a851a850a8519886a791a495a354a3718387a184a1a981a38193814381a08140818031
private theorem box17503_8_gram835_checked : box17503_8_gram835.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram833_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram835_run (by decide +kernel)

def box17503_8_gram833 : Tree 11 := .split 12 0x91a46052a98153a891a850a8504384a154a1a381a081a031 1 8 (112424931593711) box17503_8_gram834 box17503_8_gram835
private theorem box17503_8_gram833_checked : box17503_8_gram833.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram829_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram833_run box17503_8_gram833_left_eq box17503_8_gram833_right_eq box17503_8_gram834_checked box17503_8_gram835_checked

def box17503_8_gram829 : Tree 11 := .split 10 0x51a443814081903153a891a851a882a584a1a381 1 10 (160217974637284) box17503_8_gram830 box17503_8_gram833
private theorem box17503_8_gram829_checked : box17503_8_gram829.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram828_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram829_run box17503_8_gram829_left_eq box17503_8_gram829_right_eq box17503_8_gram830_checked box17503_8_gram833_checked

private theorem box17503_8_gram836_run : box17503_8_gram828_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram828_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram828_right

private def box17503_8_gram836_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram828_right 0 0 1 10 (160217974637284) false).map Grid.toRows)
private def box17503_8_gram836_left : Option (Grid 11) := box17503_8_gram836_leftRows.map Grid.ofRows
private theorem box17503_8_gram836_left_eq : splitChild? row17503Orientation.signs box17503_8_gram828_right 0 0 1 10 (160217974637284) false = box17503_8_gram836_left := by decide +kernel

private def box17503_8_gram836_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram828_right 0 0 1 10 (160217974637284) true).map Grid.toRows)
private def box17503_8_gram836_right : Option (Grid 11) := box17503_8_gram836_rightRows.map Grid.ofRows
private theorem box17503_8_gram836_right_eq : splitChild? row17503Orientation.signs box17503_8_gram828_right 0 0 1 10 (160217974637284) true = box17503_8_gram836_right := by decide +kernel

private def box17503_8_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram836_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9419180a920905292a19081a941954391a221a0a28582a0a28591a4903182a054a1a981938143814081a25153a851a850a891a451a484a1a981a381a081a041))).map Grid.toRows)
private def box17503_8_gram837_run0 : Option (Grid 11) := box17503_8_gram837_run0Rows.map Grid.ofRows
private theorem box17503_8_gram837_run0_eq : (box17503_8_gram836_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9419180a920905292a19081a941954391a221a0a28582a0a28591a4903182a054a1a981938143814081a25153a851a850a891a451a484a1a981a381a081a041)) = box17503_8_gram837_run0 := by decide +kernel

private def box17503_8_gram837_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram837_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9419180a920905292a19081a941954391a221a0a28582a0a28591a4903182a054a1a981938143814081a25153a851a8))).map Grid.toRows)
private def box17503_8_gram837_run8 : Option (Grid 11) := box17503_8_gram837_run8Rows.map Grid.ofRows
private theorem box17503_8_gram837_run8_eq : (box17503_8_gram837_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9419180a920905292a19081a941954391a221a0a28582a0a28591a4903182a054a1a981938143814081a25153a851a8)) = box17503_8_gram837_run8 := by decide +kernel

private def box17503_8_gram837_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram837_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9419180a920905292a19081a941954391a221a0a28582a0a28591a4903182a0))).map Grid.toRows)
private def box17503_8_gram837_run16 : Option (Grid 11) := box17503_8_gram837_run16Rows.map Grid.ofRows
private theorem box17503_8_gram837_run16_eq : (box17503_8_gram837_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9419180a920905292a19081a941954391a221a0a28582a0a28591a4903182a0)) = box17503_8_gram837_run16 := by decide +kernel

private def box17503_8_gram837_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram837_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9419180a920905292a19081a9419543))).map Grid.toRows)
private def box17503_8_gram837_run24 : Option (Grid 11) := box17503_8_gram837_run24Rows.map Grid.ofRows
private theorem box17503_8_gram837_run24_eq : (box17503_8_gram837_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9419180a920905292a19081a9419543)) = box17503_8_gram837_run24 := by decide +kernel

private def box17503_8_gram837_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram837_run24.bind (run row17503Orientation.signs 4 0x809490a2905292a1))).map Grid.toRows)
private def box17503_8_gram837_run32 : Option (Grid 11) := box17503_8_gram837_run32Rows.map Grid.ofRows
private theorem box17503_8_gram837_run32_eq : (box17503_8_gram837_run24.bind (run row17503Orientation.signs 4 0x809490a2905292a1)) = box17503_8_gram837_run32 := by decide +kernel

private theorem box17503_8_gram837_run : box17503_8_gram836_left.bind (run row17503Orientation.signs 36 0x809490a2905292a1a9419180a920905292a19081a941954391a221a0a28582a0a28591a4903182a054a1a981938143814081a25153a851a850a891a451a484a1a981a381a081a041) = box17503_8_gram837_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x809490a2905292a1a9419180a920905292a19081a941954391a221a0a28582a0a28591a4903182a054a1a981938143814081a25153a851a850a891a451a484a1a981a381a081a041 box17503_8_gram837_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x809490a2905292a1a9419180a920905292a19081a941954391a221a0a28582a0a28591a4903182a054a1a981938143814081a25153a851a8 box17503_8_gram837_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x809490a2905292a1a9419180a920905292a19081a941954391a221a0a28582a0a28591a4903182a0 box17503_8_gram837_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x809490a2905292a1a9419180a920905292a19081a9419543 box17503_8_gram837_run24_eq (box17503_8_gram837_run32_eq))))

def box17503_8_gram837 : Tree 11 := .close 36 0x809490a2905292a1a9419180a920905292a19081a941954391a221a0a28582a0a28591a4903182a054a1a981938143814081a25153a851a850a891a451a484a1a981a381a081a041
private theorem box17503_8_gram837_checked : box17503_8_gram837.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram836_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram837_run (by decide +kernel)

private def box17503_8_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram836_right.bind (run row17503Orientation.signs 8 0x54a1903153a891a851a891a451a484a1a981a381))).map Grid.toRows)
private def box17503_8_gram838_run0 : Option (Grid 11) := box17503_8_gram838_run0Rows.map Grid.ofRows
private theorem box17503_8_gram838_run0_eq : (box17503_8_gram836_right.bind (run row17503Orientation.signs 8 0x54a1903153a891a851a891a451a484a1a981a381)) = box17503_8_gram838_run0 := by decide +kernel

private def box17503_8_gram838_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram838_run0.bind (run row17503Orientation.signs 2 0x54a19031))).map Grid.toRows)
private def box17503_8_gram838_run8 : Option (Grid 11) := box17503_8_gram838_run8Rows.map Grid.ofRows
private theorem box17503_8_gram838_run8_eq : (box17503_8_gram838_run0.bind (run row17503Orientation.signs 2 0x54a19031)) = box17503_8_gram838_run8 := by decide +kernel

private theorem box17503_8_gram838_run : box17503_8_gram836_right.bind (run row17503Orientation.signs 10 0x54a1903153a891a851a891a451a484a1a981a381) = box17503_8_gram838_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x54a1903153a891a851a891a451a484a1a981a381 box17503_8_gram838_run0_eq (box17503_8_gram838_run8_eq)

private def box17503_8_gram838_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram838_run8 0 0 1 8 (112424931593711) false).map Grid.toRows)
private def box17503_8_gram838_left : Option (Grid 11) := box17503_8_gram838_leftRows.map Grid.ofRows
private theorem box17503_8_gram838_left_eq : splitChild? row17503Orientation.signs box17503_8_gram838_run8 0 0 1 8 (112424931593711) false = box17503_8_gram838_left := by decide +kernel

private def box17503_8_gram838_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram838_run8 0 0 1 8 (112424931593711) true).map Grid.toRows)
private def box17503_8_gram838_right : Option (Grid 11) := box17503_8_gram838_rightRows.map Grid.ofRows
private theorem box17503_8_gram838_right_eq : splitChild? row17503Orientation.signs box17503_8_gram838_run8 0 0 1 8 (112424931593711) true = box17503_8_gram838_right := by decide +kernel

private def box17503_8_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram838_left.bind (run row17503Orientation.signs 8 0x90a2905292a19081213032a9a285a94395439381438182a0a25050a891a484a1a981a381a0818031))).map Grid.toRows)
private def box17503_8_gram839_run0 : Option (Grid 11) := box17503_8_gram839_run0Rows.map Grid.ofRows
private theorem box17503_8_gram839_run0_eq : (box17503_8_gram838_left.bind (run row17503Orientation.signs 8 0x90a2905292a19081213032a9a285a94395439381438182a0a25050a891a484a1a981a381a0818031)) = box17503_8_gram839_run0 := by decide +kernel

private def box17503_8_gram839_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram839_run0.bind (run row17503Orientation.signs 8 0x90a2905292a19081213032a9a285a94395439381438182a0))).map Grid.toRows)
private def box17503_8_gram839_run8 : Option (Grid 11) := box17503_8_gram839_run8Rows.map Grid.ofRows
private theorem box17503_8_gram839_run8_eq : (box17503_8_gram839_run0.bind (run row17503Orientation.signs 8 0x90a2905292a19081213032a9a285a94395439381438182a0)) = box17503_8_gram839_run8 := by decide +kernel

private def box17503_8_gram839_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram839_run8.bind (run row17503Orientation.signs 4 0x90a2905292a19081))).map Grid.toRows)
private def box17503_8_gram839_run16 : Option (Grid 11) := box17503_8_gram839_run16Rows.map Grid.ofRows
private theorem box17503_8_gram839_run16_eq : (box17503_8_gram839_run8.bind (run row17503Orientation.signs 4 0x90a2905292a19081)) = box17503_8_gram839_run16 := by decide +kernel

private theorem box17503_8_gram839_run : box17503_8_gram838_left.bind (run row17503Orientation.signs 20 0x90a2905292a19081213032a9a285a94395439381438182a0a25050a891a484a1a981a381a0818031) = box17503_8_gram839_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x90a2905292a19081213032a9a285a94395439381438182a0a25050a891a484a1a981a381a0818031 box17503_8_gram839_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x90a2905292a19081213032a9a285a94395439381438182a0 box17503_8_gram839_run8_eq (box17503_8_gram839_run16_eq))

def box17503_8_gram839 : Tree 11 := .close 20 0x90a2905292a19081213032a9a285a94395439381438182a0a25050a891a484a1a981a381a0818031
private theorem box17503_8_gram839_checked : box17503_8_gram839.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram838_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram839_run (by decide +kernel)

private def box17503_8_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram838_right.bind (run row17503Orientation.signs 8 0xa940a9204098a28590a2a092905292a1908182a02130321032a9a28591a4a9439381438182a0a250215091a851a850a891a4a943954384a1a38193814381a08140818031))).map Grid.toRows)
private def box17503_8_gram840_run0 : Option (Grid 11) := box17503_8_gram840_run0Rows.map Grid.ofRows
private theorem box17503_8_gram840_run0_eq : (box17503_8_gram838_right.bind (run row17503Orientation.signs 8 0xa940a9204098a28590a2a092905292a1908182a02130321032a9a28591a4a9439381438182a0a250215091a851a850a891a4a943954384a1a38193814381a08140818031)) = box17503_8_gram840_run0 := by decide +kernel

private def box17503_8_gram840_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram840_run0.bind (run row17503Orientation.signs 8 0xa940a9204098a28590a2a092905292a1908182a02130321032a9a28591a4a9439381438182a0a250215091a851a850a891a4a943))).map Grid.toRows)
private def box17503_8_gram840_run8 : Option (Grid 11) := box17503_8_gram840_run8Rows.map Grid.ofRows
private theorem box17503_8_gram840_run8_eq : (box17503_8_gram840_run0.bind (run row17503Orientation.signs 8 0xa940a9204098a28590a2a092905292a1908182a02130321032a9a28591a4a9439381438182a0a250215091a851a850a891a4a943)) = box17503_8_gram840_run8 := by decide +kernel

private def box17503_8_gram840_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram840_run8.bind (run row17503Orientation.signs 8 0xa940a9204098a28590a2a092905292a1908182a02130321032a9a28591a4a94393814381))).map Grid.toRows)
private def box17503_8_gram840_run16 : Option (Grid 11) := box17503_8_gram840_run16Rows.map Grid.ofRows
private theorem box17503_8_gram840_run16_eq : (box17503_8_gram840_run8.bind (run row17503Orientation.signs 8 0xa940a9204098a28590a2a092905292a1908182a02130321032a9a28591a4a94393814381)) = box17503_8_gram840_run16 := by decide +kernel

private def box17503_8_gram840_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram840_run16.bind (run row17503Orientation.signs 8 0xa940a9204098a28590a2a092905292a1908182a0))).map Grid.toRows)
private def box17503_8_gram840_run24 : Option (Grid 11) := box17503_8_gram840_run24Rows.map Grid.ofRows
private theorem box17503_8_gram840_run24_eq : (box17503_8_gram840_run16.bind (run row17503Orientation.signs 8 0xa940a9204098a28590a2a092905292a1908182a0)) = box17503_8_gram840_run24 := by decide +kernel

private def box17503_8_gram840_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram840_run24.bind (run row17503Orientation.signs 2 0xa940a920))).map Grid.toRows)
private def box17503_8_gram840_run32 : Option (Grid 11) := box17503_8_gram840_run32Rows.map Grid.ofRows
private theorem box17503_8_gram840_run32_eq : (box17503_8_gram840_run24.bind (run row17503Orientation.signs 2 0xa940a920)) = box17503_8_gram840_run32 := by decide +kernel

private theorem box17503_8_gram840_run : box17503_8_gram838_right.bind (run row17503Orientation.signs 34 0xa940a9204098a28590a2a092905292a1908182a02130321032a9a28591a4a9439381438182a0a250215091a851a850a891a4a943954384a1a38193814381a08140818031) = box17503_8_gram840_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa940a9204098a28590a2a092905292a1908182a02130321032a9a28591a4a9439381438182a0a250215091a851a850a891a4a943954384a1a38193814381a08140818031 box17503_8_gram840_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa940a9204098a28590a2a092905292a1908182a02130321032a9a28591a4a9439381438182a0a250215091a851a850a891a4a943 box17503_8_gram840_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa940a9204098a28590a2a092905292a1908182a02130321032a9a28591a4a94393814381 box17503_8_gram840_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa940a9204098a28590a2a092905292a1908182a0 box17503_8_gram840_run24_eq (box17503_8_gram840_run32_eq))))

def box17503_8_gram840 : Tree 11 := .close 34 0xa940a9204098a28590a2a092905292a1908182a02130321032a9a28591a4a9439381438182a0a250215091a851a850a891a4a943954384a1a38193814381a08140818031
private theorem box17503_8_gram840_checked : box17503_8_gram840.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram838_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram840_run (by decide +kernel)

def box17503_8_gram838 : Tree 11 := .split 10 0x54a1903153a891a851a891a451a484a1a981a381 1 8 (112424931593711) box17503_8_gram839 box17503_8_gram840
private theorem box17503_8_gram838_checked : box17503_8_gram838.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram836_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram838_run box17503_8_gram838_left_eq box17503_8_gram838_right_eq box17503_8_gram839_checked box17503_8_gram840_checked

def box17503_8_gram836 : Tree 11 := .split 0 0x0 1 10 (160217974637284) box17503_8_gram837 box17503_8_gram838
private theorem box17503_8_gram836_checked : box17503_8_gram836.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram828_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram836_run box17503_8_gram836_left_eq box17503_8_gram836_right_eq box17503_8_gram837_checked box17503_8_gram838_checked

def box17503_8_gram828 : Tree 11 := .split 2 0x93818031 8 10 (-109726581454584) box17503_8_gram829 box17503_8_gram836
private theorem box17503_8_gram828_checked : box17503_8_gram828.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram827_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram828_run box17503_8_gram828_left_eq box17503_8_gram828_right_eq box17503_8_gram829_checked box17503_8_gram836_checked

private def box17503_8_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram827_right.bind (run row17503Orientation.signs 8 0x51a4a371903191a8718387a193814381a0818031))).map Grid.toRows)
private def box17503_8_gram841_run0 : Option (Grid 11) := box17503_8_gram841_run0Rows.map Grid.ofRows
private theorem box17503_8_gram841_run0_eq : (box17503_8_gram827_right.bind (run row17503Orientation.signs 8 0x51a4a371903191a8718387a193814381a0818031)) = box17503_8_gram841_run0 := by decide +kernel

private def box17503_8_gram841_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram841_run0.bind (run row17503Orientation.signs 2 0x51a4a371))).map Grid.toRows)
private def box17503_8_gram841_run8 : Option (Grid 11) := box17503_8_gram841_run8Rows.map Grid.ofRows
private theorem box17503_8_gram841_run8_eq : (box17503_8_gram841_run0.bind (run row17503Orientation.signs 2 0x51a4a371)) = box17503_8_gram841_run8 := by decide +kernel

private theorem box17503_8_gram841_run : box17503_8_gram827_right.bind (run row17503Orientation.signs 10 0x51a4a371903191a8718387a193814381a0818031) = box17503_8_gram841_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x51a4a371903191a8718387a193814381a0818031 box17503_8_gram841_run0_eq (box17503_8_gram841_run8_eq)

private def box17503_8_gram841_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram841_run8 0 0 8 10 (-109726581454584) false).map Grid.toRows)
private def box17503_8_gram841_left : Option (Grid 11) := box17503_8_gram841_leftRows.map Grid.ofRows
private theorem box17503_8_gram841_left_eq : splitChild? row17503Orientation.signs box17503_8_gram841_run8 0 0 8 10 (-109726581454584) false = box17503_8_gram841_left := by decide +kernel

private def box17503_8_gram841_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram841_run8 0 0 8 10 (-109726581454584) true).map Grid.toRows)
private def box17503_8_gram841_right : Option (Grid 11) := box17503_8_gram841_rightRows.map Grid.ofRows
private theorem box17503_8_gram841_right_eq : splitChild? row17503Orientation.signs box17503_8_gram841_run8 0 0 8 10 (-109726581454584) true = box17503_8_gram841_right := by decide +kernel

private def box17503_8_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram841_left.bind (run row17503Orientation.signs 8 0x605250a891a495a39381a371a941503175a853a891a851a8a28591a4718387a1a981a081))).map Grid.toRows)
private def box17503_8_gram842_run0 : Option (Grid 11) := box17503_8_gram842_run0Rows.map Grid.ofRows
private theorem box17503_8_gram842_run0_eq : (box17503_8_gram841_left.bind (run row17503Orientation.signs 8 0x605250a891a495a39381a371a941503175a853a891a851a8a28591a4718387a1a981a081)) = box17503_8_gram842_run0 := by decide +kernel

private def box17503_8_gram842_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram842_run0.bind (run row17503Orientation.signs 8 0x605250a891a495a39381a371a941503175a853a8))).map Grid.toRows)
private def box17503_8_gram842_run8 : Option (Grid 11) := box17503_8_gram842_run8Rows.map Grid.ofRows
private theorem box17503_8_gram842_run8_eq : (box17503_8_gram842_run0.bind (run row17503Orientation.signs 8 0x605250a891a495a39381a371a941503175a853a8)) = box17503_8_gram842_run8 := by decide +kernel

private def box17503_8_gram842_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram842_run8.bind (run row17503Orientation.signs 2 0x605250a8))).map Grid.toRows)
private def box17503_8_gram842_run16 : Option (Grid 11) := box17503_8_gram842_run16Rows.map Grid.ofRows
private theorem box17503_8_gram842_run16_eq : (box17503_8_gram842_run8.bind (run row17503Orientation.signs 2 0x605250a8)) = box17503_8_gram842_run16 := by decide +kernel

private theorem box17503_8_gram842_run : box17503_8_gram841_left.bind (run row17503Orientation.signs 18 0x605250a891a495a39381a371a941503175a853a891a851a8a28591a4718387a1a981a081) = box17503_8_gram842_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x605250a891a495a39381a371a941503175a853a891a851a8a28591a4718387a1a981a081 box17503_8_gram842_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x605250a891a495a39381a371a941503175a853a8 box17503_8_gram842_run8_eq (box17503_8_gram842_run16_eq))

private def box17503_8_gram842_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram842_run16 0 0 1 10 (160217974637284) false).map Grid.toRows)
private def box17503_8_gram842_left : Option (Grid 11) := box17503_8_gram842_leftRows.map Grid.ofRows
private theorem box17503_8_gram842_left_eq : splitChild? row17503Orientation.signs box17503_8_gram842_run16 0 0 1 10 (160217974637284) false = box17503_8_gram842_left := by decide +kernel

private def box17503_8_gram842_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram842_run16 0 0 1 10 (160217974637284) true).map Grid.toRows)
private def box17503_8_gram842_right : Option (Grid 11) := box17503_8_gram842_rightRows.map Grid.ofRows
private theorem box17503_8_gram842_right_eq : splitChild? row17503Orientation.signs box17503_8_gram842_run16 0 0 1 10 (160217974637284) true = box17503_8_gram842_right := by decide +kernel

private def box17503_8_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram842_left.bind (run row17503Orientation.signs 7 0x91a4619464a995a853a8a371a941))).map Grid.toRows)
private def box17503_8_gram843_run0 : Option (Grid 11) := box17503_8_gram843_run0Rows.map Grid.ofRows
private theorem box17503_8_gram843_run0_eq : (box17503_8_gram842_left.bind (run row17503Orientation.signs 7 0x91a4619464a995a853a8a371a941)) = box17503_8_gram843_run0 := by decide +kernel

private theorem box17503_8_gram843_run : box17503_8_gram842_left.bind (run row17503Orientation.signs 7 0x91a4619464a995a853a8a371a941) = box17503_8_gram843_run0 :=
  box17503_8_gram843_run0_eq

private def box17503_8_gram843_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram843_run0 0 0 1 8 (136899671002453) false).map Grid.toRows)
private def box17503_8_gram843_left : Option (Grid 11) := box17503_8_gram843_leftRows.map Grid.ofRows
private theorem box17503_8_gram843_left_eq : splitChild? row17503Orientation.signs box17503_8_gram843_run0 0 0 1 8 (136899671002453) false = box17503_8_gram843_left := by decide +kernel

private def box17503_8_gram843_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram843_run0 0 0 1 8 (136899671002453) true).map Grid.toRows)
private def box17503_8_gram843_right : Option (Grid 11) := box17503_8_gram843_rightRows.map Grid.ofRows
private theorem box17503_8_gram843_right_eq : splitChild? row17503Orientation.signs box17503_8_gram843_run0 0 0 1 8 (136899671002453) true = box17503_8_gram843_right := by decide +kernel

private def box17503_8_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram843_left.bind (run row17503Orientation.signs 8 0x5120509821769076619460846152605297a186716571725164802150612095a891a46194a9435043605297819381438140818671849064802150612050439052605275a154a192a1438140818671a25170318490215090a850a851987183708387a184a1a081908140818031))).map Grid.toRows)
private def box17503_8_gram844_run0 : Option (Grid 11) := box17503_8_gram844_run0Rows.map Grid.ofRows
private theorem box17503_8_gram844_run0_eq : (box17503_8_gram843_left.bind (run row17503Orientation.signs 8 0x5120509821769076619460846152605297a186716571725164802150612095a891a46194a9435043605297819381438140818671849064802150612050439052605275a154a192a1438140818671a25170318490215090a850a851987183708387a184a1a081908140818031)) = box17503_8_gram844_run0 := by decide +kernel

private def box17503_8_gram844_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram844_run0.bind (run row17503Orientation.signs 8 0x5120509821769076619460846152605297a186716571725164802150612095a891a46194a9435043605297819381438140818671849064802150612050439052605275a154a192a1438140818671a25170318490215090a850a85198))).map Grid.toRows)
private def box17503_8_gram844_run8 : Option (Grid 11) := box17503_8_gram844_run8Rows.map Grid.ofRows
private theorem box17503_8_gram844_run8_eq : (box17503_8_gram844_run0.bind (run row17503Orientation.signs 8 0x5120509821769076619460846152605297a186716571725164802150612095a891a46194a9435043605297819381438140818671849064802150612050439052605275a154a192a1438140818671a25170318490215090a850a85198)) = box17503_8_gram844_run8 := by decide +kernel

private def box17503_8_gram844_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram844_run8.bind (run row17503Orientation.signs 8 0x5120509821769076619460846152605297a186716571725164802150612095a891a46194a9435043605297819381438140818671849064802150612050439052605275a154a192a143814081))).map Grid.toRows)
private def box17503_8_gram844_run16 : Option (Grid 11) := box17503_8_gram844_run16Rows.map Grid.ofRows
private theorem box17503_8_gram844_run16_eq : (box17503_8_gram844_run8.bind (run row17503Orientation.signs 8 0x5120509821769076619460846152605297a186716571725164802150612095a891a46194a9435043605297819381438140818671849064802150612050439052605275a154a192a143814081)) = box17503_8_gram844_run16 := by decide +kernel

private def box17503_8_gram844_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram844_run16.bind (run row17503Orientation.signs 8 0x5120509821769076619460846152605297a186716571725164802150612095a891a46194a94350436052978193814381408186718490648021506120))).map Grid.toRows)
private def box17503_8_gram844_run24 : Option (Grid 11) := box17503_8_gram844_run24Rows.map Grid.ofRows
private theorem box17503_8_gram844_run24_eq : (box17503_8_gram844_run16.bind (run row17503Orientation.signs 8 0x5120509821769076619460846152605297a186716571725164802150612095a891a46194a94350436052978193814381408186718490648021506120)) = box17503_8_gram844_run24 := by decide +kernel

private def box17503_8_gram844_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram844_run24.bind (run row17503Orientation.signs 8 0x5120509821769076619460846152605297a186716571725164802150612095a891a46194a943504360529781))).map Grid.toRows)
private def box17503_8_gram844_run32 : Option (Grid 11) := box17503_8_gram844_run32Rows.map Grid.ofRows
private theorem box17503_8_gram844_run32_eq : (box17503_8_gram844_run24.bind (run row17503Orientation.signs 8 0x5120509821769076619460846152605297a186716571725164802150612095a891a46194a943504360529781)) = box17503_8_gram844_run32 := by decide +kernel

private def box17503_8_gram844_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram844_run32.bind (run row17503Orientation.signs 8 0x5120509821769076619460846152605297a186716571725164802150))).map Grid.toRows)
private def box17503_8_gram844_run40 : Option (Grid 11) := box17503_8_gram844_run40Rows.map Grid.ofRows
private theorem box17503_8_gram844_run40_eq : (box17503_8_gram844_run32.bind (run row17503Orientation.signs 8 0x5120509821769076619460846152605297a186716571725164802150)) = box17503_8_gram844_run40 := by decide +kernel

private def box17503_8_gram844_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram844_run40.bind (run row17503Orientation.signs 6 0x512050982176907661946084))).map Grid.toRows)
private def box17503_8_gram844_run48 : Option (Grid 11) := box17503_8_gram844_run48Rows.map Grid.ofRows
private theorem box17503_8_gram844_run48_eq : (box17503_8_gram844_run40.bind (run row17503Orientation.signs 6 0x512050982176907661946084)) = box17503_8_gram844_run48 := by decide +kernel

private theorem box17503_8_gram844_run : box17503_8_gram843_left.bind (run row17503Orientation.signs 54 0x5120509821769076619460846152605297a186716571725164802150612095a891a46194a9435043605297819381438140818671849064802150612050439052605275a154a192a1438140818671a25170318490215090a850a851987183708387a184a1a081908140818031) = box17503_8_gram844_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x5120509821769076619460846152605297a186716571725164802150612095a891a46194a9435043605297819381438140818671849064802150612050439052605275a154a192a1438140818671a25170318490215090a850a851987183708387a184a1a081908140818031 box17503_8_gram844_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x5120509821769076619460846152605297a186716571725164802150612095a891a46194a9435043605297819381438140818671849064802150612050439052605275a154a192a1438140818671a25170318490215090a850a85198 box17503_8_gram844_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x5120509821769076619460846152605297a186716571725164802150612095a891a46194a9435043605297819381438140818671849064802150612050439052605275a154a192a143814081 box17503_8_gram844_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x5120509821769076619460846152605297a186716571725164802150612095a891a46194a94350436052978193814381408186718490648021506120 box17503_8_gram844_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x5120509821769076619460846152605297a186716571725164802150612095a891a46194a943504360529781 box17503_8_gram844_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x5120509821769076619460846152605297a186716571725164802150 box17503_8_gram844_run40_eq (box17503_8_gram844_run48_eq))))))

def box17503_8_gram844 : Tree 11 := .close 54 0x5120509821769076619460846152605297a186716571725164802150612095a891a46194a9435043605297819381438140818671849064802150612050439052605275a154a192a1438140818671a25170318490215090a850a851987183708387a184a1a081908140818031
private theorem box17503_8_gram844_checked : box17503_8_gram844.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram843_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram844_run (by decide +kernel)

private def box17503_8_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram843_right.bind (run row17503Orientation.signs 8 0x729197817261725121306120321032a991a46194a253605275a19381a251a941215064a953a891a851a850a85198718387a1a981a381a0818031))).map Grid.toRows)
private def box17503_8_gram845_run0 : Option (Grid 11) := box17503_8_gram845_run0Rows.map Grid.ofRows
private theorem box17503_8_gram845_run0_eq : (box17503_8_gram843_right.bind (run row17503Orientation.signs 8 0x729197817261725121306120321032a991a46194a253605275a19381a251a941215064a953a891a851a850a85198718387a1a981a381a0818031)) = box17503_8_gram845_run0 := by decide +kernel

private def box17503_8_gram845_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram845_run0.bind (run row17503Orientation.signs 8 0x729197817261725121306120321032a991a46194a253605275a19381a251a941215064a953a891a851a8))).map Grid.toRows)
private def box17503_8_gram845_run8 : Option (Grid 11) := box17503_8_gram845_run8Rows.map Grid.ofRows
private theorem box17503_8_gram845_run8_eq : (box17503_8_gram845_run0.bind (run row17503Orientation.signs 8 0x729197817261725121306120321032a991a46194a253605275a19381a251a941215064a953a891a851a8)) = box17503_8_gram845_run8 := by decide +kernel

private def box17503_8_gram845_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram845_run8.bind (run row17503Orientation.signs 8 0x729197817261725121306120321032a991a46194a253605275a1))).map Grid.toRows)
private def box17503_8_gram845_run16 : Option (Grid 11) := box17503_8_gram845_run16Rows.map Grid.ofRows
private theorem box17503_8_gram845_run16_eq : (box17503_8_gram845_run8.bind (run row17503Orientation.signs 8 0x729197817261725121306120321032a991a46194a253605275a1)) = box17503_8_gram845_run16 := by decide +kernel

private def box17503_8_gram845_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram845_run16.bind (run row17503Orientation.signs 5 0x72919781726172512130))).map Grid.toRows)
private def box17503_8_gram845_run24 : Option (Grid 11) := box17503_8_gram845_run24Rows.map Grid.ofRows
private theorem box17503_8_gram845_run24_eq : (box17503_8_gram845_run16.bind (run row17503Orientation.signs 5 0x72919781726172512130)) = box17503_8_gram845_run24 := by decide +kernel

private theorem box17503_8_gram845_run : box17503_8_gram843_right.bind (run row17503Orientation.signs 29 0x729197817261725121306120321032a991a46194a253605275a19381a251a941215064a953a891a851a850a85198718387a1a981a381a0818031) = box17503_8_gram845_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x729197817261725121306120321032a991a46194a253605275a19381a251a941215064a953a891a851a850a85198718387a1a981a381a0818031 box17503_8_gram845_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x729197817261725121306120321032a991a46194a253605275a19381a251a941215064a953a891a851a8 box17503_8_gram845_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x729197817261725121306120321032a991a46194a253605275a1 box17503_8_gram845_run16_eq (box17503_8_gram845_run24_eq)))

def box17503_8_gram845 : Tree 11 := .close 29 0x729197817261725121306120321032a991a46194a253605275a19381a251a941215064a953a891a851a850a85198718387a1a981a381a0818031
private theorem box17503_8_gram845_checked : box17503_8_gram845.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram843_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram845_run (by decide +kernel)

def box17503_8_gram843 : Tree 11 := .split 7 0x91a4619464a995a853a8a371a941 1 8 (136899671002453) box17503_8_gram844 box17503_8_gram845
private theorem box17503_8_gram843_checked : box17503_8_gram843.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram842_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram843_run box17503_8_gram843_left_eq box17503_8_gram843_right_eq box17503_8_gram844_checked box17503_8_gram845_checked

private def box17503_8_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram842_right.bind (run row17503Orientation.signs 8 0x9062605265719271903121306120321093a8329591a46194608495a392a36052849197819381a3717251a9416480215075a853a891a851a850a8519886a791a4718387a184a140a1a981a081a371a031))).map Grid.toRows)
private def box17503_8_gram846_run0 : Option (Grid 11) := box17503_8_gram846_run0Rows.map Grid.ofRows
private theorem box17503_8_gram846_run0_eq : (box17503_8_gram842_right.bind (run row17503Orientation.signs 8 0x9062605265719271903121306120321093a8329591a46194608495a392a36052849197819381a3717251a9416480215075a853a891a851a850a8519886a791a4718387a184a140a1a981a081a371a031)) = box17503_8_gram846_run0 := by decide +kernel

private def box17503_8_gram846_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram846_run0.bind (run row17503Orientation.signs 8 0x9062605265719271903121306120321093a8329591a46194608495a392a36052849197819381a3717251a9416480215075a853a891a851a850a8519886a791a4))).map Grid.toRows)
private def box17503_8_gram846_run8 : Option (Grid 11) := box17503_8_gram846_run8Rows.map Grid.ofRows
private theorem box17503_8_gram846_run8_eq : (box17503_8_gram846_run0.bind (run row17503Orientation.signs 8 0x9062605265719271903121306120321093a8329591a46194608495a392a36052849197819381a3717251a9416480215075a853a891a851a850a8519886a791a4)) = box17503_8_gram846_run8 := by decide +kernel

private def box17503_8_gram846_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram846_run8.bind (run row17503Orientation.signs 8 0x9062605265719271903121306120321093a8329591a46194608495a392a36052849197819381a3717251a94164802150))).map Grid.toRows)
private def box17503_8_gram846_run16 : Option (Grid 11) := box17503_8_gram846_run16Rows.map Grid.ofRows
private theorem box17503_8_gram846_run16_eq : (box17503_8_gram846_run8.bind (run row17503Orientation.signs 8 0x9062605265719271903121306120321093a8329591a46194608495a392a36052849197819381a3717251a94164802150)) = box17503_8_gram846_run16 := by decide +kernel

private def box17503_8_gram846_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram846_run16.bind (run row17503Orientation.signs 8 0x9062605265719271903121306120321093a8329591a46194608495a392a36052))).map Grid.toRows)
private def box17503_8_gram846_run24 : Option (Grid 11) := box17503_8_gram846_run24Rows.map Grid.ofRows
private theorem box17503_8_gram846_run24_eq : (box17503_8_gram846_run16.bind (run row17503Orientation.signs 8 0x9062605265719271903121306120321093a8329591a46194608495a392a36052)) = box17503_8_gram846_run24 := by decide +kernel

private def box17503_8_gram846_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram846_run24.bind (run row17503Orientation.signs 8 0x90626052657192719031213061203210))).map Grid.toRows)
private def box17503_8_gram846_run32 : Option (Grid 11) := box17503_8_gram846_run32Rows.map Grid.ofRows
private theorem box17503_8_gram846_run32_eq : (box17503_8_gram846_run24.bind (run row17503Orientation.signs 8 0x90626052657192719031213061203210)) = box17503_8_gram846_run32 := by decide +kernel

private theorem box17503_8_gram846_run : box17503_8_gram842_right.bind (run row17503Orientation.signs 40 0x9062605265719271903121306120321093a8329591a46194608495a392a36052849197819381a3717251a9416480215075a853a891a851a850a8519886a791a4718387a184a140a1a981a081a371a031) = box17503_8_gram846_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x9062605265719271903121306120321093a8329591a46194608495a392a36052849197819381a3717251a9416480215075a853a891a851a850a8519886a791a4718387a184a140a1a981a081a371a031 box17503_8_gram846_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x9062605265719271903121306120321093a8329591a46194608495a392a36052849197819381a3717251a9416480215075a853a891a851a850a8519886a791a4 box17503_8_gram846_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x9062605265719271903121306120321093a8329591a46194608495a392a36052849197819381a3717251a94164802150 box17503_8_gram846_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x9062605265719271903121306120321093a8329591a46194608495a392a36052 box17503_8_gram846_run24_eq (box17503_8_gram846_run32_eq))))

def box17503_8_gram846 : Tree 11 := .close 40 0x9062605265719271903121306120321093a8329591a46194608495a392a36052849197819381a3717251a9416480215075a853a891a851a850a8519886a791a4718387a184a140a1a981a081a371a031
private theorem box17503_8_gram846_checked : box17503_8_gram846.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram842_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram846_run (by decide +kernel)

def box17503_8_gram842 : Tree 11 := .split 18 0x605250a891a495a39381a371a941503175a853a891a851a8a28591a4718387a1a981a081 1 10 (160217974637284) box17503_8_gram843 box17503_8_gram846
private theorem box17503_8_gram842_checked : box17503_8_gram842.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram841_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram842_run box17503_8_gram842_left_eq box17503_8_gram842_right_eq box17503_8_gram843_checked box17503_8_gram846_checked

private def box17503_8_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram841_right.bind (run row17503Orientation.signs 6 0x91a451a454a1a94153a851a8))).map Grid.toRows)
private def box17503_8_gram847_run0 : Option (Grid 11) := box17503_8_gram847_run0Rows.map Grid.ofRows
private theorem box17503_8_gram847_run0_eq : (box17503_8_gram841_right.bind (run row17503Orientation.signs 6 0x91a451a454a1a94153a851a8)) = box17503_8_gram847_run0 := by decide +kernel

private theorem box17503_8_gram847_run : box17503_8_gram841_right.bind (run row17503Orientation.signs 6 0x91a451a454a1a94153a851a8) = box17503_8_gram847_run0 :=
  box17503_8_gram847_run0_eq

private def box17503_8_gram847_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram847_run0 0 0 1 10 (160217974637284) false).map Grid.toRows)
private def box17503_8_gram847_left : Option (Grid 11) := box17503_8_gram847_leftRows.map Grid.ofRows
private theorem box17503_8_gram847_left_eq : splitChild? row17503Orientation.signs box17503_8_gram847_run0 0 0 1 10 (160217974637284) false = box17503_8_gram847_left := by decide +kernel

private def box17503_8_gram847_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram847_run0 0 0 1 10 (160217974637284) true).map Grid.toRows)
private def box17503_8_gram847_right : Option (Grid 11) := box17503_8_gram847_rightRows.map Grid.ofRows
private theorem box17503_8_gram847_right_eq : splitChild? row17503Orientation.signs box17503_8_gram847_run0 0 0 1 10 (160217974637284) true = box17503_8_gram847_right := by decide +kernel

private def box17503_8_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram847_left.bind (run row17503Orientation.signs 3 0x504354a140a1))).map Grid.toRows)
private def box17503_8_gram848_run0 : Option (Grid 11) := box17503_8_gram848_run0Rows.map Grid.ofRows
private theorem box17503_8_gram848_run0_eq : (box17503_8_gram847_left.bind (run row17503Orientation.signs 3 0x504354a140a1)) = box17503_8_gram848_run0 := by decide +kernel

private theorem box17503_8_gram848_run : box17503_8_gram847_left.bind (run row17503Orientation.signs 3 0x504354a140a1) = box17503_8_gram848_run0 :=
  box17503_8_gram848_run0_eq

private def box17503_8_gram848_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram848_run0 0 0 1 8 (136899671002453) false).map Grid.toRows)
private def box17503_8_gram848_left : Option (Grid 11) := box17503_8_gram848_leftRows.map Grid.ofRows
private theorem box17503_8_gram848_left_eq : splitChild? row17503Orientation.signs box17503_8_gram848_run0 0 0 1 8 (136899671002453) false = box17503_8_gram848_left := by decide +kernel

private def box17503_8_gram848_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram848_run0 0 0 1 8 (136899671002453) true).map Grid.toRows)
private def box17503_8_gram848_right : Option (Grid 11) := box17503_8_gram848_rightRows.map Grid.ofRows
private theorem box17503_8_gram848_right_eq : splitChild? row17503Orientation.signs box17503_8_gram848_run0 0 0 1 8 (136899671002453) true = box17503_8_gram848_right := by decide +kernel

private def box17503_8_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram848_left.bind (run row17503Orientation.signs 8 0x321032a921a991a49381a94191802130321032a921a9a28591a4a943905292a19381908182a021a095a8a28591a4a94395439381438182a0a25050a891a484a1a981a381a0818031))).map Grid.toRows)
private def box17503_8_gram849_run0 : Option (Grid 11) := box17503_8_gram849_run0Rows.map Grid.ofRows
private theorem box17503_8_gram849_run0_eq : (box17503_8_gram848_left.bind (run row17503Orientation.signs 8 0x321032a921a991a49381a94191802130321032a921a9a28591a4a943905292a19381908182a021a095a8a28591a4a94395439381438182a0a25050a891a484a1a981a381a0818031)) = box17503_8_gram849_run0 := by decide +kernel

private def box17503_8_gram849_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram849_run0.bind (run row17503Orientation.signs 8 0x321032a921a991a49381a94191802130321032a921a9a28591a4a943905292a19381908182a021a095a8a28591a4a94395439381438182a0))).map Grid.toRows)
private def box17503_8_gram849_run8 : Option (Grid 11) := box17503_8_gram849_run8Rows.map Grid.ofRows
private theorem box17503_8_gram849_run8_eq : (box17503_8_gram849_run0.bind (run row17503Orientation.signs 8 0x321032a921a991a49381a94191802130321032a921a9a28591a4a943905292a19381908182a021a095a8a28591a4a94395439381438182a0)) = box17503_8_gram849_run8 := by decide +kernel

private def box17503_8_gram849_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram849_run8.bind (run row17503Orientation.signs 8 0x321032a921a991a49381a94191802130321032a921a9a28591a4a943905292a19381908182a021a0))).map Grid.toRows)
private def box17503_8_gram849_run16 : Option (Grid 11) := box17503_8_gram849_run16Rows.map Grid.ofRows
private theorem box17503_8_gram849_run16_eq : (box17503_8_gram849_run8.bind (run row17503Orientation.signs 8 0x321032a921a991a49381a94191802130321032a921a9a28591a4a943905292a19381908182a021a0)) = box17503_8_gram849_run16 := by decide +kernel

private def box17503_8_gram849_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram849_run16.bind (run row17503Orientation.signs 8 0x321032a921a991a49381a94191802130321032a921a9a285))).map Grid.toRows)
private def box17503_8_gram849_run24 : Option (Grid 11) := box17503_8_gram849_run24Rows.map Grid.ofRows
private theorem box17503_8_gram849_run24_eq : (box17503_8_gram849_run16.bind (run row17503Orientation.signs 8 0x321032a921a991a49381a94191802130321032a921a9a285)) = box17503_8_gram849_run24 := by decide +kernel

private def box17503_8_gram849_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram849_run24.bind (run row17503Orientation.signs 4 0x321032a921a991a4))).map Grid.toRows)
private def box17503_8_gram849_run32 : Option (Grid 11) := box17503_8_gram849_run32Rows.map Grid.ofRows
private theorem box17503_8_gram849_run32_eq : (box17503_8_gram849_run24.bind (run row17503Orientation.signs 4 0x321032a921a991a4)) = box17503_8_gram849_run32 := by decide +kernel

private theorem box17503_8_gram849_run : box17503_8_gram848_left.bind (run row17503Orientation.signs 36 0x321032a921a991a49381a94191802130321032a921a9a28591a4a943905292a19381908182a021a095a8a28591a4a94395439381438182a0a25050a891a484a1a981a381a0818031) = box17503_8_gram849_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x321032a921a991a49381a94191802130321032a921a9a28591a4a943905292a19381908182a021a095a8a28591a4a94395439381438182a0a25050a891a484a1a981a381a0818031 box17503_8_gram849_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x321032a921a991a49381a94191802130321032a921a9a28591a4a943905292a19381908182a021a095a8a28591a4a94395439381438182a0 box17503_8_gram849_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x321032a921a991a49381a94191802130321032a921a9a28591a4a943905292a19381908182a021a0 box17503_8_gram849_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a921a991a49381a94191802130321032a921a9a285 box17503_8_gram849_run24_eq (box17503_8_gram849_run32_eq))))

def box17503_8_gram849 : Tree 11 := .close 36 0x321032a921a991a49381a94191802130321032a921a9a28591a4a943905292a19381908182a021a095a8a28591a4a94395439381438182a0a25050a891a484a1a981a381a0818031
private theorem box17503_8_gram849_checked : box17503_8_gram849.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram848_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram849_run (by decide +kernel)

private def box17503_8_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram848_right.bind (run row17503Orientation.signs 8 0x31202176329561946152938165717251648091802130612095a85198329591a461949052605275a193818671a94191802150321064a995a8519891a46194905292a1a9419180215064a995a8519891a4905292a1a251a9419180215095a8519891a4a943905292a1938143819081a251215095a853a851988491a371a94195a891a851a850a891a495a3718387a184a1a981a3819381a0818031))).map Grid.toRows)
private def box17503_8_gram850_run0 : Option (Grid 11) := box17503_8_gram850_run0Rows.map Grid.ofRows
private theorem box17503_8_gram850_run0_eq : (box17503_8_gram848_right.bind (run row17503Orientation.signs 8 0x31202176329561946152938165717251648091802130612095a85198329591a461949052605275a193818671a94191802150321064a995a8519891a46194905292a1a9419180215064a995a8519891a4905292a1a251a9419180215095a8519891a4a943905292a1938143819081a251215095a853a851988491a371a94195a891a851a850a891a495a3718387a184a1a981a3819381a0818031)) = box17503_8_gram850_run0 := by decide +kernel

private def box17503_8_gram850_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram850_run0.bind (run row17503Orientation.signs 8 0x31202176329561946152938165717251648091802130612095a85198329591a461949052605275a193818671a94191802150321064a995a8519891a46194905292a1a9419180215064a995a8519891a4905292a1a251a9419180215095a8519891a4a943905292a1938143819081a251215095a853a851988491a371a94195a891a851a850a891a495a3))).map Grid.toRows)
private def box17503_8_gram850_run8 : Option (Grid 11) := box17503_8_gram850_run8Rows.map Grid.ofRows
private theorem box17503_8_gram850_run8_eq : (box17503_8_gram850_run0.bind (run row17503Orientation.signs 8 0x31202176329561946152938165717251648091802130612095a85198329591a461949052605275a193818671a94191802150321064a995a8519891a46194905292a1a9419180215064a995a8519891a4905292a1a251a9419180215095a8519891a4a943905292a1938143819081a251215095a853a851988491a371a94195a891a851a850a891a495a3)) = box17503_8_gram850_run8 := by decide +kernel

private def box17503_8_gram850_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram850_run8.bind (run row17503Orientation.signs 8 0x31202176329561946152938165717251648091802130612095a85198329591a461949052605275a193818671a94191802150321064a995a8519891a46194905292a1a9419180215064a995a8519891a4905292a1a251a9419180215095a8519891a4a943905292a1938143819081a251215095a853a851988491))).map Grid.toRows)
private def box17503_8_gram850_run16 : Option (Grid 11) := box17503_8_gram850_run16Rows.map Grid.ofRows
private theorem box17503_8_gram850_run16_eq : (box17503_8_gram850_run8.bind (run row17503Orientation.signs 8 0x31202176329561946152938165717251648091802130612095a85198329591a461949052605275a193818671a94191802150321064a995a8519891a46194905292a1a9419180215064a995a8519891a4905292a1a251a9419180215095a8519891a4a943905292a1938143819081a251215095a853a851988491)) = box17503_8_gram850_run16 := by decide +kernel

private def box17503_8_gram850_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram850_run16.bind (run row17503Orientation.signs 8 0x31202176329561946152938165717251648091802130612095a85198329591a461949052605275a193818671a94191802150321064a995a8519891a46194905292a1a9419180215064a995a8519891a4905292a1a251a9419180215095a8519891a4a943905292a19381))).map Grid.toRows)
private def box17503_8_gram850_run24 : Option (Grid 11) := box17503_8_gram850_run24Rows.map Grid.ofRows
private theorem box17503_8_gram850_run24_eq : (box17503_8_gram850_run16.bind (run row17503Orientation.signs 8 0x31202176329561946152938165717251648091802130612095a85198329591a461949052605275a193818671a94191802150321064a995a8519891a46194905292a1a9419180215064a995a8519891a4905292a1a251a9419180215095a8519891a4a943905292a19381)) = box17503_8_gram850_run24 := by decide +kernel

private def box17503_8_gram850_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram850_run24.bind (run row17503Orientation.signs 8 0x31202176329561946152938165717251648091802130612095a85198329591a461949052605275a193818671a94191802150321064a995a8519891a46194905292a1a9419180215064a995a8519891a4905292a1a251a9419180))).map Grid.toRows)
private def box17503_8_gram850_run32 : Option (Grid 11) := box17503_8_gram850_run32Rows.map Grid.ofRows
private theorem box17503_8_gram850_run32_eq : (box17503_8_gram850_run24.bind (run row17503Orientation.signs 8 0x31202176329561946152938165717251648091802130612095a85198329591a461949052605275a193818671a94191802150321064a995a8519891a46194905292a1a9419180215064a995a8519891a4905292a1a251a9419180)) = box17503_8_gram850_run32 := by decide +kernel

private def box17503_8_gram850_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram850_run32.bind (run row17503Orientation.signs 8 0x31202176329561946152938165717251648091802130612095a85198329591a461949052605275a193818671a94191802150321064a995a8519891a46194905292a1a9419180215064a9))).map Grid.toRows)
private def box17503_8_gram850_run40 : Option (Grid 11) := box17503_8_gram850_run40Rows.map Grid.ofRows
private theorem box17503_8_gram850_run40_eq : (box17503_8_gram850_run32.bind (run row17503Orientation.signs 8 0x31202176329561946152938165717251648091802130612095a85198329591a461949052605275a193818671a94191802150321064a995a8519891a46194905292a1a9419180215064a9)) = box17503_8_gram850_run40 := by decide +kernel

private def box17503_8_gram850_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram850_run40.bind (run row17503Orientation.signs 8 0x31202176329561946152938165717251648091802130612095a85198329591a461949052605275a193818671a94191802150321064a995a85198))).map Grid.toRows)
private def box17503_8_gram850_run48 : Option (Grid 11) := box17503_8_gram850_run48Rows.map Grid.ofRows
private theorem box17503_8_gram850_run48_eq : (box17503_8_gram850_run40.bind (run row17503Orientation.signs 8 0x31202176329561946152938165717251648091802130612095a85198329591a461949052605275a193818671a94191802150321064a995a85198)) = box17503_8_gram850_run48 := by decide +kernel

private def box17503_8_gram850_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram850_run48.bind (run row17503Orientation.signs 8 0x31202176329561946152938165717251648091802130612095a85198329591a461949052605275a19381))).map Grid.toRows)
private def box17503_8_gram850_run56 : Option (Grid 11) := box17503_8_gram850_run56Rows.map Grid.ofRows
private theorem box17503_8_gram850_run56_eq : (box17503_8_gram850_run48.bind (run row17503Orientation.signs 8 0x31202176329561946152938165717251648091802130612095a85198329591a461949052605275a19381)) = box17503_8_gram850_run56 := by decide +kernel

private def box17503_8_gram850_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram850_run56.bind (run row17503Orientation.signs 8 0x31202176329561946152938165717251648091802130612095a8))).map Grid.toRows)
private def box17503_8_gram850_run64 : Option (Grid 11) := box17503_8_gram850_run64Rows.map Grid.ofRows
private theorem box17503_8_gram850_run64_eq : (box17503_8_gram850_run56.bind (run row17503Orientation.signs 8 0x31202176329561946152938165717251648091802130612095a8)) = box17503_8_gram850_run64 := by decide +kernel

private def box17503_8_gram850_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram850_run64.bind (run row17503Orientation.signs 5 0x31202176329561946152))).map Grid.toRows)
private def box17503_8_gram850_run72 : Option (Grid 11) := box17503_8_gram850_run72Rows.map Grid.ofRows
private theorem box17503_8_gram850_run72_eq : (box17503_8_gram850_run64.bind (run row17503Orientation.signs 5 0x31202176329561946152)) = box17503_8_gram850_run72 := by decide +kernel

private theorem box17503_8_gram850_run : box17503_8_gram848_right.bind (run row17503Orientation.signs 77 0x31202176329561946152938165717251648091802130612095a85198329591a461949052605275a193818671a94191802150321064a995a8519891a46194905292a1a9419180215064a995a8519891a4905292a1a251a9419180215095a8519891a4a943905292a1938143819081a251215095a853a851988491a371a94195a891a851a850a891a495a3718387a184a1a981a3819381a0818031) = box17503_8_gram850_run72 :=
  run_from_eq row17503Orientation.signs 8 69 0x31202176329561946152938165717251648091802130612095a85198329591a461949052605275a193818671a94191802150321064a995a8519891a46194905292a1a9419180215064a995a8519891a4905292a1a251a9419180215095a8519891a4a943905292a1938143819081a251215095a853a851988491a371a94195a891a851a850a891a495a3718387a184a1a981a3819381a0818031 box17503_8_gram850_run0_eq (run_from_eq row17503Orientation.signs 8 61 0x31202176329561946152938165717251648091802130612095a85198329591a461949052605275a193818671a94191802150321064a995a8519891a46194905292a1a9419180215064a995a8519891a4905292a1a251a9419180215095a8519891a4a943905292a1938143819081a251215095a853a851988491a371a94195a891a851a850a891a495a3 box17503_8_gram850_run8_eq (run_from_eq row17503Orientation.signs 8 53 0x31202176329561946152938165717251648091802130612095a85198329591a461949052605275a193818671a94191802150321064a995a8519891a46194905292a1a9419180215064a995a8519891a4905292a1a251a9419180215095a8519891a4a943905292a1938143819081a251215095a853a851988491 box17503_8_gram850_run16_eq (run_from_eq row17503Orientation.signs 8 45 0x31202176329561946152938165717251648091802130612095a85198329591a461949052605275a193818671a94191802150321064a995a8519891a46194905292a1a9419180215064a995a8519891a4905292a1a251a9419180215095a8519891a4a943905292a19381 box17503_8_gram850_run24_eq (run_from_eq row17503Orientation.signs 8 37 0x31202176329561946152938165717251648091802130612095a85198329591a461949052605275a193818671a94191802150321064a995a8519891a46194905292a1a9419180215064a995a8519891a4905292a1a251a9419180 box17503_8_gram850_run32_eq (run_from_eq row17503Orientation.signs 8 29 0x31202176329561946152938165717251648091802130612095a85198329591a461949052605275a193818671a94191802150321064a995a8519891a46194905292a1a9419180215064a9 box17503_8_gram850_run40_eq (run_from_eq row17503Orientation.signs 8 21 0x31202176329561946152938165717251648091802130612095a85198329591a461949052605275a193818671a94191802150321064a995a85198 box17503_8_gram850_run48_eq (run_from_eq row17503Orientation.signs 8 13 0x31202176329561946152938165717251648091802130612095a85198329591a461949052605275a19381 box17503_8_gram850_run56_eq (run_from_eq row17503Orientation.signs 8 5 0x31202176329561946152938165717251648091802130612095a8 box17503_8_gram850_run64_eq (box17503_8_gram850_run72_eq)))))))))

def box17503_8_gram850 : Tree 11 := .close 77 0x31202176329561946152938165717251648091802130612095a85198329591a461949052605275a193818671a94191802150321064a995a8519891a46194905292a1a9419180215064a995a8519891a4905292a1a251a9419180215095a8519891a4a943905292a1938143819081a251215095a853a851988491a371a94195a891a851a850a891a495a3718387a184a1a981a3819381a0818031
private theorem box17503_8_gram850_checked : box17503_8_gram850.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram848_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram850_run (by decide +kernel)

def box17503_8_gram848 : Tree 11 := .split 3 0x504354a140a1 1 8 (136899671002453) box17503_8_gram849 box17503_8_gram850
private theorem box17503_8_gram848_checked : box17503_8_gram848.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram847_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram848_run box17503_8_gram848_left_eq box17503_8_gram848_right_eq box17503_8_gram849_checked box17503_8_gram850_checked

private def box17503_8_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram847_right.bind (run row17503Orientation.signs 8 0x61946480849186716194648064a995a853a895a36052a371a94191a850a886a791a47183504387a184a154a140a1a981a081a031))).map Grid.toRows)
private def box17503_8_gram851_run0 : Option (Grid 11) := box17503_8_gram851_run0Rows.map Grid.ofRows
private theorem box17503_8_gram851_run0_eq : (box17503_8_gram847_right.bind (run row17503Orientation.signs 8 0x61946480849186716194648064a995a853a895a36052a371a94191a850a886a791a47183504387a184a154a140a1a981a081a031)) = box17503_8_gram851_run0 := by decide +kernel

private def box17503_8_gram851_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram851_run0.bind (run row17503Orientation.signs 8 0x61946480849186716194648064a995a853a895a36052a371a94191a850a886a791a47183))).map Grid.toRows)
private def box17503_8_gram851_run8 : Option (Grid 11) := box17503_8_gram851_run8Rows.map Grid.ofRows
private theorem box17503_8_gram851_run8_eq : (box17503_8_gram851_run0.bind (run row17503Orientation.signs 8 0x61946480849186716194648064a995a853a895a36052a371a94191a850a886a791a47183)) = box17503_8_gram851_run8 := by decide +kernel

private def box17503_8_gram851_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram851_run8.bind (run row17503Orientation.signs 8 0x61946480849186716194648064a995a853a895a3))).map Grid.toRows)
private def box17503_8_gram851_run16 : Option (Grid 11) := box17503_8_gram851_run16Rows.map Grid.ofRows
private theorem box17503_8_gram851_run16_eq : (box17503_8_gram851_run8.bind (run row17503Orientation.signs 8 0x61946480849186716194648064a995a853a895a3)) = box17503_8_gram851_run16 := by decide +kernel

private def box17503_8_gram851_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram851_run16.bind (run row17503Orientation.signs 2 0x61946480))).map Grid.toRows)
private def box17503_8_gram851_run24 : Option (Grid 11) := box17503_8_gram851_run24Rows.map Grid.ofRows
private theorem box17503_8_gram851_run24_eq : (box17503_8_gram851_run16.bind (run row17503Orientation.signs 2 0x61946480)) = box17503_8_gram851_run24 := by decide +kernel

private theorem box17503_8_gram851_run : box17503_8_gram847_right.bind (run row17503Orientation.signs 26 0x61946480849186716194648064a995a853a895a36052a371a94191a850a886a791a47183504387a184a154a140a1a981a081a031) = box17503_8_gram851_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x61946480849186716194648064a995a853a895a36052a371a94191a850a886a791a47183504387a184a154a140a1a981a081a031 box17503_8_gram851_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x61946480849186716194648064a995a853a895a36052a371a94191a850a886a791a47183 box17503_8_gram851_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x61946480849186716194648064a995a853a895a3 box17503_8_gram851_run16_eq (box17503_8_gram851_run24_eq)))

private def box17503_8_gram851_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram851_run24 0 0 1 8 (136899671002453) false).map Grid.toRows)
private def box17503_8_gram851_left : Option (Grid 11) := box17503_8_gram851_leftRows.map Grid.ofRows
private theorem box17503_8_gram851_left_eq : splitChild? row17503Orientation.signs box17503_8_gram851_run24 0 0 1 8 (136899671002453) false = box17503_8_gram851_left := by decide +kernel

private def box17503_8_gram851_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram851_run24 0 0 1 8 (136899671002453) true).map Grid.toRows)
private def box17503_8_gram851_right : Option (Grid 11) := box17503_8_gram851_rightRows.map Grid.ofRows
private theorem box17503_8_gram851_right_eq : splitChild? row17503Orientation.signs box17503_8_gram851_run24 0 0 1 8 (136899671002453) true = box17503_8_gram851_right := by decide +kernel

private def box17503_8_gram852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram851_left.bind (run row17503Orientation.signs 8 0xa291a251a941a241923193809180218082403240213032a951984296829591a492a3a253a9439062605292a193814381a251425164802150652095a851a850a8519891a4608454a3a94384a1849193814381a081908186718031))).map Grid.toRows)
private def box17503_8_gram852_run0 : Option (Grid 11) := box17503_8_gram852_run0Rows.map Grid.ofRows
private theorem box17503_8_gram852_run0_eq : (box17503_8_gram851_left.bind (run row17503Orientation.signs 8 0xa291a251a941a241923193809180218082403240213032a951984296829591a492a3a253a9439062605292a193814381a251425164802150652095a851a850a8519891a4608454a3a94384a1849193814381a081908186718031)) = box17503_8_gram852_run0 := by decide +kernel

private def box17503_8_gram852_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram852_run0.bind (run row17503Orientation.signs 8 0xa291a251a941a241923193809180218082403240213032a951984296829591a492a3a253a9439062605292a193814381a251425164802150652095a851a850a8519891a4608454a3a943))).map Grid.toRows)
private def box17503_8_gram852_run8 : Option (Grid 11) := box17503_8_gram852_run8Rows.map Grid.ofRows
private theorem box17503_8_gram852_run8_eq : (box17503_8_gram852_run0.bind (run row17503Orientation.signs 8 0xa291a251a941a241923193809180218082403240213032a951984296829591a492a3a253a9439062605292a193814381a251425164802150652095a851a850a8519891a4608454a3a943)) = box17503_8_gram852_run8 := by decide +kernel

private def box17503_8_gram852_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram852_run8.bind (run row17503Orientation.signs 8 0xa291a251a941a241923193809180218082403240213032a951984296829591a492a3a253a9439062605292a193814381a2514251648021506520))).map Grid.toRows)
private def box17503_8_gram852_run16 : Option (Grid 11) := box17503_8_gram852_run16Rows.map Grid.ofRows
private theorem box17503_8_gram852_run16_eq : (box17503_8_gram852_run8.bind (run row17503Orientation.signs 8 0xa291a251a941a241923193809180218082403240213032a951984296829591a492a3a253a9439062605292a193814381a2514251648021506520)) = box17503_8_gram852_run16 := by decide +kernel

private def box17503_8_gram852_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram852_run16.bind (run row17503Orientation.signs 8 0xa291a251a941a241923193809180218082403240213032a951984296829591a492a3a253a94390626052))).map Grid.toRows)
private def box17503_8_gram852_run24 : Option (Grid 11) := box17503_8_gram852_run24Rows.map Grid.ofRows
private theorem box17503_8_gram852_run24_eq : (box17503_8_gram852_run16.bind (run row17503Orientation.signs 8 0xa291a251a941a241923193809180218082403240213032a951984296829591a492a3a253a94390626052)) = box17503_8_gram852_run24 := by decide +kernel

private def box17503_8_gram852_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram852_run24.bind (run row17503Orientation.signs 8 0xa291a251a941a241923193809180218082403240213032a95198))).map Grid.toRows)
private def box17503_8_gram852_run32 : Option (Grid 11) := box17503_8_gram852_run32Rows.map Grid.ofRows
private theorem box17503_8_gram852_run32_eq : (box17503_8_gram852_run24.bind (run row17503Orientation.signs 8 0xa291a251a941a241923193809180218082403240213032a95198)) = box17503_8_gram852_run32 := by decide +kernel

private def box17503_8_gram852_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram852_run32.bind (run row17503Orientation.signs 5 0xa291a251a941a2419231))).map Grid.toRows)
private def box17503_8_gram852_run40 : Option (Grid 11) := box17503_8_gram852_run40Rows.map Grid.ofRows
private theorem box17503_8_gram852_run40_eq : (box17503_8_gram852_run32.bind (run row17503Orientation.signs 5 0xa291a251a941a2419231)) = box17503_8_gram852_run40 := by decide +kernel

private theorem box17503_8_gram852_run : box17503_8_gram851_left.bind (run row17503Orientation.signs 45 0xa291a251a941a241923193809180218082403240213032a951984296829591a492a3a253a9439062605292a193814381a251425164802150652095a851a850a8519891a4608454a3a94384a1849193814381a081908186718031) = box17503_8_gram852_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0xa291a251a941a241923193809180218082403240213032a951984296829591a492a3a253a9439062605292a193814381a251425164802150652095a851a850a8519891a4608454a3a94384a1849193814381a081908186718031 box17503_8_gram852_run0_eq (run_from_eq row17503Orientation.signs 8 29 0xa291a251a941a241923193809180218082403240213032a951984296829591a492a3a253a9439062605292a193814381a251425164802150652095a851a850a8519891a4608454a3a943 box17503_8_gram852_run8_eq (run_from_eq row17503Orientation.signs 8 21 0xa291a251a941a241923193809180218082403240213032a951984296829591a492a3a253a9439062605292a193814381a2514251648021506520 box17503_8_gram852_run16_eq (run_from_eq row17503Orientation.signs 8 13 0xa291a251a941a241923193809180218082403240213032a951984296829591a492a3a253a94390626052 box17503_8_gram852_run24_eq (run_from_eq row17503Orientation.signs 8 5 0xa291a251a941a241923193809180218082403240213032a95198 box17503_8_gram852_run32_eq (box17503_8_gram852_run40_eq)))))

def box17503_8_gram852 : Tree 11 := .close 45 0xa291a251a941a241923193809180218082403240213032a951984296829591a492a3a253a9439062605292a193814381a251425164802150652095a851a850a8519891a4608454a3a94384a1849193814381a081908186718031
private theorem box17503_8_gram852_checked : box17503_8_gram852.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram851_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram852_run (by decide +kernel)

private def box17503_8_gram853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram851_right.bind (run row17503Orientation.signs 8 0x9062605292a19081a2512150652091a851a850a8519891a4608484a18491a981a08186718031))).map Grid.toRows)
private def box17503_8_gram853_run0 : Option (Grid 11) := box17503_8_gram853_run0Rows.map Grid.ofRows
private theorem box17503_8_gram853_run0_eq : (box17503_8_gram851_right.bind (run row17503Orientation.signs 8 0x9062605292a19081a2512150652091a851a850a8519891a4608484a18491a981a08186718031)) = box17503_8_gram853_run0 := by decide +kernel

private def box17503_8_gram853_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram853_run0.bind (run row17503Orientation.signs 8 0x9062605292a19081a2512150652091a851a850a85198))).map Grid.toRows)
private def box17503_8_gram853_run8 : Option (Grid 11) := box17503_8_gram853_run8Rows.map Grid.ofRows
private theorem box17503_8_gram853_run8_eq : (box17503_8_gram853_run0.bind (run row17503Orientation.signs 8 0x9062605292a19081a2512150652091a851a850a85198)) = box17503_8_gram853_run8 := by decide +kernel

private def box17503_8_gram853_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram853_run8.bind (run row17503Orientation.signs 3 0x9062605292a1))).map Grid.toRows)
private def box17503_8_gram853_run16 : Option (Grid 11) := box17503_8_gram853_run16Rows.map Grid.ofRows
private theorem box17503_8_gram853_run16_eq : (box17503_8_gram853_run8.bind (run row17503Orientation.signs 3 0x9062605292a1)) = box17503_8_gram853_run16 := by decide +kernel

private theorem box17503_8_gram853_run : box17503_8_gram851_right.bind (run row17503Orientation.signs 19 0x9062605292a19081a2512150652091a851a850a8519891a4608484a18491a981a08186718031) = box17503_8_gram853_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x9062605292a19081a2512150652091a851a850a8519891a4608484a18491a981a08186718031 box17503_8_gram853_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x9062605292a19081a2512150652091a851a850a85198 box17503_8_gram853_run8_eq (box17503_8_gram853_run16_eq))

def box17503_8_gram853 : Tree 11 := .close 19 0x9062605292a19081a2512150652091a851a850a8519891a4608484a18491a981a08186718031
private theorem box17503_8_gram853_checked : box17503_8_gram853.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram851_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram853_run (by decide +kernel)

def box17503_8_gram851 : Tree 11 := .split 26 0x61946480849186716194648064a995a853a895a36052a371a94191a850a886a791a47183504387a184a154a140a1a981a081a031 1 8 (136899671002453) box17503_8_gram852 box17503_8_gram853
private theorem box17503_8_gram851_checked : box17503_8_gram851.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram847_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram851_run box17503_8_gram851_left_eq box17503_8_gram851_right_eq box17503_8_gram852_checked box17503_8_gram853_checked

def box17503_8_gram847 : Tree 11 := .split 6 0x91a451a454a1a94153a851a8 1 10 (160217974637284) box17503_8_gram848 box17503_8_gram851
private theorem box17503_8_gram847_checked : box17503_8_gram847.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram841_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram847_run box17503_8_gram847_left_eq box17503_8_gram847_right_eq box17503_8_gram848_checked box17503_8_gram851_checked

def box17503_8_gram841 : Tree 11 := .split 10 0x51a4a371903191a8718387a193814381a0818031 8 10 (-109726581454584) box17503_8_gram842 box17503_8_gram847
private theorem box17503_8_gram841_checked : box17503_8_gram841.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram827_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram841_run box17503_8_gram841_left_eq box17503_8_gram841_right_eq box17503_8_gram842_checked box17503_8_gram847_checked

def box17503_8_gram827 : Tree 11 := .split 0 0x0 1 8 (124662301298082) box17503_8_gram828 box17503_8_gram841
theorem box17503_8_gram827_checked : box17503_8_gram827.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram811_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram827_run box17503_8_gram827_left_eq box17503_8_gram827_right_eq box17503_8_gram828_checked box17503_8_gram841_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
