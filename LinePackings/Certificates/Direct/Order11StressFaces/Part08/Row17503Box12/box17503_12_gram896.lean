module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_12_gram896_run : box17503_12_gram862_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram862_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram862_right

private def box17503_12_gram896_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram862_right 0 0 1 8 (127412003606019) false).map Grid.toRows)
private def box17503_12_gram896_left : Option (Grid 11) := box17503_12_gram896_leftRows.map Grid.ofRows
private theorem box17503_12_gram896_left_eq : splitChild? row17503Orientation.signs box17503_12_gram862_right 0 0 1 8 (127412003606019) false = box17503_12_gram896_left := by decide +kernel

private def box17503_12_gram896_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram862_right 0 0 1 8 (127412003606019) true).map Grid.toRows)
private def box17503_12_gram896_right : Option (Grid 11) := box17503_12_gram896_rightRows.map Grid.ofRows
private theorem box17503_12_gram896_right_eq : splitChild? row17503Orientation.signs box17503_12_gram862_right 0 0 1 8 (127412003606019) true = box17503_12_gram896_right := by decide +kernel

private def box17503_12_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram896_left.bind (run row17503Orientation.signs 5 0xa081a083a38187318031))).map Grid.toRows)
private def box17503_12_gram897_run0 : Option (Grid 11) := box17503_12_gram897_run0Rows.map Grid.ofRows
private theorem box17503_12_gram897_run0_eq : (box17503_12_gram896_left.bind (run row17503Orientation.signs 5 0xa081a083a38187318031)) = box17503_12_gram897_run0 := by decide +kernel

private theorem box17503_12_gram897_run : box17503_12_gram896_left.bind (run row17503Orientation.signs 5 0xa081a083a38187318031) = box17503_12_gram897_run0 :=
  box17503_12_gram897_run0_eq

private def box17503_12_gram897_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram897_run0 0 0 1 10 (112815980040712) false).map Grid.toRows)
private def box17503_12_gram897_left : Option (Grid 11) := box17503_12_gram897_leftRows.map Grid.ofRows
private theorem box17503_12_gram897_left_eq : splitChild? row17503Orientation.signs box17503_12_gram897_run0 0 0 1 10 (112815980040712) false = box17503_12_gram897_left := by decide +kernel

private def box17503_12_gram897_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram897_run0 0 0 1 10 (112815980040712) true).map Grid.toRows)
private def box17503_12_gram897_right : Option (Grid 11) := box17503_12_gram897_rightRows.map Grid.ofRows
private theorem box17503_12_gram897_right_eq : splitChild? row17503Orientation.signs box17503_12_gram897_run0 0 0 1 10 (112815980040712) true = box17503_12_gram897_right := by decide +kernel

private def box17503_12_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram897_left.bind (run row17503Orientation.signs 8 0x408184a0408187a384a1a381a081a371))).map Grid.toRows)
private def box17503_12_gram898_run0 : Option (Grid 11) := box17503_12_gram898_run0Rows.map Grid.ofRows
private theorem box17503_12_gram898_run0_eq : (box17503_12_gram897_left.bind (run row17503Orientation.signs 8 0x408184a0408187a384a1a381a081a371)) = box17503_12_gram898_run0 := by decide +kernel

private theorem box17503_12_gram898_run : box17503_12_gram897_left.bind (run row17503Orientation.signs 8 0x408184a0408187a384a1a381a081a371) = box17503_12_gram898_run0 :=
  box17503_12_gram898_run0_eq

private def box17503_12_gram898_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram898_run0 0 0 8 10 (-112815980040714) false).map Grid.toRows)
private def box17503_12_gram898_left : Option (Grid 11) := box17503_12_gram898_leftRows.map Grid.ofRows
private theorem box17503_12_gram898_left_eq : splitChild? row17503Orientation.signs box17503_12_gram898_run0 0 0 8 10 (-112815980040714) false = box17503_12_gram898_left := by decide +kernel

private def box17503_12_gram898_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram898_run0 0 0 8 10 (-112815980040714) true).map Grid.toRows)
private def box17503_12_gram898_right : Option (Grid 11) := box17503_12_gram898_rightRows.map Grid.ofRows
private theorem box17503_12_gram898_right_eq : splitChild? row17503Orientation.signs box17503_12_gram898_run0 0 0 8 10 (-112815980040714) true = box17503_12_gram898_right := by decide +kernel

private def box17503_12_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram898_left.bind (run row17503Orientation.signs 8 0xa9212130321021a99276a28572859184a981978184a082a0a25175a851a882a59184718387a1a081408184a0))).map Grid.toRows)
private def box17503_12_gram899_run0 : Option (Grid 11) := box17503_12_gram899_run0Rows.map Grid.ofRows
private theorem box17503_12_gram899_run0_eq : (box17503_12_gram898_left.bind (run row17503Orientation.signs 8 0xa9212130321021a99276a28572859184a981978184a082a0a25175a851a882a59184718387a1a081408184a0)) = box17503_12_gram899_run0 := by decide +kernel

private def box17503_12_gram899_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram899_run0.bind (run row17503Orientation.signs 8 0xa9212130321021a99276a28572859184a981978184a082a0a25175a8))).map Grid.toRows)
private def box17503_12_gram899_run8 : Option (Grid 11) := box17503_12_gram899_run8Rows.map Grid.ofRows
private theorem box17503_12_gram899_run8_eq : (box17503_12_gram899_run0.bind (run row17503Orientation.signs 8 0xa9212130321021a99276a28572859184a981978184a082a0a25175a8)) = box17503_12_gram899_run8 := by decide +kernel

private def box17503_12_gram899_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram899_run8.bind (run row17503Orientation.signs 6 0xa9212130321021a99276a285))).map Grid.toRows)
private def box17503_12_gram899_run16 : Option (Grid 11) := box17503_12_gram899_run16Rows.map Grid.ofRows
private theorem box17503_12_gram899_run16_eq : (box17503_12_gram899_run8.bind (run row17503Orientation.signs 6 0xa9212130321021a99276a285)) = box17503_12_gram899_run16 := by decide +kernel

private theorem box17503_12_gram899_run : box17503_12_gram898_left.bind (run row17503Orientation.signs 22 0xa9212130321021a99276a28572859184a981978184a082a0a25175a851a882a59184718387a1a081408184a0) = box17503_12_gram899_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa9212130321021a99276a28572859184a981978184a082a0a25175a851a882a59184718387a1a081408184a0 box17503_12_gram899_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa9212130321021a99276a28572859184a981978184a082a0a25175a8 box17503_12_gram899_run8_eq (box17503_12_gram899_run16_eq))

def box17503_12_gram899 : Tree 11 := .close 22 0xa9212130321021a99276a28572859184a981978184a082a0a25175a851a882a59184718387a1a081408184a0
private theorem box17503_12_gram899_checked : box17503_12_gram899.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram898_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram899_run (by decide +kernel)

private def box17503_12_gram900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram898_right.bind (run row17503Orientation.signs 8 0xa291a981a251a92121305120321021a950a8a0879276a285918482a1a9819781a2517251873184a075a851a8a08791847183708387a184a1a081408184a0))).map Grid.toRows)
private def box17503_12_gram900_run0 : Option (Grid 11) := box17503_12_gram900_run0Rows.map Grid.ofRows
private theorem box17503_12_gram900_run0_eq : (box17503_12_gram898_right.bind (run row17503Orientation.signs 8 0xa291a981a251a92121305120321021a950a8a0879276a285918482a1a9819781a2517251873184a075a851a8a08791847183708387a184a1a081408184a0)) = box17503_12_gram900_run0 := by decide +kernel

private def box17503_12_gram900_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram900_run0.bind (run row17503Orientation.signs 8 0xa291a981a251a92121305120321021a950a8a0879276a285918482a1a9819781a2517251873184a075a851a8a087))).map Grid.toRows)
private def box17503_12_gram900_run8 : Option (Grid 11) := box17503_12_gram900_run8Rows.map Grid.ofRows
private theorem box17503_12_gram900_run8_eq : (box17503_12_gram900_run0.bind (run row17503Orientation.signs 8 0xa291a981a251a92121305120321021a950a8a0879276a285918482a1a9819781a2517251873184a075a851a8a087)) = box17503_12_gram900_run8 := by decide +kernel

private def box17503_12_gram900_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram900_run8.bind (run row17503Orientation.signs 8 0xa291a981a251a92121305120321021a950a8a0879276a285918482a1a981))).map Grid.toRows)
private def box17503_12_gram900_run16 : Option (Grid 11) := box17503_12_gram900_run16Rows.map Grid.ofRows
private theorem box17503_12_gram900_run16_eq : (box17503_12_gram900_run8.bind (run row17503Orientation.signs 8 0xa291a981a251a92121305120321021a950a8a0879276a285918482a1a981)) = box17503_12_gram900_run16 := by decide +kernel

private def box17503_12_gram900_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram900_run16.bind (run row17503Orientation.signs 7 0xa291a981a251a921213051203210))).map Grid.toRows)
private def box17503_12_gram900_run24 : Option (Grid 11) := box17503_12_gram900_run24Rows.map Grid.ofRows
private theorem box17503_12_gram900_run24_eq : (box17503_12_gram900_run16.bind (run row17503Orientation.signs 7 0xa291a981a251a921213051203210)) = box17503_12_gram900_run24 := by decide +kernel

private theorem box17503_12_gram900_run : box17503_12_gram898_right.bind (run row17503Orientation.signs 31 0xa291a981a251a92121305120321021a950a8a0879276a285918482a1a9819781a2517251873184a075a851a8a08791847183708387a184a1a081408184a0) = box17503_12_gram900_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa291a981a251a92121305120321021a950a8a0879276a285918482a1a9819781a2517251873184a075a851a8a08791847183708387a184a1a081408184a0 box17503_12_gram900_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa291a981a251a92121305120321021a950a8a0879276a285918482a1a9819781a2517251873184a075a851a8a087 box17503_12_gram900_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa291a981a251a92121305120321021a950a8a0879276a285918482a1a981 box17503_12_gram900_run16_eq (box17503_12_gram900_run24_eq)))

def box17503_12_gram900 : Tree 11 := .close 31 0xa291a981a251a92121305120321021a950a8a0879276a285918482a1a9819781a2517251873184a075a851a8a08791847183708387a184a1a081408184a0
private theorem box17503_12_gram900_checked : box17503_12_gram900.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram898_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram900_run (by decide +kernel)

def box17503_12_gram898 : Tree 11 := .split 8 0x408184a0408187a384a1a381a081a371 8 10 (-112815980040714) box17503_12_gram899 box17503_12_gram900
private theorem box17503_12_gram898_checked : box17503_12_gram898.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram897_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram898_run box17503_12_gram898_left_eq box17503_12_gram898_right_eq box17503_12_gram899_checked box17503_12_gram900_checked

private def box17503_12_gram901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram897_right.bind (run row17503Orientation.signs 3 0x408151a484a1))).map Grid.toRows)
private def box17503_12_gram901_run0 : Option (Grid 11) := box17503_12_gram901_run0Rows.map Grid.ofRows
private theorem box17503_12_gram901_run0_eq : (box17503_12_gram897_right.bind (run row17503Orientation.signs 3 0x408151a484a1)) = box17503_12_gram901_run0 := by decide +kernel

private theorem box17503_12_gram901_run : box17503_12_gram897_right.bind (run row17503Orientation.signs 3 0x408151a484a1) = box17503_12_gram901_run0 :=
  box17503_12_gram901_run0_eq

private def box17503_12_gram901_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram901_run0 0 0 8 10 (-112815980040714) false).map Grid.toRows)
private def box17503_12_gram901_left : Option (Grid 11) := box17503_12_gram901_leftRows.map Grid.ofRows
private theorem box17503_12_gram901_left_eq : splitChild? row17503Orientation.signs box17503_12_gram901_run0 0 0 8 10 (-112815980040714) false = box17503_12_gram901_left := by decide +kernel

private def box17503_12_gram901_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram901_run0 0 0 8 10 (-112815980040714) true).map Grid.toRows)
private def box17503_12_gram901_right : Option (Grid 11) := box17503_12_gram901_rightRows.map Grid.ofRows
private theorem box17503_12_gram901_right_eq : splitChild? row17503Orientation.signs box17503_12_gram901_run0 0 0 8 10 (-112815980040714) true = box17503_12_gram901_right := by decide +kernel

private def box17503_12_gram902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram901_left.bind (run row17503Orientation.signs 8 0x84104098809490a2905292a1408184a021a0a9809580a28582a0a2859084408182a0a251904151a850a89184a08184a0))).map Grid.toRows)
private def box17503_12_gram902_run0 : Option (Grid 11) := box17503_12_gram902_run0Rows.map Grid.ofRows
private theorem box17503_12_gram902_run0_eq : (box17503_12_gram901_left.bind (run row17503Orientation.signs 8 0x84104098809490a2905292a1408184a021a0a9809580a28582a0a2859084408182a0a251904151a850a89184a08184a0)) = box17503_12_gram902_run0 := by decide +kernel

private def box17503_12_gram902_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram902_run0.bind (run row17503Orientation.signs 8 0x84104098809490a2905292a1408184a021a0a9809580a28582a0a28590844081))).map Grid.toRows)
private def box17503_12_gram902_run8 : Option (Grid 11) := box17503_12_gram902_run8Rows.map Grid.ofRows
private theorem box17503_12_gram902_run8_eq : (box17503_12_gram902_run0.bind (run row17503Orientation.signs 8 0x84104098809490a2905292a1408184a021a0a9809580a28582a0a28590844081)) = box17503_12_gram902_run8 := by decide +kernel

private def box17503_12_gram902_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram902_run8.bind (run row17503Orientation.signs 8 0x84104098809490a2905292a1408184a0))).map Grid.toRows)
private def box17503_12_gram902_run16 : Option (Grid 11) := box17503_12_gram902_run16Rows.map Grid.ofRows
private theorem box17503_12_gram902_run16_eq : (box17503_12_gram902_run8.bind (run row17503Orientation.signs 8 0x84104098809490a2905292a1408184a0)) = box17503_12_gram902_run16 := by decide +kernel

private theorem box17503_12_gram902_run : box17503_12_gram901_left.bind (run row17503Orientation.signs 24 0x84104098809490a2905292a1408184a021a0a9809580a28582a0a2859084408182a0a251904151a850a89184a08184a0) = box17503_12_gram902_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x84104098809490a2905292a1408184a021a0a9809580a28582a0a2859084408182a0a251904151a850a89184a08184a0 box17503_12_gram902_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x84104098809490a2905292a1408184a021a0a9809580a28582a0a28590844081 box17503_12_gram902_run8_eq (box17503_12_gram902_run16_eq))

def box17503_12_gram902 : Tree 11 := .close 24 0x84104098809490a2905292a1408184a021a0a9809580a28582a0a2859084408182a0a251904151a850a89184a08184a0
private theorem box17503_12_gram902_checked : box17503_12_gram902.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram901_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram902_run (by decide +kernel)

private def box17503_12_gram903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram901_right.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1a981978182a021a0a285918484a082a0718387a14081a25184a051a887a384a1a381a081))).map Grid.toRows)
private def box17503_12_gram903_run0 : Option (Grid 11) := box17503_12_gram903_run0Rows.map Grid.ofRows
private theorem box17503_12_gram903_run0_eq : (box17503_12_gram901_right.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1a981978182a021a0a285918484a082a0718387a14081a25184a051a887a384a1a381a081)) = box17503_12_gram903_run0 := by decide +kernel

private def box17503_12_gram903_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram903_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1a981978182a021a0a285918484a082a0718387a1))).map Grid.toRows)
private def box17503_12_gram903_run8 : Option (Grid 11) := box17503_12_gram903_run8Rows.map Grid.ofRows
private theorem box17503_12_gram903_run8_eq : (box17503_12_gram903_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1a981978182a021a0a285918484a082a0718387a1)) = box17503_12_gram903_run8 := by decide +kernel

private def box17503_12_gram903_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram903_run8.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1a9819781))).map Grid.toRows)
private def box17503_12_gram903_run16 : Option (Grid 11) := box17503_12_gram903_run16Rows.map Grid.ofRows
private theorem box17503_12_gram903_run16_eq : (box17503_12_gram903_run8.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1a9819781)) = box17503_12_gram903_run16 := by decide +kernel

private theorem box17503_12_gram903_run : box17503_12_gram901_right.bind (run row17503Orientation.signs 24 0x21a772969276a28592a172a1a981978182a021a0a285918484a082a0718387a14081a25184a051a887a384a1a381a081) = box17503_12_gram903_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x21a772969276a28592a172a1a981978182a021a0a285918484a082a0718387a14081a25184a051a887a384a1a381a081 box17503_12_gram903_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x21a772969276a28592a172a1a981978182a021a0a285918484a082a0718387a1 box17503_12_gram903_run8_eq (box17503_12_gram903_run16_eq))

def box17503_12_gram903 : Tree 11 := .close 24 0x21a772969276a28592a172a1a981978182a021a0a285918484a082a0718387a14081a25184a051a887a384a1a381a081
private theorem box17503_12_gram903_checked : box17503_12_gram903.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram901_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram903_run (by decide +kernel)

def box17503_12_gram901 : Tree 11 := .split 3 0x408151a484a1 8 10 (-112815980040714) box17503_12_gram902 box17503_12_gram903
private theorem box17503_12_gram901_checked : box17503_12_gram901.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram897_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram901_run box17503_12_gram901_left_eq box17503_12_gram901_right_eq box17503_12_gram902_checked box17503_12_gram903_checked

def box17503_12_gram897 : Tree 11 := .split 5 0xa081a083a38187318031 1 10 (112815980040712) box17503_12_gram898 box17503_12_gram901
private theorem box17503_12_gram897_checked : box17503_12_gram897.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram896_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram897_run box17503_12_gram897_left_eq box17503_12_gram897_right_eq box17503_12_gram898_checked box17503_12_gram901_checked

private def box17503_12_gram904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram896_right.bind (run row17503Orientation.signs 3 0x408184a18031))).map Grid.toRows)
private def box17503_12_gram904_run0 : Option (Grid 11) := box17503_12_gram904_run0Rows.map Grid.ofRows
private theorem box17503_12_gram904_run0_eq : (box17503_12_gram896_right.bind (run row17503Orientation.signs 3 0x408184a18031)) = box17503_12_gram904_run0 := by decide +kernel

private theorem box17503_12_gram904_run : box17503_12_gram896_right.bind (run row17503Orientation.signs 3 0x408184a18031) = box17503_12_gram904_run0 :=
  box17503_12_gram904_run0_eq

private def box17503_12_gram904_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram904_run0 0 0 1 10 (112815980040712) false).map Grid.toRows)
private def box17503_12_gram904_left : Option (Grid 11) := box17503_12_gram904_leftRows.map Grid.ofRows
private theorem box17503_12_gram904_left_eq : splitChild? row17503Orientation.signs box17503_12_gram904_run0 0 0 1 10 (112815980040712) false = box17503_12_gram904_left := by decide +kernel

private def box17503_12_gram904_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram904_run0 0 0 1 10 (112815980040712) true).map Grid.toRows)
private def box17503_12_gram904_right : Option (Grid 11) := box17503_12_gram904_rightRows.map Grid.ofRows
private theorem box17503_12_gram904_right_eq : splitChild? row17503Orientation.signs box17503_12_gram904_run0 0 0 1 10 (112815980040712) true = box17503_12_gram904_right := by decide +kernel

private def box17503_12_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram904_left.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_12_gram905_run0 : Option (Grid 11) := box17503_12_gram905_run0Rows.map Grid.ofRows
private theorem box17503_12_gram905_run0_eq : (box17503_12_gram904_left.bind (run row17503Orientation.signs 1 0xa041)) = box17503_12_gram905_run0 := by decide +kernel

private theorem box17503_12_gram905_run : box17503_12_gram904_left.bind (run row17503Orientation.signs 1 0xa041) = box17503_12_gram905_run0 :=
  box17503_12_gram905_run0_eq

private def box17503_12_gram905_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram905_run0 0 0 8 10 (-112815980040714) false).map Grid.toRows)
private def box17503_12_gram905_left : Option (Grid 11) := box17503_12_gram905_leftRows.map Grid.ofRows
private theorem box17503_12_gram905_left_eq : splitChild? row17503Orientation.signs box17503_12_gram905_run0 0 0 8 10 (-112815980040714) false = box17503_12_gram905_left := by decide +kernel

private def box17503_12_gram905_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram905_run0 0 0 8 10 (-112815980040714) true).map Grid.toRows)
private def box17503_12_gram905_right : Option (Grid 11) := box17503_12_gram905_rightRows.map Grid.ofRows
private theorem box17503_12_gram905_right_eq : splitChild? row17503Orientation.signs box17503_12_gram905_run0 0 0 8 10 (-112815980040714) true = box17503_12_gram905_right := by decide +kernel

private def box17503_12_gram906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram905_left.bind (run row17503Orientation.signs 8 0x927672a121a0a28582a0a28582a0a28582a0a25151a8a081))).map Grid.toRows)
private def box17503_12_gram906_run0 : Option (Grid 11) := box17503_12_gram906_run0Rows.map Grid.ofRows
private theorem box17503_12_gram906_run0_eq : (box17503_12_gram905_left.bind (run row17503Orientation.signs 8 0x927672a121a0a28582a0a28582a0a28582a0a25151a8a081)) = box17503_12_gram906_run0 := by decide +kernel

private def box17503_12_gram906_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram906_run0.bind (run row17503Orientation.signs 4 0x927672a121a0a285))).map Grid.toRows)
private def box17503_12_gram906_run8 : Option (Grid 11) := box17503_12_gram906_run8Rows.map Grid.ofRows
private theorem box17503_12_gram906_run8_eq : (box17503_12_gram906_run0.bind (run row17503Orientation.signs 4 0x927672a121a0a285)) = box17503_12_gram906_run8 := by decide +kernel

private theorem box17503_12_gram906_run : box17503_12_gram905_left.bind (run row17503Orientation.signs 12 0x927672a121a0a28582a0a28582a0a28582a0a25151a8a081) = box17503_12_gram906_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x927672a121a0a28582a0a28582a0a28582a0a25151a8a081 box17503_12_gram906_run0_eq (box17503_12_gram906_run8_eq)

private def box17503_12_gram906_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram906_run8 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram906_left : Option (Grid 11) := box17503_12_gram906_leftRows.map Grid.ofRows
private theorem box17503_12_gram906_left_eq : splitChild? row17503Orientation.signs box17503_12_gram906_run8 0 0 1 8 (139477666303064) false = box17503_12_gram906_left := by decide +kernel

private def box17503_12_gram906_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram906_run8 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram906_right : Option (Grid 11) := box17503_12_gram906_rightRows.map Grid.ofRows
private theorem box17503_12_gram906_right_eq : splitChild? row17503Orientation.signs box17503_12_gram906_run8 0 0 1 8 (139477666303064) true = box17503_12_gram906_right := by decide +kernel

private def box17503_12_gram907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram906_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98150a89184908384a19381a08140818031))).map Grid.toRows)
private def box17503_12_gram907_run0 : Option (Grid 11) := box17503_12_gram907_run0Rows.map Grid.ofRows
private theorem box17503_12_gram907_run0_eq : (box17503_12_gram906_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98150a89184908384a19381a08140818031)) = box17503_12_gram907_run0 := by decide +kernel

private def box17503_12_gram907_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram907_run0.bind (run row17503Orientation.signs 5 0x809490a2905292a1a981))).map Grid.toRows)
private def box17503_12_gram907_run8 : Option (Grid 11) := box17503_12_gram907_run8Rows.map Grid.ofRows
private theorem box17503_12_gram907_run8_eq : (box17503_12_gram907_run0.bind (run row17503Orientation.signs 5 0x809490a2905292a1a981)) = box17503_12_gram907_run8 := by decide +kernel

private theorem box17503_12_gram907_run : box17503_12_gram906_left.bind (run row17503Orientation.signs 13 0x809490a2905292a1a98150a89184908384a19381a08140818031) = box17503_12_gram907_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x809490a2905292a1a98150a89184908384a19381a08140818031 box17503_12_gram907_run0_eq (box17503_12_gram907_run8_eq)

def box17503_12_gram907 : Tree 11 := .close 13 0x809490a2905292a1a98150a89184908384a19381a08140818031
private theorem box17503_12_gram907_checked : box17503_12_gram907.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram906_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram907_run (by decide +kernel)

private def box17503_12_gram908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram906_right.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a941903121a050a8918491a284a1a9819381a0818031))).map Grid.toRows)
private def box17503_12_gram908_run0 : Option (Grid 11) := box17503_12_gram908_run0Rows.map Grid.ofRows
private theorem box17503_12_gram908_run0_eq : (box17503_12_gram906_right.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a941903121a050a8918491a284a1a9819381a0818031)) = box17503_12_gram908_run0 := by decide +kernel

private def box17503_12_gram908_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram908_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a941903121a0))).map Grid.toRows)
private def box17503_12_gram908_run8 : Option (Grid 11) := box17503_12_gram908_run8Rows.map Grid.ofRows
private theorem box17503_12_gram908_run8_eq : (box17503_12_gram908_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a941903121a0)) = box17503_12_gram908_run8 := by decide +kernel

private theorem box17503_12_gram908_run : box17503_12_gram906_right.bind (run row17503Orientation.signs 16 0x809490a2905292a14081a941903121a050a8918491a284a1a9819381a0818031) = box17503_12_gram908_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x809490a2905292a14081a941903121a050a8918491a284a1a9819381a0818031 box17503_12_gram908_run0_eq (box17503_12_gram908_run8_eq)

def box17503_12_gram908 : Tree 11 := .close 16 0x809490a2905292a14081a941903121a050a8918491a284a1a9819381a0818031
private theorem box17503_12_gram908_checked : box17503_12_gram908.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram906_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram908_run (by decide +kernel)

def box17503_12_gram906 : Tree 11 := .split 12 0x927672a121a0a28582a0a28582a0a28582a0a25151a8a081 1 8 (139477666303064) box17503_12_gram907 box17503_12_gram908
private theorem box17503_12_gram906_checked : box17503_12_gram906.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram905_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram906_run box17503_12_gram906_left_eq box17503_12_gram906_right_eq box17503_12_gram907_checked box17503_12_gram908_checked

private def box17503_12_gram909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram905_right.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a941927691a272a121a09276a28572a182a021a0a28582a0a980a285904182a04081a25151a850a8918484a1a081))).map Grid.toRows)
private def box17503_12_gram909_run0 : Option (Grid 11) := box17503_12_gram909_run0Rows.map Grid.ofRows
private theorem box17503_12_gram909_run0_eq : (box17503_12_gram905_right.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a941927691a272a121a09276a28572a182a021a0a28582a0a980a285904182a04081a25151a850a8918484a1a081)) = box17503_12_gram909_run0 := by decide +kernel

private def box17503_12_gram909_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram909_run0.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a941927691a272a121a09276a28572a182a021a0a28582a0a980a2859041))).map Grid.toRows)
private def box17503_12_gram909_run8 : Option (Grid 11) := box17503_12_gram909_run8Rows.map Grid.ofRows
private theorem box17503_12_gram909_run8_eq : (box17503_12_gram909_run0.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a941927691a272a121a09276a28572a182a021a0a28582a0a980a2859041)) = box17503_12_gram909_run8 := by decide +kernel

private def box17503_12_gram909_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram909_run8.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a941927691a272a121a09276a285))).map Grid.toRows)
private def box17503_12_gram909_run16 : Option (Grid 11) := box17503_12_gram909_run16Rows.map Grid.ofRows
private theorem box17503_12_gram909_run16_eq : (box17503_12_gram909_run8.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a941927691a272a121a09276a285)) = box17503_12_gram909_run16 := by decide +kernel

private def box17503_12_gram909_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram909_run16.bind (run row17503Orientation.signs 4 0x4098809490a29052))).map Grid.toRows)
private def box17503_12_gram909_run24 : Option (Grid 11) := box17503_12_gram909_run24Rows.map Grid.ofRows
private theorem box17503_12_gram909_run24_eq : (box17503_12_gram909_run16.bind (run row17503Orientation.signs 4 0x4098809490a29052)) = box17503_12_gram909_run24 := by decide +kernel

private theorem box17503_12_gram909_run : box17503_12_gram905_right.bind (run row17503Orientation.signs 28 0x4098809490a2905292a1a941927691a272a121a09276a28572a182a021a0a28582a0a980a285904182a04081a25151a850a8918484a1a081) = box17503_12_gram909_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x4098809490a2905292a1a941927691a272a121a09276a28572a182a021a0a28582a0a980a285904182a04081a25151a850a8918484a1a081 box17503_12_gram909_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x4098809490a2905292a1a941927691a272a121a09276a28572a182a021a0a28582a0a980a2859041 box17503_12_gram909_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x4098809490a2905292a1a941927691a272a121a09276a285 box17503_12_gram909_run16_eq (box17503_12_gram909_run24_eq)))

def box17503_12_gram909 : Tree 11 := .close 28 0x4098809490a2905292a1a941927691a272a121a09276a28572a182a021a0a28582a0a980a285904182a04081a25151a850a8918484a1a081
private theorem box17503_12_gram909_checked : box17503_12_gram909.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram905_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram909_run (by decide +kernel)

def box17503_12_gram905 : Tree 11 := .split 1 0xa041 8 10 (-112815980040714) box17503_12_gram906 box17503_12_gram909
private theorem box17503_12_gram905_checked : box17503_12_gram905.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram904_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram905_run box17503_12_gram905_left_eq box17503_12_gram905_right_eq box17503_12_gram906_checked box17503_12_gram909_checked

private def box17503_12_gram910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram904_right.bind (run row17503Orientation.signs 4 0xa041904191a451a4))).map Grid.toRows)
private def box17503_12_gram910_run0 : Option (Grid 11) := box17503_12_gram910_run0Rows.map Grid.ofRows
private theorem box17503_12_gram910_run0_eq : (box17503_12_gram904_right.bind (run row17503Orientation.signs 4 0xa041904191a451a4)) = box17503_12_gram910_run0 := by decide +kernel

private theorem box17503_12_gram910_run : box17503_12_gram904_right.bind (run row17503Orientation.signs 4 0xa041904191a451a4) = box17503_12_gram910_run0 :=
  box17503_12_gram910_run0_eq

private def box17503_12_gram910_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram910_run0 0 0 8 10 (-112815980040714) false).map Grid.toRows)
private def box17503_12_gram910_left : Option (Grid 11) := box17503_12_gram910_leftRows.map Grid.ofRows
private theorem box17503_12_gram910_left_eq : splitChild? row17503Orientation.signs box17503_12_gram910_run0 0 0 8 10 (-112815980040714) false = box17503_12_gram910_left := by decide +kernel

private def box17503_12_gram910_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram910_run0 0 0 8 10 (-112815980040714) true).map Grid.toRows)
private def box17503_12_gram910_right : Option (Grid 11) := box17503_12_gram910_rightRows.map Grid.ofRows
private theorem box17503_12_gram910_right_eq : splitChild? row17503Orientation.signs box17503_12_gram910_run0 0 0 8 10 (-112815980040714) true = box17503_12_gram910_right := by decide +kernel

private def box17503_12_gram911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram910_left.bind (run row17503Orientation.signs 2 0x91a8a285))).map Grid.toRows)
private def box17503_12_gram911_run0 : Option (Grid 11) := box17503_12_gram911_run0Rows.map Grid.ofRows
private theorem box17503_12_gram911_run0_eq : (box17503_12_gram910_left.bind (run row17503Orientation.signs 2 0x91a8a285)) = box17503_12_gram911_run0 := by decide +kernel

private theorem box17503_12_gram911_run : box17503_12_gram910_left.bind (run row17503Orientation.signs 2 0x91a8a285) = box17503_12_gram911_run0 :=
  box17503_12_gram911_run0_eq

private def box17503_12_gram911_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram911_run0 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram911_left : Option (Grid 11) := box17503_12_gram911_leftRows.map Grid.ofRows
private theorem box17503_12_gram911_left_eq : splitChild? row17503Orientation.signs box17503_12_gram911_run0 0 0 1 8 (139477666303064) false = box17503_12_gram911_left := by decide +kernel

private def box17503_12_gram911_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram911_run0 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram911_right : Option (Grid 11) := box17503_12_gram911_rightRows.map Grid.ofRows
private theorem box17503_12_gram911_right_eq : splitChild? row17503Orientation.signs box17503_12_gram911_run0 0 0 1 8 (139477666303064) true = box17503_12_gram911_right := by decide +kernel

private def box17503_12_gram912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram911_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a04081a251a9809580215051a850a8908484a190a1a981a0818031))).map Grid.toRows)
private def box17503_12_gram912_run0 : Option (Grid 11) := box17503_12_gram912_run0Rows.map Grid.ofRows
private theorem box17503_12_gram912_run0_eq : (box17503_12_gram911_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a04081a251a9809580215051a850a8908484a190a1a981a0818031)) = box17503_12_gram912_run0 := by decide +kernel

private def box17503_12_gram912_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram912_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a04081a251a98095802150))).map Grid.toRows)
private def box17503_12_gram912_run8 : Option (Grid 11) := box17503_12_gram912_run8Rows.map Grid.ofRows
private theorem box17503_12_gram912_run8_eq : (box17503_12_gram912_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a04081a251a98095802150)) = box17503_12_gram912_run8 := by decide +kernel

private def box17503_12_gram912_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram912_run8.bind (run row17503Orientation.signs 4 0x809490a2905292a1))).map Grid.toRows)
private def box17503_12_gram912_run16 : Option (Grid 11) := box17503_12_gram912_run16Rows.map Grid.ofRows
private theorem box17503_12_gram912_run16_eq : (box17503_12_gram912_run8.bind (run row17503Orientation.signs 4 0x809490a2905292a1)) = box17503_12_gram912_run16 := by decide +kernel

private theorem box17503_12_gram912_run : box17503_12_gram911_left.bind (run row17503Orientation.signs 20 0x809490a2905292a121a0a28582a04081a251a9809580215051a850a8908484a190a1a981a0818031) = box17503_12_gram912_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x809490a2905292a121a0a28582a04081a251a9809580215051a850a8908484a190a1a981a0818031 box17503_12_gram912_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x809490a2905292a121a0a28582a04081a251a98095802150 box17503_12_gram912_run8_eq (box17503_12_gram912_run16_eq))

def box17503_12_gram912 : Tree 11 := .close 20 0x809490a2905292a121a0a28582a04081a251a9809580215051a850a8908484a190a1a981a0818031
private theorem box17503_12_gram912_checked : box17503_12_gram912.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram911_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram912_run (by decide +kernel)

private def box17503_12_gram913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram911_right.bind (run row17503Orientation.signs 8 0xa094a984a084908490a2a9418490a9809180409890a292a1a9419180a285905292a182a021a0a28582a0a980a285908182a0958091a850a8908484a190a140a1a981a0818031))).map Grid.toRows)
private def box17503_12_gram913_run0 : Option (Grid 11) := box17503_12_gram913_run0Rows.map Grid.ofRows
private theorem box17503_12_gram913_run0_eq : (box17503_12_gram911_right.bind (run row17503Orientation.signs 8 0xa094a984a084908490a2a9418490a9809180409890a292a1a9419180a285905292a182a021a0a28582a0a980a285908182a0958091a850a8908484a190a140a1a981a0818031)) = box17503_12_gram913_run0 := by decide +kernel

private def box17503_12_gram913_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram913_run0.bind (run row17503Orientation.signs 8 0xa094a984a084908490a2a9418490a9809180409890a292a1a9419180a285905292a182a021a0a28582a0a980a285908182a0958091a8))).map Grid.toRows)
private def box17503_12_gram913_run8 : Option (Grid 11) := box17503_12_gram913_run8Rows.map Grid.ofRows
private theorem box17503_12_gram913_run8_eq : (box17503_12_gram913_run0.bind (run row17503Orientation.signs 8 0xa094a984a084908490a2a9418490a9809180409890a292a1a9419180a285905292a182a021a0a28582a0a980a285908182a0958091a8)) = box17503_12_gram913_run8 := by decide +kernel

private def box17503_12_gram913_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram913_run8.bind (run row17503Orientation.signs 8 0xa094a984a084908490a2a9418490a9809180409890a292a1a9419180a285905292a182a021a0))).map Grid.toRows)
private def box17503_12_gram913_run16 : Option (Grid 11) := box17503_12_gram913_run16Rows.map Grid.ofRows
private theorem box17503_12_gram913_run16_eq : (box17503_12_gram913_run8.bind (run row17503Orientation.signs 8 0xa094a984a084908490a2a9418490a9809180409890a292a1a9419180a285905292a182a021a0)) = box17503_12_gram913_run16 := by decide +kernel

private def box17503_12_gram913_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram913_run16.bind (run row17503Orientation.signs 8 0xa094a984a084908490a2a9418490a9809180409890a2))).map Grid.toRows)
private def box17503_12_gram913_run24 : Option (Grid 11) := box17503_12_gram913_run24Rows.map Grid.ofRows
private theorem box17503_12_gram913_run24_eq : (box17503_12_gram913_run16.bind (run row17503Orientation.signs 8 0xa094a984a084908490a2a9418490a9809180409890a2)) = box17503_12_gram913_run24 := by decide +kernel

private def box17503_12_gram913_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram913_run24.bind (run row17503Orientation.signs 3 0xa094a984a084))).map Grid.toRows)
private def box17503_12_gram913_run32 : Option (Grid 11) := box17503_12_gram913_run32Rows.map Grid.ofRows
private theorem box17503_12_gram913_run32_eq : (box17503_12_gram913_run24.bind (run row17503Orientation.signs 3 0xa094a984a084)) = box17503_12_gram913_run32 := by decide +kernel

private theorem box17503_12_gram913_run : box17503_12_gram911_right.bind (run row17503Orientation.signs 35 0xa094a984a084908490a2a9418490a9809180409890a292a1a9419180a285905292a182a021a0a28582a0a980a285908182a0958091a850a8908484a190a140a1a981a0818031) = box17503_12_gram913_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa094a984a084908490a2a9418490a9809180409890a292a1a9419180a285905292a182a021a0a28582a0a980a285908182a0958091a850a8908484a190a140a1a981a0818031 box17503_12_gram913_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa094a984a084908490a2a9418490a9809180409890a292a1a9419180a285905292a182a021a0a28582a0a980a285908182a0958091a8 box17503_12_gram913_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa094a984a084908490a2a9418490a9809180409890a292a1a9419180a285905292a182a021a0 box17503_12_gram913_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa094a984a084908490a2a9418490a9809180409890a2 box17503_12_gram913_run24_eq (box17503_12_gram913_run32_eq))))

def box17503_12_gram913 : Tree 11 := .close 35 0xa094a984a084908490a2a9418490a9809180409890a292a1a9419180a285905292a182a021a0a28582a0a980a285908182a0958091a850a8908484a190a140a1a981a0818031
private theorem box17503_12_gram913_checked : box17503_12_gram913.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram911_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram913_run (by decide +kernel)

def box17503_12_gram911 : Tree 11 := .split 2 0x91a8a285 1 8 (139477666303064) box17503_12_gram912 box17503_12_gram913
private theorem box17503_12_gram911_checked : box17503_12_gram911.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram910_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram911_run box17503_12_gram911_left_eq box17503_12_gram911_right_eq box17503_12_gram912_checked box17503_12_gram913_checked

private def box17503_12_gram914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram910_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25191a851a8a081))).map Grid.toRows)
private def box17503_12_gram914_run0 : Option (Grid 11) := box17503_12_gram914_run0Rows.map Grid.ofRows
private theorem box17503_12_gram914_run0_eq : (box17503_12_gram910_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25191a851a8a081)) = box17503_12_gram914_run0 := by decide +kernel

private def box17503_12_gram914_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram914_run0.bind (run row17503Orientation.signs 2 0xa28582a0))).map Grid.toRows)
private def box17503_12_gram914_run8 : Option (Grid 11) := box17503_12_gram914_run8Rows.map Grid.ofRows
private theorem box17503_12_gram914_run8_eq : (box17503_12_gram914_run0.bind (run row17503Orientation.signs 2 0xa28582a0)) = box17503_12_gram914_run8 := by decide +kernel

private theorem box17503_12_gram914_run : box17503_12_gram910_right.bind (run row17503Orientation.signs 10 0xa28582a0a28582a0a28582a0a25191a851a8a081) = box17503_12_gram914_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa28582a0a28582a0a28582a0a25191a851a8a081 box17503_12_gram914_run0_eq (box17503_12_gram914_run8_eq)

private def box17503_12_gram914_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram914_run8 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram914_left : Option (Grid 11) := box17503_12_gram914_leftRows.map Grid.ofRows
private theorem box17503_12_gram914_left_eq : splitChild? row17503Orientation.signs box17503_12_gram914_run8 0 0 1 8 (139477666303064) false = box17503_12_gram914_left := by decide +kernel

private def box17503_12_gram914_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram914_run8 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram914_right : Option (Grid 11) := box17503_12_gram914_rightRows.map Grid.ofRows
private theorem box17503_12_gram914_right_eq : splitChild? row17503Orientation.signs box17503_12_gram914_run8 0 0 1 8 (139477666303064) true = box17503_12_gram914_right := by decide +kernel

private def box17503_12_gram915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram914_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a0958050a891849084908384a19381a08140818031))).map Grid.toRows)
private def box17503_12_gram915_run0 : Option (Grid 11) := box17503_12_gram915_run0Rows.map Grid.ofRows
private theorem box17503_12_gram915_run0_eq : (box17503_12_gram914_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a0958050a891849084908384a19381a08140818031)) = box17503_12_gram915_run0 := by decide +kernel

private def box17503_12_gram915_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram915_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a0958050a8))).map Grid.toRows)
private def box17503_12_gram915_run8 : Option (Grid 11) := box17503_12_gram915_run8Rows.map Grid.ofRows
private theorem box17503_12_gram915_run8_eq : (box17503_12_gram915_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a0958050a8)) = box17503_12_gram915_run8 := by decide +kernel

private def box17503_12_gram915_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram915_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_12_gram915_run16 : Option (Grid 11) := box17503_12_gram915_run16Rows.map Grid.ofRows
private theorem box17503_12_gram915_run16_eq : (box17503_12_gram915_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_12_gram915_run16 := by decide +kernel

private theorem box17503_12_gram915_run : box17503_12_gram914_left.bind (run row17503Orientation.signs 17 0x809490a2905292a1a981408121a0958050a891849084908384a19381a08140818031) = box17503_12_gram915_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x809490a2905292a1a981408121a0958050a891849084908384a19381a08140818031 box17503_12_gram915_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a2905292a1a981408121a0958050a8 box17503_12_gram915_run8_eq (box17503_12_gram915_run16_eq))

def box17503_12_gram915 : Tree 11 := .close 17 0x809490a2905292a1a981408121a0958050a891849084908384a19381a08140818031
private theorem box17503_12_gram915_checked : box17503_12_gram915.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram914_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram915_run (by decide +kernel)

private def box17503_12_gram916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram914_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941954391a254a1a98193814381408121a053a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_12_gram916_run0 : Option (Grid 11) := box17503_12_gram916_run0Rows.map Grid.ofRows
private theorem box17503_12_gram916_run0_eq : (box17503_12_gram914_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941954391a254a1a98193814381408121a053a850a8918484a1a0818031)) = box17503_12_gram916_run0 := by decide +kernel

private def box17503_12_gram916_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram916_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941954391a254a1a98193814381))).map Grid.toRows)
private def box17503_12_gram916_run8 : Option (Grid 11) := box17503_12_gram916_run8Rows.map Grid.ofRows
private theorem box17503_12_gram916_run8_eq : (box17503_12_gram916_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941954391a254a1a98193814381)) = box17503_12_gram916_run8 := by decide +kernel

private def box17503_12_gram916_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram916_run8.bind (run row17503Orientation.signs 3 0x809490a29052))).map Grid.toRows)
private def box17503_12_gram916_run16 : Option (Grid 11) := box17503_12_gram916_run16Rows.map Grid.ofRows
private theorem box17503_12_gram916_run16_eq : (box17503_12_gram916_run8.bind (run row17503Orientation.signs 3 0x809490a29052)) = box17503_12_gram916_run16 := by decide +kernel

private theorem box17503_12_gram916_run : box17503_12_gram914_right.bind (run row17503Orientation.signs 19 0x809490a2905292a1a941954391a254a1a98193814381408121a053a850a8918484a1a0818031) = box17503_12_gram916_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x809490a2905292a1a941954391a254a1a98193814381408121a053a850a8918484a1a0818031 box17503_12_gram916_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x809490a2905292a1a941954391a254a1a98193814381 box17503_12_gram916_run8_eq (box17503_12_gram916_run16_eq))

def box17503_12_gram916 : Tree 11 := .close 19 0x809490a2905292a1a941954391a254a1a98193814381408121a053a850a8918484a1a0818031
private theorem box17503_12_gram916_checked : box17503_12_gram916.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram914_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram916_run (by decide +kernel)

def box17503_12_gram914 : Tree 11 := .split 10 0xa28582a0a28582a0a28582a0a25191a851a8a081 1 8 (139477666303064) box17503_12_gram915 box17503_12_gram916
private theorem box17503_12_gram914_checked : box17503_12_gram914.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram910_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram914_run box17503_12_gram914_left_eq box17503_12_gram914_right_eq box17503_12_gram915_checked box17503_12_gram916_checked

def box17503_12_gram910 : Tree 11 := .split 4 0xa041904191a451a4 8 10 (-112815980040714) box17503_12_gram911 box17503_12_gram914
private theorem box17503_12_gram910_checked : box17503_12_gram910.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram904_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram910_run box17503_12_gram910_left_eq box17503_12_gram910_right_eq box17503_12_gram911_checked box17503_12_gram914_checked

def box17503_12_gram904 : Tree 11 := .split 3 0x408184a18031 1 10 (112815980040712) box17503_12_gram905 box17503_12_gram910
private theorem box17503_12_gram904_checked : box17503_12_gram904.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram896_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram904_run box17503_12_gram904_left_eq box17503_12_gram904_right_eq box17503_12_gram905_checked box17503_12_gram910_checked

def box17503_12_gram896 : Tree 11 := .split 0 0x0 1 8 (127412003606019) box17503_12_gram897 box17503_12_gram904
theorem box17503_12_gram896_checked : box17503_12_gram896.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram862_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram896_run box17503_12_gram896_left_eq box17503_12_gram896_right_eq box17503_12_gram897_checked box17503_12_gram904_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
