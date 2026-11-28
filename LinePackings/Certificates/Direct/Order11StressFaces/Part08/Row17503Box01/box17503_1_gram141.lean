module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

/-! # Gram checks for row 17503 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_1_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram140_left.bind (run row17503Orientation.signs 2 0x40314381))).map Grid.toRows)
private def box17503_1_gram141_run0 : Option (Grid 11) := box17503_1_gram141_run0Rows.map Grid.ofRows
private theorem box17503_1_gram141_run0_eq : (box17503_1_gram140_left.bind (run row17503Orientation.signs 2 0x40314381)) = box17503_1_gram141_run0 := by decide +kernel

private theorem box17503_1_gram141_run : box17503_1_gram140_left.bind (run row17503Orientation.signs 2 0x40314381) = box17503_1_gram141_run0 :=
  box17503_1_gram141_run0_eq

private def box17503_1_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram141_run0 0 0 1 10 (65487321938682) false).map Grid.toRows)
private def box17503_1_gram141_left : Option (Grid 11) := box17503_1_gram141_leftRows.map Grid.ofRows
private theorem box17503_1_gram141_left_eq : splitChild? row17503Orientation.signs box17503_1_gram141_run0 0 0 1 10 (65487321938682) false = box17503_1_gram141_left := by decide +kernel

private def box17503_1_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram141_run0 0 0 1 10 (65487321938682) true).map Grid.toRows)
private def box17503_1_gram141_right : Option (Grid 11) := box17503_1_gram141_rightRows.map Grid.ofRows
private theorem box17503_1_gram141_right_eq : splitChild? row17503Orientation.signs box17503_1_gram141_run0 0 0 1 10 (65487321938682) true = box17503_1_gram141_right := by decide +kernel

private theorem box17503_1_gram142_run : box17503_1_gram141_left.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram141_left :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram141_left

private def box17503_1_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram141_left 0 0 8 10 (-117323378788146) false).map Grid.toRows)
private def box17503_1_gram142_left : Option (Grid 11) := box17503_1_gram142_leftRows.map Grid.ofRows
private theorem box17503_1_gram142_left_eq : splitChild? row17503Orientation.signs box17503_1_gram141_left 0 0 8 10 (-117323378788146) false = box17503_1_gram142_left := by decide +kernel

private def box17503_1_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram141_left 0 0 8 10 (-117323378788146) true).map Grid.toRows)
private def box17503_1_gram142_right : Option (Grid 11) := box17503_1_gram142_rightRows.map Grid.ofRows
private theorem box17503_1_gram142_right_eq : splitChild? row17503Orientation.signs box17503_1_gram141_left 0 0 8 10 (-117323378788146) true = box17503_1_gram142_right := by decide +kernel

private def box17503_1_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram142_left.bind (run row17503Orientation.signs 6 0xa041408175a853a882a584a1))).map Grid.toRows)
private def box17503_1_gram143_run0 : Option (Grid 11) := box17503_1_gram143_run0Rows.map Grid.ofRows
private theorem box17503_1_gram143_run0_eq : (box17503_1_gram142_left.bind (run row17503Orientation.signs 6 0xa041408175a853a882a584a1)) = box17503_1_gram143_run0 := by decide +kernel

private theorem box17503_1_gram143_run : box17503_1_gram142_left.bind (run row17503Orientation.signs 6 0xa041408175a853a882a584a1) = box17503_1_gram143_run0 :=
  box17503_1_gram143_run0_eq

private def box17503_1_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram143_run0 0 0 1 8 (119903842321146) false).map Grid.toRows)
private def box17503_1_gram143_left : Option (Grid 11) := box17503_1_gram143_leftRows.map Grid.ofRows
private theorem box17503_1_gram143_left_eq : splitChild? row17503Orientation.signs box17503_1_gram143_run0 0 0 1 8 (119903842321146) false = box17503_1_gram143_left := by decide +kernel

private def box17503_1_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram143_run0 0 0 1 8 (119903842321146) true).map Grid.toRows)
private def box17503_1_gram143_right : Option (Grid 11) := box17503_1_gram143_rightRows.map Grid.ofRows
private theorem box17503_1_gram143_right_eq : splitChild? row17503Orientation.signs box17503_1_gram143_run0 0 0 1 8 (119903842321146) true = box17503_1_gram143_right := by decide +kernel

private def box17503_1_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram143_left.bind (run row17503Orientation.signs 2 0x817387a1))).map Grid.toRows)
private def box17503_1_gram144_run0 : Option (Grid 11) := box17503_1_gram144_run0Rows.map Grid.ofRows
private theorem box17503_1_gram144_run0_eq : (box17503_1_gram143_left.bind (run row17503Orientation.signs 2 0x817387a1)) = box17503_1_gram144_run0 := by decide +kernel

private theorem box17503_1_gram144_run : box17503_1_gram143_left.bind (run row17503Orientation.signs 2 0x817387a1) = box17503_1_gram144_run0 :=
  box17503_1_gram144_run0_eq

def box17503_1_gram144 : Tree 11 := .close 2 0x817387a1
private theorem box17503_1_gram144_checked : box17503_1_gram144.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram143_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram144_run (by decide +kernel)

private def box17503_1_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram143_right.bind (run row17503Orientation.signs 8 0x97a4a982976274a192a172a182a021a0a980a2808270a0879276a285728597a47183708387a175a174a182a17481a25151a887a3518384a1a381a0818031))).map Grid.toRows)
private def box17503_1_gram145_run0 : Option (Grid 11) := box17503_1_gram145_run0Rows.map Grid.ofRows
private theorem box17503_1_gram145_run0_eq : (box17503_1_gram143_right.bind (run row17503Orientation.signs 8 0x97a4a982976274a192a172a182a021a0a980a2808270a0879276a285728597a47183708387a175a174a182a17481a25151a887a3518384a1a381a0818031)) = box17503_1_gram145_run0 := by decide +kernel

private def box17503_1_gram145_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram145_run0.bind (run row17503Orientation.signs 8 0x97a4a982976274a192a172a182a021a0a980a2808270a0879276a285728597a47183708387a175a174a182a17481))).map Grid.toRows)
private def box17503_1_gram145_run8 : Option (Grid 11) := box17503_1_gram145_run8Rows.map Grid.ofRows
private theorem box17503_1_gram145_run8_eq : (box17503_1_gram145_run0.bind (run row17503Orientation.signs 8 0x97a4a982976274a192a172a182a021a0a980a2808270a0879276a285728597a47183708387a175a174a182a17481)) = box17503_1_gram145_run8 := by decide +kernel

private def box17503_1_gram145_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram145_run8.bind (run row17503Orientation.signs 8 0x97a4a982976274a192a172a182a021a0a980a2808270a0879276a2857285))).map Grid.toRows)
private def box17503_1_gram145_run16 : Option (Grid 11) := box17503_1_gram145_run16Rows.map Grid.ofRows
private theorem box17503_1_gram145_run16_eq : (box17503_1_gram145_run8.bind (run row17503Orientation.signs 8 0x97a4a982976274a192a172a182a021a0a980a2808270a0879276a2857285)) = box17503_1_gram145_run16 := by decide +kernel

private def box17503_1_gram145_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram145_run16.bind (run row17503Orientation.signs 7 0x97a4a982976274a192a172a182a0))).map Grid.toRows)
private def box17503_1_gram145_run24 : Option (Grid 11) := box17503_1_gram145_run24Rows.map Grid.ofRows
private theorem box17503_1_gram145_run24_eq : (box17503_1_gram145_run16.bind (run row17503Orientation.signs 7 0x97a4a982976274a192a172a182a0)) = box17503_1_gram145_run24 := by decide +kernel

private theorem box17503_1_gram145_run : box17503_1_gram143_right.bind (run row17503Orientation.signs 31 0x97a4a982976274a192a172a182a021a0a980a2808270a0879276a285728597a47183708387a175a174a182a17481a25151a887a3518384a1a381a0818031) = box17503_1_gram145_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x97a4a982976274a192a172a182a021a0a980a2808270a0879276a285728597a47183708387a175a174a182a17481a25151a887a3518384a1a381a0818031 box17503_1_gram145_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x97a4a982976274a192a172a182a021a0a980a2808270a0879276a285728597a47183708387a175a174a182a17481 box17503_1_gram145_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x97a4a982976274a192a172a182a021a0a980a2808270a0879276a2857285 box17503_1_gram145_run16_eq (box17503_1_gram145_run24_eq)))

def box17503_1_gram145 : Tree 11 := .close 31 0x97a4a982976274a192a172a182a021a0a980a2808270a0879276a285728597a47183708387a175a174a182a17481a25151a887a3518384a1a381a0818031
private theorem box17503_1_gram145_checked : box17503_1_gram145.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram143_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram145_run (by decide +kernel)

def box17503_1_gram143 : Tree 11 := .split 6 0xa041408175a853a882a584a1 1 8 (119903842321146) box17503_1_gram144 box17503_1_gram145
private theorem box17503_1_gram143_checked : box17503_1_gram143.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram142_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram143_run box17503_1_gram143_left_eq box17503_1_gram143_right_eq box17503_1_gram144_checked box17503_1_gram145_checked

private def box17503_1_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram142_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_1_gram146_run0 : Option (Grid 11) := box17503_1_gram146_run0Rows.map Grid.ofRows
private theorem box17503_1_gram146_run0_eq : (box17503_1_gram142_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_1_gram146_run0 := by decide +kernel

private theorem box17503_1_gram146_run : box17503_1_gram142_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_1_gram146_run0 :=
  box17503_1_gram146_run0_eq

def box17503_1_gram146 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_1_gram146_checked : box17503_1_gram146.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram142_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram146_run (by decide +kernel)

def box17503_1_gram142 : Tree 11 := .split 0 0x0 8 10 (-117323378788146) box17503_1_gram143 box17503_1_gram146
private theorem box17503_1_gram142_checked : box17503_1_gram142.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram141_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram142_run box17503_1_gram142_left_eq box17503_1_gram142_right_eq box17503_1_gram143_checked box17503_1_gram146_checked

private theorem box17503_1_gram147_run : box17503_1_gram141_right.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram141_right :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram141_right

private def box17503_1_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram141_right 0 0 8 10 (-117323378788146) false).map Grid.toRows)
private def box17503_1_gram147_left : Option (Grid 11) := box17503_1_gram147_leftRows.map Grid.ofRows
private theorem box17503_1_gram147_left_eq : splitChild? row17503Orientation.signs box17503_1_gram141_right 0 0 8 10 (-117323378788146) false = box17503_1_gram147_left := by decide +kernel

private def box17503_1_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram141_right 0 0 8 10 (-117323378788146) true).map Grid.toRows)
private def box17503_1_gram147_right : Option (Grid 11) := box17503_1_gram147_rightRows.map Grid.ofRows
private theorem box17503_1_gram147_right_eq : splitChild? row17503Orientation.signs box17503_1_gram141_right 0 0 8 10 (-117323378788146) true = box17503_1_gram147_right := by decide +kernel

private def box17503_1_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram147_left.bind (run row17503Orientation.signs 5 0xa041408175a882a584a1))).map Grid.toRows)
private def box17503_1_gram148_run0 : Option (Grid 11) := box17503_1_gram148_run0Rows.map Grid.ofRows
private theorem box17503_1_gram148_run0_eq : (box17503_1_gram147_left.bind (run row17503Orientation.signs 5 0xa041408175a882a584a1)) = box17503_1_gram148_run0 := by decide +kernel

private theorem box17503_1_gram148_run : box17503_1_gram147_left.bind (run row17503Orientation.signs 5 0xa041408175a882a584a1) = box17503_1_gram148_run0 :=
  box17503_1_gram148_run0_eq

private def box17503_1_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram148_run0 0 0 1 8 (119903842321146) false).map Grid.toRows)
private def box17503_1_gram148_left : Option (Grid 11) := box17503_1_gram148_leftRows.map Grid.ofRows
private theorem box17503_1_gram148_left_eq : splitChild? row17503Orientation.signs box17503_1_gram148_run0 0 0 1 8 (119903842321146) false = box17503_1_gram148_left := by decide +kernel

private def box17503_1_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram148_run0 0 0 1 8 (119903842321146) true).map Grid.toRows)
private def box17503_1_gram148_right : Option (Grid 11) := box17503_1_gram148_rightRows.map Grid.ofRows
private theorem box17503_1_gram148_right_eq : splitChild? row17503Orientation.signs box17503_1_gram148_run0 0 0 1 8 (119903842321146) true = box17503_1_gram148_right := by decide +kernel

private def box17503_1_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram148_left.bind (run row17503Orientation.signs 8 0x9276728575a192a19781a2818271a251a9802180215050a85187a0877183708387a175a8918487a3518350a284a1a381a08187318031))).map Grid.toRows)
private def box17503_1_gram149_run0 : Option (Grid 11) := box17503_1_gram149_run0Rows.map Grid.ofRows
private theorem box17503_1_gram149_run0_eq : (box17503_1_gram148_left.bind (run row17503Orientation.signs 8 0x9276728575a192a19781a2818271a251a9802180215050a85187a0877183708387a175a8918487a3518350a284a1a381a08187318031)) = box17503_1_gram149_run0 := by decide +kernel

private def box17503_1_gram149_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram149_run0.bind (run row17503Orientation.signs 8 0x9276728575a192a19781a2818271a251a9802180215050a85187a0877183708387a175a89184))).map Grid.toRows)
private def box17503_1_gram149_run8 : Option (Grid 11) := box17503_1_gram149_run8Rows.map Grid.ofRows
private theorem box17503_1_gram149_run8_eq : (box17503_1_gram149_run0.bind (run row17503Orientation.signs 8 0x9276728575a192a19781a2818271a251a9802180215050a85187a0877183708387a175a89184)) = box17503_1_gram149_run8 := by decide +kernel

private def box17503_1_gram149_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram149_run8.bind (run row17503Orientation.signs 8 0x9276728575a192a19781a2818271a251a98021802150))).map Grid.toRows)
private def box17503_1_gram149_run16 : Option (Grid 11) := box17503_1_gram149_run16Rows.map Grid.ofRows
private theorem box17503_1_gram149_run16_eq : (box17503_1_gram149_run8.bind (run row17503Orientation.signs 8 0x9276728575a192a19781a2818271a251a98021802150)) = box17503_1_gram149_run16 := by decide +kernel

private def box17503_1_gram149_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram149_run16.bind (run row17503Orientation.signs 3 0x9276728575a1))).map Grid.toRows)
private def box17503_1_gram149_run24 : Option (Grid 11) := box17503_1_gram149_run24Rows.map Grid.ofRows
private theorem box17503_1_gram149_run24_eq : (box17503_1_gram149_run16.bind (run row17503Orientation.signs 3 0x9276728575a1)) = box17503_1_gram149_run24 := by decide +kernel

private theorem box17503_1_gram149_run : box17503_1_gram148_left.bind (run row17503Orientation.signs 27 0x9276728575a192a19781a2818271a251a9802180215050a85187a0877183708387a175a8918487a3518350a284a1a381a08187318031) = box17503_1_gram149_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x9276728575a192a19781a2818271a251a9802180215050a85187a0877183708387a175a8918487a3518350a284a1a381a08187318031 box17503_1_gram149_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x9276728575a192a19781a2818271a251a9802180215050a85187a0877183708387a175a89184 box17503_1_gram149_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x9276728575a192a19781a2818271a251a98021802150 box17503_1_gram149_run16_eq (box17503_1_gram149_run24_eq)))

def box17503_1_gram149 : Tree 11 := .close 27 0x9276728575a192a19781a2818271a251a9802180215050a85187a0877183708387a175a8918487a3518350a284a1a381a08187318031
private theorem box17503_1_gram149_checked : box17503_1_gram149.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram148_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram149_run (by decide +kernel)

private def box17503_1_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram148_right.bind (run row17503Orientation.signs 3 0x518353a88031))).map Grid.toRows)
private def box17503_1_gram150_run0 : Option (Grid 11) := box17503_1_gram150_run0Rows.map Grid.ofRows
private theorem box17503_1_gram150_run0_eq : (box17503_1_gram148_right.bind (run row17503Orientation.signs 3 0x518353a88031)) = box17503_1_gram150_run0 := by decide +kernel

private theorem box17503_1_gram150_run : box17503_1_gram148_right.bind (run row17503Orientation.signs 3 0x518353a88031) = box17503_1_gram150_run0 :=
  box17503_1_gram150_run0_eq

private def box17503_1_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram150_run0 0 0 1 10 (78446336151048) false).map Grid.toRows)
private def box17503_1_gram150_left : Option (Grid 11) := box17503_1_gram150_leftRows.map Grid.ofRows
private theorem box17503_1_gram150_left_eq : splitChild? row17503Orientation.signs box17503_1_gram150_run0 0 0 1 10 (78446336151048) false = box17503_1_gram150_left := by decide +kernel

private def box17503_1_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram150_run0 0 0 1 10 (78446336151048) true).map Grid.toRows)
private def box17503_1_gram150_right : Option (Grid 11) := box17503_1_gram150_rightRows.map Grid.ofRows
private theorem box17503_1_gram150_right_eq : splitChild? row17503Orientation.signs box17503_1_gram150_run0 0 0 1 10 (78446336151048) true = box17503_1_gram150_right := by decide +kernel

private def box17503_1_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram150_left.bind (run row17503Orientation.signs 8 0x21a99276a2859184a97474a192a1a9819781a251725184a082705187a08771a49184708387a175a174a172a174814081a25184a051a8518787a375a184a140a1a381a081))).map Grid.toRows)
private def box17503_1_gram151_run0 : Option (Grid 11) := box17503_1_gram151_run0Rows.map Grid.ofRows
private theorem box17503_1_gram151_run0_eq : (box17503_1_gram150_left.bind (run row17503Orientation.signs 8 0x21a99276a2859184a97474a192a1a9819781a251725184a082705187a08771a49184708387a175a174a172a174814081a25184a051a8518787a375a184a140a1a381a081)) = box17503_1_gram151_run0 := by decide +kernel

private def box17503_1_gram151_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram151_run0.bind (run row17503Orientation.signs 8 0x21a99276a2859184a97474a192a1a9819781a251725184a082705187a08771a49184708387a175a174a172a174814081a25184a0))).map Grid.toRows)
private def box17503_1_gram151_run8 : Option (Grid 11) := box17503_1_gram151_run8Rows.map Grid.ofRows
private theorem box17503_1_gram151_run8_eq : (box17503_1_gram151_run0.bind (run row17503Orientation.signs 8 0x21a99276a2859184a97474a192a1a9819781a251725184a082705187a08771a49184708387a175a174a172a174814081a25184a0)) = box17503_1_gram151_run8 := by decide +kernel

private def box17503_1_gram151_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram151_run8.bind (run row17503Orientation.signs 8 0x21a99276a2859184a97474a192a1a9819781a251725184a082705187a08771a491847083))).map Grid.toRows)
private def box17503_1_gram151_run16 : Option (Grid 11) := box17503_1_gram151_run16Rows.map Grid.ofRows
private theorem box17503_1_gram151_run16_eq : (box17503_1_gram151_run8.bind (run row17503Orientation.signs 8 0x21a99276a2859184a97474a192a1a9819781a251725184a082705187a08771a491847083)) = box17503_1_gram151_run16 := by decide +kernel

private def box17503_1_gram151_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram151_run16.bind (run row17503Orientation.signs 8 0x21a99276a2859184a97474a192a1a9819781a251))).map Grid.toRows)
private def box17503_1_gram151_run24 : Option (Grid 11) := box17503_1_gram151_run24Rows.map Grid.ofRows
private theorem box17503_1_gram151_run24_eq : (box17503_1_gram151_run16.bind (run row17503Orientation.signs 8 0x21a99276a2859184a97474a192a1a9819781a251)) = box17503_1_gram151_run24 := by decide +kernel

private def box17503_1_gram151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram151_run24.bind (run row17503Orientation.signs 2 0x21a99276))).map Grid.toRows)
private def box17503_1_gram151_run32 : Option (Grid 11) := box17503_1_gram151_run32Rows.map Grid.ofRows
private theorem box17503_1_gram151_run32_eq : (box17503_1_gram151_run24.bind (run row17503Orientation.signs 2 0x21a99276)) = box17503_1_gram151_run32 := by decide +kernel

private theorem box17503_1_gram151_run : box17503_1_gram150_left.bind (run row17503Orientation.signs 34 0x21a99276a2859184a97474a192a1a9819781a251725184a082705187a08771a49184708387a175a174a172a174814081a25184a051a8518787a375a184a140a1a381a081) = box17503_1_gram151_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x21a99276a2859184a97474a192a1a9819781a251725184a082705187a08771a49184708387a175a174a172a174814081a25184a051a8518787a375a184a140a1a381a081 box17503_1_gram151_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x21a99276a2859184a97474a192a1a9819781a251725184a082705187a08771a49184708387a175a174a172a174814081a25184a0 box17503_1_gram151_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x21a99276a2859184a97474a192a1a9819781a251725184a082705187a08771a491847083 box17503_1_gram151_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x21a99276a2859184a97474a192a1a9819781a251 box17503_1_gram151_run24_eq (box17503_1_gram151_run32_eq))))

def box17503_1_gram151 : Tree 11 := .close 34 0x21a99276a2859184a97474a192a1a9819781a251725184a082705187a08771a49184708387a175a174a172a174814081a25184a051a8518787a375a184a140a1a381a081
private theorem box17503_1_gram151_checked : box17503_1_gram151.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram150_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram151_run (by decide +kernel)

private def box17503_1_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram150_right.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97482a08270a07375a19781a371a2517251703175a851a8518771a49184708387a175a174a1748151a851a487a384a1a381a371))).map Grid.toRows)
private def box17503_1_gram152_run0 : Option (Grid 11) := box17503_1_gram152_run0Rows.map Grid.ofRows
private theorem box17503_1_gram152_run0_eq : (box17503_1_gram150_right.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97482a08270a07375a19781a371a2517251703175a851a8518771a49184708387a175a174a1748151a851a487a384a1a381a371)) = box17503_1_gram152_run0 := by decide +kernel

private def box17503_1_gram152_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram152_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97482a08270a07375a19781a371a2517251703175a851a8518771a49184708387a175a1))).map Grid.toRows)
private def box17503_1_gram152_run8 : Option (Grid 11) := box17503_1_gram152_run8Rows.map Grid.ofRows
private theorem box17503_1_gram152_run8_eq : (box17503_1_gram152_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97482a08270a07375a19781a371a2517251703175a851a8518771a49184708387a175a1)) = box17503_1_gram152_run8 := by decide +kernel

private def box17503_1_gram152_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram152_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97482a08270a07375a19781a371a25172517031))).map Grid.toRows)
private def box17503_1_gram152_run16 : Option (Grid 11) := box17503_1_gram152_run16Rows.map Grid.ofRows
private theorem box17503_1_gram152_run16_eq : (box17503_1_gram152_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97482a08270a07375a19781a371a25172517031)) = box17503_1_gram152_run16 := by decide +kernel

private def box17503_1_gram152_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram152_run16.bind (run row17503Orientation.signs 7 0xa21021a99276a2857285a97482a0))).map Grid.toRows)
private def box17503_1_gram152_run24 : Option (Grid 11) := box17503_1_gram152_run24Rows.map Grid.ofRows
private theorem box17503_1_gram152_run24_eq : (box17503_1_gram152_run16.bind (run row17503Orientation.signs 7 0xa21021a99276a2857285a97482a0)) = box17503_1_gram152_run24 := by decide +kernel

private theorem box17503_1_gram152_run : box17503_1_gram150_right.bind (run row17503Orientation.signs 31 0xa21021a99276a2857285a97482a08270a07375a19781a371a2517251703175a851a8518771a49184708387a175a174a1748151a851a487a384a1a381a371) = box17503_1_gram152_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa21021a99276a2857285a97482a08270a07375a19781a371a2517251703175a851a8518771a49184708387a175a174a1748151a851a487a384a1a381a371 box17503_1_gram152_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa21021a99276a2857285a97482a08270a07375a19781a371a2517251703175a851a8518771a49184708387a175a1 box17503_1_gram152_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa21021a99276a2857285a97482a08270a07375a19781a371a25172517031 box17503_1_gram152_run16_eq (box17503_1_gram152_run24_eq)))

def box17503_1_gram152 : Tree 11 := .close 31 0xa21021a99276a2857285a97482a08270a07375a19781a371a2517251703175a851a8518771a49184708387a175a174a1748151a851a487a384a1a381a371
private theorem box17503_1_gram152_checked : box17503_1_gram152.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram150_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram152_run (by decide +kernel)

def box17503_1_gram150 : Tree 11 := .split 3 0x518353a88031 1 10 (78446336151048) box17503_1_gram151 box17503_1_gram152
private theorem box17503_1_gram150_checked : box17503_1_gram150.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram148_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram150_run box17503_1_gram150_left_eq box17503_1_gram150_right_eq box17503_1_gram151_checked box17503_1_gram152_checked

def box17503_1_gram148 : Tree 11 := .split 5 0xa041408175a882a584a1 1 8 (119903842321146) box17503_1_gram149 box17503_1_gram150
private theorem box17503_1_gram148_checked : box17503_1_gram148.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram147_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram148_run box17503_1_gram148_left_eq box17503_1_gram148_right_eq box17503_1_gram149_checked box17503_1_gram150_checked

private def box17503_1_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram147_right.bind (run row17503Orientation.signs 5 0xa041408153a884a1a381))).map Grid.toRows)
private def box17503_1_gram153_run0 : Option (Grid 11) := box17503_1_gram153_run0Rows.map Grid.ofRows
private theorem box17503_1_gram153_run0_eq : (box17503_1_gram147_right.bind (run row17503Orientation.signs 5 0xa041408153a884a1a381)) = box17503_1_gram153_run0 := by decide +kernel

private theorem box17503_1_gram153_run : box17503_1_gram147_right.bind (run row17503Orientation.signs 5 0xa041408153a884a1a381) = box17503_1_gram153_run0 :=
  box17503_1_gram153_run0_eq

private def box17503_1_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram153_run0 0 0 1 8 (119903842321146) false).map Grid.toRows)
private def box17503_1_gram153_left : Option (Grid 11) := box17503_1_gram153_leftRows.map Grid.ofRows
private theorem box17503_1_gram153_left_eq : splitChild? row17503Orientation.signs box17503_1_gram153_run0 0 0 1 8 (119903842321146) false = box17503_1_gram153_left := by decide +kernel

private def box17503_1_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram153_run0 0 0 1 8 (119903842321146) true).map Grid.toRows)
private def box17503_1_gram153_right : Option (Grid 11) := box17503_1_gram153_rightRows.map Grid.ofRows
private theorem box17503_1_gram153_right_eq : splitChild? row17503Orientation.signs box17503_1_gram153_run0 0 0 1 8 (119903842321146) true = box17503_1_gram153_right := by decide +kernel

private def box17503_1_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram153_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_1_gram154_run0 : Option (Grid 11) := box17503_1_gram154_run0Rows.map Grid.ofRows
private theorem box17503_1_gram154_run0_eq : (box17503_1_gram153_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_1_gram154_run0 := by decide +kernel

private theorem box17503_1_gram154_run : box17503_1_gram153_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_1_gram154_run0 :=
  box17503_1_gram154_run0_eq

def box17503_1_gram154 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_1_gram154_checked : box17503_1_gram154.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram153_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram154_run (by decide +kernel)

private def box17503_1_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram153_right.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a2859184a97450a275a174a182a197817481a2517251873184a0215075a851a850a85187a08791847183708387a175a1408184a075a887a3518384a1a381a08140818031))).map Grid.toRows)
private def box17503_1_gram155_run0 : Option (Grid 11) := box17503_1_gram155_run0Rows.map Grid.ofRows
private theorem box17503_1_gram155_run0_eq : (box17503_1_gram153_right.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a2859184a97450a275a174a182a197817481a2517251873184a0215075a851a850a85187a08791847183708387a175a1408184a075a887a3518384a1a381a08140818031)) = box17503_1_gram155_run0 := by decide +kernel

private def box17503_1_gram155_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram155_run0.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a2859184a97450a275a174a182a197817481a2517251873184a0215075a851a850a85187a08791847183708387a175a1408184a0))).map Grid.toRows)
private def box17503_1_gram155_run8 : Option (Grid 11) := box17503_1_gram155_run8Rows.map Grid.ofRows
private theorem box17503_1_gram155_run8_eq : (box17503_1_gram155_run0.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a2859184a97450a275a174a182a197817481a2517251873184a0215075a851a850a85187a08791847183708387a175a1408184a0)) = box17503_1_gram155_run8 := by decide +kernel

private def box17503_1_gram155_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram155_run8.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a2859184a97450a275a174a182a197817481a2517251873184a0215075a851a850a85187))).map Grid.toRows)
private def box17503_1_gram155_run16 : Option (Grid 11) := box17503_1_gram155_run16Rows.map Grid.ofRows
private theorem box17503_1_gram155_run16_eq : (box17503_1_gram155_run8.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a2859184a97450a275a174a182a197817481a2517251873184a0215075a851a850a85187)) = box17503_1_gram155_run16 := by decide +kernel

private def box17503_1_gram155_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram155_run16.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a2859184a97450a275a174a182a197817481a251))).map Grid.toRows)
private def box17503_1_gram155_run24 : Option (Grid 11) := box17503_1_gram155_run24Rows.map Grid.ofRows
private theorem box17503_1_gram155_run24_eq : (box17503_1_gram155_run16.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a2859184a97450a275a174a182a197817481a251)) = box17503_1_gram155_run24 := by decide +kernel

private def box17503_1_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram155_run24.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a2859184))).map Grid.toRows)
private def box17503_1_gram155_run32 : Option (Grid 11) := box17503_1_gram155_run32Rows.map Grid.ofRows
private theorem box17503_1_gram155_run32_eq : (box17503_1_gram155_run24.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a2859184)) = box17503_1_gram155_run32 := by decide +kernel

private theorem box17503_1_gram155_run : box17503_1_gram153_right.bind (run row17503Orientation.signs 40 0x521021a950a85187a0879276a2859184a97450a275a174a182a197817481a2517251873184a0215075a851a850a85187a08791847183708387a175a1408184a075a887a3518384a1a381a08140818031) = box17503_1_gram155_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x521021a950a85187a0879276a2859184a97450a275a174a182a197817481a2517251873184a0215075a851a850a85187a08791847183708387a175a1408184a075a887a3518384a1a381a08140818031 box17503_1_gram155_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x521021a950a85187a0879276a2859184a97450a275a174a182a197817481a2517251873184a0215075a851a850a85187a08791847183708387a175a1408184a0 box17503_1_gram155_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x521021a950a85187a0879276a2859184a97450a275a174a182a197817481a2517251873184a0215075a851a850a85187 box17503_1_gram155_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x521021a950a85187a0879276a2859184a97450a275a174a182a197817481a251 box17503_1_gram155_run24_eq (box17503_1_gram155_run32_eq))))

def box17503_1_gram155 : Tree 11 := .close 40 0x521021a950a85187a0879276a2859184a97450a275a174a182a197817481a2517251873184a0215075a851a850a85187a08791847183708387a175a1408184a075a887a3518384a1a381a08140818031
private theorem box17503_1_gram155_checked : box17503_1_gram155.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram153_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram155_run (by decide +kernel)

def box17503_1_gram153 : Tree 11 := .split 5 0xa041408153a884a1a381 1 8 (119903842321146) box17503_1_gram154 box17503_1_gram155
private theorem box17503_1_gram153_checked : box17503_1_gram153.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram147_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram153_run box17503_1_gram153_left_eq box17503_1_gram153_right_eq box17503_1_gram154_checked box17503_1_gram155_checked

def box17503_1_gram147 : Tree 11 := .split 0 0x0 8 10 (-117323378788146) box17503_1_gram148 box17503_1_gram153
private theorem box17503_1_gram147_checked : box17503_1_gram147.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram141_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram147_run box17503_1_gram147_left_eq box17503_1_gram147_right_eq box17503_1_gram148_checked box17503_1_gram153_checked

def box17503_1_gram141 : Tree 11 := .split 2 0x40314381 1 10 (65487321938682) box17503_1_gram142 box17503_1_gram147
theorem box17503_1_gram141_checked : box17503_1_gram141.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram140_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram141_run box17503_1_gram141_left_eq box17503_1_gram141_right_eq box17503_1_gram142_checked box17503_1_gram147_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
