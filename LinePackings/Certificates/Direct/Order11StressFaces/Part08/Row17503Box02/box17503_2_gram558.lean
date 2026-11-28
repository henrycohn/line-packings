module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

/-! # Gram checks for row 17503 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_2_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram557_left.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_2_gram558_run0 : Option (Grid 11) := box17503_2_gram558_run0Rows.map Grid.ofRows
private theorem box17503_2_gram558_run0_eq : (box17503_2_gram557_left.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_2_gram558_run0 := by decide +kernel

private theorem box17503_2_gram558_run : box17503_2_gram557_left.bind (run row17503Orientation.signs 1 0x91a8) = box17503_2_gram558_run0 :=
  box17503_2_gram558_run0_eq

private def box17503_2_gram558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram558_run0 0 0 1 8 (136484381149914) false).map Grid.toRows)
private def box17503_2_gram558_left : Option (Grid 11) := box17503_2_gram558_leftRows.map Grid.ofRows
private theorem box17503_2_gram558_left_eq : splitChild? row17503Orientation.signs box17503_2_gram558_run0 0 0 1 8 (136484381149914) false = box17503_2_gram558_left := by decide +kernel

private def box17503_2_gram558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram558_run0 0 0 1 8 (136484381149914) true).map Grid.toRows)
private def box17503_2_gram558_right : Option (Grid 11) := box17503_2_gram558_rightRows.map Grid.ofRows
private theorem box17503_2_gram558_right_eq : splitChild? row17503Orientation.signs box17503_2_gram558_run0 0 0 1 8 (136484381149914) true = box17503_2_gram558_right := by decide +kernel

private def box17503_2_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram558_left.bind (run row17503Orientation.signs 6 0x91a4a980903191a493818031))).map Grid.toRows)
private def box17503_2_gram559_run0 : Option (Grid 11) := box17503_2_gram559_run0Rows.map Grid.ofRows
private theorem box17503_2_gram559_run0_eq : (box17503_2_gram558_left.bind (run row17503Orientation.signs 6 0x91a4a980903191a493818031)) = box17503_2_gram559_run0 := by decide +kernel

private theorem box17503_2_gram559_run : box17503_2_gram558_left.bind (run row17503Orientation.signs 6 0x91a4a980903191a493818031) = box17503_2_gram559_run0 :=
  box17503_2_gram559_run0_eq

private def box17503_2_gram559_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram559_run0 0 0 1 10 (169684363381540) false).map Grid.toRows)
private def box17503_2_gram559_left : Option (Grid 11) := box17503_2_gram559_leftRows.map Grid.ofRows
private theorem box17503_2_gram559_left_eq : splitChild? row17503Orientation.signs box17503_2_gram559_run0 0 0 1 10 (169684363381540) false = box17503_2_gram559_left := by decide +kernel

private def box17503_2_gram559_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram559_run0 0 0 1 10 (169684363381540) true).map Grid.toRows)
private def box17503_2_gram559_right : Option (Grid 11) := box17503_2_gram559_rightRows.map Grid.ofRows
private theorem box17503_2_gram559_right_eq : splitChild? row17503Orientation.signs box17503_2_gram559_run0 0 0 1 10 (169684363381540) true = box17503_2_gram559_right := by decide +kernel

private theorem box17503_2_gram560_run : box17503_2_gram559_left.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram559_left :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram559_left

private def box17503_2_gram560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram559_left 0 0 8 10 (-169684363381541) false).map Grid.toRows)
private def box17503_2_gram560_left : Option (Grid 11) := box17503_2_gram560_leftRows.map Grid.ofRows
private theorem box17503_2_gram560_left_eq : splitChild? row17503Orientation.signs box17503_2_gram559_left 0 0 8 10 (-169684363381541) false = box17503_2_gram560_left := by decide +kernel

private def box17503_2_gram560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram559_left 0 0 8 10 (-169684363381541) true).map Grid.toRows)
private def box17503_2_gram560_right : Option (Grid 11) := box17503_2_gram560_rightRows.map Grid.ofRows
private theorem box17503_2_gram560_right_eq : splitChild? row17503Orientation.signs box17503_2_gram559_left 0 0 8 10 (-169684363381541) true = box17503_2_gram560_right := by decide +kernel

private def box17503_2_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram560_left.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_2_gram561_run0 : Option (Grid 11) := box17503_2_gram561_run0Rows.map Grid.ofRows
private theorem box17503_2_gram561_run0_eq : (box17503_2_gram560_left.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_2_gram561_run0 := by decide +kernel

private theorem box17503_2_gram561_run : box17503_2_gram560_left.bind (run row17503Orientation.signs 1 0x91a8) = box17503_2_gram561_run0 :=
  box17503_2_gram561_run0_eq

def box17503_2_gram561 : Tree 11 := .close 1 0x91a8
private theorem box17503_2_gram561_checked : box17503_2_gram561.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram560_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram561_run (by decide +kernel)

private def box17503_2_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram560_right.bind (run row17503Orientation.signs 8 0x619464a953a882a5a285a94182a5a28591a4a941))).map Grid.toRows)
private def box17503_2_gram562_run0 : Option (Grid 11) := box17503_2_gram562_run0Rows.map Grid.ofRows
private theorem box17503_2_gram562_run0_eq : (box17503_2_gram560_right.bind (run row17503Orientation.signs 8 0x619464a953a882a5a285a94182a5a28591a4a941)) = box17503_2_gram562_run0 := by decide +kernel

private def box17503_2_gram562_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram562_run0.bind (run row17503Orientation.signs 2 0x619464a9))).map Grid.toRows)
private def box17503_2_gram562_run8 : Option (Grid 11) := box17503_2_gram562_run8Rows.map Grid.ofRows
private theorem box17503_2_gram562_run8_eq : (box17503_2_gram562_run0.bind (run row17503Orientation.signs 2 0x619464a9)) = box17503_2_gram562_run8 := by decide +kernel

private theorem box17503_2_gram562_run : box17503_2_gram560_right.bind (run row17503Orientation.signs 10 0x619464a953a882a5a285a94182a5a28591a4a941) = box17503_2_gram562_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x619464a953a882a5a285a94182a5a28591a4a941 box17503_2_gram562_run0_eq (box17503_2_gram562_run8_eq)

private def box17503_2_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram562_run8 0 0 1 8 (116043920361235) false).map Grid.toRows)
private def box17503_2_gram562_left : Option (Grid 11) := box17503_2_gram562_leftRows.map Grid.ofRows
private theorem box17503_2_gram562_left_eq : splitChild? row17503Orientation.signs box17503_2_gram562_run8 0 0 1 8 (116043920361235) false = box17503_2_gram562_left := by decide +kernel

private def box17503_2_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram562_run8 0 0 1 8 (116043920361235) true).map Grid.toRows)
private def box17503_2_gram562_right : Option (Grid 11) := box17503_2_gram562_rightRows.map Grid.ofRows
private theorem box17503_2_gram562_right_eq : splitChild? row17503Orientation.signs box17503_2_gram562_run8 0 0 1 8 (116043920361235) true = box17503_2_gram562_right := by decide +kernel

private def box17503_2_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram562_left.bind (run row17503Orientation.signs 8 0x321032a9219882a7a28582717261a321218061207296718387a192a1938180312180))).map Grid.toRows)
private def box17503_2_gram563_run0 : Option (Grid 11) := box17503_2_gram563_run0Rows.map Grid.ofRows
private theorem box17503_2_gram563_run0_eq : (box17503_2_gram562_left.bind (run row17503Orientation.signs 8 0x321032a9219882a7a28582717261a321218061207296718387a192a1938180312180)) = box17503_2_gram563_run0 := by decide +kernel

private def box17503_2_gram563_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram563_run0.bind (run row17503Orientation.signs 8 0x321032a9219882a7a28582717261a3212180))).map Grid.toRows)
private def box17503_2_gram563_run8 : Option (Grid 11) := box17503_2_gram563_run8Rows.map Grid.ofRows
private theorem box17503_2_gram563_run8_eq : (box17503_2_gram563_run0.bind (run row17503Orientation.signs 8 0x321032a9219882a7a28582717261a3212180)) = box17503_2_gram563_run8 := by decide +kernel

private def box17503_2_gram563_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram563_run8.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_2_gram563_run16 : Option (Grid 11) := box17503_2_gram563_run16Rows.map Grid.ofRows
private theorem box17503_2_gram563_run16_eq : (box17503_2_gram563_run8.bind (run row17503Orientation.signs 1 0x3210)) = box17503_2_gram563_run16 := by decide +kernel

private theorem box17503_2_gram563_run : box17503_2_gram562_left.bind (run row17503Orientation.signs 17 0x321032a9219882a7a28582717261a321218061207296718387a192a1938180312180) = box17503_2_gram563_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x321032a9219882a7a28582717261a321218061207296718387a192a1938180312180 box17503_2_gram563_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a9219882a7a28582717261a3212180 box17503_2_gram563_run8_eq (box17503_2_gram563_run16_eq))

def box17503_2_gram563 : Tree 11 := .close 17 0x321032a9219882a7a28582717261a321218061207296718387a192a1938180312180
private theorem box17503_2_gram563_checked : box17503_2_gram563.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram562_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram563_run (by decide +kernel)

private def box17503_2_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram562_right.bind (run row17503Orientation.signs 8 0x217661946152657172512180213064a932a961a975a891a8519895a3718387a1a981a38193818031))).map Grid.toRows)
private def box17503_2_gram564_run0 : Option (Grid 11) := box17503_2_gram564_run0Rows.map Grid.ofRows
private theorem box17503_2_gram564_run0_eq : (box17503_2_gram562_right.bind (run row17503Orientation.signs 8 0x217661946152657172512180213064a932a961a975a891a8519895a3718387a1a981a38193818031)) = box17503_2_gram564_run0 := by decide +kernel

private def box17503_2_gram564_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram564_run0.bind (run row17503Orientation.signs 8 0x217661946152657172512180213064a932a961a975a891a8))).map Grid.toRows)
private def box17503_2_gram564_run8 : Option (Grid 11) := box17503_2_gram564_run8Rows.map Grid.ofRows
private theorem box17503_2_gram564_run8_eq : (box17503_2_gram564_run0.bind (run row17503Orientation.signs 8 0x217661946152657172512180213064a932a961a975a891a8)) = box17503_2_gram564_run8 := by decide +kernel

private def box17503_2_gram564_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram564_run8.bind (run row17503Orientation.signs 4 0x2176619461526571))).map Grid.toRows)
private def box17503_2_gram564_run16 : Option (Grid 11) := box17503_2_gram564_run16Rows.map Grid.ofRows
private theorem box17503_2_gram564_run16_eq : (box17503_2_gram564_run8.bind (run row17503Orientation.signs 4 0x2176619461526571)) = box17503_2_gram564_run16 := by decide +kernel

private theorem box17503_2_gram564_run : box17503_2_gram562_right.bind (run row17503Orientation.signs 20 0x217661946152657172512180213064a932a961a975a891a8519895a3718387a1a981a38193818031) = box17503_2_gram564_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x217661946152657172512180213064a932a961a975a891a8519895a3718387a1a981a38193818031 box17503_2_gram564_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x217661946152657172512180213064a932a961a975a891a8 box17503_2_gram564_run8_eq (box17503_2_gram564_run16_eq))

def box17503_2_gram564 : Tree 11 := .close 20 0x217661946152657172512180213064a932a961a975a891a8519895a3718387a1a981a38193818031
private theorem box17503_2_gram564_checked : box17503_2_gram564.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram562_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram564_run (by decide +kernel)

def box17503_2_gram562 : Tree 11 := .split 10 0x619464a953a882a5a285a94182a5a28591a4a941 1 8 (116043920361235) box17503_2_gram563 box17503_2_gram564
private theorem box17503_2_gram562_checked : box17503_2_gram562.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram560_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram562_run box17503_2_gram562_left_eq box17503_2_gram562_right_eq box17503_2_gram563_checked box17503_2_gram564_checked

def box17503_2_gram560 : Tree 11 := .split 0 0x0 8 10 (-169684363381541) box17503_2_gram561 box17503_2_gram562
private theorem box17503_2_gram560_checked : box17503_2_gram560.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram559_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram560_run box17503_2_gram560_left_eq box17503_2_gram560_right_eq box17503_2_gram561_checked box17503_2_gram562_checked

private def box17503_2_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram559_right.bind (run row17503Orientation.signs 3 0x91a891a4a981))).map Grid.toRows)
private def box17503_2_gram565_run0 : Option (Grid 11) := box17503_2_gram565_run0Rows.map Grid.ofRows
private theorem box17503_2_gram565_run0_eq : (box17503_2_gram559_right.bind (run row17503Orientation.signs 3 0x91a891a4a981)) = box17503_2_gram565_run0 := by decide +kernel

private theorem box17503_2_gram565_run : box17503_2_gram559_right.bind (run row17503Orientation.signs 3 0x91a891a4a981) = box17503_2_gram565_run0 :=
  box17503_2_gram565_run0_eq

def box17503_2_gram565 : Tree 11 := .close 3 0x91a891a4a981
private theorem box17503_2_gram565_checked : box17503_2_gram565.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram559_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram565_run (by decide +kernel)

def box17503_2_gram559 : Tree 11 := .split 6 0x91a4a980903191a493818031 1 10 (169684363381540) box17503_2_gram560 box17503_2_gram565
private theorem box17503_2_gram559_checked : box17503_2_gram559.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram558_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram559_run box17503_2_gram559_left_eq box17503_2_gram559_right_eq box17503_2_gram560_checked box17503_2_gram565_checked

private def box17503_2_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram558_right.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_2_gram566_run0 : Option (Grid 11) := box17503_2_gram566_run0Rows.map Grid.ofRows
private theorem box17503_2_gram566_run0_eq : (box17503_2_gram558_right.bind (run row17503Orientation.signs 1 0xa081)) = box17503_2_gram566_run0 := by decide +kernel

private theorem box17503_2_gram566_run : box17503_2_gram558_right.bind (run row17503Orientation.signs 1 0xa081) = box17503_2_gram566_run0 :=
  box17503_2_gram566_run0_eq

def box17503_2_gram566 : Tree 11 := .close 1 0xa081
private theorem box17503_2_gram566_checked : box17503_2_gram566.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram558_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram566_run (by decide +kernel)

def box17503_2_gram558 : Tree 11 := .split 1 0x91a8 1 8 (136484381149914) box17503_2_gram559 box17503_2_gram566
theorem box17503_2_gram558_checked : box17503_2_gram558.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram557_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram558_run box17503_2_gram558_left_eq box17503_2_gram558_right_eq box17503_2_gram559_checked box17503_2_gram566_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
