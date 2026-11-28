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
private def box17503_3_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram593_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_3_gram647_run0 : Option (Grid 11) := box17503_3_gram647_run0Rows.map Grid.ofRows
private theorem box17503_3_gram647_run0_eq : (box17503_3_gram593_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_3_gram647_run0 := by decide +kernel

private theorem box17503_3_gram647_run : box17503_3_gram593_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_3_gram647_run0 :=
  box17503_3_gram647_run0_eq

private def box17503_3_gram647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram647_run0 0 0 1 10 (170209619367749) false).map Grid.toRows)
private def box17503_3_gram647_left : Option (Grid 11) := box17503_3_gram647_leftRows.map Grid.ofRows
private theorem box17503_3_gram647_left_eq : splitChild? row17503Orientation.signs box17503_3_gram647_run0 0 0 1 10 (170209619367749) false = box17503_3_gram647_left := by decide +kernel

private def box17503_3_gram647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram647_run0 0 0 1 10 (170209619367749) true).map Grid.toRows)
private def box17503_3_gram647_right : Option (Grid 11) := box17503_3_gram647_rightRows.map Grid.ofRows
private theorem box17503_3_gram647_right_eq : splitChild? row17503Orientation.signs box17503_3_gram647_run0 0 0 1 10 (170209619367749) true = box17503_3_gram647_right := by decide +kernel

private def box17503_3_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram647_left.bind (run row17503Orientation.signs 4 0x91a4a94191a4a371))).map Grid.toRows)
private def box17503_3_gram648_run0 : Option (Grid 11) := box17503_3_gram648_run0Rows.map Grid.ofRows
private theorem box17503_3_gram648_run0_eq : (box17503_3_gram647_left.bind (run row17503Orientation.signs 4 0x91a4a94191a4a371)) = box17503_3_gram648_run0 := by decide +kernel

private theorem box17503_3_gram648_run : box17503_3_gram647_left.bind (run row17503Orientation.signs 4 0x91a4a94191a4a371) = box17503_3_gram648_run0 :=
  box17503_3_gram648_run0_eq

private def box17503_3_gram648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram648_run0 0 0 8 10 (-118754469714583) false).map Grid.toRows)
private def box17503_3_gram648_left : Option (Grid 11) := box17503_3_gram648_leftRows.map Grid.ofRows
private theorem box17503_3_gram648_left_eq : splitChild? row17503Orientation.signs box17503_3_gram648_run0 0 0 8 10 (-118754469714583) false = box17503_3_gram648_left := by decide +kernel

private def box17503_3_gram648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram648_run0 0 0 8 10 (-118754469714583) true).map Grid.toRows)
private def box17503_3_gram648_right : Option (Grid 11) := box17503_3_gram648_rightRows.map Grid.ofRows
private theorem box17503_3_gram648_right_eq : splitChild? row17503Orientation.signs box17503_3_gram648_run0 0 0 8 10 (-118754469714583) true = box17503_3_gram648_right := by decide +kernel

private def box17503_3_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram648_left.bind (run row17503Orientation.signs 8 0x72617251213061a975a832a8519882a5619495a3a293718387a1a3919381a94164a981a953a891a8a28591a4a981))).map Grid.toRows)
private def box17503_3_gram649_run0 : Option (Grid 11) := box17503_3_gram649_run0Rows.map Grid.ofRows
private theorem box17503_3_gram649_run0_eq : (box17503_3_gram648_left.bind (run row17503Orientation.signs 8 0x72617251213061a975a832a8519882a5619495a3a293718387a1a3919381a94164a981a953a891a8a28591a4a981)) = box17503_3_gram649_run0 := by decide +kernel

private def box17503_3_gram649_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram649_run0.bind (run row17503Orientation.signs 8 0x72617251213061a975a832a8519882a5619495a3a293718387a1a3919381))).map Grid.toRows)
private def box17503_3_gram649_run8 : Option (Grid 11) := box17503_3_gram649_run8Rows.map Grid.ofRows
private theorem box17503_3_gram649_run8_eq : (box17503_3_gram649_run0.bind (run row17503Orientation.signs 8 0x72617251213061a975a832a8519882a5619495a3a293718387a1a3919381)) = box17503_3_gram649_run8 := by decide +kernel

private def box17503_3_gram649_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram649_run8.bind (run row17503Orientation.signs 7 0x72617251213061a975a832a85198))).map Grid.toRows)
private def box17503_3_gram649_run16 : Option (Grid 11) := box17503_3_gram649_run16Rows.map Grid.ofRows
private theorem box17503_3_gram649_run16_eq : (box17503_3_gram649_run8.bind (run row17503Orientation.signs 7 0x72617251213061a975a832a85198)) = box17503_3_gram649_run16 := by decide +kernel

private theorem box17503_3_gram649_run : box17503_3_gram648_left.bind (run row17503Orientation.signs 23 0x72617251213061a975a832a8519882a5619495a3a293718387a1a3919381a94164a981a953a891a8a28591a4a981) = box17503_3_gram649_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x72617251213061a975a832a8519882a5619495a3a293718387a1a3919381a94164a981a953a891a8a28591a4a981 box17503_3_gram649_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x72617251213061a975a832a8519882a5619495a3a293718387a1a3919381 box17503_3_gram649_run8_eq (box17503_3_gram649_run16_eq))

def box17503_3_gram649 : Tree 11 := .close 23 0x72617251213061a975a832a8519882a5619495a3a293718387a1a3919381a94164a981a953a891a8a28591a4a981
private theorem box17503_3_gram649_checked : box17503_3_gram649.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram648_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram649_run (by decide +kernel)

private def box17503_3_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram648_right.bind (run row17503Orientation.signs 4 0x91a4a94153a891a8))).map Grid.toRows)
private def box17503_3_gram650_run0 : Option (Grid 11) := box17503_3_gram650_run0Rows.map Grid.ofRows
private theorem box17503_3_gram650_run0_eq : (box17503_3_gram648_right.bind (run row17503Orientation.signs 4 0x91a4a94153a891a8)) = box17503_3_gram650_run0 := by decide +kernel

private theorem box17503_3_gram650_run : box17503_3_gram648_right.bind (run row17503Orientation.signs 4 0x91a4a94153a891a8) = box17503_3_gram650_run0 :=
  box17503_3_gram650_run0_eq

private def box17503_3_gram650_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram650_run0 0 0 1 8 (171043600849265) false).map Grid.toRows)
private def box17503_3_gram650_left : Option (Grid 11) := box17503_3_gram650_leftRows.map Grid.ofRows
private theorem box17503_3_gram650_left_eq : splitChild? row17503Orientation.signs box17503_3_gram650_run0 0 0 1 8 (171043600849265) false = box17503_3_gram650_left := by decide +kernel

private def box17503_3_gram650_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram650_run0 0 0 1 8 (171043600849265) true).map Grid.toRows)
private def box17503_3_gram650_right : Option (Grid 11) := box17503_3_gram650_rightRows.map Grid.ofRows
private theorem box17503_3_gram650_right_eq : splitChild? row17503Orientation.signs box17503_3_gram650_run0 0 0 1 8 (171043600849265) true = box17503_3_gram650_right := by decide +kernel

private def box17503_3_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram650_left.bind (run row17503Orientation.signs 8 0x50a851a454a1503153a851a44381a371519895a3718387a184a184919381a0818031))).map Grid.toRows)
private def box17503_3_gram651_run0 : Option (Grid 11) := box17503_3_gram651_run0Rows.map Grid.ofRows
private theorem box17503_3_gram651_run0_eq : (box17503_3_gram650_left.bind (run row17503Orientation.signs 8 0x50a851a454a1503153a851a44381a371519895a3718387a184a184919381a0818031)) = box17503_3_gram651_run0 := by decide +kernel

private def box17503_3_gram651_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram651_run0.bind (run row17503Orientation.signs 8 0x50a851a454a1503153a851a44381a3715198))).map Grid.toRows)
private def box17503_3_gram651_run8 : Option (Grid 11) := box17503_3_gram651_run8Rows.map Grid.ofRows
private theorem box17503_3_gram651_run8_eq : (box17503_3_gram651_run0.bind (run row17503Orientation.signs 8 0x50a851a454a1503153a851a44381a3715198)) = box17503_3_gram651_run8 := by decide +kernel

private def box17503_3_gram651_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram651_run8.bind (run row17503Orientation.signs 1 0x50a8))).map Grid.toRows)
private def box17503_3_gram651_run16 : Option (Grid 11) := box17503_3_gram651_run16Rows.map Grid.ofRows
private theorem box17503_3_gram651_run16_eq : (box17503_3_gram651_run8.bind (run row17503Orientation.signs 1 0x50a8)) = box17503_3_gram651_run16 := by decide +kernel

private theorem box17503_3_gram651_run : box17503_3_gram650_left.bind (run row17503Orientation.signs 17 0x50a851a454a1503153a851a44381a371519895a3718387a184a184919381a0818031) = box17503_3_gram651_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x50a851a454a1503153a851a44381a371519895a3718387a184a184919381a0818031 box17503_3_gram651_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x50a851a454a1503153a851a44381a3715198 box17503_3_gram651_run8_eq (box17503_3_gram651_run16_eq))

private def box17503_3_gram651_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram651_run16 0 0 1 10 (157345831954457) false).map Grid.toRows)
private def box17503_3_gram651_left : Option (Grid 11) := box17503_3_gram651_leftRows.map Grid.ofRows
private theorem box17503_3_gram651_left_eq : splitChild? row17503Orientation.signs box17503_3_gram651_run16 0 0 1 10 (157345831954457) false = box17503_3_gram651_left := by decide +kernel

private def box17503_3_gram651_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram651_run16 0 0 1 10 (157345831954457) true).map Grid.toRows)
private def box17503_3_gram651_right : Option (Grid 11) := box17503_3_gram651_rightRows.map Grid.ofRows
private theorem box17503_3_gram651_right_eq : splitChild? row17503Orientation.signs box17503_3_gram651_run16 0 0 1 10 (157345831954457) true = box17503_3_gram651_right := by decide +kernel

private def box17503_3_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram651_left.bind (run row17503Orientation.signs 8 0x9130931091a4905292a19381a251a941903195a8519891a49381a94195a891a8a98591a4a94195a8a985954354a1))).map Grid.toRows)
private def box17503_3_gram652_run0 : Option (Grid 11) := box17503_3_gram652_run0Rows.map Grid.ofRows
private theorem box17503_3_gram652_run0_eq : (box17503_3_gram651_left.bind (run row17503Orientation.signs 8 0x9130931091a4905292a19381a251a941903195a8519891a49381a94195a891a8a98591a4a94195a8a985954354a1)) = box17503_3_gram652_run0 := by decide +kernel

private def box17503_3_gram652_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram652_run0.bind (run row17503Orientation.signs 8 0x9130931091a4905292a19381a251a941903195a8519891a49381a94195a8))).map Grid.toRows)
private def box17503_3_gram652_run8 : Option (Grid 11) := box17503_3_gram652_run8Rows.map Grid.ofRows
private theorem box17503_3_gram652_run8_eq : (box17503_3_gram652_run0.bind (run row17503Orientation.signs 8 0x9130931091a4905292a19381a251a941903195a8519891a49381a94195a8)) = box17503_3_gram652_run8 := by decide +kernel

private def box17503_3_gram652_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram652_run8.bind (run row17503Orientation.signs 7 0x9130931091a4905292a19381a251))).map Grid.toRows)
private def box17503_3_gram652_run16 : Option (Grid 11) := box17503_3_gram652_run16Rows.map Grid.ofRows
private theorem box17503_3_gram652_run16_eq : (box17503_3_gram652_run8.bind (run row17503Orientation.signs 7 0x9130931091a4905292a19381a251)) = box17503_3_gram652_run16 := by decide +kernel

private theorem box17503_3_gram652_run : box17503_3_gram651_left.bind (run row17503Orientation.signs 23 0x9130931091a4905292a19381a251a941903195a8519891a49381a94195a891a8a98591a4a94195a8a985954354a1) = box17503_3_gram652_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x9130931091a4905292a19381a251a941903195a8519891a49381a94195a891a8a98591a4a94195a8a985954354a1 box17503_3_gram652_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x9130931091a4905292a19381a251a941903195a8519891a49381a94195a8 box17503_3_gram652_run8_eq (box17503_3_gram652_run16_eq))

def box17503_3_gram652 : Tree 11 := .close 23 0x9130931091a4905292a19381a251a941903195a8519891a49381a94195a891a8a98591a4a94195a8a985954354a1
private theorem box17503_3_gram652_checked : box17503_3_gram652.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram651_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram652_run (by decide +kernel)

private def box17503_3_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram651_right.bind (run row17503Orientation.signs 6 0xa19491a8a98595a3a371a941))).map Grid.toRows)
private def box17503_3_gram653_run0 : Option (Grid 11) := box17503_3_gram653_run0Rows.map Grid.ofRows
private theorem box17503_3_gram653_run0_eq : (box17503_3_gram651_right.bind (run row17503Orientation.signs 6 0xa19491a8a98595a3a371a941)) = box17503_3_gram653_run0 := by decide +kernel

private theorem box17503_3_gram653_run : box17503_3_gram651_right.bind (run row17503Orientation.signs 6 0xa19491a8a98595a3a371a941) = box17503_3_gram653_run0 :=
  box17503_3_gram653_run0_eq

def box17503_3_gram653 : Tree 11 := .close 6 0xa19491a8a98595a3a371a941
private theorem box17503_3_gram653_checked : box17503_3_gram653.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram651_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram653_run (by decide +kernel)

def box17503_3_gram651 : Tree 11 := .split 17 0x50a851a454a1503153a851a44381a371519895a3718387a184a184919381a0818031 1 10 (157345831954457) box17503_3_gram652 box17503_3_gram653
private theorem box17503_3_gram651_checked : box17503_3_gram651.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram650_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram651_run box17503_3_gram651_left_eq box17503_3_gram651_right_eq box17503_3_gram652_checked box17503_3_gram653_checked

private def box17503_3_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram650_right.bind (run row17503Orientation.signs 6 0xa19491a8a98595a3a9819381))).map Grid.toRows)
private def box17503_3_gram654_run0 : Option (Grid 11) := box17503_3_gram654_run0Rows.map Grid.ofRows
private theorem box17503_3_gram654_run0_eq : (box17503_3_gram650_right.bind (run row17503Orientation.signs 6 0xa19491a8a98595a3a9819381)) = box17503_3_gram654_run0 := by decide +kernel

private theorem box17503_3_gram654_run : box17503_3_gram650_right.bind (run row17503Orientation.signs 6 0xa19491a8a98595a3a9819381) = box17503_3_gram654_run0 :=
  box17503_3_gram654_run0_eq

def box17503_3_gram654 : Tree 11 := .close 6 0xa19491a8a98595a3a9819381
private theorem box17503_3_gram654_checked : box17503_3_gram654.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram650_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram654_run (by decide +kernel)

def box17503_3_gram650 : Tree 11 := .split 4 0x91a4a94153a891a8 1 8 (171043600849265) box17503_3_gram651 box17503_3_gram654
private theorem box17503_3_gram650_checked : box17503_3_gram650.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram648_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram650_run box17503_3_gram650_left_eq box17503_3_gram650_right_eq box17503_3_gram651_checked box17503_3_gram654_checked

def box17503_3_gram648 : Tree 11 := .split 4 0x91a4a94191a4a371 8 10 (-118754469714583) box17503_3_gram649 box17503_3_gram650
private theorem box17503_3_gram648_checked : box17503_3_gram648.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram647_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram648_run box17503_3_gram648_left_eq box17503_3_gram648_right_eq box17503_3_gram649_checked box17503_3_gram650_checked

private def box17503_3_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram647_right.bind (run row17503Orientation.signs 2 0xa19491a8))).map Grid.toRows)
private def box17503_3_gram655_run0 : Option (Grid 11) := box17503_3_gram655_run0Rows.map Grid.ofRows
private theorem box17503_3_gram655_run0_eq : (box17503_3_gram647_right.bind (run row17503Orientation.signs 2 0xa19491a8)) = box17503_3_gram655_run0 := by decide +kernel

private theorem box17503_3_gram655_run : box17503_3_gram647_right.bind (run row17503Orientation.signs 2 0xa19491a8) = box17503_3_gram655_run0 :=
  box17503_3_gram655_run0_eq

def box17503_3_gram655 : Tree 11 := .close 2 0xa19491a8
private theorem box17503_3_gram655_checked : box17503_3_gram655.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram647_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram655_run (by decide +kernel)

def box17503_3_gram647 : Tree 11 := .split 1 0x91a8 1 10 (170209619367749) box17503_3_gram648 box17503_3_gram655
theorem box17503_3_gram647_checked : box17503_3_gram647.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram593_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram647_run box17503_3_gram647_left_eq box17503_3_gram647_right_eq box17503_3_gram648_checked box17503_3_gram655_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
