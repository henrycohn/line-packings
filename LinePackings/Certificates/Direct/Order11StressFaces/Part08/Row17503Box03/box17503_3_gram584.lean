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
private def box17503_3_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram583_left.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_3_gram584_run0 : Option (Grid 11) := box17503_3_gram584_run0Rows.map Grid.ofRows
private theorem box17503_3_gram584_run0_eq : (box17503_3_gram583_left.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_3_gram584_run0 := by decide +kernel

private theorem box17503_3_gram584_run : box17503_3_gram583_left.bind (run row17503Orientation.signs 1 0x91a8) = box17503_3_gram584_run0 :=
  box17503_3_gram584_run0_eq

private def box17503_3_gram584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram584_run0 0 0 1 8 (134269920203448) false).map Grid.toRows)
private def box17503_3_gram584_left : Option (Grid 11) := box17503_3_gram584_leftRows.map Grid.ofRows
private theorem box17503_3_gram584_left_eq : splitChild? row17503Orientation.signs box17503_3_gram584_run0 0 0 1 8 (134269920203448) false = box17503_3_gram584_left := by decide +kernel

private def box17503_3_gram584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram584_run0 0 0 1 8 (134269920203448) true).map Grid.toRows)
private def box17503_3_gram584_right : Option (Grid 11) := box17503_3_gram584_rightRows.map Grid.ofRows
private theorem box17503_3_gram584_right_eq : splitChild? row17503Orientation.signs box17503_3_gram584_run0 0 0 1 8 (134269920203448) true = box17503_3_gram584_right := by decide +kernel

private def box17503_3_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram584_left.bind (run row17503Orientation.signs 2 0x91a48031))).map Grid.toRows)
private def box17503_3_gram585_run0 : Option (Grid 11) := box17503_3_gram585_run0Rows.map Grid.ofRows
private theorem box17503_3_gram585_run0_eq : (box17503_3_gram584_left.bind (run row17503Orientation.signs 2 0x91a48031)) = box17503_3_gram585_run0 := by decide +kernel

private theorem box17503_3_gram585_run : box17503_3_gram584_left.bind (run row17503Orientation.signs 2 0x91a48031) = box17503_3_gram585_run0 :=
  box17503_3_gram585_run0_eq

private def box17503_3_gram585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram585_run0 0 0 1 10 (170209619367749) false).map Grid.toRows)
private def box17503_3_gram585_left : Option (Grid 11) := box17503_3_gram585_leftRows.map Grid.ofRows
private theorem box17503_3_gram585_left_eq : splitChild? row17503Orientation.signs box17503_3_gram585_run0 0 0 1 10 (170209619367749) false = box17503_3_gram585_left := by decide +kernel

private def box17503_3_gram585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram585_run0 0 0 1 10 (170209619367749) true).map Grid.toRows)
private def box17503_3_gram585_right : Option (Grid 11) := box17503_3_gram585_rightRows.map Grid.ofRows
private theorem box17503_3_gram585_right_eq : splitChild? row17503Orientation.signs box17503_3_gram585_run0 0 0 1 10 (170209619367749) true = box17503_3_gram585_right := by decide +kernel

private def box17503_3_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram585_left.bind (run row17503Orientation.signs 8 0x619464a9a94191a49381a371a94191a4718387a184a1a941))).map Grid.toRows)
private def box17503_3_gram586_run0 : Option (Grid 11) := box17503_3_gram586_run0Rows.map Grid.ofRows
private theorem box17503_3_gram586_run0_eq : (box17503_3_gram585_left.bind (run row17503Orientation.signs 8 0x619464a9a94191a49381a371a94191a4718387a184a1a941)) = box17503_3_gram586_run0 := by decide +kernel

private def box17503_3_gram586_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram586_run0.bind (run row17503Orientation.signs 4 0x619464a9a94191a4))).map Grid.toRows)
private def box17503_3_gram586_run8 : Option (Grid 11) := box17503_3_gram586_run8Rows.map Grid.ofRows
private theorem box17503_3_gram586_run8_eq : (box17503_3_gram586_run0.bind (run row17503Orientation.signs 4 0x619464a9a94191a4)) = box17503_3_gram586_run8 := by decide +kernel

private theorem box17503_3_gram586_run : box17503_3_gram585_left.bind (run row17503Orientation.signs 12 0x619464a9a94191a49381a371a94191a4718387a184a1a941) = box17503_3_gram586_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x619464a9a94191a49381a371a94191a4718387a184a1a941 box17503_3_gram586_run0_eq (box17503_3_gram586_run8_eq)

private def box17503_3_gram586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram586_run8 0 0 8 10 (-170209619367750) false).map Grid.toRows)
private def box17503_3_gram586_left : Option (Grid 11) := box17503_3_gram586_leftRows.map Grid.ofRows
private theorem box17503_3_gram586_left_eq : splitChild? row17503Orientation.signs box17503_3_gram586_run8 0 0 8 10 (-170209619367750) false = box17503_3_gram586_left := by decide +kernel

private def box17503_3_gram586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram586_run8 0 0 8 10 (-170209619367750) true).map Grid.toRows)
private def box17503_3_gram586_right : Option (Grid 11) := box17503_3_gram586_rightRows.map Grid.ofRows
private theorem box17503_3_gram586_right_eq : splitChild? row17503Orientation.signs box17503_3_gram586_run8 0 0 8 10 (-170209619367750) true = box17503_3_gram586_right := by decide +kernel

private def box17503_3_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram586_left.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_3_gram587_run0 : Option (Grid 11) := box17503_3_gram587_run0Rows.map Grid.ofRows
private theorem box17503_3_gram587_run0_eq : (box17503_3_gram586_left.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_3_gram587_run0 := by decide +kernel

private theorem box17503_3_gram587_run : box17503_3_gram586_left.bind (run row17503Orientation.signs 1 0x91a8) = box17503_3_gram587_run0 :=
  box17503_3_gram587_run0_eq

def box17503_3_gram587 : Tree 11 := .close 1 0x91a8
private theorem box17503_3_gram587_checked : box17503_3_gram587.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram586_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram587_run (by decide +kernel)

private def box17503_3_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram586_right.bind (run row17503Orientation.signs 8 0x54a1519882a5a28595a353a882a5a285))).map Grid.toRows)
private def box17503_3_gram588_run0 : Option (Grid 11) := box17503_3_gram588_run0Rows.map Grid.ofRows
private theorem box17503_3_gram588_run0_eq : (box17503_3_gram586_right.bind (run row17503Orientation.signs 8 0x54a1519882a5a28595a353a882a5a285)) = box17503_3_gram588_run0 := by decide +kernel

private theorem box17503_3_gram588_run : box17503_3_gram586_right.bind (run row17503Orientation.signs 8 0x54a1519882a5a28595a353a882a5a285) = box17503_3_gram588_run0 :=
  box17503_3_gram588_run0_eq

private def box17503_3_gram588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram588_run0 0 0 1 8 (115316370508754) false).map Grid.toRows)
private def box17503_3_gram588_left : Option (Grid 11) := box17503_3_gram588_leftRows.map Grid.ofRows
private theorem box17503_3_gram588_left_eq : splitChild? row17503Orientation.signs box17503_3_gram588_run0 0 0 1 8 (115316370508754) false = box17503_3_gram588_left := by decide +kernel

private def box17503_3_gram588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram588_run0 0 0 1 8 (115316370508754) true).map Grid.toRows)
private def box17503_3_gram588_right : Option (Grid 11) := box17503_3_gram588_rightRows.map Grid.ofRows
private theorem box17503_3_gram588_right_eq : splitChild? row17503Orientation.signs box17503_3_gram588_run0 0 0 1 8 (115316370508754) true = box17503_3_gram588_right := by decide +kernel

private def box17503_3_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram588_left.bind (run row17503Orientation.signs 8 0x21a7218682a5a2856194219486929281a271827172616480428021806120429684a192a140818671425180312180))).map Grid.toRows)
private def box17503_3_gram589_run0 : Option (Grid 11) := box17503_3_gram589_run0Rows.map Grid.ofRows
private theorem box17503_3_gram589_run0_eq : (box17503_3_gram588_left.bind (run row17503Orientation.signs 8 0x21a7218682a5a2856194219486929281a271827172616480428021806120429684a192a140818671425180312180)) = box17503_3_gram589_run0 := by decide +kernel

private def box17503_3_gram589_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram589_run0.bind (run row17503Orientation.signs 8 0x21a7218682a5a2856194219486929281a271827172616480428021806120))).map Grid.toRows)
private def box17503_3_gram589_run8 : Option (Grid 11) := box17503_3_gram589_run8Rows.map Grid.ofRows
private theorem box17503_3_gram589_run8_eq : (box17503_3_gram589_run0.bind (run row17503Orientation.signs 8 0x21a7218682a5a2856194219486929281a271827172616480428021806120)) = box17503_3_gram589_run8 := by decide +kernel

private def box17503_3_gram589_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram589_run8.bind (run row17503Orientation.signs 7 0x21a7218682a5a285619421948692))).map Grid.toRows)
private def box17503_3_gram589_run16 : Option (Grid 11) := box17503_3_gram589_run16Rows.map Grid.ofRows
private theorem box17503_3_gram589_run16_eq : (box17503_3_gram589_run8.bind (run row17503Orientation.signs 7 0x21a7218682a5a285619421948692)) = box17503_3_gram589_run16 := by decide +kernel

private theorem box17503_3_gram589_run : box17503_3_gram588_left.bind (run row17503Orientation.signs 23 0x21a7218682a5a2856194219486929281a271827172616480428021806120429684a192a140818671425180312180) = box17503_3_gram589_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x21a7218682a5a2856194219486929281a271827172616480428021806120429684a192a140818671425180312180 box17503_3_gram589_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x21a7218682a5a2856194219486929281a271827172616480428021806120 box17503_3_gram589_run8_eq (box17503_3_gram589_run16_eq))

def box17503_3_gram589 : Tree 11 := .close 23 0x21a7218682a5a2856194219486929281a271827172616480428021806120429684a192a140818671425180312180
private theorem box17503_3_gram589_checked : box17503_3_gram589.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram588_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram589_run (by decide +kernel)

private def box17503_3_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram588_right.bind (run row17503Orientation.signs 8 0x9062605292a19081657190312180213032a961a975a891a8519891a46084508495a354a3718387a184a18491a981a38193814381408186718031))).map Grid.toRows)
private def box17503_3_gram590_run0 : Option (Grid 11) := box17503_3_gram590_run0Rows.map Grid.ofRows
private theorem box17503_3_gram590_run0_eq : (box17503_3_gram588_right.bind (run row17503Orientation.signs 8 0x9062605292a19081657190312180213032a961a975a891a8519891a46084508495a354a3718387a184a18491a981a38193814381408186718031)) = box17503_3_gram590_run0 := by decide +kernel

private def box17503_3_gram590_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram590_run0.bind (run row17503Orientation.signs 8 0x9062605292a19081657190312180213032a961a975a891a8519891a46084508495a354a3718387a184a1))).map Grid.toRows)
private def box17503_3_gram590_run8 : Option (Grid 11) := box17503_3_gram590_run8Rows.map Grid.ofRows
private theorem box17503_3_gram590_run8_eq : (box17503_3_gram590_run0.bind (run row17503Orientation.signs 8 0x9062605292a19081657190312180213032a961a975a891a8519891a46084508495a354a3718387a184a1)) = box17503_3_gram590_run8 := by decide +kernel

private def box17503_3_gram590_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram590_run8.bind (run row17503Orientation.signs 8 0x9062605292a19081657190312180213032a961a975a891a85198))).map Grid.toRows)
private def box17503_3_gram590_run16 : Option (Grid 11) := box17503_3_gram590_run16Rows.map Grid.ofRows
private theorem box17503_3_gram590_run16_eq : (box17503_3_gram590_run8.bind (run row17503Orientation.signs 8 0x9062605292a19081657190312180213032a961a975a891a85198)) = box17503_3_gram590_run16 := by decide +kernel

private def box17503_3_gram590_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram590_run16.bind (run row17503Orientation.signs 5 0x9062605292a190816571))).map Grid.toRows)
private def box17503_3_gram590_run24 : Option (Grid 11) := box17503_3_gram590_run24Rows.map Grid.ofRows
private theorem box17503_3_gram590_run24_eq : (box17503_3_gram590_run16.bind (run row17503Orientation.signs 5 0x9062605292a190816571)) = box17503_3_gram590_run24 := by decide +kernel

private theorem box17503_3_gram590_run : box17503_3_gram588_right.bind (run row17503Orientation.signs 29 0x9062605292a19081657190312180213032a961a975a891a8519891a46084508495a354a3718387a184a18491a981a38193814381408186718031) = box17503_3_gram590_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x9062605292a19081657190312180213032a961a975a891a8519891a46084508495a354a3718387a184a18491a981a38193814381408186718031 box17503_3_gram590_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x9062605292a19081657190312180213032a961a975a891a8519891a46084508495a354a3718387a184a1 box17503_3_gram590_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x9062605292a19081657190312180213032a961a975a891a85198 box17503_3_gram590_run16_eq (box17503_3_gram590_run24_eq)))

def box17503_3_gram590 : Tree 11 := .close 29 0x9062605292a19081657190312180213032a961a975a891a8519891a46084508495a354a3718387a184a18491a981a38193814381408186718031
private theorem box17503_3_gram590_checked : box17503_3_gram590.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram588_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram590_run (by decide +kernel)

def box17503_3_gram588 : Tree 11 := .split 8 0x54a1519882a5a28595a353a882a5a285 1 8 (115316370508754) box17503_3_gram589 box17503_3_gram590
private theorem box17503_3_gram588_checked : box17503_3_gram588.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram586_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram588_run box17503_3_gram588_left_eq box17503_3_gram588_right_eq box17503_3_gram589_checked box17503_3_gram590_checked

def box17503_3_gram586 : Tree 11 := .split 12 0x619464a9a94191a49381a371a94191a4718387a184a1a941 8 10 (-170209619367750) box17503_3_gram587 box17503_3_gram588
private theorem box17503_3_gram586_checked : box17503_3_gram586.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram585_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram586_run box17503_3_gram586_left_eq box17503_3_gram586_right_eq box17503_3_gram587_checked box17503_3_gram588_checked

private def box17503_3_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram585_right.bind (run row17503Orientation.signs 3 0x91a891a4a981))).map Grid.toRows)
private def box17503_3_gram591_run0 : Option (Grid 11) := box17503_3_gram591_run0Rows.map Grid.ofRows
private theorem box17503_3_gram591_run0_eq : (box17503_3_gram585_right.bind (run row17503Orientation.signs 3 0x91a891a4a981)) = box17503_3_gram591_run0 := by decide +kernel

private theorem box17503_3_gram591_run : box17503_3_gram585_right.bind (run row17503Orientation.signs 3 0x91a891a4a981) = box17503_3_gram591_run0 :=
  box17503_3_gram591_run0_eq

def box17503_3_gram591 : Tree 11 := .close 3 0x91a891a4a981
private theorem box17503_3_gram591_checked : box17503_3_gram591.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram585_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram591_run (by decide +kernel)

def box17503_3_gram585 : Tree 11 := .split 2 0x91a48031 1 10 (170209619367749) box17503_3_gram586 box17503_3_gram591
private theorem box17503_3_gram585_checked : box17503_3_gram585.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram584_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram585_run box17503_3_gram585_left_eq box17503_3_gram585_right_eq box17503_3_gram586_checked box17503_3_gram591_checked

private def box17503_3_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram584_right.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_3_gram592_run0 : Option (Grid 11) := box17503_3_gram592_run0Rows.map Grid.ofRows
private theorem box17503_3_gram592_run0_eq : (box17503_3_gram584_right.bind (run row17503Orientation.signs 1 0xa081)) = box17503_3_gram592_run0 := by decide +kernel

private theorem box17503_3_gram592_run : box17503_3_gram584_right.bind (run row17503Orientation.signs 1 0xa081) = box17503_3_gram592_run0 :=
  box17503_3_gram592_run0_eq

def box17503_3_gram592 : Tree 11 := .close 1 0xa081
private theorem box17503_3_gram592_checked : box17503_3_gram592.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram584_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram592_run (by decide +kernel)

def box17503_3_gram584 : Tree 11 := .split 1 0x91a8 1 8 (134269920203448) box17503_3_gram585 box17503_3_gram592
theorem box17503_3_gram584_checked : box17503_3_gram584.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram583_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram584_run box17503_3_gram584_left_eq box17503_3_gram584_right_eq box17503_3_gram585_checked box17503_3_gram592_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
