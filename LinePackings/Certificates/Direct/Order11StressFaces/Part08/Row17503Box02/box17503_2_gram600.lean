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
private theorem box17503_2_gram600_run : box17503_2_gram568_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram568_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram568_right

private def box17503_2_gram600_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram568_right 0 0 8 10 (-118038431887948) false).map Grid.toRows)
private def box17503_2_gram600_left : Option (Grid 11) := box17503_2_gram600_leftRows.map Grid.ofRows
private theorem box17503_2_gram600_left_eq : splitChild? row17503Orientation.signs box17503_2_gram568_right 0 0 8 10 (-118038431887948) false = box17503_2_gram600_left := by decide +kernel

private def box17503_2_gram600_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram568_right 0 0 8 10 (-118038431887948) true).map Grid.toRows)
private def box17503_2_gram600_right : Option (Grid 11) := box17503_2_gram600_rightRows.map Grid.ofRows
private theorem box17503_2_gram600_right_eq : splitChild? row17503Orientation.signs box17503_2_gram568_right 0 0 8 10 (-118038431887948) true = box17503_2_gram600_right := by decide +kernel

private def box17503_2_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram600_left.bind (run row17503Orientation.signs 8 0x91a4619454a354a1a94153a891a451a454a14381a371a94191a851a882a5a28551a4718387a184a1))).map Grid.toRows)
private def box17503_2_gram601_run0 : Option (Grid 11) := box17503_2_gram601_run0Rows.map Grid.ofRows
private theorem box17503_2_gram601_run0_eq : (box17503_2_gram600_left.bind (run row17503Orientation.signs 8 0x91a4619454a354a1a94153a891a451a454a14381a371a94191a851a882a5a28551a4718387a184a1)) = box17503_2_gram601_run0 := by decide +kernel

private def box17503_2_gram601_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram601_run0.bind (run row17503Orientation.signs 8 0x91a4619454a354a1a94153a891a451a454a14381a371a941))).map Grid.toRows)
private def box17503_2_gram601_run8 : Option (Grid 11) := box17503_2_gram601_run8Rows.map Grid.ofRows
private theorem box17503_2_gram601_run8_eq : (box17503_2_gram601_run0.bind (run row17503Orientation.signs 8 0x91a4619454a354a1a94153a891a451a454a14381a371a941)) = box17503_2_gram601_run8 := by decide +kernel

private def box17503_2_gram601_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram601_run8.bind (run row17503Orientation.signs 4 0x91a4619454a354a1))).map Grid.toRows)
private def box17503_2_gram601_run16 : Option (Grid 11) := box17503_2_gram601_run16Rows.map Grid.ofRows
private theorem box17503_2_gram601_run16_eq : (box17503_2_gram601_run8.bind (run row17503Orientation.signs 4 0x91a4619454a354a1)) = box17503_2_gram601_run16 := by decide +kernel

private theorem box17503_2_gram601_run : box17503_2_gram600_left.bind (run row17503Orientation.signs 20 0x91a4619454a354a1a94153a891a451a454a14381a371a94191a851a882a5a28551a4718387a184a1) = box17503_2_gram601_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x91a4619454a354a1a94153a891a451a454a14381a371a94191a851a882a5a28551a4718387a184a1 box17503_2_gram601_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x91a4619454a354a1a94153a891a451a454a14381a371a941 box17503_2_gram601_run8_eq (box17503_2_gram601_run16_eq))

private def box17503_2_gram601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram601_run16 0 0 1 8 (120579426961502) false).map Grid.toRows)
private def box17503_2_gram601_left : Option (Grid 11) := box17503_2_gram601_leftRows.map Grid.ofRows
private theorem box17503_2_gram601_left_eq : splitChild? row17503Orientation.signs box17503_2_gram601_run16 0 0 1 8 (120579426961502) false = box17503_2_gram601_left := by decide +kernel

private def box17503_2_gram601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram601_run16 0 0 1 8 (120579426961502) true).map Grid.toRows)
private def box17503_2_gram601_right : Option (Grid 11) := box17503_2_gram601_rightRows.map Grid.ofRows
private theorem box17503_2_gram601_right_eq : splitChild? row17503Orientation.signs box17503_2_gram601_run16 0 0 1 8 (120579426961502) true = box17503_2_gram601_right := by decide +kernel

private def box17503_2_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram601_left.bind (run row17503Orientation.signs 8 0x60529781425150a8519895a354a37183504387a193814381a081408186718031))).map Grid.toRows)
private def box17503_2_gram602_run0 : Option (Grid 11) := box17503_2_gram602_run0Rows.map Grid.ofRows
private theorem box17503_2_gram602_run0_eq : (box17503_2_gram601_left.bind (run row17503Orientation.signs 8 0x60529781425150a8519895a354a37183504387a193814381a081408186718031)) = box17503_2_gram602_run0 := by decide +kernel

private def box17503_2_gram602_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram602_run0.bind (run row17503Orientation.signs 8 0x60529781425150a8519895a354a37183))).map Grid.toRows)
private def box17503_2_gram602_run8 : Option (Grid 11) := box17503_2_gram602_run8Rows.map Grid.ofRows
private theorem box17503_2_gram602_run8_eq : (box17503_2_gram602_run0.bind (run row17503Orientation.signs 8 0x60529781425150a8519895a354a37183)) = box17503_2_gram602_run8 := by decide +kernel

private theorem box17503_2_gram602_run : box17503_2_gram601_left.bind (run row17503Orientation.signs 16 0x60529781425150a8519895a354a37183504387a193814381a081408186718031) = box17503_2_gram602_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x60529781425150a8519895a354a37183504387a193814381a081408186718031 box17503_2_gram602_run0_eq (box17503_2_gram602_run8_eq)

private def box17503_2_gram602_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram602_run8 0 0 1 10 (182595846254938) false).map Grid.toRows)
private def box17503_2_gram602_left : Option (Grid 11) := box17503_2_gram602_leftRows.map Grid.ofRows
private theorem box17503_2_gram602_left_eq : splitChild? row17503Orientation.signs box17503_2_gram602_run8 0 0 1 10 (182595846254938) false = box17503_2_gram602_left := by decide +kernel

private def box17503_2_gram602_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram602_run8 0 0 1 10 (182595846254938) true).map Grid.toRows)
private def box17503_2_gram602_right : Option (Grid 11) := box17503_2_gram602_rightRows.map Grid.ofRows
private theorem box17503_2_gram602_right_eq : splitChild? row17503Orientation.signs box17503_2_gram602_run8 0 0 1 10 (182595846254938) true = box17503_2_gram602_right := by decide +kernel

private def box17503_2_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram602_left.bind (run row17503Orientation.signs 8 0x312032a92194a2539243428032404296425354a143819271648053a8519891a495a392a384a140a1a371a941))).map Grid.toRows)
private def box17503_2_gram603_run0 : Option (Grid 11) := box17503_2_gram603_run0Rows.map Grid.ofRows
private theorem box17503_2_gram603_run0_eq : (box17503_2_gram602_left.bind (run row17503Orientation.signs 8 0x312032a92194a2539243428032404296425354a143819271648053a8519891a495a392a384a140a1a371a941)) = box17503_2_gram603_run0 := by decide +kernel

private def box17503_2_gram603_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram603_run0.bind (run row17503Orientation.signs 8 0x312032a92194a2539243428032404296425354a143819271648053a8))).map Grid.toRows)
private def box17503_2_gram603_run8 : Option (Grid 11) := box17503_2_gram603_run8Rows.map Grid.ofRows
private theorem box17503_2_gram603_run8_eq : (box17503_2_gram603_run0.bind (run row17503Orientation.signs 8 0x312032a92194a2539243428032404296425354a143819271648053a8)) = box17503_2_gram603_run8 := by decide +kernel

private def box17503_2_gram603_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram603_run8.bind (run row17503Orientation.signs 6 0x312032a92194a25392434280))).map Grid.toRows)
private def box17503_2_gram603_run16 : Option (Grid 11) := box17503_2_gram603_run16Rows.map Grid.ofRows
private theorem box17503_2_gram603_run16_eq : (box17503_2_gram603_run8.bind (run row17503Orientation.signs 6 0x312032a92194a25392434280)) = box17503_2_gram603_run16 := by decide +kernel

private theorem box17503_2_gram603_run : box17503_2_gram602_left.bind (run row17503Orientation.signs 22 0x312032a92194a2539243428032404296425354a143819271648053a8519891a495a392a384a140a1a371a941) = box17503_2_gram603_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x312032a92194a2539243428032404296425354a143819271648053a8519891a495a392a384a140a1a371a941 box17503_2_gram603_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x312032a92194a2539243428032404296425354a143819271648053a8 box17503_2_gram603_run8_eq (box17503_2_gram603_run16_eq))

def box17503_2_gram603 : Tree 11 := .close 22 0x312032a92194a2539243428032404296425354a143819271648053a8519891a495a392a384a140a1a371a941
private theorem box17503_2_gram603_checked : box17503_2_gram603.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram602_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram603_run (by decide +kernel)

private def box17503_2_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram602_right.bind (run row17503Orientation.signs 8 0x7291978172612130612032a9619886a7729691a492a3a25387a1a981a371))).map Grid.toRows)
private def box17503_2_gram604_run0 : Option (Grid 11) := box17503_2_gram604_run0Rows.map Grid.ofRows
private theorem box17503_2_gram604_run0_eq : (box17503_2_gram602_right.bind (run row17503Orientation.signs 8 0x7291978172612130612032a9619886a7729691a492a3a25387a1a981a371)) = box17503_2_gram604_run0 := by decide +kernel

private def box17503_2_gram604_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram604_run0.bind (run row17503Orientation.signs 7 0x7291978172612130612032a96198))).map Grid.toRows)
private def box17503_2_gram604_run8 : Option (Grid 11) := box17503_2_gram604_run8Rows.map Grid.ofRows
private theorem box17503_2_gram604_run8_eq : (box17503_2_gram604_run0.bind (run row17503Orientation.signs 7 0x7291978172612130612032a96198)) = box17503_2_gram604_run8 := by decide +kernel

private theorem box17503_2_gram604_run : box17503_2_gram602_right.bind (run row17503Orientation.signs 15 0x7291978172612130612032a9619886a7729691a492a3a25387a1a981a371) = box17503_2_gram604_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x7291978172612130612032a9619886a7729691a492a3a25387a1a981a371 box17503_2_gram604_run0_eq (box17503_2_gram604_run8_eq)

def box17503_2_gram604 : Tree 11 := .close 15 0x7291978172612130612032a9619886a7729691a492a3a25387a1a981a371
private theorem box17503_2_gram604_checked : box17503_2_gram604.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram602_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram604_run (by decide +kernel)

def box17503_2_gram602 : Tree 11 := .split 16 0x60529781425150a8519895a354a37183504387a193814381a081408186718031 1 10 (182595846254938) box17503_2_gram603 box17503_2_gram604
private theorem box17503_2_gram602_checked : box17503_2_gram602.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram601_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram602_run box17503_2_gram602_left_eq box17503_2_gram602_right_eq box17503_2_gram603_checked box17503_2_gram604_checked

private def box17503_2_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram601_right.bind (run row17503Orientation.signs 8 0x90626052657192319031213061a975a891a851a8a198619886a7329591a46084508495a354a392a37183867387a184a140a18491a981a38193814381a081))).map Grid.toRows)
private def box17503_2_gram605_run0 : Option (Grid 11) := box17503_2_gram605_run0Rows.map Grid.ofRows
private theorem box17503_2_gram605_run0_eq : (box17503_2_gram601_right.bind (run row17503Orientation.signs 8 0x90626052657192319031213061a975a891a851a8a198619886a7329591a46084508495a354a392a37183867387a184a140a18491a981a38193814381a081)) = box17503_2_gram605_run0 := by decide +kernel

private def box17503_2_gram605_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram605_run0.bind (run row17503Orientation.signs 8 0x90626052657192319031213061a975a891a851a8a198619886a7329591a46084508495a354a392a37183867387a1))).map Grid.toRows)
private def box17503_2_gram605_run8 : Option (Grid 11) := box17503_2_gram605_run8Rows.map Grid.ofRows
private theorem box17503_2_gram605_run8_eq : (box17503_2_gram605_run0.bind (run row17503Orientation.signs 8 0x90626052657192319031213061a975a891a851a8a198619886a7329591a46084508495a354a392a37183867387a1)) = box17503_2_gram605_run8 := by decide +kernel

private def box17503_2_gram605_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram605_run8.bind (run row17503Orientation.signs 8 0x90626052657192319031213061a975a891a851a8a198619886a7329591a4))).map Grid.toRows)
private def box17503_2_gram605_run16 : Option (Grid 11) := box17503_2_gram605_run16Rows.map Grid.ofRows
private theorem box17503_2_gram605_run16_eq : (box17503_2_gram605_run8.bind (run row17503Orientation.signs 8 0x90626052657192319031213061a975a891a851a8a198619886a7329591a4)) = box17503_2_gram605_run16 := by decide +kernel

private def box17503_2_gram605_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram605_run16.bind (run row17503Orientation.signs 7 0x90626052657192319031213061a9))).map Grid.toRows)
private def box17503_2_gram605_run24 : Option (Grid 11) := box17503_2_gram605_run24Rows.map Grid.ofRows
private theorem box17503_2_gram605_run24_eq : (box17503_2_gram605_run16.bind (run row17503Orientation.signs 7 0x90626052657192319031213061a9)) = box17503_2_gram605_run24 := by decide +kernel

private theorem box17503_2_gram605_run : box17503_2_gram601_right.bind (run row17503Orientation.signs 31 0x90626052657192319031213061a975a891a851a8a198619886a7329591a46084508495a354a392a37183867387a184a140a18491a981a38193814381a081) = box17503_2_gram605_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x90626052657192319031213061a975a891a851a8a198619886a7329591a46084508495a354a392a37183867387a184a140a18491a981a38193814381a081 box17503_2_gram605_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x90626052657192319031213061a975a891a851a8a198619886a7329591a46084508495a354a392a37183867387a1 box17503_2_gram605_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x90626052657192319031213061a975a891a851a8a198619886a7329591a4 box17503_2_gram605_run16_eq (box17503_2_gram605_run24_eq)))

def box17503_2_gram605 : Tree 11 := .close 31 0x90626052657192319031213061a975a891a851a8a198619886a7329591a46084508495a354a392a37183867387a184a140a18491a981a38193814381a081
private theorem box17503_2_gram605_checked : box17503_2_gram605.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram601_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram605_run (by decide +kernel)

def box17503_2_gram601 : Tree 11 := .split 20 0x91a4619454a354a1a94153a891a451a454a14381a371a94191a851a882a5a28551a4718387a184a1 1 8 (120579426961502) box17503_2_gram602 box17503_2_gram605
private theorem box17503_2_gram601_checked : box17503_2_gram601.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram600_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram601_run box17503_2_gram601_left_eq box17503_2_gram601_right_eq box17503_2_gram602_checked box17503_2_gram605_checked

private theorem box17503_2_gram606_run : box17503_2_gram600_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram600_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram600_right

private def box17503_2_gram606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram600_right 0 0 1 8 (120579426961502) false).map Grid.toRows)
private def box17503_2_gram606_left : Option (Grid 11) := box17503_2_gram606_leftRows.map Grid.ofRows
private theorem box17503_2_gram606_left_eq : splitChild? row17503Orientation.signs box17503_2_gram600_right 0 0 1 8 (120579426961502) false = box17503_2_gram606_left := by decide +kernel

private def box17503_2_gram606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram600_right 0 0 1 8 (120579426961502) true).map Grid.toRows)
private def box17503_2_gram606_right : Option (Grid 11) := box17503_2_gram606_rightRows.map Grid.ofRows
private theorem box17503_2_gram606_right_eq : splitChild? row17503Orientation.signs box17503_2_gram600_right 0 0 1 8 (120579426961502) true = box17503_2_gram606_right := by decide +kernel

private def box17503_2_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram606_left.bind (run row17503Orientation.signs 8 0x91a4a98191a4a981938191a4a9818031))).map Grid.toRows)
private def box17503_2_gram607_run0 : Option (Grid 11) := box17503_2_gram607_run0Rows.map Grid.ofRows
private theorem box17503_2_gram607_run0_eq : (box17503_2_gram606_left.bind (run row17503Orientation.signs 8 0x91a4a98191a4a981938191a4a9818031)) = box17503_2_gram607_run0 := by decide +kernel

private theorem box17503_2_gram607_run : box17503_2_gram606_left.bind (run row17503Orientation.signs 8 0x91a4a98191a4a981938191a4a9818031) = box17503_2_gram607_run0 :=
  box17503_2_gram607_run0_eq

private def box17503_2_gram607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram607_run0 0 0 1 10 (182595846254938) false).map Grid.toRows)
private def box17503_2_gram607_left : Option (Grid 11) := box17503_2_gram607_leftRows.map Grid.ofRows
private theorem box17503_2_gram607_left_eq : splitChild? row17503Orientation.signs box17503_2_gram607_run0 0 0 1 10 (182595846254938) false = box17503_2_gram607_left := by decide +kernel

private def box17503_2_gram607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram607_run0 0 0 1 10 (182595846254938) true).map Grid.toRows)
private def box17503_2_gram607_right : Option (Grid 11) := box17503_2_gram607_rightRows.map Grid.ofRows
private theorem box17503_2_gram607_right_eq : splitChild? row17503Orientation.signs box17503_2_gram607_run0 0 0 1 10 (182595846254938) true = box17503_2_gram607_right := by decide +kernel

private def box17503_2_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram607_left.bind (run row17503Orientation.signs 8 0x504354a143814081903153a851a851a484a1a381))).map Grid.toRows)
private def box17503_2_gram608_run0 : Option (Grid 11) := box17503_2_gram608_run0Rows.map Grid.ofRows
private theorem box17503_2_gram608_run0_eq : (box17503_2_gram607_left.bind (run row17503Orientation.signs 8 0x504354a143814081903153a851a851a484a1a381)) = box17503_2_gram608_run0 := by decide +kernel

private def box17503_2_gram608_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram608_run0.bind (run row17503Orientation.signs 2 0x504354a1))).map Grid.toRows)
private def box17503_2_gram608_run8 : Option (Grid 11) := box17503_2_gram608_run8Rows.map Grid.ofRows
private theorem box17503_2_gram608_run8_eq : (box17503_2_gram608_run0.bind (run row17503Orientation.signs 2 0x504354a1)) = box17503_2_gram608_run8 := by decide +kernel

private theorem box17503_2_gram608_run : box17503_2_gram607_left.bind (run row17503Orientation.signs 10 0x504354a143814081903153a851a851a484a1a381) = box17503_2_gram608_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x504354a143814081903153a851a851a484a1a381 box17503_2_gram608_run0_eq (box17503_2_gram608_run8_eq)

private def box17503_2_gram608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram608_run8 0 0 8 10 (-105126949014550) false).map Grid.toRows)
private def box17503_2_gram608_left : Option (Grid 11) := box17503_2_gram608_leftRows.map Grid.ofRows
private theorem box17503_2_gram608_left_eq : splitChild? row17503Orientation.signs box17503_2_gram608_run8 0 0 8 10 (-105126949014550) false = box17503_2_gram608_left := by decide +kernel

private def box17503_2_gram608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram608_run8 0 0 8 10 (-105126949014550) true).map Grid.toRows)
private def box17503_2_gram608_right : Option (Grid 11) := box17503_2_gram608_rightRows.map Grid.ofRows
private theorem box17503_2_gram608_right_eq : splitChild? row17503Orientation.signs box17503_2_gram608_run8 0 0 8 10 (-105126949014550) true = box17503_2_gram608_right := by decide +kernel

private def box17503_2_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram608_left.bind (run row17503Orientation.signs 8 0x3190918093a891a4905293819081a9419231215095a891a85198a98591a495a3a9819381a98591a495439381a94191a8a9859543938153a891a454a3a9814381a37153a891a851a850a891a4718387a184a1a981a081))).map Grid.toRows)
private def box17503_2_gram609_run0 : Option (Grid 11) := box17503_2_gram609_run0Rows.map Grid.ofRows
private theorem box17503_2_gram609_run0_eq : (box17503_2_gram608_left.bind (run row17503Orientation.signs 8 0x3190918093a891a4905293819081a9419231215095a891a85198a98591a495a3a9819381a98591a495439381a94191a8a9859543938153a891a454a3a9814381a37153a891a851a850a891a4718387a184a1a981a081)) = box17503_2_gram609_run0 := by decide +kernel

private def box17503_2_gram609_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram609_run0.bind (run row17503Orientation.signs 8 0x3190918093a891a4905293819081a9419231215095a891a85198a98591a495a3a9819381a98591a495439381a94191a8a9859543938153a891a454a3a9814381a37153a891a8))).map Grid.toRows)
private def box17503_2_gram609_run8 : Option (Grid 11) := box17503_2_gram609_run8Rows.map Grid.ofRows
private theorem box17503_2_gram609_run8_eq : (box17503_2_gram609_run0.bind (run row17503Orientation.signs 8 0x3190918093a891a4905293819081a9419231215095a891a85198a98591a495a3a9819381a98591a495439381a94191a8a9859543938153a891a454a3a9814381a37153a891a8)) = box17503_2_gram609_run8 := by decide +kernel

private def box17503_2_gram609_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram609_run8.bind (run row17503Orientation.signs 8 0x3190918093a891a4905293819081a9419231215095a891a85198a98591a495a3a9819381a98591a495439381a94191a8a98595439381))).map Grid.toRows)
private def box17503_2_gram609_run16 : Option (Grid 11) := box17503_2_gram609_run16Rows.map Grid.ofRows
private theorem box17503_2_gram609_run16_eq : (box17503_2_gram609_run8.bind (run row17503Orientation.signs 8 0x3190918093a891a4905293819081a9419231215095a891a85198a98591a495a3a9819381a98591a495439381a94191a8a98595439381)) = box17503_2_gram609_run16 := by decide +kernel

private def box17503_2_gram609_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram609_run16.bind (run row17503Orientation.signs 8 0x3190918093a891a4905293819081a9419231215095a891a85198a98591a495a3a9819381a985))).map Grid.toRows)
private def box17503_2_gram609_run24 : Option (Grid 11) := box17503_2_gram609_run24Rows.map Grid.ofRows
private theorem box17503_2_gram609_run24_eq : (box17503_2_gram609_run16.bind (run row17503Orientation.signs 8 0x3190918093a891a4905293819081a9419231215095a891a85198a98591a495a3a9819381a985)) = box17503_2_gram609_run24 := by decide +kernel

private def box17503_2_gram609_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram609_run24.bind (run row17503Orientation.signs 8 0x3190918093a891a4905293819081a9419231215095a8))).map Grid.toRows)
private def box17503_2_gram609_run32 : Option (Grid 11) := box17503_2_gram609_run32Rows.map Grid.ofRows
private theorem box17503_2_gram609_run32_eq : (box17503_2_gram609_run24.bind (run row17503Orientation.signs 8 0x3190918093a891a4905293819081a9419231215095a8)) = box17503_2_gram609_run32 := by decide +kernel

private def box17503_2_gram609_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram609_run32.bind (run row17503Orientation.signs 3 0x3190918093a8))).map Grid.toRows)
private def box17503_2_gram609_run40 : Option (Grid 11) := box17503_2_gram609_run40Rows.map Grid.ofRows
private theorem box17503_2_gram609_run40_eq : (box17503_2_gram609_run32.bind (run row17503Orientation.signs 3 0x3190918093a8)) = box17503_2_gram609_run40 := by decide +kernel

private theorem box17503_2_gram609_run : box17503_2_gram608_left.bind (run row17503Orientation.signs 43 0x3190918093a891a4905293819081a9419231215095a891a85198a98591a495a3a9819381a98591a495439381a94191a8a9859543938153a891a454a3a9814381a37153a891a851a850a891a4718387a184a1a981a081) = box17503_2_gram609_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x3190918093a891a4905293819081a9419231215095a891a85198a98591a495a3a9819381a98591a495439381a94191a8a9859543938153a891a454a3a9814381a37153a891a851a850a891a4718387a184a1a981a081 box17503_2_gram609_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x3190918093a891a4905293819081a9419231215095a891a85198a98591a495a3a9819381a98591a495439381a94191a8a9859543938153a891a454a3a9814381a37153a891a8 box17503_2_gram609_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x3190918093a891a4905293819081a9419231215095a891a85198a98591a495a3a9819381a98591a495439381a94191a8a98595439381 box17503_2_gram609_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x3190918093a891a4905293819081a9419231215095a891a85198a98591a495a3a9819381a985 box17503_2_gram609_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x3190918093a891a4905293819081a9419231215095a8 box17503_2_gram609_run32_eq (box17503_2_gram609_run40_eq)))))

def box17503_2_gram609 : Tree 11 := .close 43 0x3190918093a891a4905293819081a9419231215095a891a85198a98591a495a3a9819381a98591a495439381a94191a8a9859543938153a891a454a3a9814381a37153a891a851a850a891a4718387a184a1a981a081
private theorem box17503_2_gram609_checked : box17503_2_gram609.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram608_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram609_run (by decide +kernel)

private def box17503_2_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram608_right.bind (run row17503Orientation.signs 2 0x91a884a1))).map Grid.toRows)
private def box17503_2_gram610_run0 : Option (Grid 11) := box17503_2_gram610_run0Rows.map Grid.ofRows
private theorem box17503_2_gram610_run0_eq : (box17503_2_gram608_right.bind (run row17503Orientation.signs 2 0x91a884a1)) = box17503_2_gram610_run0 := by decide +kernel

private theorem box17503_2_gram610_run : box17503_2_gram608_right.bind (run row17503Orientation.signs 2 0x91a884a1) = box17503_2_gram610_run0 :=
  box17503_2_gram610_run0_eq

private def box17503_2_gram610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram610_run0 0 0 1 8 (108091443267029) false).map Grid.toRows)
private def box17503_2_gram610_left : Option (Grid 11) := box17503_2_gram610_leftRows.map Grid.ofRows
private theorem box17503_2_gram610_left_eq : splitChild? row17503Orientation.signs box17503_2_gram610_run0 0 0 1 8 (108091443267029) false = box17503_2_gram610_left := by decide +kernel

private def box17503_2_gram610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram610_run0 0 0 1 8 (108091443267029) true).map Grid.toRows)
private def box17503_2_gram610_right : Option (Grid 11) := box17503_2_gram610_rightRows.map Grid.ofRows
private theorem box17503_2_gram610_right_eq : splitChild? row17503Orientation.signs box17503_2_gram610_run0 0 0 1 8 (108091443267029) true = box17503_2_gram610_right := by decide +kernel

private def box17503_2_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram610_left.bind (run row17503Orientation.signs 8 0x321032a92198a285928591a482a0a250215095a851a850a895a3a943a38193814381a0818031))).map Grid.toRows)
private def box17503_2_gram611_run0 : Option (Grid 11) := box17503_2_gram611_run0Rows.map Grid.ofRows
private theorem box17503_2_gram611_run0_eq : (box17503_2_gram610_left.bind (run row17503Orientation.signs 8 0x321032a92198a285928591a482a0a250215095a851a850a895a3a943a38193814381a0818031)) = box17503_2_gram611_run0 := by decide +kernel

private def box17503_2_gram611_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram611_run0.bind (run row17503Orientation.signs 8 0x321032a92198a285928591a482a0a250215095a851a8))).map Grid.toRows)
private def box17503_2_gram611_run8 : Option (Grid 11) := box17503_2_gram611_run8Rows.map Grid.ofRows
private theorem box17503_2_gram611_run8_eq : (box17503_2_gram611_run0.bind (run row17503Orientation.signs 8 0x321032a92198a285928591a482a0a250215095a851a8)) = box17503_2_gram611_run8 := by decide +kernel

private def box17503_2_gram611_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram611_run8.bind (run row17503Orientation.signs 3 0x321032a92198))).map Grid.toRows)
private def box17503_2_gram611_run16 : Option (Grid 11) := box17503_2_gram611_run16Rows.map Grid.ofRows
private theorem box17503_2_gram611_run16_eq : (box17503_2_gram611_run8.bind (run row17503Orientation.signs 3 0x321032a92198)) = box17503_2_gram611_run16 := by decide +kernel

private theorem box17503_2_gram611_run : box17503_2_gram610_left.bind (run row17503Orientation.signs 19 0x321032a92198a285928591a482a0a250215095a851a850a895a3a943a38193814381a0818031) = box17503_2_gram611_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x321032a92198a285928591a482a0a250215095a851a850a895a3a943a38193814381a0818031 box17503_2_gram611_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a92198a285928591a482a0a250215095a851a8 box17503_2_gram611_run8_eq (box17503_2_gram611_run16_eq))

def box17503_2_gram611 : Tree 11 := .close 19 0x321032a92198a285928591a482a0a250215095a851a850a895a3a943a38193814381a0818031
private theorem box17503_2_gram611_checked : box17503_2_gram611.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram610_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram611_run (by decide +kernel)

private def box17503_2_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram610_right.bind (run row17503Orientation.signs 8 0x109891a4a943905292a1938143819081a250215095a891a851a850a85198a98591a495a3a94384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_2_gram612_run0 : Option (Grid 11) := box17503_2_gram612_run0Rows.map Grid.ofRows
private theorem box17503_2_gram612_run0_eq : (box17503_2_gram610_right.bind (run row17503Orientation.signs 8 0x109891a4a943905292a1938143819081a250215095a891a851a850a85198a98591a495a3a94384a1a38193814381a0818031)) = box17503_2_gram612_run0 := by decide +kernel

private def box17503_2_gram612_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram612_run0.bind (run row17503Orientation.signs 8 0x109891a4a943905292a1938143819081a250215095a891a851a850a85198a98591a4))).map Grid.toRows)
private def box17503_2_gram612_run8 : Option (Grid 11) := box17503_2_gram612_run8Rows.map Grid.ofRows
private theorem box17503_2_gram612_run8_eq : (box17503_2_gram612_run0.bind (run row17503Orientation.signs 8 0x109891a4a943905292a1938143819081a250215095a891a851a850a85198a98591a4)) = box17503_2_gram612_run8 := by decide +kernel

private def box17503_2_gram612_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram612_run8.bind (run row17503Orientation.signs 8 0x109891a4a943905292a1938143819081a250))).map Grid.toRows)
private def box17503_2_gram612_run16 : Option (Grid 11) := box17503_2_gram612_run16Rows.map Grid.ofRows
private theorem box17503_2_gram612_run16_eq : (box17503_2_gram612_run8.bind (run row17503Orientation.signs 8 0x109891a4a943905292a1938143819081a250)) = box17503_2_gram612_run16 := by decide +kernel

private def box17503_2_gram612_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram612_run16.bind (run row17503Orientation.signs 1 0x1098))).map Grid.toRows)
private def box17503_2_gram612_run24 : Option (Grid 11) := box17503_2_gram612_run24Rows.map Grid.ofRows
private theorem box17503_2_gram612_run24_eq : (box17503_2_gram612_run16.bind (run row17503Orientation.signs 1 0x1098)) = box17503_2_gram612_run24 := by decide +kernel

private theorem box17503_2_gram612_run : box17503_2_gram610_right.bind (run row17503Orientation.signs 25 0x109891a4a943905292a1938143819081a250215095a891a851a850a85198a98591a495a3a94384a1a38193814381a0818031) = box17503_2_gram612_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x109891a4a943905292a1938143819081a250215095a891a851a850a85198a98591a495a3a94384a1a38193814381a0818031 box17503_2_gram612_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x109891a4a943905292a1938143819081a250215095a891a851a850a85198a98591a4 box17503_2_gram612_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x109891a4a943905292a1938143819081a250 box17503_2_gram612_run16_eq (box17503_2_gram612_run24_eq)))

def box17503_2_gram612 : Tree 11 := .close 25 0x109891a4a943905292a1938143819081a250215095a891a851a850a85198a98591a495a3a94384a1a38193814381a0818031
private theorem box17503_2_gram612_checked : box17503_2_gram612.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram610_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram612_run (by decide +kernel)

def box17503_2_gram610 : Tree 11 := .split 2 0x91a884a1 1 8 (108091443267029) box17503_2_gram611 box17503_2_gram612
private theorem box17503_2_gram610_checked : box17503_2_gram610.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram608_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram610_run box17503_2_gram610_left_eq box17503_2_gram610_right_eq box17503_2_gram611_checked box17503_2_gram612_checked

def box17503_2_gram608 : Tree 11 := .split 10 0x504354a143814081903153a851a851a484a1a381 8 10 (-105126949014550) box17503_2_gram609 box17503_2_gram610
private theorem box17503_2_gram608_checked : box17503_2_gram608.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram607_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram608_run box17503_2_gram608_left_eq box17503_2_gram608_right_eq box17503_2_gram609_checked box17503_2_gram610_checked

private def box17503_2_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram607_right.bind (run row17503Orientation.signs 8 0x609460846092905284914081867192719761903164802180213095a861988295329591a495a392a38491a391a98197819381867161206198a98591a495a3a9436052938153a891a850a8a98591a495a3a943504354a193814381a37153a891a886a791a451a4718387a184a140a1a981a381a081a031))).map Grid.toRows)
private def box17503_2_gram613_run0 : Option (Grid 11) := box17503_2_gram613_run0Rows.map Grid.ofRows
private theorem box17503_2_gram613_run0_eq : (box17503_2_gram607_right.bind (run row17503Orientation.signs 8 0x609460846092905284914081867192719761903164802180213095a861988295329591a495a392a38491a391a98197819381867161206198a98591a495a3a9436052938153a891a850a8a98591a495a3a943504354a193814381a37153a891a886a791a451a4718387a184a140a1a981a381a081a031)) = box17503_2_gram613_run0 := by decide +kernel

private def box17503_2_gram613_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram613_run0.bind (run row17503Orientation.signs 8 0x609460846092905284914081867192719761903164802180213095a861988295329591a495a392a38491a391a98197819381867161206198a98591a495a3a9436052938153a891a850a8a98591a495a3a943504354a193814381a37153a891a886a791a451a4))).map Grid.toRows)
private def box17503_2_gram613_run8 : Option (Grid 11) := box17503_2_gram613_run8Rows.map Grid.ofRows
private theorem box17503_2_gram613_run8_eq : (box17503_2_gram613_run0.bind (run row17503Orientation.signs 8 0x609460846092905284914081867192719761903164802180213095a861988295329591a495a392a38491a391a98197819381867161206198a98591a495a3a9436052938153a891a850a8a98591a495a3a943504354a193814381a37153a891a886a791a451a4)) = box17503_2_gram613_run8 := by decide +kernel

private def box17503_2_gram613_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram613_run8.bind (run row17503Orientation.signs 8 0x609460846092905284914081867192719761903164802180213095a861988295329591a495a392a38491a391a98197819381867161206198a98591a495a3a9436052938153a891a850a8a98591a495a3a943504354a1))).map Grid.toRows)
private def box17503_2_gram613_run16 : Option (Grid 11) := box17503_2_gram613_run16Rows.map Grid.ofRows
private theorem box17503_2_gram613_run16_eq : (box17503_2_gram613_run8.bind (run row17503Orientation.signs 8 0x609460846092905284914081867192719761903164802180213095a861988295329591a495a392a38491a391a98197819381867161206198a98591a495a3a9436052938153a891a850a8a98591a495a3a943504354a1)) = box17503_2_gram613_run16 := by decide +kernel

private def box17503_2_gram613_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram613_run16.bind (run row17503Orientation.signs 8 0x609460846092905284914081867192719761903164802180213095a861988295329591a495a392a38491a391a98197819381867161206198a98591a495a3a9436052938153a8))).map Grid.toRows)
private def box17503_2_gram613_run24 : Option (Grid 11) := box17503_2_gram613_run24Rows.map Grid.ofRows
private theorem box17503_2_gram613_run24_eq : (box17503_2_gram613_run16.bind (run row17503Orientation.signs 8 0x609460846092905284914081867192719761903164802180213095a861988295329591a495a392a38491a391a98197819381867161206198a98591a495a3a9436052938153a8)) = box17503_2_gram613_run24 := by decide +kernel

private def box17503_2_gram613_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram613_run24.bind (run row17503Orientation.signs 8 0x609460846092905284914081867192719761903164802180213095a861988295329591a495a392a38491a391a9819781938186716120))).map Grid.toRows)
private def box17503_2_gram613_run32 : Option (Grid 11) := box17503_2_gram613_run32Rows.map Grid.ofRows
private theorem box17503_2_gram613_run32_eq : (box17503_2_gram613_run24.bind (run row17503Orientation.signs 8 0x609460846092905284914081867192719761903164802180213095a861988295329591a495a392a38491a391a9819781938186716120)) = box17503_2_gram613_run32 := by decide +kernel

private def box17503_2_gram613_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram613_run32.bind (run row17503Orientation.signs 8 0x609460846092905284914081867192719761903164802180213095a861988295329591a495a3))).map Grid.toRows)
private def box17503_2_gram613_run40 : Option (Grid 11) := box17503_2_gram613_run40Rows.map Grid.ofRows
private theorem box17503_2_gram613_run40_eq : (box17503_2_gram613_run32.bind (run row17503Orientation.signs 8 0x609460846092905284914081867192719761903164802180213095a861988295329591a495a3)) = box17503_2_gram613_run40 := by decide +kernel

private def box17503_2_gram613_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram613_run40.bind (run row17503Orientation.signs 8 0x60946084609290528491408186719271976190316480))).map Grid.toRows)
private def box17503_2_gram613_run48 : Option (Grid 11) := box17503_2_gram613_run48Rows.map Grid.ofRows
private theorem box17503_2_gram613_run48_eq : (box17503_2_gram613_run40.bind (run row17503Orientation.signs 8 0x60946084609290528491408186719271976190316480)) = box17503_2_gram613_run48 := by decide +kernel

private def box17503_2_gram613_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram613_run48.bind (run row17503Orientation.signs 3 0x609460846092))).map Grid.toRows)
private def box17503_2_gram613_run56 : Option (Grid 11) := box17503_2_gram613_run56Rows.map Grid.ofRows
private theorem box17503_2_gram613_run56_eq : (box17503_2_gram613_run48.bind (run row17503Orientation.signs 3 0x609460846092)) = box17503_2_gram613_run56 := by decide +kernel

private theorem box17503_2_gram613_run : box17503_2_gram607_right.bind (run row17503Orientation.signs 59 0x609460846092905284914081867192719761903164802180213095a861988295329591a495a392a38491a391a98197819381867161206198a98591a495a3a9436052938153a891a850a8a98591a495a3a943504354a193814381a37153a891a886a791a451a4718387a184a140a1a981a381a081a031) = box17503_2_gram613_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x609460846092905284914081867192719761903164802180213095a861988295329591a495a392a38491a391a98197819381867161206198a98591a495a3a9436052938153a891a850a8a98591a495a3a943504354a193814381a37153a891a886a791a451a4718387a184a140a1a981a381a081a031 box17503_2_gram613_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x609460846092905284914081867192719761903164802180213095a861988295329591a495a392a38491a391a98197819381867161206198a98591a495a3a9436052938153a891a850a8a98591a495a3a943504354a193814381a37153a891a886a791a451a4 box17503_2_gram613_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x609460846092905284914081867192719761903164802180213095a861988295329591a495a392a38491a391a98197819381867161206198a98591a495a3a9436052938153a891a850a8a98591a495a3a943504354a1 box17503_2_gram613_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x609460846092905284914081867192719761903164802180213095a861988295329591a495a392a38491a391a98197819381867161206198a98591a495a3a9436052938153a8 box17503_2_gram613_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x609460846092905284914081867192719761903164802180213095a861988295329591a495a392a38491a391a9819781938186716120 box17503_2_gram613_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x609460846092905284914081867192719761903164802180213095a861988295329591a495a3 box17503_2_gram613_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x60946084609290528491408186719271976190316480 box17503_2_gram613_run48_eq (box17503_2_gram613_run56_eq)))))))

def box17503_2_gram613 : Tree 11 := .close 59 0x609460846092905284914081867192719761903164802180213095a861988295329591a495a392a38491a391a98197819381867161206198a98591a495a3a9436052938153a891a850a8a98591a495a3a943504354a193814381a37153a891a886a791a451a4718387a184a140a1a981a381a081a031
private theorem box17503_2_gram613_checked : box17503_2_gram613.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram607_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram613_run (by decide +kernel)

def box17503_2_gram607 : Tree 11 := .split 8 0x91a4a98191a4a981938191a4a9818031 1 10 (182595846254938) box17503_2_gram608 box17503_2_gram613
private theorem box17503_2_gram607_checked : box17503_2_gram607.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram606_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram607_run box17503_2_gram607_left_eq box17503_2_gram607_right_eq box17503_2_gram608_checked box17503_2_gram613_checked

private def box17503_2_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram606_right.bind (run row17503Orientation.signs 8 0x321032a882a521a5a293a3919381a941519891a4a19495a3a94191a8a98591a495a3a94393814381a37153a891a891a4718387a184a1a981a381))).map Grid.toRows)
private def box17503_2_gram614_run0 : Option (Grid 11) := box17503_2_gram614_run0Rows.map Grid.ofRows
private theorem box17503_2_gram614_run0_eq : (box17503_2_gram606_right.bind (run row17503Orientation.signs 8 0x321032a882a521a5a293a3919381a941519891a4a19495a3a94191a8a98591a495a3a94393814381a37153a891a891a4718387a184a1a981a381)) = box17503_2_gram614_run0 := by decide +kernel

private def box17503_2_gram614_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram614_run0.bind (run row17503Orientation.signs 8 0x321032a882a521a5a293a3919381a941519891a4a19495a3a94191a8a98591a495a3a94393814381a371))).map Grid.toRows)
private def box17503_2_gram614_run8 : Option (Grid 11) := box17503_2_gram614_run8Rows.map Grid.ofRows
private theorem box17503_2_gram614_run8_eq : (box17503_2_gram614_run0.bind (run row17503Orientation.signs 8 0x321032a882a521a5a293a3919381a941519891a4a19495a3a94191a8a98591a495a3a94393814381a371)) = box17503_2_gram614_run8 := by decide +kernel

private def box17503_2_gram614_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram614_run8.bind (run row17503Orientation.signs 8 0x321032a882a521a5a293a3919381a941519891a4a19495a3a941))).map Grid.toRows)
private def box17503_2_gram614_run16 : Option (Grid 11) := box17503_2_gram614_run16Rows.map Grid.ofRows
private theorem box17503_2_gram614_run16_eq : (box17503_2_gram614_run8.bind (run row17503Orientation.signs 8 0x321032a882a521a5a293a3919381a941519891a4a19495a3a941)) = box17503_2_gram614_run16 := by decide +kernel

private def box17503_2_gram614_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram614_run16.bind (run row17503Orientation.signs 5 0x321032a882a521a5a293))).map Grid.toRows)
private def box17503_2_gram614_run24 : Option (Grid 11) := box17503_2_gram614_run24Rows.map Grid.ofRows
private theorem box17503_2_gram614_run24_eq : (box17503_2_gram614_run16.bind (run row17503Orientation.signs 5 0x321032a882a521a5a293)) = box17503_2_gram614_run24 := by decide +kernel

private theorem box17503_2_gram614_run : box17503_2_gram606_right.bind (run row17503Orientation.signs 29 0x321032a882a521a5a293a3919381a941519891a4a19495a3a94191a8a98591a495a3a94393814381a37153a891a891a4718387a184a1a981a381) = box17503_2_gram614_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x321032a882a521a5a293a3919381a941519891a4a19495a3a94191a8a98591a495a3a94393814381a37153a891a891a4718387a184a1a981a381 box17503_2_gram614_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x321032a882a521a5a293a3919381a941519891a4a19495a3a94191a8a98591a495a3a94393814381a371 box17503_2_gram614_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x321032a882a521a5a293a3919381a941519891a4a19495a3a941 box17503_2_gram614_run16_eq (box17503_2_gram614_run24_eq)))

def box17503_2_gram614 : Tree 11 := .close 29 0x321032a882a521a5a293a3919381a941519891a4a19495a3a94191a8a98591a495a3a94393814381a37153a891a891a4718387a184a1a981a381
private theorem box17503_2_gram614_checked : box17503_2_gram614.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram606_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram614_run (by decide +kernel)

def box17503_2_gram606 : Tree 11 := .split 0 0x0 1 8 (120579426961502) box17503_2_gram607 box17503_2_gram614
private theorem box17503_2_gram606_checked : box17503_2_gram606.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram600_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram606_run box17503_2_gram606_left_eq box17503_2_gram606_right_eq box17503_2_gram607_checked box17503_2_gram614_checked

def box17503_2_gram600 : Tree 11 := .split 0 0x0 8 10 (-118038431887948) box17503_2_gram601 box17503_2_gram606
theorem box17503_2_gram600_checked : box17503_2_gram600.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram568_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram600_run box17503_2_gram600_left_eq box17503_2_gram600_right_eq box17503_2_gram601_checked box17503_2_gram606_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
