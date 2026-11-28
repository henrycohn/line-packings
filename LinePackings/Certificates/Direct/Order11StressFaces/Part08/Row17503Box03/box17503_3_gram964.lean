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
private def box17503_3_gram964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram963_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_3_gram964_run0 : Option (Grid 11) := box17503_3_gram964_run0Rows.map Grid.ofRows
private theorem box17503_3_gram964_run0_eq : (box17503_3_gram963_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_3_gram964_run0 := by decide +kernel

private theorem box17503_3_gram964_run : box17503_3_gram963_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_3_gram964_run0 :=
  box17503_3_gram964_run0_eq

private def box17503_3_gram964_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram964_run0 0 0 8 10 (-67299320061416) false).map Grid.toRows)
private def box17503_3_gram964_left : Option (Grid 11) := box17503_3_gram964_leftRows.map Grid.ofRows
private theorem box17503_3_gram964_left_eq : splitChild? row17503Orientation.signs box17503_3_gram964_run0 0 0 8 10 (-67299320061416) false = box17503_3_gram964_left := by decide +kernel

private def box17503_3_gram964_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram964_run0 0 0 8 10 (-67299320061416) true).map Grid.toRows)
private def box17503_3_gram964_right : Option (Grid 11) := box17503_3_gram964_rightRows.map Grid.ofRows
private theorem box17503_3_gram964_right_eq : splitChild? row17503Orientation.signs box17503_3_gram964_run0 0 0 8 10 (-67299320061416) true = box17503_3_gram964_right := by decide +kernel

private def box17503_3_gram965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram964_left.bind (run row17503Orientation.signs 2 0x53a891a4))).map Grid.toRows)
private def box17503_3_gram965_run0 : Option (Grid 11) := box17503_3_gram965_run0Rows.map Grid.ofRows
private theorem box17503_3_gram965_run0_eq : (box17503_3_gram964_left.bind (run row17503Orientation.signs 2 0x53a891a4)) = box17503_3_gram965_run0 := by decide +kernel

private theorem box17503_3_gram965_run : box17503_3_gram964_left.bind (run row17503Orientation.signs 2 0x53a891a4) = box17503_3_gram965_run0 :=
  box17503_3_gram965_run0_eq

private def box17503_3_gram965_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram965_run0 0 0 1 8 (171043600849265) false).map Grid.toRows)
private def box17503_3_gram965_left : Option (Grid 11) := box17503_3_gram965_leftRows.map Grid.ofRows
private theorem box17503_3_gram965_left_eq : splitChild? row17503Orientation.signs box17503_3_gram965_run0 0 0 1 8 (171043600849265) false = box17503_3_gram965_left := by decide +kernel

private def box17503_3_gram965_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram965_run0 0 0 1 8 (171043600849265) true).map Grid.toRows)
private def box17503_3_gram965_right : Option (Grid 11) := box17503_3_gram965_rightRows.map Grid.ofRows
private theorem box17503_3_gram965_right_eq : splitChild? row17503Orientation.signs box17503_3_gram965_run0 0 0 1 8 (171043600849265) true = box17503_3_gram965_right := by decide +kernel

private def box17503_3_gram966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram965_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_3_gram966_run0 : Option (Grid 11) := box17503_3_gram966_run0Rows.map Grid.ofRows
private theorem box17503_3_gram966_run0_eq : (box17503_3_gram965_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_3_gram966_run0 := by decide +kernel

private theorem box17503_3_gram966_run : box17503_3_gram965_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_3_gram966_run0 :=
  box17503_3_gram966_run0_eq

private def box17503_3_gram966_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram966_run0 0 0 1 10 (157345831954457) false).map Grid.toRows)
private def box17503_3_gram966_left : Option (Grid 11) := box17503_3_gram966_leftRows.map Grid.ofRows
private theorem box17503_3_gram966_left_eq : splitChild? row17503Orientation.signs box17503_3_gram966_run0 0 0 1 10 (157345831954457) false = box17503_3_gram966_left := by decide +kernel

private def box17503_3_gram966_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram966_run0 0 0 1 10 (157345831954457) true).map Grid.toRows)
private def box17503_3_gram966_right : Option (Grid 11) := box17503_3_gram966_rightRows.map Grid.ofRows
private theorem box17503_3_gram966_right_eq : splitChild? row17503Orientation.signs box17503_3_gram966_run0 0 0 1 10 (157345831954457) true = box17503_3_gram966_right := by decide +kernel

private def box17503_3_gram967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram966_left.bind (run row17503Orientation.signs 7 0x51a454a1438151a851a484a140a1))).map Grid.toRows)
private def box17503_3_gram967_run0 : Option (Grid 11) := box17503_3_gram967_run0Rows.map Grid.ofRows
private theorem box17503_3_gram967_run0_eq : (box17503_3_gram966_left.bind (run row17503Orientation.signs 7 0x51a454a1438151a851a484a140a1)) = box17503_3_gram967_run0 := by decide +kernel

private theorem box17503_3_gram967_run : box17503_3_gram966_left.bind (run row17503Orientation.signs 7 0x51a454a1438151a851a484a140a1) = box17503_3_gram967_run0 :=
  box17503_3_gram967_run0_eq

private def box17503_3_gram967_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram967_run0 0 0 8 10 (-80163107474708) false).map Grid.toRows)
private def box17503_3_gram967_left : Option (Grid 11) := box17503_3_gram967_leftRows.map Grid.ofRows
private theorem box17503_3_gram967_left_eq : splitChild? row17503Orientation.signs box17503_3_gram967_run0 0 0 8 10 (-80163107474708) false = box17503_3_gram967_left := by decide +kernel

private def box17503_3_gram967_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram967_run0 0 0 8 10 (-80163107474708) true).map Grid.toRows)
private def box17503_3_gram967_right : Option (Grid 11) := box17503_3_gram967_rightRows.map Grid.ofRows
private theorem box17503_3_gram967_right_eq : splitChild? row17503Orientation.signs box17503_3_gram967_run0 0 0 8 10 (-80163107474708) true = box17503_3_gram967_right := by decide +kernel

private def box17503_3_gram968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram967_left.bind (run row17503Orientation.signs 8 0x31909180931093a891a4905292a1a391a251a941903195a891a8a98591a451a4a94195a891a850a8a98591a49543504354a193814381a94153a891a851a891a484a1a981a381a081))).map Grid.toRows)
private def box17503_3_gram968_run0 : Option (Grid 11) := box17503_3_gram968_run0Rows.map Grid.ofRows
private theorem box17503_3_gram968_run0_eq : (box17503_3_gram967_left.bind (run row17503Orientation.signs 8 0x31909180931093a891a4905292a1a391a251a941903195a891a8a98591a451a4a94195a891a850a8a98591a49543504354a193814381a94153a891a851a891a484a1a981a381a081)) = box17503_3_gram968_run0 := by decide +kernel

private def box17503_3_gram968_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram968_run0.bind (run row17503Orientation.signs 8 0x31909180931093a891a4905292a1a391a251a941903195a891a8a98591a451a4a94195a891a850a8a98591a49543504354a193814381a941))).map Grid.toRows)
private def box17503_3_gram968_run8 : Option (Grid 11) := box17503_3_gram968_run8Rows.map Grid.ofRows
private theorem box17503_3_gram968_run8_eq : (box17503_3_gram968_run0.bind (run row17503Orientation.signs 8 0x31909180931093a891a4905292a1a391a251a941903195a891a8a98591a451a4a94195a891a850a8a98591a49543504354a193814381a941)) = box17503_3_gram968_run8 := by decide +kernel

private def box17503_3_gram968_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram968_run8.bind (run row17503Orientation.signs 8 0x31909180931093a891a4905292a1a391a251a941903195a891a8a98591a451a4a94195a891a850a8))).map Grid.toRows)
private def box17503_3_gram968_run16 : Option (Grid 11) := box17503_3_gram968_run16Rows.map Grid.ofRows
private theorem box17503_3_gram968_run16_eq : (box17503_3_gram968_run8.bind (run row17503Orientation.signs 8 0x31909180931093a891a4905292a1a391a251a941903195a891a8a98591a451a4a94195a891a850a8)) = box17503_3_gram968_run16 := by decide +kernel

private def box17503_3_gram968_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram968_run16.bind (run row17503Orientation.signs 8 0x31909180931093a891a4905292a1a391a251a941903195a8))).map Grid.toRows)
private def box17503_3_gram968_run24 : Option (Grid 11) := box17503_3_gram968_run24Rows.map Grid.ofRows
private theorem box17503_3_gram968_run24_eq : (box17503_3_gram968_run16.bind (run row17503Orientation.signs 8 0x31909180931093a891a4905292a1a391a251a941903195a8)) = box17503_3_gram968_run24 := by decide +kernel

private def box17503_3_gram968_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram968_run24.bind (run row17503Orientation.signs 4 0x31909180931093a8))).map Grid.toRows)
private def box17503_3_gram968_run32 : Option (Grid 11) := box17503_3_gram968_run32Rows.map Grid.ofRows
private theorem box17503_3_gram968_run32_eq : (box17503_3_gram968_run24.bind (run row17503Orientation.signs 4 0x31909180931093a8)) = box17503_3_gram968_run32 := by decide +kernel

private theorem box17503_3_gram968_run : box17503_3_gram967_left.bind (run row17503Orientation.signs 36 0x31909180931093a891a4905292a1a391a251a941903195a891a8a98591a451a4a94195a891a850a8a98591a49543504354a193814381a94153a891a851a891a484a1a981a381a081) = box17503_3_gram968_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x31909180931093a891a4905292a1a391a251a941903195a891a8a98591a451a4a94195a891a850a8a98591a49543504354a193814381a94153a891a851a891a484a1a981a381a081 box17503_3_gram968_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x31909180931093a891a4905292a1a391a251a941903195a891a8a98591a451a4a94195a891a850a8a98591a49543504354a193814381a941 box17503_3_gram968_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x31909180931093a891a4905292a1a391a251a941903195a891a8a98591a451a4a94195a891a850a8 box17503_3_gram968_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x31909180931093a891a4905292a1a391a251a941903195a8 box17503_3_gram968_run24_eq (box17503_3_gram968_run32_eq))))

def box17503_3_gram968 : Tree 11 := .close 36 0x31909180931093a891a4905292a1a391a251a941903195a891a8a98591a451a4a94195a891a850a8a98591a49543504354a193814381a94153a891a851a891a484a1a981a381a081
private theorem box17503_3_gram968_checked : box17503_3_gram968.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram967_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram968_run (by decide +kernel)

private def box17503_3_gram969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram967_right.bind (run row17503Orientation.signs 8 0x91a4504354a1a251a94153a891a851a8))).map Grid.toRows)
private def box17503_3_gram969_run0 : Option (Grid 11) := box17503_3_gram969_run0Rows.map Grid.ofRows
private theorem box17503_3_gram969_run0_eq : (box17503_3_gram967_right.bind (run row17503Orientation.signs 8 0x91a4504354a1a251a94153a891a851a8)) = box17503_3_gram969_run0 := by decide +kernel

private theorem box17503_3_gram969_run : box17503_3_gram967_right.bind (run row17503Orientation.signs 8 0x91a4504354a1a251a94153a891a851a8) = box17503_3_gram969_run0 :=
  box17503_3_gram969_run0_eq

private def box17503_3_gram969_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram969_run0 0 0 1 8 (158596804176731) false).map Grid.toRows)
private def box17503_3_gram969_left : Option (Grid 11) := box17503_3_gram969_leftRows.map Grid.ofRows
private theorem box17503_3_gram969_left_eq : splitChild? row17503Orientation.signs box17503_3_gram969_run0 0 0 1 8 (158596804176731) false = box17503_3_gram969_left := by decide +kernel

private def box17503_3_gram969_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram969_run0 0 0 1 8 (158596804176731) true).map Grid.toRows)
private def box17503_3_gram969_right : Option (Grid 11) := box17503_3_gram969_rightRows.map Grid.ofRows
private theorem box17503_3_gram969_right_eq : splitChild? row17503Orientation.signs box17503_3_gram969_run0 0 0 1 8 (158596804176731) true = box17503_3_gram969_right := by decide +kernel

private def box17503_3_gram970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram969_left.bind (run row17503Orientation.signs 8 0x80944093905292a1938190312130321032a993a891a8a985a28591a4a94395439381438182a0215091a851a850a8a985954384a140a1a38193814381a0818031))).map Grid.toRows)
private def box17503_3_gram970_run0 : Option (Grid 11) := box17503_3_gram970_run0Rows.map Grid.ofRows
private theorem box17503_3_gram970_run0_eq : (box17503_3_gram969_left.bind (run row17503Orientation.signs 8 0x80944093905292a1938190312130321032a993a891a8a985a28591a4a94395439381438182a0215091a851a850a8a985954384a140a1a38193814381a0818031)) = box17503_3_gram970_run0 := by decide +kernel

private def box17503_3_gram970_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram970_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1938190312130321032a993a891a8a985a28591a4a94395439381438182a0215091a851a850a8a985))).map Grid.toRows)
private def box17503_3_gram970_run8 : Option (Grid 11) := box17503_3_gram970_run8Rows.map Grid.ofRows
private theorem box17503_3_gram970_run8_eq : (box17503_3_gram970_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1938190312130321032a993a891a8a985a28591a4a94395439381438182a0215091a851a850a8a985)) = box17503_3_gram970_run8 := by decide +kernel

private def box17503_3_gram970_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram970_run8.bind (run row17503Orientation.signs 8 0x80944093905292a1938190312130321032a993a891a8a985a28591a4a9439543))).map Grid.toRows)
private def box17503_3_gram970_run16 : Option (Grid 11) := box17503_3_gram970_run16Rows.map Grid.ofRows
private theorem box17503_3_gram970_run16_eq : (box17503_3_gram970_run8.bind (run row17503Orientation.signs 8 0x80944093905292a1938190312130321032a993a891a8a985a28591a4a9439543)) = box17503_3_gram970_run16 := by decide +kernel

private def box17503_3_gram970_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram970_run16.bind (run row17503Orientation.signs 8 0x80944093905292a19381903121303210))).map Grid.toRows)
private def box17503_3_gram970_run24 : Option (Grid 11) := box17503_3_gram970_run24Rows.map Grid.ofRows
private theorem box17503_3_gram970_run24_eq : (box17503_3_gram970_run16.bind (run row17503Orientation.signs 8 0x80944093905292a19381903121303210)) = box17503_3_gram970_run24 := by decide +kernel

private theorem box17503_3_gram970_run : box17503_3_gram969_left.bind (run row17503Orientation.signs 32 0x80944093905292a1938190312130321032a993a891a8a985a28591a4a94395439381438182a0215091a851a850a8a985954384a140a1a38193814381a0818031) = box17503_3_gram970_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x80944093905292a1938190312130321032a993a891a8a985a28591a4a94395439381438182a0215091a851a850a8a985954384a140a1a38193814381a0818031 box17503_3_gram970_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x80944093905292a1938190312130321032a993a891a8a985a28591a4a94395439381438182a0215091a851a850a8a985 box17503_3_gram970_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x80944093905292a1938190312130321032a993a891a8a985a28591a4a9439543 box17503_3_gram970_run16_eq (box17503_3_gram970_run24_eq)))

def box17503_3_gram970 : Tree 11 := .close 32 0x80944093905292a1938190312130321032a993a891a8a985a28591a4a94395439381438182a0215091a851a850a8a985954384a140a1a38193814381a0818031
private theorem box17503_3_gram970_checked : box17503_3_gram970.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram969_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram970_run (by decide +kernel)

private def box17503_3_gram971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram969_right.bind (run row17503Orientation.signs 8 0x905292a1903195a893a891a4a94393814381a251215091a851a850a8a985954384a1a38193814381a08184318031))).map Grid.toRows)
private def box17503_3_gram971_run0 : Option (Grid 11) := box17503_3_gram971_run0Rows.map Grid.ofRows
private theorem box17503_3_gram971_run0_eq : (box17503_3_gram969_right.bind (run row17503Orientation.signs 8 0x905292a1903195a893a891a4a94393814381a251215091a851a850a8a985954384a1a38193814381a08184318031)) = box17503_3_gram971_run0 := by decide +kernel

private def box17503_3_gram971_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram971_run0.bind (run row17503Orientation.signs 8 0x905292a1903195a893a891a4a94393814381a251215091a851a850a8a985))).map Grid.toRows)
private def box17503_3_gram971_run8 : Option (Grid 11) := box17503_3_gram971_run8Rows.map Grid.ofRows
private theorem box17503_3_gram971_run8_eq : (box17503_3_gram971_run0.bind (run row17503Orientation.signs 8 0x905292a1903195a893a891a4a94393814381a251215091a851a850a8a985)) = box17503_3_gram971_run8 := by decide +kernel

private def box17503_3_gram971_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram971_run8.bind (run row17503Orientation.signs 7 0x905292a1903195a893a891a4a943))).map Grid.toRows)
private def box17503_3_gram971_run16 : Option (Grid 11) := box17503_3_gram971_run16Rows.map Grid.ofRows
private theorem box17503_3_gram971_run16_eq : (box17503_3_gram971_run8.bind (run row17503Orientation.signs 7 0x905292a1903195a893a891a4a943)) = box17503_3_gram971_run16 := by decide +kernel

private theorem box17503_3_gram971_run : box17503_3_gram969_right.bind (run row17503Orientation.signs 23 0x905292a1903195a893a891a4a94393814381a251215091a851a850a8a985954384a1a38193814381a08184318031) = box17503_3_gram971_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x905292a1903195a893a891a4a94393814381a251215091a851a850a8a985954384a1a38193814381a08184318031 box17503_3_gram971_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x905292a1903195a893a891a4a94393814381a251215091a851a850a8a985 box17503_3_gram971_run8_eq (box17503_3_gram971_run16_eq))

def box17503_3_gram971 : Tree 11 := .close 23 0x905292a1903195a893a891a4a94393814381a251215091a851a850a8a985954384a1a38193814381a08184318031
private theorem box17503_3_gram971_checked : box17503_3_gram971.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram969_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram971_run (by decide +kernel)

def box17503_3_gram969 : Tree 11 := .split 8 0x91a4504354a1a251a94153a891a851a8 1 8 (158596804176731) box17503_3_gram970 box17503_3_gram971
private theorem box17503_3_gram969_checked : box17503_3_gram969.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram967_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram969_run box17503_3_gram969_left_eq box17503_3_gram969_right_eq box17503_3_gram970_checked box17503_3_gram971_checked

def box17503_3_gram967 : Tree 11 := .split 7 0x51a454a1438151a851a484a140a1 8 10 (-80163107474708) box17503_3_gram968 box17503_3_gram969
private theorem box17503_3_gram967_checked : box17503_3_gram967.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram966_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram967_run box17503_3_gram967_left_eq box17503_3_gram967_right_eq box17503_3_gram968_checked box17503_3_gram969_checked

private def box17503_3_gram972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram966_right.bind (run row17503Orientation.signs 8 0x51a4504354a193814381a94153a891a851a891a451a484a140a1a981a081a371))).map Grid.toRows)
private def box17503_3_gram972_run0 : Option (Grid 11) := box17503_3_gram972_run0Rows.map Grid.ofRows
private theorem box17503_3_gram972_run0_eq : (box17503_3_gram966_right.bind (run row17503Orientation.signs 8 0x51a4504354a193814381a94153a891a851a891a451a484a140a1a981a081a371)) = box17503_3_gram972_run0 := by decide +kernel

private def box17503_3_gram972_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram972_run0.bind (run row17503Orientation.signs 8 0x51a4504354a193814381a94153a891a8))).map Grid.toRows)
private def box17503_3_gram972_run8 : Option (Grid 11) := box17503_3_gram972_run8Rows.map Grid.ofRows
private theorem box17503_3_gram972_run8_eq : (box17503_3_gram972_run0.bind (run row17503Orientation.signs 8 0x51a4504354a193814381a94153a891a8)) = box17503_3_gram972_run8 := by decide +kernel

private theorem box17503_3_gram972_run : box17503_3_gram966_right.bind (run row17503Orientation.signs 16 0x51a4504354a193814381a94153a891a851a891a451a484a140a1a981a081a371) = box17503_3_gram972_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x51a4504354a193814381a94153a891a851a891a451a484a140a1a981a081a371 box17503_3_gram972_run0_eq (box17503_3_gram972_run8_eq)

private def box17503_3_gram972_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram972_run8 0 0 8 10 (-80163107474708) false).map Grid.toRows)
private def box17503_3_gram972_left : Option (Grid 11) := box17503_3_gram972_leftRows.map Grid.ofRows
private theorem box17503_3_gram972_left_eq : splitChild? row17503Orientation.signs box17503_3_gram972_run8 0 0 8 10 (-80163107474708) false = box17503_3_gram972_left := by decide +kernel

private def box17503_3_gram972_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram972_run8 0 0 8 10 (-80163107474708) true).map Grid.toRows)
private def box17503_3_gram972_right : Option (Grid 11) := box17503_3_gram972_rightRows.map Grid.ofRows
private theorem box17503_3_gram972_right_eq : splitChild? row17503Orientation.signs box17503_3_gram972_run8 0 0 8 10 (-80163107474708) true = box17503_3_gram972_right := by decide +kernel

private def box17503_3_gram973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram972_left.bind (run row17503Orientation.signs 8 0x31909180931081a993a891a4a194905292a1a251a9419031215095a893a891a8a98591a451a4954354a19381a94153a891a851a850a891a4a981a081))).map Grid.toRows)
private def box17503_3_gram973_run0 : Option (Grid 11) := box17503_3_gram973_run0Rows.map Grid.ofRows
private theorem box17503_3_gram973_run0_eq : (box17503_3_gram972_left.bind (run row17503Orientation.signs 8 0x31909180931081a993a891a4a194905292a1a251a9419031215095a893a891a8a98591a451a4954354a19381a94153a891a851a850a891a4a981a081)) = box17503_3_gram973_run0 := by decide +kernel

private def box17503_3_gram973_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram973_run0.bind (run row17503Orientation.signs 8 0x31909180931081a993a891a4a194905292a1a251a9419031215095a893a891a8a98591a451a4954354a19381))).map Grid.toRows)
private def box17503_3_gram973_run8 : Option (Grid 11) := box17503_3_gram973_run8Rows.map Grid.ofRows
private theorem box17503_3_gram973_run8_eq : (box17503_3_gram973_run0.bind (run row17503Orientation.signs 8 0x31909180931081a993a891a4a194905292a1a251a9419031215095a893a891a8a98591a451a4954354a19381)) = box17503_3_gram973_run8 := by decide +kernel

private def box17503_3_gram973_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram973_run8.bind (run row17503Orientation.signs 8 0x31909180931081a993a891a4a194905292a1a251a9419031215095a8))).map Grid.toRows)
private def box17503_3_gram973_run16 : Option (Grid 11) := box17503_3_gram973_run16Rows.map Grid.ofRows
private theorem box17503_3_gram973_run16_eq : (box17503_3_gram973_run8.bind (run row17503Orientation.signs 8 0x31909180931081a993a891a4a194905292a1a251a9419031215095a8)) = box17503_3_gram973_run16 := by decide +kernel

private def box17503_3_gram973_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram973_run16.bind (run row17503Orientation.signs 6 0x31909180931081a993a891a4))).map Grid.toRows)
private def box17503_3_gram973_run24 : Option (Grid 11) := box17503_3_gram973_run24Rows.map Grid.ofRows
private theorem box17503_3_gram973_run24_eq : (box17503_3_gram973_run16.bind (run row17503Orientation.signs 6 0x31909180931081a993a891a4)) = box17503_3_gram973_run24 := by decide +kernel

private theorem box17503_3_gram973_run : box17503_3_gram972_left.bind (run row17503Orientation.signs 30 0x31909180931081a993a891a4a194905292a1a251a9419031215095a893a891a8a98591a451a4954354a19381a94153a891a851a850a891a4a981a081) = box17503_3_gram973_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x31909180931081a993a891a4a194905292a1a251a9419031215095a893a891a8a98591a451a4954354a19381a94153a891a851a850a891a4a981a081 box17503_3_gram973_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x31909180931081a993a891a4a194905292a1a251a9419031215095a893a891a8a98591a451a4954354a19381 box17503_3_gram973_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x31909180931081a993a891a4a194905292a1a251a9419031215095a8 box17503_3_gram973_run16_eq (box17503_3_gram973_run24_eq)))

def box17503_3_gram973 : Tree 11 := .close 30 0x31909180931081a993a891a4a194905292a1a251a9419031215095a893a891a8a98591a451a4954354a19381a94153a891a851a850a891a4a981a081
private theorem box17503_3_gram973_checked : box17503_3_gram973.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram972_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram973_run (by decide +kernel)

private def box17503_3_gram974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram972_right.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a941903195a891a8a98591a4a94195a891a8a98591a451a4954354a193a853a851a850a8))).map Grid.toRows)
private def box17503_3_gram974_run0 : Option (Grid 11) := box17503_3_gram974_run0Rows.map Grid.ofRows
private theorem box17503_3_gram974_run0_eq : (box17503_3_gram972_right.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a941903195a891a8a98591a4a94195a891a8a98591a451a4954354a193a853a851a850a8)) = box17503_3_gram974_run0 := by decide +kernel

private def box17503_3_gram974_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram974_run0.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a941903195a891a8a98591a4a94195a891a8a985))).map Grid.toRows)
private def box17503_3_gram974_run8 : Option (Grid 11) := box17503_3_gram974_run8Rows.map Grid.ofRows
private theorem box17503_3_gram974_run8_eq : (box17503_3_gram974_run0.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a941903195a891a8a98591a4a94195a891a8a985)) = box17503_3_gram974_run8 := by decide +kernel

private def box17503_3_gram974_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram974_run8.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a9419031))).map Grid.toRows)
private def box17503_3_gram974_run16 : Option (Grid 11) := box17503_3_gram974_run16Rows.map Grid.ofRows
private theorem box17503_3_gram974_run16_eq : (box17503_3_gram974_run8.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a9419031)) = box17503_3_gram974_run16 := by decide +kernel

private def box17503_3_gram974_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram974_run16.bind (run row17503Orientation.signs 1 0x9310))).map Grid.toRows)
private def box17503_3_gram974_run24 : Option (Grid 11) := box17503_3_gram974_run24Rows.map Grid.ofRows
private theorem box17503_3_gram974_run24_eq : (box17503_3_gram974_run16.bind (run row17503Orientation.signs 1 0x9310)) = box17503_3_gram974_run24 := by decide +kernel

private theorem box17503_3_gram974_run : box17503_3_gram972_right.bind (run row17503Orientation.signs 25 0x931093a891a4905292a1a391a251a941903195a891a8a98591a4a94195a891a8a98591a451a4954354a193a853a851a850a8) = box17503_3_gram974_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x931093a891a4905292a1a391a251a941903195a891a8a98591a4a94195a891a8a98591a451a4954354a193a853a851a850a8 box17503_3_gram974_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x931093a891a4905292a1a391a251a941903195a891a8a98591a4a94195a891a8a985 box17503_3_gram974_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x931093a891a4905292a1a391a251a9419031 box17503_3_gram974_run16_eq (box17503_3_gram974_run24_eq)))

def box17503_3_gram974 : Tree 11 := .close 25 0x931093a891a4905292a1a391a251a941903195a891a8a98591a4a94195a891a8a98591a451a4954354a193a853a851a850a8
private theorem box17503_3_gram974_checked : box17503_3_gram974.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram972_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram974_run (by decide +kernel)

def box17503_3_gram972 : Tree 11 := .split 16 0x51a4504354a193814381a94153a891a851a891a451a484a140a1a981a081a371 8 10 (-80163107474708) box17503_3_gram973 box17503_3_gram974
private theorem box17503_3_gram972_checked : box17503_3_gram972.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram966_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram972_run box17503_3_gram972_left_eq box17503_3_gram972_right_eq box17503_3_gram973_checked box17503_3_gram974_checked

def box17503_3_gram966 : Tree 11 := .split 1 0x8031 1 10 (157345831954457) box17503_3_gram967 box17503_3_gram972
private theorem box17503_3_gram966_checked : box17503_3_gram966.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram965_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram966_run box17503_3_gram966_left_eq box17503_3_gram966_right_eq box17503_3_gram967_checked box17503_3_gram972_checked

private def box17503_3_gram975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram965_right.bind (run row17503Orientation.signs 8 0x3190931093a891a4905292a1a391a251a94190312150a198519891a451a454a191a850a8a985503195a8519851a495a39381a941a31091a891a4a981a0818031))).map Grid.toRows)
private def box17503_3_gram975_run0 : Option (Grid 11) := box17503_3_gram975_run0Rows.map Grid.ofRows
private theorem box17503_3_gram975_run0_eq : (box17503_3_gram965_right.bind (run row17503Orientation.signs 8 0x3190931093a891a4905292a1a391a251a94190312150a198519891a451a454a191a850a8a985503195a8519851a495a39381a941a31091a891a4a981a0818031)) = box17503_3_gram975_run0 := by decide +kernel

private def box17503_3_gram975_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram975_run0.bind (run row17503Orientation.signs 8 0x3190931093a891a4905292a1a391a251a94190312150a198519891a451a454a191a850a8a985503195a8519851a495a3))).map Grid.toRows)
private def box17503_3_gram975_run8 : Option (Grid 11) := box17503_3_gram975_run8Rows.map Grid.ofRows
private theorem box17503_3_gram975_run8_eq : (box17503_3_gram975_run0.bind (run row17503Orientation.signs 8 0x3190931093a891a4905292a1a391a251a94190312150a198519891a451a454a191a850a8a985503195a8519851a495a3)) = box17503_3_gram975_run8 := by decide +kernel

private def box17503_3_gram975_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram975_run8.bind (run row17503Orientation.signs 8 0x3190931093a891a4905292a1a391a251a94190312150a198519891a451a454a1))).map Grid.toRows)
private def box17503_3_gram975_run16 : Option (Grid 11) := box17503_3_gram975_run16Rows.map Grid.ofRows
private theorem box17503_3_gram975_run16_eq : (box17503_3_gram975_run8.bind (run row17503Orientation.signs 8 0x3190931093a891a4905292a1a391a251a94190312150a198519891a451a454a1)) = box17503_3_gram975_run16 := by decide +kernel

private def box17503_3_gram975_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram975_run16.bind (run row17503Orientation.signs 8 0x3190931093a891a4905292a1a391a251))).map Grid.toRows)
private def box17503_3_gram975_run24 : Option (Grid 11) := box17503_3_gram975_run24Rows.map Grid.ofRows
private theorem box17503_3_gram975_run24_eq : (box17503_3_gram975_run16.bind (run row17503Orientation.signs 8 0x3190931093a891a4905292a1a391a251)) = box17503_3_gram975_run24 := by decide +kernel

private theorem box17503_3_gram975_run : box17503_3_gram965_right.bind (run row17503Orientation.signs 32 0x3190931093a891a4905292a1a391a251a94190312150a198519891a451a454a191a850a8a985503195a8519851a495a39381a941a31091a891a4a981a0818031) = box17503_3_gram975_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x3190931093a891a4905292a1a391a251a94190312150a198519891a451a454a191a850a8a985503195a8519851a495a39381a941a31091a891a4a981a0818031 box17503_3_gram975_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x3190931093a891a4905292a1a391a251a94190312150a198519891a451a454a191a850a8a985503195a8519851a495a3 box17503_3_gram975_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x3190931093a891a4905292a1a391a251a94190312150a198519891a451a454a1 box17503_3_gram975_run16_eq (box17503_3_gram975_run24_eq)))

def box17503_3_gram975 : Tree 11 := .close 32 0x3190931093a891a4905292a1a391a251a94190312150a198519891a451a454a191a850a8a985503195a8519851a495a39381a941a31091a891a4a981a0818031
private theorem box17503_3_gram975_checked : box17503_3_gram975.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram965_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram975_run (by decide +kernel)

def box17503_3_gram965 : Tree 11 := .split 2 0x53a891a4 1 8 (171043600849265) box17503_3_gram966 box17503_3_gram975
private theorem box17503_3_gram965_checked : box17503_3_gram965.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram964_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram965_run box17503_3_gram965_left_eq box17503_3_gram965_right_eq box17503_3_gram966_checked box17503_3_gram975_checked

private theorem box17503_3_gram976_run : box17503_3_gram964_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram964_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram964_right

private def box17503_3_gram976_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram964_right 0 0 1 8 (171043600849265) false).map Grid.toRows)
private def box17503_3_gram976_left : Option (Grid 11) := box17503_3_gram976_leftRows.map Grid.ofRows
private theorem box17503_3_gram976_left_eq : splitChild? row17503Orientation.signs box17503_3_gram964_right 0 0 1 8 (171043600849265) false = box17503_3_gram976_left := by decide +kernel

private def box17503_3_gram976_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram964_right 0 0 1 8 (171043600849265) true).map Grid.toRows)
private def box17503_3_gram976_right : Option (Grid 11) := box17503_3_gram976_rightRows.map Grid.ofRows
private theorem box17503_3_gram976_right_eq : splitChild? row17503Orientation.signs box17503_3_gram964_right 0 0 1 8 (171043600849265) true = box17503_3_gram976_right := by decide +kernel

private def box17503_3_gram977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram976_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_3_gram977_run0 : Option (Grid 11) := box17503_3_gram977_run0Rows.map Grid.ofRows
private theorem box17503_3_gram977_run0_eq : (box17503_3_gram976_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_3_gram977_run0 := by decide +kernel

private theorem box17503_3_gram977_run : box17503_3_gram976_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_3_gram977_run0 :=
  box17503_3_gram977_run0_eq

private def box17503_3_gram977_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram977_run0 0 0 1 10 (157345831954457) false).map Grid.toRows)
private def box17503_3_gram977_left : Option (Grid 11) := box17503_3_gram977_leftRows.map Grid.ofRows
private theorem box17503_3_gram977_left_eq : splitChild? row17503Orientation.signs box17503_3_gram977_run0 0 0 1 10 (157345831954457) false = box17503_3_gram977_left := by decide +kernel

private def box17503_3_gram977_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram977_run0 0 0 1 10 (157345831954457) true).map Grid.toRows)
private def box17503_3_gram977_right : Option (Grid 11) := box17503_3_gram977_rightRows.map Grid.ofRows
private theorem box17503_3_gram977_right_eq : splitChild? row17503Orientation.signs box17503_3_gram977_run0 0 0 1 10 (157345831954457) true = box17503_3_gram977_right := by decide +kernel

private def box17503_3_gram978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram977_left.bind (run row17503Orientation.signs 5 0x84a554a151a891a451a4))).map Grid.toRows)
private def box17503_3_gram978_run0 : Option (Grid 11) := box17503_3_gram978_run0Rows.map Grid.ofRows
private theorem box17503_3_gram978_run0_eq : (box17503_3_gram977_left.bind (run row17503Orientation.signs 5 0x84a554a151a891a451a4)) = box17503_3_gram978_run0 := by decide +kernel

private theorem box17503_3_gram978_run : box17503_3_gram977_left.bind (run row17503Orientation.signs 5 0x84a554a151a891a451a4) = box17503_3_gram978_run0 :=
  box17503_3_gram978_run0_eq

private def box17503_3_gram978_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram978_run0 0 0 8 10 (-54435532648124) false).map Grid.toRows)
private def box17503_3_gram978_left : Option (Grid 11) := box17503_3_gram978_leftRows.map Grid.ofRows
private theorem box17503_3_gram978_left_eq : splitChild? row17503Orientation.signs box17503_3_gram978_run0 0 0 8 10 (-54435532648124) false = box17503_3_gram978_left := by decide +kernel

private def box17503_3_gram978_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram978_run0 0 0 8 10 (-54435532648124) true).map Grid.toRows)
private def box17503_3_gram978_right : Option (Grid 11) := box17503_3_gram978_rightRows.map Grid.ofRows
private theorem box17503_3_gram978_right_eq : splitChild? row17503Orientation.signs box17503_3_gram978_run0 0 0 8 10 (-54435532648124) true = box17503_3_gram978_right := by decide +kernel

private def box17503_3_gram979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram978_left.bind (run row17503Orientation.signs 8 0x91a4918354a1a9819381a25153a851a884a1))).map Grid.toRows)
private def box17503_3_gram979_run0 : Option (Grid 11) := box17503_3_gram979_run0Rows.map Grid.ofRows
private theorem box17503_3_gram979_run0_eq : (box17503_3_gram978_left.bind (run row17503Orientation.signs 8 0x91a4918354a1a9819381a25153a851a884a1)) = box17503_3_gram979_run0 := by decide +kernel

private def box17503_3_gram979_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram979_run0.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_3_gram979_run8 : Option (Grid 11) := box17503_3_gram979_run8Rows.map Grid.ofRows
private theorem box17503_3_gram979_run8_eq : (box17503_3_gram979_run0.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_3_gram979_run8 := by decide +kernel

private theorem box17503_3_gram979_run : box17503_3_gram978_left.bind (run row17503Orientation.signs 9 0x91a4918354a1a9819381a25153a851a884a1) = box17503_3_gram979_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x91a4918354a1a9819381a25153a851a884a1 box17503_3_gram979_run0_eq (box17503_3_gram979_run8_eq)

private def box17503_3_gram979_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram979_run8 0 0 1 8 (158596804176731) false).map Grid.toRows)
private def box17503_3_gram979_left : Option (Grid 11) := box17503_3_gram979_leftRows.map Grid.ofRows
private theorem box17503_3_gram979_left_eq : splitChild? row17503Orientation.signs box17503_3_gram979_run8 0 0 1 8 (158596804176731) false = box17503_3_gram979_left := by decide +kernel

private def box17503_3_gram979_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram979_run8 0 0 1 8 (158596804176731) true).map Grid.toRows)
private def box17503_3_gram979_right : Option (Grid 11) := box17503_3_gram979_rightRows.map Grid.ofRows
private theorem box17503_3_gram979_right_eq : splitChild? row17503Orientation.signs box17503_3_gram979_run8 0 0 1 8 (158596804176731) true = box17503_3_gram979_right := by decide +kernel

private def box17503_3_gram980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram979_left.bind (run row17503Orientation.signs 8 0x8094905292a19031213032a993a891a8a985a28591a4a9439543a98193814381408182a050a8a9859184954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_3_gram980_run0 : Option (Grid 11) := box17503_3_gram980_run0Rows.map Grid.ofRows
private theorem box17503_3_gram980_run0_eq : (box17503_3_gram979_left.bind (run row17503Orientation.signs 8 0x8094905292a19031213032a993a891a8a985a28591a4a9439543a98193814381408182a050a8a9859184954384a1a38193814381a0818031)) = box17503_3_gram980_run0 := by decide +kernel

private def box17503_3_gram980_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram980_run0.bind (run row17503Orientation.signs 8 0x8094905292a19031213032a993a891a8a985a28591a4a9439543a98193814381408182a050a8a985))).map Grid.toRows)
private def box17503_3_gram980_run8 : Option (Grid 11) := box17503_3_gram980_run8Rows.map Grid.ofRows
private theorem box17503_3_gram980_run8_eq : (box17503_3_gram980_run0.bind (run row17503Orientation.signs 8 0x8094905292a19031213032a993a891a8a985a28591a4a9439543a98193814381408182a050a8a985)) = box17503_3_gram980_run8 := by decide +kernel

private def box17503_3_gram980_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram980_run8.bind (run row17503Orientation.signs 8 0x8094905292a19031213032a993a891a8a985a28591a4a943))).map Grid.toRows)
private def box17503_3_gram980_run16 : Option (Grid 11) := box17503_3_gram980_run16Rows.map Grid.ofRows
private theorem box17503_3_gram980_run16_eq : (box17503_3_gram980_run8.bind (run row17503Orientation.signs 8 0x8094905292a19031213032a993a891a8a985a28591a4a943)) = box17503_3_gram980_run16 := by decide +kernel

private def box17503_3_gram980_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram980_run16.bind (run row17503Orientation.signs 4 0x8094905292a19031))).map Grid.toRows)
private def box17503_3_gram980_run24 : Option (Grid 11) := box17503_3_gram980_run24Rows.map Grid.ofRows
private theorem box17503_3_gram980_run24_eq : (box17503_3_gram980_run16.bind (run row17503Orientation.signs 4 0x8094905292a19031)) = box17503_3_gram980_run24 := by decide +kernel

private theorem box17503_3_gram980_run : box17503_3_gram979_left.bind (run row17503Orientation.signs 28 0x8094905292a19031213032a993a891a8a985a28591a4a9439543a98193814381408182a050a8a9859184954384a1a38193814381a0818031) = box17503_3_gram980_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x8094905292a19031213032a993a891a8a985a28591a4a9439543a98193814381408182a050a8a9859184954384a1a38193814381a0818031 box17503_3_gram980_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x8094905292a19031213032a993a891a8a985a28591a4a9439543a98193814381408182a050a8a985 box17503_3_gram980_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x8094905292a19031213032a993a891a8a985a28591a4a943 box17503_3_gram980_run16_eq (box17503_3_gram980_run24_eq)))

def box17503_3_gram980 : Tree 11 := .close 28 0x8094905292a19031213032a993a891a8a985a28591a4a9439543a98193814381408182a050a8a9859184954384a1a38193814381a0818031
private theorem box17503_3_gram980_checked : box17503_3_gram980.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram979_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram980_run (by decide +kernel)

private def box17503_3_gram981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram979_right.bind (run row17503Orientation.signs 8 0x80944093905292a1a2519031213032a995a893a891a8a985a28591a4a9439543438182a093a851a850a8a943504384a140a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_3_gram981_run0 : Option (Grid 11) := box17503_3_gram981_run0Rows.map Grid.ofRows
private theorem box17503_3_gram981_run0_eq : (box17503_3_gram979_right.bind (run row17503Orientation.signs 8 0x80944093905292a1a2519031213032a995a893a891a8a985a28591a4a9439543438182a093a851a850a8a943504384a140a1a981a38193814381a0818031)) = box17503_3_gram981_run0 := by decide +kernel

private def box17503_3_gram981_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram981_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1a2519031213032a995a893a891a8a985a28591a4a9439543438182a093a851a850a8a9435043))).map Grid.toRows)
private def box17503_3_gram981_run8 : Option (Grid 11) := box17503_3_gram981_run8Rows.map Grid.ofRows
private theorem box17503_3_gram981_run8_eq : (box17503_3_gram981_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1a2519031213032a995a893a891a8a985a28591a4a9439543438182a093a851a850a8a9435043)) = box17503_3_gram981_run8 := by decide +kernel

private def box17503_3_gram981_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram981_run8.bind (run row17503Orientation.signs 8 0x80944093905292a1a2519031213032a995a893a891a8a985a28591a4a943))).map Grid.toRows)
private def box17503_3_gram981_run16 : Option (Grid 11) := box17503_3_gram981_run16Rows.map Grid.ofRows
private theorem box17503_3_gram981_run16_eq : (box17503_3_gram981_run8.bind (run row17503Orientation.signs 8 0x80944093905292a1a2519031213032a995a893a891a8a985a28591a4a943)) = box17503_3_gram981_run16 := by decide +kernel

private def box17503_3_gram981_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram981_run16.bind (run row17503Orientation.signs 7 0x80944093905292a1a25190312130))).map Grid.toRows)
private def box17503_3_gram981_run24 : Option (Grid 11) := box17503_3_gram981_run24Rows.map Grid.ofRows
private theorem box17503_3_gram981_run24_eq : (box17503_3_gram981_run16.bind (run row17503Orientation.signs 7 0x80944093905292a1a25190312130)) = box17503_3_gram981_run24 := by decide +kernel

private theorem box17503_3_gram981_run : box17503_3_gram979_right.bind (run row17503Orientation.signs 31 0x80944093905292a1a2519031213032a995a893a891a8a985a28591a4a9439543438182a093a851a850a8a943504384a140a1a981a38193814381a0818031) = box17503_3_gram981_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x80944093905292a1a2519031213032a995a893a891a8a985a28591a4a9439543438182a093a851a850a8a943504384a140a1a981a38193814381a0818031 box17503_3_gram981_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x80944093905292a1a2519031213032a995a893a891a8a985a28591a4a9439543438182a093a851a850a8a9435043 box17503_3_gram981_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x80944093905292a1a2519031213032a995a893a891a8a985a28591a4a943 box17503_3_gram981_run16_eq (box17503_3_gram981_run24_eq)))

def box17503_3_gram981 : Tree 11 := .close 31 0x80944093905292a1a2519031213032a995a893a891a8a985a28591a4a9439543438182a093a851a850a8a943504384a140a1a981a38193814381a0818031
private theorem box17503_3_gram981_checked : box17503_3_gram981.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram979_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram981_run (by decide +kernel)

def box17503_3_gram979 : Tree 11 := .split 9 0x91a4918354a1a9819381a25153a851a884a1 1 8 (158596804176731) box17503_3_gram980 box17503_3_gram981
private theorem box17503_3_gram979_checked : box17503_3_gram979.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram978_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram979_run box17503_3_gram979_left_eq box17503_3_gram979_right_eq box17503_3_gram980_checked box17503_3_gram981_checked

private def box17503_3_gram982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram978_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a25151a8a081))).map Grid.toRows)
private def box17503_3_gram982_run0 : Option (Grid 11) := box17503_3_gram982_run0Rows.map Grid.ofRows
private theorem box17503_3_gram982_run0_eq : (box17503_3_gram978_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a25151a8a081)) = box17503_3_gram982_run0 := by decide +kernel

private def box17503_3_gram982_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram982_run0.bind (run row17503Orientation.signs 3 0xa28582a0a285))).map Grid.toRows)
private def box17503_3_gram982_run8 : Option (Grid 11) := box17503_3_gram982_run8Rows.map Grid.ofRows
private theorem box17503_3_gram982_run8_eq : (box17503_3_gram982_run0.bind (run row17503Orientation.signs 3 0xa28582a0a285)) = box17503_3_gram982_run8 := by decide +kernel

private theorem box17503_3_gram982_run : box17503_3_gram978_right.bind (run row17503Orientation.signs 11 0xa28582a0a28582a0a28582a0a28582a0a25151a8a081) = box17503_3_gram982_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa28582a0a28582a0a28582a0a28582a0a25151a8a081 box17503_3_gram982_run0_eq (box17503_3_gram982_run8_eq)

private def box17503_3_gram982_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram982_run8 0 0 1 8 (158596804176731) false).map Grid.toRows)
private def box17503_3_gram982_left : Option (Grid 11) := box17503_3_gram982_leftRows.map Grid.ofRows
private theorem box17503_3_gram982_left_eq : splitChild? row17503Orientation.signs box17503_3_gram982_run8 0 0 1 8 (158596804176731) false = box17503_3_gram982_left := by decide +kernel

private def box17503_3_gram982_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram982_run8 0 0 1 8 (158596804176731) true).map Grid.toRows)
private def box17503_3_gram982_right : Option (Grid 11) := box17503_3_gram982_rightRows.map Grid.ofRows
private theorem box17503_3_gram982_right_eq : splitChild? row17503Orientation.signs box17503_3_gram982_run8 0 0 1 8 (158596804176731) true = box17503_3_gram982_right := by decide +kernel

private def box17503_3_gram983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram982_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298a985a2859285a943954354a1a9819381438182a053a851a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_3_gram983_run0 : Option (Grid 11) := box17503_3_gram983_run0Rows.map Grid.ofRows
private theorem box17503_3_gram983_run0_eq : (box17503_3_gram982_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298a985a2859285a943954354a1a9819381438182a053a851a89184918384a1a3819381a0818031)) = box17503_3_gram983_run0 := by decide +kernel

private def box17503_3_gram983_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram983_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298a985a2859285a943954354a1a9819381438182a053a8))).map Grid.toRows)
private def box17503_3_gram983_run8 : Option (Grid 11) := box17503_3_gram983_run8Rows.map Grid.ofRows
private theorem box17503_3_gram983_run8_eq : (box17503_3_gram983_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298a985a2859285a943954354a1a9819381438182a053a8)) = box17503_3_gram983_run8 := by decide +kernel

private def box17503_3_gram983_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram983_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298a985a2859285))).map Grid.toRows)
private def box17503_3_gram983_run16 : Option (Grid 11) := box17503_3_gram983_run16Rows.map Grid.ofRows
private theorem box17503_3_gram983_run16_eq : (box17503_3_gram983_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298a985a2859285)) = box17503_3_gram983_run16 := by decide +kernel

private theorem box17503_3_gram983_run : box17503_3_gram982_left.bind (run row17503Orientation.signs 24 0x312032a921a993a8a298a985a2859285a943954354a1a9819381438182a053a851a89184918384a1a3819381a0818031) = box17503_3_gram983_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x312032a921a993a8a298a985a2859285a943954354a1a9819381438182a053a851a89184918384a1a3819381a0818031 box17503_3_gram983_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x312032a921a993a8a298a985a2859285a943954354a1a9819381438182a053a8 box17503_3_gram983_run8_eq (box17503_3_gram983_run16_eq))

def box17503_3_gram983 : Tree 11 := .close 24 0x312032a921a993a8a298a985a2859285a943954354a1a9819381438182a053a851a89184918384a1a3819381a0818031
private theorem box17503_3_gram983_checked : box17503_3_gram983.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram982_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram983_run (by decide +kernel)

private def box17503_3_gram984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram982_right.bind (run row17503Orientation.signs 8 0x809490529285954354a19381438182a053a851a850a89184918384a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_3_gram984_run0 : Option (Grid 11) := box17503_3_gram984_run0Rows.map Grid.ofRows
private theorem box17503_3_gram984_run0_eq : (box17503_3_gram982_right.bind (run row17503Orientation.signs 8 0x809490529285954354a19381438182a053a851a850a89184918384a140a1a3819381a0818031)) = box17503_3_gram984_run0 := by decide +kernel

private def box17503_3_gram984_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram984_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a19381438182a053a851a850a8))).map Grid.toRows)
private def box17503_3_gram984_run8 : Option (Grid 11) := box17503_3_gram984_run8Rows.map Grid.ofRows
private theorem box17503_3_gram984_run8_eq : (box17503_3_gram984_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a19381438182a053a851a850a8)) = box17503_3_gram984_run8 := by decide +kernel

private def box17503_3_gram984_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram984_run8.bind (run row17503Orientation.signs 3 0x809490529285))).map Grid.toRows)
private def box17503_3_gram984_run16 : Option (Grid 11) := box17503_3_gram984_run16Rows.map Grid.ofRows
private theorem box17503_3_gram984_run16_eq : (box17503_3_gram984_run8.bind (run row17503Orientation.signs 3 0x809490529285)) = box17503_3_gram984_run16 := by decide +kernel

private theorem box17503_3_gram984_run : box17503_3_gram982_right.bind (run row17503Orientation.signs 19 0x809490529285954354a19381438182a053a851a850a89184918384a140a1a3819381a0818031) = box17503_3_gram984_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x809490529285954354a19381438182a053a851a850a89184918384a140a1a3819381a0818031 box17503_3_gram984_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x809490529285954354a19381438182a053a851a850a8 box17503_3_gram984_run8_eq (box17503_3_gram984_run16_eq))

def box17503_3_gram984 : Tree 11 := .close 19 0x809490529285954354a19381438182a053a851a850a89184918384a140a1a3819381a0818031
private theorem box17503_3_gram984_checked : box17503_3_gram984.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram982_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram984_run (by decide +kernel)

def box17503_3_gram982 : Tree 11 := .split 11 0xa28582a0a28582a0a28582a0a28582a0a25151a8a081 1 8 (158596804176731) box17503_3_gram983 box17503_3_gram984
private theorem box17503_3_gram982_checked : box17503_3_gram982.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram978_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram982_run box17503_3_gram982_left_eq box17503_3_gram982_right_eq box17503_3_gram983_checked box17503_3_gram984_checked

def box17503_3_gram978 : Tree 11 := .split 5 0x84a554a151a891a451a4 8 10 (-54435532648124) box17503_3_gram979 box17503_3_gram982
private theorem box17503_3_gram978_checked : box17503_3_gram978.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram977_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram978_run box17503_3_gram978_left_eq box17503_3_gram978_right_eq box17503_3_gram979_checked box17503_3_gram982_checked

private def box17503_3_gram985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram977_right.bind (run row17503Orientation.signs 8 0x84a591a454a1a94191a451a4918354a151a851a4a371))).map Grid.toRows)
private def box17503_3_gram985_run0 : Option (Grid 11) := box17503_3_gram985_run0Rows.map Grid.ofRows
private theorem box17503_3_gram985_run0_eq : (box17503_3_gram977_right.bind (run row17503Orientation.signs 8 0x84a591a454a1a94191a451a4918354a151a851a4a371)) = box17503_3_gram985_run0 := by decide +kernel

private def box17503_3_gram985_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram985_run0.bind (run row17503Orientation.signs 3 0x84a591a454a1))).map Grid.toRows)
private def box17503_3_gram985_run8 : Option (Grid 11) := box17503_3_gram985_run8Rows.map Grid.ofRows
private theorem box17503_3_gram985_run8_eq : (box17503_3_gram985_run0.bind (run row17503Orientation.signs 3 0x84a591a454a1)) = box17503_3_gram985_run8 := by decide +kernel

private theorem box17503_3_gram985_run : box17503_3_gram977_right.bind (run row17503Orientation.signs 11 0x84a591a454a1a94191a451a4918354a151a851a4a371) = box17503_3_gram985_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x84a591a454a1a94191a451a4918354a151a851a4a371 box17503_3_gram985_run0_eq (box17503_3_gram985_run8_eq)

private def box17503_3_gram985_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram985_run8 0 0 8 10 (-54435532648124) false).map Grid.toRows)
private def box17503_3_gram985_left : Option (Grid 11) := box17503_3_gram985_leftRows.map Grid.ofRows
private theorem box17503_3_gram985_left_eq : splitChild? row17503Orientation.signs box17503_3_gram985_run8 0 0 8 10 (-54435532648124) false = box17503_3_gram985_left := by decide +kernel

private def box17503_3_gram985_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram985_run8 0 0 8 10 (-54435532648124) true).map Grid.toRows)
private def box17503_3_gram985_right : Option (Grid 11) := box17503_3_gram985_rightRows.map Grid.ofRows
private theorem box17503_3_gram985_right_eq : splitChild? row17503Orientation.signs box17503_3_gram985_run8 0 0 8 10 (-54435532648124) true = box17503_3_gram985_right := by decide +kernel

private def box17503_3_gram986_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram985_left.bind (run row17503Orientation.signs 8 0x93a891a8a98591a4a94195a891a8a98591a495438491a94193a8a98591a49543a94193a891a8a98591a49543a94193a8a98591a4954354a1a94193a891a451a4a94191a8a985954354a1438193a8a94191a884a5a98591a451a4954354a1438193a8a94184a591a451a4504354a193814381a94153a891a851a891a484a140a1a981a081))).map Grid.toRows)
private def box17503_3_gram986_run0 : Option (Grid 11) := box17503_3_gram986_run0Rows.map Grid.ofRows
private theorem box17503_3_gram986_run0_eq : (box17503_3_gram985_left.bind (run row17503Orientation.signs 8 0x93a891a8a98591a4a94195a891a8a98591a495438491a94193a8a98591a49543a94193a891a8a98591a49543a94193a8a98591a4954354a1a94193a891a451a4a94191a8a985954354a1438193a8a94191a884a5a98591a451a4954354a1438193a8a94184a591a451a4504354a193814381a94153a891a851a891a484a140a1a981a081)) = box17503_3_gram986_run0 := by decide +kernel

private def box17503_3_gram986_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram986_run0.bind (run row17503Orientation.signs 8 0x93a891a8a98591a4a94195a891a8a98591a495438491a94193a8a98591a49543a94193a891a8a98591a49543a94193a8a98591a4954354a1a94193a891a451a4a94191a8a985954354a1438193a8a94191a884a5a98591a451a4954354a1438193a8a94184a591a451a4504354a193814381a941))).map Grid.toRows)
private def box17503_3_gram986_run8 : Option (Grid 11) := box17503_3_gram986_run8Rows.map Grid.ofRows
private theorem box17503_3_gram986_run8_eq : (box17503_3_gram986_run0.bind (run row17503Orientation.signs 8 0x93a891a8a98591a4a94195a891a8a98591a495438491a94193a8a98591a49543a94193a891a8a98591a49543a94193a8a98591a4954354a1a94193a891a451a4a94191a8a985954354a1438193a8a94191a884a5a98591a451a4954354a1438193a8a94184a591a451a4504354a193814381a941)) = box17503_3_gram986_run8 := by decide +kernel

private def box17503_3_gram986_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram986_run8.bind (run row17503Orientation.signs 8 0x93a891a8a98591a4a94195a891a8a98591a495438491a94193a8a98591a49543a94193a891a8a98591a49543a94193a8a98591a4954354a1a94193a891a451a4a94191a8a985954354a1438193a8a94191a884a5a98591a451a4954354a1438193a8a941))).map Grid.toRows)
private def box17503_3_gram986_run16 : Option (Grid 11) := box17503_3_gram986_run16Rows.map Grid.ofRows
private theorem box17503_3_gram986_run16_eq : (box17503_3_gram986_run8.bind (run row17503Orientation.signs 8 0x93a891a8a98591a4a94195a891a8a98591a495438491a94193a8a98591a49543a94193a891a8a98591a49543a94193a8a98591a4954354a1a94193a891a451a4a94191a8a985954354a1438193a8a94191a884a5a98591a451a4954354a1438193a8a941)) = box17503_3_gram986_run16 := by decide +kernel

private def box17503_3_gram986_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram986_run16.bind (run row17503Orientation.signs 8 0x93a891a8a98591a4a94195a891a8a98591a495438491a94193a8a98591a49543a94193a891a8a98591a49543a94193a8a98591a4954354a1a94193a891a451a4a94191a8a985954354a1438193a8a94191a884a5))).map Grid.toRows)
private def box17503_3_gram986_run24 : Option (Grid 11) := box17503_3_gram986_run24Rows.map Grid.ofRows
private theorem box17503_3_gram986_run24_eq : (box17503_3_gram986_run16.bind (run row17503Orientation.signs 8 0x93a891a8a98591a4a94195a891a8a98591a495438491a94193a8a98591a49543a94193a891a8a98591a49543a94193a8a98591a4954354a1a94193a891a451a4a94191a8a985954354a1438193a8a94191a884a5)) = box17503_3_gram986_run24 := by decide +kernel

private def box17503_3_gram986_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram986_run24.bind (run row17503Orientation.signs 8 0x93a891a8a98591a4a94195a891a8a98591a495438491a94193a8a98591a49543a94193a891a8a98591a49543a94193a8a98591a4954354a1a94193a891a451a4a94191a8))).map Grid.toRows)
private def box17503_3_gram986_run32 : Option (Grid 11) := box17503_3_gram986_run32Rows.map Grid.ofRows
private theorem box17503_3_gram986_run32_eq : (box17503_3_gram986_run24.bind (run row17503Orientation.signs 8 0x93a891a8a98591a4a94195a891a8a98591a495438491a94193a8a98591a49543a94193a891a8a98591a49543a94193a8a98591a4954354a1a94193a891a451a4a94191a8)) = box17503_3_gram986_run32 := by decide +kernel

private def box17503_3_gram986_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram986_run32.bind (run row17503Orientation.signs 8 0x93a891a8a98591a4a94195a891a8a98591a495438491a94193a8a98591a49543a94193a891a8a98591a49543a94193a8a98591a4))).map Grid.toRows)
private def box17503_3_gram986_run40 : Option (Grid 11) := box17503_3_gram986_run40Rows.map Grid.ofRows
private theorem box17503_3_gram986_run40_eq : (box17503_3_gram986_run32.bind (run row17503Orientation.signs 8 0x93a891a8a98591a4a94195a891a8a98591a495438491a94193a8a98591a49543a94193a891a8a98591a49543a94193a8a98591a4)) = box17503_3_gram986_run40 := by decide +kernel

private def box17503_3_gram986_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram986_run40.bind (run row17503Orientation.signs 8 0x93a891a8a98591a4a94195a891a8a98591a495438491a94193a8a98591a49543a94193a8))).map Grid.toRows)
private def box17503_3_gram986_run48 : Option (Grid 11) := box17503_3_gram986_run48Rows.map Grid.ofRows
private theorem box17503_3_gram986_run48_eq : (box17503_3_gram986_run40.bind (run row17503Orientation.signs 8 0x93a891a8a98591a4a94195a891a8a98591a495438491a94193a8a98591a49543a94193a8)) = box17503_3_gram986_run48 := by decide +kernel

private def box17503_3_gram986_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram986_run48.bind (run row17503Orientation.signs 8 0x93a891a8a98591a4a94195a891a8a98591a49543))).map Grid.toRows)
private def box17503_3_gram986_run56 : Option (Grid 11) := box17503_3_gram986_run56Rows.map Grid.ofRows
private theorem box17503_3_gram986_run56_eq : (box17503_3_gram986_run48.bind (run row17503Orientation.signs 8 0x93a891a8a98591a4a94195a891a8a98591a49543)) = box17503_3_gram986_run56 := by decide +kernel

private def box17503_3_gram986_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram986_run56.bind (run row17503Orientation.signs 2 0x93a891a8))).map Grid.toRows)
private def box17503_3_gram986_run64 : Option (Grid 11) := box17503_3_gram986_run64Rows.map Grid.ofRows
private theorem box17503_3_gram986_run64_eq : (box17503_3_gram986_run56.bind (run row17503Orientation.signs 2 0x93a891a8)) = box17503_3_gram986_run64 := by decide +kernel

private theorem box17503_3_gram986_run : box17503_3_gram985_left.bind (run row17503Orientation.signs 66 0x93a891a8a98591a4a94195a891a8a98591a495438491a94193a8a98591a49543a94193a891a8a98591a49543a94193a8a98591a4954354a1a94193a891a451a4a94191a8a985954354a1438193a8a94191a884a5a98591a451a4954354a1438193a8a94184a591a451a4504354a193814381a94153a891a851a891a484a140a1a981a081) = box17503_3_gram986_run64 :=
  run_from_eq row17503Orientation.signs 8 58 0x93a891a8a98591a4a94195a891a8a98591a495438491a94193a8a98591a49543a94193a891a8a98591a49543a94193a8a98591a4954354a1a94193a891a451a4a94191a8a985954354a1438193a8a94191a884a5a98591a451a4954354a1438193a8a94184a591a451a4504354a193814381a94153a891a851a891a484a140a1a981a081 box17503_3_gram986_run0_eq (run_from_eq row17503Orientation.signs 8 50 0x93a891a8a98591a4a94195a891a8a98591a495438491a94193a8a98591a49543a94193a891a8a98591a49543a94193a8a98591a4954354a1a94193a891a451a4a94191a8a985954354a1438193a8a94191a884a5a98591a451a4954354a1438193a8a94184a591a451a4504354a193814381a941 box17503_3_gram986_run8_eq (run_from_eq row17503Orientation.signs 8 42 0x93a891a8a98591a4a94195a891a8a98591a495438491a94193a8a98591a49543a94193a891a8a98591a49543a94193a8a98591a4954354a1a94193a891a451a4a94191a8a985954354a1438193a8a94191a884a5a98591a451a4954354a1438193a8a941 box17503_3_gram986_run16_eq (run_from_eq row17503Orientation.signs 8 34 0x93a891a8a98591a4a94195a891a8a98591a495438491a94193a8a98591a49543a94193a891a8a98591a49543a94193a8a98591a4954354a1a94193a891a451a4a94191a8a985954354a1438193a8a94191a884a5 box17503_3_gram986_run24_eq (run_from_eq row17503Orientation.signs 8 26 0x93a891a8a98591a4a94195a891a8a98591a495438491a94193a8a98591a49543a94193a891a8a98591a49543a94193a8a98591a4954354a1a94193a891a451a4a94191a8 box17503_3_gram986_run32_eq (run_from_eq row17503Orientation.signs 8 18 0x93a891a8a98591a4a94195a891a8a98591a495438491a94193a8a98591a49543a94193a891a8a98591a49543a94193a8a98591a4 box17503_3_gram986_run40_eq (run_from_eq row17503Orientation.signs 8 10 0x93a891a8a98591a4a94195a891a8a98591a495438491a94193a8a98591a49543a94193a8 box17503_3_gram986_run48_eq (run_from_eq row17503Orientation.signs 8 2 0x93a891a8a98591a4a94195a891a8a98591a49543 box17503_3_gram986_run56_eq (box17503_3_gram986_run64_eq))))))))

private def box17503_3_gram986_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram986_run64 0 0 1 8 (158596804176731) false).map Grid.toRows)
private def box17503_3_gram986_left : Option (Grid 11) := box17503_3_gram986_leftRows.map Grid.ofRows
private theorem box17503_3_gram986_left_eq : splitChild? row17503Orientation.signs box17503_3_gram986_run64 0 0 1 8 (158596804176731) false = box17503_3_gram986_left := by decide +kernel

private def box17503_3_gram986_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram986_run64 0 0 1 8 (158596804176731) true).map Grid.toRows)
private def box17503_3_gram986_right : Option (Grid 11) := box17503_3_gram986_rightRows.map Grid.ofRows
private theorem box17503_3_gram986_right_eq : splitChild? row17503Orientation.signs box17503_3_gram986_run64 0 0 1 8 (158596804176731) true = box17503_3_gram986_right := by decide +kernel

private def box17503_3_gram987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram986_left.bind (run row17503Orientation.signs 8 0x905292a1a251a94190319180215095a893a851a850a891a4a9439052a38193814381a0819081923190318031))).map Grid.toRows)
private def box17503_3_gram987_run0 : Option (Grid 11) := box17503_3_gram987_run0Rows.map Grid.ofRows
private theorem box17503_3_gram987_run0_eq : (box17503_3_gram986_left.bind (run row17503Orientation.signs 8 0x905292a1a251a94190319180215095a893a851a850a891a4a9439052a38193814381a0819081923190318031)) = box17503_3_gram987_run0 := by decide +kernel

private def box17503_3_gram987_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram987_run0.bind (run row17503Orientation.signs 8 0x905292a1a251a94190319180215095a893a851a850a891a4a9439052))).map Grid.toRows)
private def box17503_3_gram987_run8 : Option (Grid 11) := box17503_3_gram987_run8Rows.map Grid.ofRows
private theorem box17503_3_gram987_run8_eq : (box17503_3_gram987_run0.bind (run row17503Orientation.signs 8 0x905292a1a251a94190319180215095a893a851a850a891a4a9439052)) = box17503_3_gram987_run8 := by decide +kernel

private def box17503_3_gram987_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram987_run8.bind (run row17503Orientation.signs 6 0x905292a1a251a94190319180))).map Grid.toRows)
private def box17503_3_gram987_run16 : Option (Grid 11) := box17503_3_gram987_run16Rows.map Grid.ofRows
private theorem box17503_3_gram987_run16_eq : (box17503_3_gram987_run8.bind (run row17503Orientation.signs 6 0x905292a1a251a94190319180)) = box17503_3_gram987_run16 := by decide +kernel

private theorem box17503_3_gram987_run : box17503_3_gram986_left.bind (run row17503Orientation.signs 22 0x905292a1a251a94190319180215095a893a851a850a891a4a9439052a38193814381a0819081923190318031) = box17503_3_gram987_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x905292a1a251a94190319180215095a893a851a850a891a4a9439052a38193814381a0819081923190318031 box17503_3_gram987_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x905292a1a251a94190319180215095a893a851a850a891a4a9439052 box17503_3_gram987_run8_eq (box17503_3_gram987_run16_eq))

def box17503_3_gram987 : Tree 11 := .close 22 0x905292a1a251a94190319180215095a893a851a850a891a4a9439052a38193814381a0819081923190318031
private theorem box17503_3_gram987_checked : box17503_3_gram987.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram986_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram987_run (by decide +kernel)

private def box17503_3_gram988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram986_right.bind (run row17503Orientation.signs 8 0x905292319031215095a893a891a851a850a891a4a943a3814381a0818031))).map Grid.toRows)
private def box17503_3_gram988_run0 : Option (Grid 11) := box17503_3_gram988_run0Rows.map Grid.ofRows
private theorem box17503_3_gram988_run0_eq : (box17503_3_gram986_right.bind (run row17503Orientation.signs 8 0x905292319031215095a893a891a851a850a891a4a943a3814381a0818031)) = box17503_3_gram988_run0 := by decide +kernel

private def box17503_3_gram988_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram988_run0.bind (run row17503Orientation.signs 7 0x905292319031215095a893a891a8))).map Grid.toRows)
private def box17503_3_gram988_run8 : Option (Grid 11) := box17503_3_gram988_run8Rows.map Grid.ofRows
private theorem box17503_3_gram988_run8_eq : (box17503_3_gram988_run0.bind (run row17503Orientation.signs 7 0x905292319031215095a893a891a8)) = box17503_3_gram988_run8 := by decide +kernel

private theorem box17503_3_gram988_run : box17503_3_gram986_right.bind (run row17503Orientation.signs 15 0x905292319031215095a893a891a851a850a891a4a943a3814381a0818031) = box17503_3_gram988_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x905292319031215095a893a891a851a850a891a4a943a3814381a0818031 box17503_3_gram988_run0_eq (box17503_3_gram988_run8_eq)

def box17503_3_gram988 : Tree 11 := .close 15 0x905292319031215095a893a891a851a850a891a4a943a3814381a0818031
private theorem box17503_3_gram988_checked : box17503_3_gram988.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram986_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram988_run (by decide +kernel)

def box17503_3_gram986 : Tree 11 := .split 66 0x93a891a8a98591a4a94195a891a8a98591a495438491a94193a8a98591a49543a94193a891a8a98591a49543a94193a8a98591a4954354a1a94193a891a451a4a94191a8a985954354a1438193a8a94191a884a5a98591a451a4954354a1438193a8a94184a591a451a4504354a193814381a94153a891a851a891a484a140a1a981a081 1 8 (158596804176731) box17503_3_gram987 box17503_3_gram988
private theorem box17503_3_gram986_checked : box17503_3_gram986.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram985_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram986_run box17503_3_gram986_left_eq box17503_3_gram986_right_eq box17503_3_gram987_checked box17503_3_gram988_checked

private def box17503_3_gram989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram985_right.bind (run row17503Orientation.signs 3 0xa25151a884a1))).map Grid.toRows)
private def box17503_3_gram989_run0 : Option (Grid 11) := box17503_3_gram989_run0Rows.map Grid.ofRows
private theorem box17503_3_gram989_run0_eq : (box17503_3_gram985_right.bind (run row17503Orientation.signs 3 0xa25151a884a1)) = box17503_3_gram989_run0 := by decide +kernel

private theorem box17503_3_gram989_run : box17503_3_gram985_right.bind (run row17503Orientation.signs 3 0xa25151a884a1) = box17503_3_gram989_run0 :=
  box17503_3_gram989_run0_eq

private def box17503_3_gram989_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram989_run0 0 0 1 8 (158596804176731) false).map Grid.toRows)
private def box17503_3_gram989_left : Option (Grid 11) := box17503_3_gram989_leftRows.map Grid.ofRows
private theorem box17503_3_gram989_left_eq : splitChild? row17503Orientation.signs box17503_3_gram989_run0 0 0 1 8 (158596804176731) false = box17503_3_gram989_left := by decide +kernel

private def box17503_3_gram989_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram989_run0 0 0 1 8 (158596804176731) true).map Grid.toRows)
private def box17503_3_gram989_right : Option (Grid 11) := box17503_3_gram989_rightRows.map Grid.ofRows
private theorem box17503_3_gram989_right_eq : splitChild? row17503Orientation.signs box17503_3_gram989_run0 0 0 1 8 (158596804176731) true = box17503_3_gram989_right := by decide +kernel

private def box17503_3_gram990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram989_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a285928591a482a0a985a285a943954354a1a9819381438182a0215053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_3_gram990_run0 : Option (Grid 11) := box17503_3_gram990_run0Rows.map Grid.ofRows
private theorem box17503_3_gram990_run0_eq : (box17503_3_gram989_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a285928591a482a0a985a285a943954354a1a9819381438182a0215053a851a850a8918484a1a381a0818031)) = box17503_3_gram990_run0 := by decide +kernel

private def box17503_3_gram990_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram990_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a285928591a482a0a985a285a943954354a1a9819381438182a02150))).map Grid.toRows)
private def box17503_3_gram990_run8 : Option (Grid 11) := box17503_3_gram990_run8Rows.map Grid.ofRows
private theorem box17503_3_gram990_run8_eq : (box17503_3_gram990_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a285928591a482a0a985a285a943954354a1a9819381438182a02150)) = box17503_3_gram990_run8 := by decide +kernel

private def box17503_3_gram990_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram990_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a285928591a482a0a985a285))).map Grid.toRows)
private def box17503_3_gram990_run16 : Option (Grid 11) := box17503_3_gram990_run16Rows.map Grid.ofRows
private theorem box17503_3_gram990_run16_eq : (box17503_3_gram990_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a285928591a482a0a985a285)) = box17503_3_gram990_run16 := by decide +kernel

private def box17503_3_gram990_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram990_run16.bind (run row17503Orientation.signs 3 0x321032a921a9))).map Grid.toRows)
private def box17503_3_gram990_run24 : Option (Grid 11) := box17503_3_gram990_run24Rows.map Grid.ofRows
private theorem box17503_3_gram990_run24_eq : (box17503_3_gram990_run16.bind (run row17503Orientation.signs 3 0x321032a921a9)) = box17503_3_gram990_run24 := by decide +kernel

private theorem box17503_3_gram990_run : box17503_3_gram989_left.bind (run row17503Orientation.signs 27 0x321032a921a993a8a298a285928591a482a0a985a285a943954354a1a9819381438182a0215053a851a850a8918484a1a381a0818031) = box17503_3_gram990_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x321032a921a993a8a298a285928591a482a0a985a285a943954354a1a9819381438182a0215053a851a850a8918484a1a381a0818031 box17503_3_gram990_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x321032a921a993a8a298a285928591a482a0a985a285a943954354a1a9819381438182a02150 box17503_3_gram990_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a921a993a8a298a285928591a482a0a985a285 box17503_3_gram990_run16_eq (box17503_3_gram990_run24_eq)))

def box17503_3_gram990 : Tree 11 := .close 27 0x321032a921a993a8a298a285928591a482a0a985a285a943954354a1a9819381438182a0215053a851a850a8918484a1a381a0818031
private theorem box17503_3_gram990_checked : box17503_3_gram990.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram989_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram990_run (by decide +kernel)

private def box17503_3_gram991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram989_right.bind (run row17503Orientation.signs 8 0x931093a890a891a4905295a8a9859285a943954354a14381903182a093a853a891a851a850a8a94384a150a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_3_gram991_run0 : Option (Grid 11) := box17503_3_gram991_run0Rows.map Grid.ofRows
private theorem box17503_3_gram991_run0_eq : (box17503_3_gram989_right.bind (run row17503Orientation.signs 8 0x931093a890a891a4905295a8a9859285a943954354a14381903182a093a853a891a851a850a8a94384a150a1a981a38193814381a0818031)) = box17503_3_gram991_run0 := by decide +kernel

private def box17503_3_gram991_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram991_run0.bind (run row17503Orientation.signs 8 0x931093a890a891a4905295a8a9859285a943954354a14381903182a093a853a891a851a850a8a943))).map Grid.toRows)
private def box17503_3_gram991_run8 : Option (Grid 11) := box17503_3_gram991_run8Rows.map Grid.ofRows
private theorem box17503_3_gram991_run8_eq : (box17503_3_gram991_run0.bind (run row17503Orientation.signs 8 0x931093a890a891a4905295a8a9859285a943954354a14381903182a093a853a891a851a850a8a943)) = box17503_3_gram991_run8 := by decide +kernel

private def box17503_3_gram991_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram991_run8.bind (run row17503Orientation.signs 8 0x931093a890a891a4905295a8a9859285a943954354a14381))).map Grid.toRows)
private def box17503_3_gram991_run16 : Option (Grid 11) := box17503_3_gram991_run16Rows.map Grid.ofRows
private theorem box17503_3_gram991_run16_eq : (box17503_3_gram991_run8.bind (run row17503Orientation.signs 8 0x931093a890a891a4905295a8a9859285a943954354a14381)) = box17503_3_gram991_run16 := by decide +kernel

private def box17503_3_gram991_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram991_run16.bind (run row17503Orientation.signs 4 0x931093a890a891a4))).map Grid.toRows)
private def box17503_3_gram991_run24 : Option (Grid 11) := box17503_3_gram991_run24Rows.map Grid.ofRows
private theorem box17503_3_gram991_run24_eq : (box17503_3_gram991_run16.bind (run row17503Orientation.signs 4 0x931093a890a891a4)) = box17503_3_gram991_run24 := by decide +kernel

private theorem box17503_3_gram991_run : box17503_3_gram989_right.bind (run row17503Orientation.signs 28 0x931093a890a891a4905295a8a9859285a943954354a14381903182a093a853a891a851a850a8a94384a150a1a981a38193814381a0818031) = box17503_3_gram991_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x931093a890a891a4905295a8a9859285a943954354a14381903182a093a853a891a851a850a8a94384a150a1a981a38193814381a0818031 box17503_3_gram991_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x931093a890a891a4905295a8a9859285a943954354a14381903182a093a853a891a851a850a8a943 box17503_3_gram991_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x931093a890a891a4905295a8a9859285a943954354a14381 box17503_3_gram991_run16_eq (box17503_3_gram991_run24_eq)))

def box17503_3_gram991 : Tree 11 := .close 28 0x931093a890a891a4905295a8a9859285a943954354a14381903182a093a853a891a851a850a8a94384a150a1a981a38193814381a0818031
private theorem box17503_3_gram991_checked : box17503_3_gram991.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram989_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram991_run (by decide +kernel)

def box17503_3_gram989 : Tree 11 := .split 3 0xa25151a884a1 1 8 (158596804176731) box17503_3_gram990 box17503_3_gram991
private theorem box17503_3_gram989_checked : box17503_3_gram989.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram985_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram989_run box17503_3_gram989_left_eq box17503_3_gram989_right_eq box17503_3_gram990_checked box17503_3_gram991_checked

def box17503_3_gram985 : Tree 11 := .split 11 0x84a591a454a1a94191a451a4918354a151a851a4a371 8 10 (-54435532648124) box17503_3_gram986 box17503_3_gram989
private theorem box17503_3_gram985_checked : box17503_3_gram985.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram977_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram985_run box17503_3_gram985_left_eq box17503_3_gram985_right_eq box17503_3_gram986_checked box17503_3_gram989_checked

def box17503_3_gram977 : Tree 11 := .split 1 0x8031 1 10 (157345831954457) box17503_3_gram978 box17503_3_gram985
private theorem box17503_3_gram977_checked : box17503_3_gram977.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram976_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram977_run box17503_3_gram977_left_eq box17503_3_gram977_right_eq box17503_3_gram978_checked box17503_3_gram985_checked

private def box17503_3_gram992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram976_right.bind (run row17503Orientation.signs 5 0x938191a8a08184318031))).map Grid.toRows)
private def box17503_3_gram992_run0 : Option (Grid 11) := box17503_3_gram992_run0Rows.map Grid.ofRows
private theorem box17503_3_gram992_run0_eq : (box17503_3_gram976_right.bind (run row17503Orientation.signs 5 0x938191a8a08184318031)) = box17503_3_gram992_run0 := by decide +kernel

private theorem box17503_3_gram992_run : box17503_3_gram976_right.bind (run row17503Orientation.signs 5 0x938191a8a08184318031) = box17503_3_gram992_run0 :=
  box17503_3_gram992_run0_eq

private def box17503_3_gram992_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram992_run0 0 0 1 10 (157345831954457) false).map Grid.toRows)
private def box17503_3_gram992_left : Option (Grid 11) := box17503_3_gram992_leftRows.map Grid.ofRows
private theorem box17503_3_gram992_left_eq : splitChild? row17503Orientation.signs box17503_3_gram992_run0 0 0 1 10 (157345831954457) false = box17503_3_gram992_left := by decide +kernel

private def box17503_3_gram992_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram992_run0 0 0 1 10 (157345831954457) true).map Grid.toRows)
private def box17503_3_gram992_right : Option (Grid 11) := box17503_3_gram992_rightRows.map Grid.ofRows
private theorem box17503_3_gram992_right_eq : splitChild? row17503Orientation.signs box17503_3_gram992_run0 0 0 1 10 (157345831954457) true = box17503_3_gram992_right := by decide +kernel

private def box17503_3_gram993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram992_left.bind (run row17503Orientation.signs 8 0x54a151a4918354a193a891a451a454a1a94151a891a451a484a1a371a941))).map Grid.toRows)
private def box17503_3_gram993_run0 : Option (Grid 11) := box17503_3_gram993_run0Rows.map Grid.ofRows
private theorem box17503_3_gram993_run0_eq : (box17503_3_gram992_left.bind (run row17503Orientation.signs 8 0x54a151a4918354a193a891a451a454a1a94151a891a451a484a1a371a941)) = box17503_3_gram993_run0 := by decide +kernel

private def box17503_3_gram993_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram993_run0.bind (run row17503Orientation.signs 7 0x54a151a4918354a193a891a451a4))).map Grid.toRows)
private def box17503_3_gram993_run8 : Option (Grid 11) := box17503_3_gram993_run8Rows.map Grid.ofRows
private theorem box17503_3_gram993_run8_eq : (box17503_3_gram993_run0.bind (run row17503Orientation.signs 7 0x54a151a4918354a193a891a451a4)) = box17503_3_gram993_run8 := by decide +kernel

private theorem box17503_3_gram993_run : box17503_3_gram992_left.bind (run row17503Orientation.signs 15 0x54a151a4918354a193a891a451a454a1a94151a891a451a484a1a371a941) = box17503_3_gram993_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x54a151a4918354a193a891a451a454a1a94151a891a451a484a1a371a941 box17503_3_gram993_run0_eq (box17503_3_gram993_run8_eq)

private def box17503_3_gram993_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram993_run8 0 0 8 10 (-54435532648124) false).map Grid.toRows)
private def box17503_3_gram993_left : Option (Grid 11) := box17503_3_gram993_leftRows.map Grid.ofRows
private theorem box17503_3_gram993_left_eq : splitChild? row17503Orientation.signs box17503_3_gram993_run8 0 0 8 10 (-54435532648124) false = box17503_3_gram993_left := by decide +kernel

private def box17503_3_gram993_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram993_run8 0 0 8 10 (-54435532648124) true).map Grid.toRows)
private def box17503_3_gram993_right : Option (Grid 11) := box17503_3_gram993_rightRows.map Grid.ofRows
private theorem box17503_3_gram993_right_eq : splitChild? row17503Orientation.signs box17503_3_gram993_run8 0 0 8 10 (-54435532648124) true = box17503_3_gram993_right := by decide +kernel

private def box17503_3_gram994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram993_left.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a941903195a893a891a451a450a8a985954354a14381a941503153a891a851a8))).map Grid.toRows)
private def box17503_3_gram994_run0 : Option (Grid 11) := box17503_3_gram994_run0Rows.map Grid.ofRows
private theorem box17503_3_gram994_run0_eq : (box17503_3_gram993_left.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a941903195a893a891a451a450a8a985954354a14381a941503153a891a851a8)) = box17503_3_gram994_run0 := by decide +kernel

private def box17503_3_gram994_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram994_run0.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a941903195a893a891a451a450a8a985))).map Grid.toRows)
private def box17503_3_gram994_run8 : Option (Grid 11) := box17503_3_gram994_run8Rows.map Grid.ofRows
private theorem box17503_3_gram994_run8_eq : (box17503_3_gram994_run0.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a941903195a893a891a451a450a8a985)) = box17503_3_gram994_run8 := by decide +kernel

private def box17503_3_gram994_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram994_run8.bind (run row17503Orientation.signs 7 0x931093a891a4905292a1a391a251))).map Grid.toRows)
private def box17503_3_gram994_run16 : Option (Grid 11) := box17503_3_gram994_run16Rows.map Grid.ofRows
private theorem box17503_3_gram994_run16_eq : (box17503_3_gram994_run8.bind (run row17503Orientation.signs 7 0x931093a891a4905292a1a391a251)) = box17503_3_gram994_run16 := by decide +kernel

private theorem box17503_3_gram994_run : box17503_3_gram993_left.bind (run row17503Orientation.signs 23 0x931093a891a4905292a1a391a251a941903195a893a891a451a450a8a985954354a14381a941503153a891a851a8) = box17503_3_gram994_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x931093a891a4905292a1a391a251a941903195a893a891a451a450a8a985954354a14381a941503153a891a851a8 box17503_3_gram994_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x931093a891a4905292a1a391a251a941903195a893a891a451a450a8a985 box17503_3_gram994_run8_eq (box17503_3_gram994_run16_eq))

def box17503_3_gram994 : Tree 11 := .close 23 0x931093a891a4905292a1a391a251a941903195a893a891a451a450a8a985954354a14381a941503153a891a851a8
private theorem box17503_3_gram994_checked : box17503_3_gram994.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram993_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram994_run (by decide +kernel)

private def box17503_3_gram995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram993_right.bind (run row17503Orientation.signs 8 0x905292a1a251a94190312150913093105098a28591a49052903195a893a850a850988295a083905292a1a391a251a941903195a891a4a94191a8a98591a495a8a985954354a14381a941503193a853a891a851a884a5a941))).map Grid.toRows)
private def box17503_3_gram995_run0 : Option (Grid 11) := box17503_3_gram995_run0Rows.map Grid.ofRows
private theorem box17503_3_gram995_run0_eq : (box17503_3_gram993_right.bind (run row17503Orientation.signs 8 0x905292a1a251a94190312150913093105098a28591a49052903195a893a850a850988295a083905292a1a391a251a941903195a891a4a94191a8a98591a495a8a985954354a14381a941503193a853a891a851a884a5a941)) = box17503_3_gram995_run0 := by decide +kernel

private def box17503_3_gram995_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram995_run0.bind (run row17503Orientation.signs 8 0x905292a1a251a94190312150913093105098a28591a49052903195a893a850a850988295a083905292a1a391a251a941903195a891a4a94191a8a98591a495a8a985954354a14381))).map Grid.toRows)
private def box17503_3_gram995_run8 : Option (Grid 11) := box17503_3_gram995_run8Rows.map Grid.ofRows
private theorem box17503_3_gram995_run8_eq : (box17503_3_gram995_run0.bind (run row17503Orientation.signs 8 0x905292a1a251a94190312150913093105098a28591a49052903195a893a850a850988295a083905292a1a391a251a941903195a891a4a94191a8a98591a495a8a985954354a14381)) = box17503_3_gram995_run8 := by decide +kernel

private def box17503_3_gram995_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram995_run8.bind (run row17503Orientation.signs 8 0x905292a1a251a94190312150913093105098a28591a49052903195a893a850a850988295a083905292a1a391a251a941903195a891a4a941))).map Grid.toRows)
private def box17503_3_gram995_run16 : Option (Grid 11) := box17503_3_gram995_run16Rows.map Grid.ofRows
private theorem box17503_3_gram995_run16_eq : (box17503_3_gram995_run8.bind (run row17503Orientation.signs 8 0x905292a1a251a94190312150913093105098a28591a49052903195a893a850a850988295a083905292a1a391a251a941903195a891a4a941)) = box17503_3_gram995_run16 := by decide +kernel

private def box17503_3_gram995_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram995_run16.bind (run row17503Orientation.signs 8 0x905292a1a251a94190312150913093105098a28591a49052903195a893a850a850988295a0839052))).map Grid.toRows)
private def box17503_3_gram995_run24 : Option (Grid 11) := box17503_3_gram995_run24Rows.map Grid.ofRows
private theorem box17503_3_gram995_run24_eq : (box17503_3_gram995_run16.bind (run row17503Orientation.signs 8 0x905292a1a251a94190312150913093105098a28591a49052903195a893a850a850988295a0839052)) = box17503_3_gram995_run24 := by decide +kernel

private def box17503_3_gram995_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram995_run24.bind (run row17503Orientation.signs 8 0x905292a1a251a94190312150913093105098a28591a49052))).map Grid.toRows)
private def box17503_3_gram995_run32 : Option (Grid 11) := box17503_3_gram995_run32Rows.map Grid.ofRows
private theorem box17503_3_gram995_run32_eq : (box17503_3_gram995_run24.bind (run row17503Orientation.signs 8 0x905292a1a251a94190312150913093105098a28591a49052)) = box17503_3_gram995_run32 := by decide +kernel

private def box17503_3_gram995_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram995_run32.bind (run row17503Orientation.signs 4 0x905292a1a251a941))).map Grid.toRows)
private def box17503_3_gram995_run40 : Option (Grid 11) := box17503_3_gram995_run40Rows.map Grid.ofRows
private theorem box17503_3_gram995_run40_eq : (box17503_3_gram995_run32.bind (run row17503Orientation.signs 4 0x905292a1a251a941)) = box17503_3_gram995_run40 := by decide +kernel

private theorem box17503_3_gram995_run : box17503_3_gram993_right.bind (run row17503Orientation.signs 44 0x905292a1a251a94190312150913093105098a28591a49052903195a893a850a850988295a083905292a1a391a251a941903195a891a4a94191a8a98591a495a8a985954354a14381a941503193a853a891a851a884a5a941) = box17503_3_gram995_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x905292a1a251a94190312150913093105098a28591a49052903195a893a850a850988295a083905292a1a391a251a941903195a891a4a94191a8a98591a495a8a985954354a14381a941503193a853a891a851a884a5a941 box17503_3_gram995_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x905292a1a251a94190312150913093105098a28591a49052903195a893a850a850988295a083905292a1a391a251a941903195a891a4a94191a8a98591a495a8a985954354a14381 box17503_3_gram995_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x905292a1a251a94190312150913093105098a28591a49052903195a893a850a850988295a083905292a1a391a251a941903195a891a4a941 box17503_3_gram995_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x905292a1a251a94190312150913093105098a28591a49052903195a893a850a850988295a0839052 box17503_3_gram995_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x905292a1a251a94190312150913093105098a28591a49052 box17503_3_gram995_run32_eq (box17503_3_gram995_run40_eq)))))

def box17503_3_gram995 : Tree 11 := .close 44 0x905292a1a251a94190312150913093105098a28591a49052903195a893a850a850988295a083905292a1a391a251a941903195a891a4a94191a8a98591a495a8a985954354a14381a941503193a853a891a851a884a5a941
private theorem box17503_3_gram995_checked : box17503_3_gram995.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram993_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram995_run (by decide +kernel)

def box17503_3_gram993 : Tree 11 := .split 15 0x54a151a4918354a193a891a451a454a1a94151a891a451a484a1a371a941 8 10 (-54435532648124) box17503_3_gram994 box17503_3_gram995
private theorem box17503_3_gram993_checked : box17503_3_gram993.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram992_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram993_run box17503_3_gram993_left_eq box17503_3_gram993_right_eq box17503_3_gram994_checked box17503_3_gram995_checked

private def box17503_3_gram996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram992_right.bind (run row17503Orientation.signs 8 0x91a4954354a1a94193a853a891a451a454a14381a941a31091a851a891a451a4a081))).map Grid.toRows)
private def box17503_3_gram996_run0 : Option (Grid 11) := box17503_3_gram996_run0Rows.map Grid.ofRows
private theorem box17503_3_gram996_run0_eq : (box17503_3_gram992_right.bind (run row17503Orientation.signs 8 0x91a4954354a1a94193a853a891a451a454a14381a941a31091a851a891a451a4a081)) = box17503_3_gram996_run0 := by decide +kernel

private def box17503_3_gram996_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram996_run0.bind (run row17503Orientation.signs 8 0x91a4954354a1a94193a853a891a451a454a1))).map Grid.toRows)
private def box17503_3_gram996_run8 : Option (Grid 11) := box17503_3_gram996_run8Rows.map Grid.ofRows
private theorem box17503_3_gram996_run8_eq : (box17503_3_gram996_run0.bind (run row17503Orientation.signs 8 0x91a4954354a1a94193a853a891a451a454a1)) = box17503_3_gram996_run8 := by decide +kernel

private def box17503_3_gram996_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram996_run8.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_3_gram996_run16 : Option (Grid 11) := box17503_3_gram996_run16Rows.map Grid.ofRows
private theorem box17503_3_gram996_run16_eq : (box17503_3_gram996_run8.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_3_gram996_run16 := by decide +kernel

private theorem box17503_3_gram996_run : box17503_3_gram992_right.bind (run row17503Orientation.signs 17 0x91a4954354a1a94193a853a891a451a454a14381a941a31091a851a891a451a4a081) = box17503_3_gram996_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x91a4954354a1a94193a853a891a451a454a14381a941a31091a851a891a451a4a081 box17503_3_gram996_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x91a4954354a1a94193a853a891a451a454a1 box17503_3_gram996_run8_eq (box17503_3_gram996_run16_eq))

private def box17503_3_gram996_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram996_run16 0 0 8 10 (-54435532648124) false).map Grid.toRows)
private def box17503_3_gram996_left : Option (Grid 11) := box17503_3_gram996_leftRows.map Grid.ofRows
private theorem box17503_3_gram996_left_eq : splitChild? row17503Orientation.signs box17503_3_gram996_run16 0 0 8 10 (-54435532648124) false = box17503_3_gram996_left := by decide +kernel

private def box17503_3_gram996_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram996_run16 0 0 8 10 (-54435532648124) true).map Grid.toRows)
private def box17503_3_gram996_right : Option (Grid 11) := box17503_3_gram996_rightRows.map Grid.ofRows
private theorem box17503_3_gram996_right_eq : splitChild? row17503Orientation.signs box17503_3_gram996_run16 0 0 8 10 (-54435532648124) true = box17503_3_gram996_right := by decide +kernel

private def box17503_3_gram997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram996_left.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a251a9419031215095a891a851a850a8a98550a1a081))).map Grid.toRows)
private def box17503_3_gram997_run0 : Option (Grid 11) := box17503_3_gram997_run0Rows.map Grid.ofRows
private theorem box17503_3_gram997_run0_eq : (box17503_3_gram996_left.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a251a9419031215095a891a851a850a8a98550a1a081)) = box17503_3_gram997_run0 := by decide +kernel

private def box17503_3_gram997_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram997_run0.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a251a9419031))).map Grid.toRows)
private def box17503_3_gram997_run8 : Option (Grid 11) := box17503_3_gram997_run8Rows.map Grid.ofRows
private theorem box17503_3_gram997_run8_eq : (box17503_3_gram997_run0.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a251a9419031)) = box17503_3_gram997_run8 := by decide +kernel

private theorem box17503_3_gram997_run : box17503_3_gram996_left.bind (run row17503Orientation.signs 16 0x931093a891a4905292a1a251a9419031215095a891a851a850a8a98550a1a081) = box17503_3_gram997_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x931093a891a4905292a1a251a9419031215095a891a851a850a8a98550a1a081 box17503_3_gram997_run0_eq (box17503_3_gram997_run8_eq)

def box17503_3_gram997 : Tree 11 := .close 16 0x931093a891a4905292a1a251a9419031215095a891a851a850a8a98550a1a081
private theorem box17503_3_gram997_checked : box17503_3_gram997.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram996_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram997_run (by decide +kernel)

private def box17503_3_gram998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram996_right.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a9419031215095a893a850a891a451a454a1a941503191a851a8a985))).map Grid.toRows)
private def box17503_3_gram998_run0 : Option (Grid 11) := box17503_3_gram998_run0Rows.map Grid.ofRows
private theorem box17503_3_gram998_run0_eq : (box17503_3_gram996_right.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a9419031215095a893a850a891a451a454a1a941503191a851a8a985)) = box17503_3_gram998_run0 := by decide +kernel

private def box17503_3_gram998_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram998_run0.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a9419031215095a893a850a8))).map Grid.toRows)
private def box17503_3_gram998_run8 : Option (Grid 11) := box17503_3_gram998_run8Rows.map Grid.ofRows
private theorem box17503_3_gram998_run8_eq : (box17503_3_gram998_run0.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a9419031215095a893a850a8)) = box17503_3_gram998_run8 := by decide +kernel

private def box17503_3_gram998_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram998_run8.bind (run row17503Orientation.signs 5 0x931093a891a4905292a1))).map Grid.toRows)
private def box17503_3_gram998_run16 : Option (Grid 11) := box17503_3_gram998_run16Rows.map Grid.ofRows
private theorem box17503_3_gram998_run16_eq : (box17503_3_gram998_run8.bind (run row17503Orientation.signs 5 0x931093a891a4905292a1)) = box17503_3_gram998_run16 := by decide +kernel

private theorem box17503_3_gram998_run : box17503_3_gram996_right.bind (run row17503Orientation.signs 21 0x931093a891a4905292a1a391a251a9419031215095a893a850a891a451a454a1a941503191a851a8a985) = box17503_3_gram998_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x931093a891a4905292a1a391a251a9419031215095a893a850a891a451a454a1a941503191a851a8a985 box17503_3_gram998_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x931093a891a4905292a1a391a251a9419031215095a893a850a8 box17503_3_gram998_run8_eq (box17503_3_gram998_run16_eq))

def box17503_3_gram998 : Tree 11 := .close 21 0x931093a891a4905292a1a391a251a9419031215095a893a850a891a451a454a1a941503191a851a8a985
private theorem box17503_3_gram998_checked : box17503_3_gram998.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram996_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram998_run (by decide +kernel)

def box17503_3_gram996 : Tree 11 := .split 17 0x91a4954354a1a94193a853a891a451a454a14381a941a31091a851a891a451a4a081 8 10 (-54435532648124) box17503_3_gram997 box17503_3_gram998
private theorem box17503_3_gram996_checked : box17503_3_gram996.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram992_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram996_run box17503_3_gram996_left_eq box17503_3_gram996_right_eq box17503_3_gram997_checked box17503_3_gram998_checked

def box17503_3_gram992 : Tree 11 := .split 5 0x938191a8a08184318031 1 10 (157345831954457) box17503_3_gram993 box17503_3_gram996
private theorem box17503_3_gram992_checked : box17503_3_gram992.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram976_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram992_run box17503_3_gram992_left_eq box17503_3_gram992_right_eq box17503_3_gram993_checked box17503_3_gram996_checked

def box17503_3_gram976 : Tree 11 := .split 0 0x0 1 8 (171043600849265) box17503_3_gram977 box17503_3_gram992
private theorem box17503_3_gram976_checked : box17503_3_gram976.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram964_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram976_run box17503_3_gram976_left_eq box17503_3_gram976_right_eq box17503_3_gram977_checked box17503_3_gram992_checked

def box17503_3_gram964 : Tree 11 := .split 1 0xa371 8 10 (-67299320061416) box17503_3_gram965 box17503_3_gram976
theorem box17503_3_gram964_checked : box17503_3_gram964.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram963_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram964_run box17503_3_gram964_left_eq box17503_3_gram964_right_eq box17503_3_gram965_checked box17503_3_gram976_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
