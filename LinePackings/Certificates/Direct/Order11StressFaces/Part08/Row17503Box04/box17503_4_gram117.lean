module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

/-! # Gram checks for row 17503 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_4_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram81_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_4_gram117_run0 : Option (Grid 11) := box17503_4_gram117_run0Rows.map Grid.ofRows
private theorem box17503_4_gram117_run0_eq : (box17503_4_gram81_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_4_gram117_run0 := by decide +kernel

private theorem box17503_4_gram117_run : box17503_4_gram81_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_4_gram117_run0 :=
  box17503_4_gram117_run0_eq

private def box17503_4_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram117_run0 0 0 1 10 (68207780939866) false).map Grid.toRows)
private def box17503_4_gram117_left : Option (Grid 11) := box17503_4_gram117_leftRows.map Grid.ofRows
private theorem box17503_4_gram117_left_eq : splitChild? row17503Orientation.signs box17503_4_gram117_run0 0 0 1 10 (68207780939866) false = box17503_4_gram117_left := by decide +kernel

private def box17503_4_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram117_run0 0 0 1 10 (68207780939866) true).map Grid.toRows)
private def box17503_4_gram117_right : Option (Grid 11) := box17503_4_gram117_rightRows.map Grid.ofRows
private theorem box17503_4_gram117_right_eq : splitChild? row17503Orientation.signs box17503_4_gram117_run0 0 0 1 10 (68207780939866) true = box17503_4_gram117_right := by decide +kernel

private theorem box17503_4_gram118_run : box17503_4_gram117_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram117_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram117_left

private def box17503_4_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram117_left 0 0 8 10 (-170735203596236) false).map Grid.toRows)
private def box17503_4_gram118_left : Option (Grid 11) := box17503_4_gram118_leftRows.map Grid.ofRows
private theorem box17503_4_gram118_left_eq : splitChild? row17503Orientation.signs box17503_4_gram117_left 0 0 8 10 (-170735203596236) false = box17503_4_gram118_left := by decide +kernel

private def box17503_4_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram117_left 0 0 8 10 (-170735203596236) true).map Grid.toRows)
private def box17503_4_gram118_right : Option (Grid 11) := box17503_4_gram118_rightRows.map Grid.ofRows
private theorem box17503_4_gram118_right_eq : splitChild? row17503Orientation.signs box17503_4_gram117_left 0 0 8 10 (-170735203596236) true = box17503_4_gram118_right := by decide +kernel

private def box17503_4_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram118_left.bind (run row17503Orientation.signs 2 0x91a884a1))).map Grid.toRows)
private def box17503_4_gram119_run0 : Option (Grid 11) := box17503_4_gram119_run0Rows.map Grid.ofRows
private theorem box17503_4_gram119_run0_eq : (box17503_4_gram118_left.bind (run row17503Orientation.signs 2 0x91a884a1)) = box17503_4_gram119_run0 := by decide +kernel

private theorem box17503_4_gram119_run : box17503_4_gram118_left.bind (run row17503Orientation.signs 2 0x91a884a1) = box17503_4_gram119_run0 :=
  box17503_4_gram119_run0_eq

private def box17503_4_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram119_run0 0 0 1 8 (171556306646228) false).map Grid.toRows)
private def box17503_4_gram119_left : Option (Grid 11) := box17503_4_gram119_leftRows.map Grid.ofRows
private theorem box17503_4_gram119_left_eq : splitChild? row17503Orientation.signs box17503_4_gram119_run0 0 0 1 8 (171556306646228) false = box17503_4_gram119_left := by decide +kernel

private def box17503_4_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram119_run0 0 0 1 8 (171556306646228) true).map Grid.toRows)
private def box17503_4_gram119_right : Option (Grid 11) := box17503_4_gram119_rightRows.map Grid.ofRows
private theorem box17503_4_gram119_right_eq : splitChild? row17503Orientation.signs box17503_4_gram119_run0 0 0 1 8 (171556306646228) true = box17503_4_gram119_right := by decide +kernel

private def box17503_4_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram119_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a1823121802130321021a9927682a5a28572a1a271a980729682a597a192a190a1a271a980729697a192a190a1a98090a121a0a98090a1a0414031a98090a14381a0419041403184a1a9814381a0818031))).map Grid.toRows)
private def box17503_4_gram120_run0 : Option (Grid 11) := box17503_4_gram120_run0Rows.map Grid.ofRows
private theorem box17503_4_gram120_run0_eq : (box17503_4_gram119_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a1823121802130321021a9927682a5a28572a1a271a980729682a597a192a190a1a271a980729697a192a190a1a98090a121a0a98090a1a0414031a98090a14381a0419041403184a1a9814381a0818031)) = box17503_4_gram120_run0 := by decide +kernel

private def box17503_4_gram120_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram120_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a1823121802130321021a9927682a5a28572a1a271a980729682a597a192a190a1a271a980729697a192a190a1a98090a121a0a98090a1a0414031a98090a14381))).map Grid.toRows)
private def box17503_4_gram120_run8 : Option (Grid 11) := box17503_4_gram120_run8Rows.map Grid.ofRows
private theorem box17503_4_gram120_run8_eq : (box17503_4_gram120_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a1823121802130321021a9927682a5a28572a1a271a980729682a597a192a190a1a271a980729697a192a190a1a98090a121a0a98090a1a0414031a98090a14381)) = box17503_4_gram120_run8 := by decide +kernel

private def box17503_4_gram120_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram120_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a1823121802130321021a9927682a5a28572a1a271a980729682a597a192a190a1a271a980729697a192a190a1a98090a1))).map Grid.toRows)
private def box17503_4_gram120_run16 : Option (Grid 11) := box17503_4_gram120_run16Rows.map Grid.ofRows
private theorem box17503_4_gram120_run16_eq : (box17503_4_gram120_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a1823121802130321021a9927682a5a28572a1a271a980729682a597a192a190a1a271a980729697a192a190a1a98090a1)) = box17503_4_gram120_run16 := by decide +kernel

private def box17503_4_gram120_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram120_run16.bind (run row17503Orientation.signs 8 0x21a77296a28592a1823121802130321021a9927682a5a28572a1a271a980729682a597a192a190a1))).map Grid.toRows)
private def box17503_4_gram120_run24 : Option (Grid 11) := box17503_4_gram120_run24Rows.map Grid.ofRows
private theorem box17503_4_gram120_run24_eq : (box17503_4_gram120_run16.bind (run row17503Orientation.signs 8 0x21a77296a28592a1823121802130321021a9927682a5a28572a1a271a980729682a597a192a190a1)) = box17503_4_gram120_run24 := by decide +kernel

private def box17503_4_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram120_run24.bind (run row17503Orientation.signs 8 0x21a77296a28592a1823121802130321021a9927682a5a285))).map Grid.toRows)
private def box17503_4_gram120_run32 : Option (Grid 11) := box17503_4_gram120_run32Rows.map Grid.ofRows
private theorem box17503_4_gram120_run32_eq : (box17503_4_gram120_run24.bind (run row17503Orientation.signs 8 0x21a77296a28592a1823121802130321021a9927682a5a285)) = box17503_4_gram120_run32 := by decide +kernel

private def box17503_4_gram120_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram120_run32.bind (run row17503Orientation.signs 4 0x21a77296a28592a1))).map Grid.toRows)
private def box17503_4_gram120_run40 : Option (Grid 11) := box17503_4_gram120_run40Rows.map Grid.ofRows
private theorem box17503_4_gram120_run40_eq : (box17503_4_gram120_run32.bind (run row17503Orientation.signs 4 0x21a77296a28592a1)) = box17503_4_gram120_run40 := by decide +kernel

private theorem box17503_4_gram120_run : box17503_4_gram119_left.bind (run row17503Orientation.signs 44 0x21a77296a28592a1823121802130321021a9927682a5a28572a1a271a980729682a597a192a190a1a271a980729697a192a190a1a98090a121a0a98090a1a0414031a98090a14381a0419041403184a1a9814381a0818031) = box17503_4_gram120_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x21a77296a28592a1823121802130321021a9927682a5a28572a1a271a980729682a597a192a190a1a271a980729697a192a190a1a98090a121a0a98090a1a0414031a98090a14381a0419041403184a1a9814381a0818031 box17503_4_gram120_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x21a77296a28592a1823121802130321021a9927682a5a28572a1a271a980729682a597a192a190a1a271a980729697a192a190a1a98090a121a0a98090a1a0414031a98090a14381 box17503_4_gram120_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x21a77296a28592a1823121802130321021a9927682a5a28572a1a271a980729682a597a192a190a1a271a980729697a192a190a1a98090a1 box17503_4_gram120_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x21a77296a28592a1823121802130321021a9927682a5a28572a1a271a980729682a597a192a190a1 box17503_4_gram120_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x21a77296a28592a1823121802130321021a9927682a5a285 box17503_4_gram120_run32_eq (box17503_4_gram120_run40_eq)))))

def box17503_4_gram120 : Tree 11 := .close 44 0x21a77296a28592a1823121802130321021a9927682a5a28572a1a271a980729682a597a192a190a1a271a980729697a192a190a1a98090a121a0a98090a1a0414031a98090a14381a0419041403184a1a9814381a0818031
private theorem box17503_4_gram120_checked : box17503_4_gram120.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram119_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram120_run (by decide +kernel)

private def box17503_4_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram119_right.bind (run row17503Orientation.signs 2 0xa0848431))).map Grid.toRows)
private def box17503_4_gram121_run0 : Option (Grid 11) := box17503_4_gram121_run0Rows.map Grid.ofRows
private theorem box17503_4_gram121_run0_eq : (box17503_4_gram119_right.bind (run row17503Orientation.signs 2 0xa0848431)) = box17503_4_gram121_run0 := by decide +kernel

private theorem box17503_4_gram121_run : box17503_4_gram119_right.bind (run row17503Orientation.signs 2 0xa0848431) = box17503_4_gram121_run0 :=
  box17503_4_gram121_run0_eq

def box17503_4_gram121 : Tree 11 := .close 2 0xa0848431
private theorem box17503_4_gram121_checked : box17503_4_gram121.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram119_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram121_run (by decide +kernel)

def box17503_4_gram119 : Tree 11 := .split 2 0x91a884a1 1 8 (171556306646228) box17503_4_gram120 box17503_4_gram121
private theorem box17503_4_gram119_checked : box17503_4_gram119.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram118_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram119_run box17503_4_gram119_left_eq box17503_4_gram119_right_eq box17503_4_gram120_checked box17503_4_gram121_checked

private def box17503_4_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram118_right.bind (run row17503Orientation.signs 2 0xa28582a5))).map Grid.toRows)
private def box17503_4_gram122_run0 : Option (Grid 11) := box17503_4_gram122_run0Rows.map Grid.ofRows
private theorem box17503_4_gram122_run0_eq : (box17503_4_gram118_right.bind (run row17503Orientation.signs 2 0xa28582a5)) = box17503_4_gram122_run0 := by decide +kernel

private theorem box17503_4_gram122_run : box17503_4_gram118_right.bind (run row17503Orientation.signs 2 0xa28582a5) = box17503_4_gram122_run0 :=
  box17503_4_gram122_run0_eq

private def box17503_4_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram122_run0 0 0 1 8 (171556306646228) false).map Grid.toRows)
private def box17503_4_gram122_left : Option (Grid 11) := box17503_4_gram122_leftRows.map Grid.ofRows
private theorem box17503_4_gram122_left_eq : splitChild? row17503Orientation.signs box17503_4_gram122_run0 0 0 1 8 (171556306646228) false = box17503_4_gram122_left := by decide +kernel

private def box17503_4_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram122_run0 0 0 1 8 (171556306646228) true).map Grid.toRows)
private def box17503_4_gram122_right : Option (Grid 11) := box17503_4_gram122_rightRows.map Grid.ofRows
private theorem box17503_4_gram122_right_eq : splitChild? row17503Orientation.signs box17503_4_gram122_run0 0 0 1 8 (171556306646228) true = box17503_4_gram122_right := by decide +kernel

private def box17503_4_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram122_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_4_gram123_run0 : Option (Grid 11) := box17503_4_gram123_run0Rows.map Grid.ofRows
private theorem box17503_4_gram123_run0_eq : (box17503_4_gram122_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_4_gram123_run0 := by decide +kernel

private theorem box17503_4_gram123_run : box17503_4_gram122_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_4_gram123_run0 :=
  box17503_4_gram123_run0_eq

private def box17503_4_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram123_run0 0 0 1 10 (55391853107820) false).map Grid.toRows)
private def box17503_4_gram123_left : Option (Grid 11) := box17503_4_gram123_leftRows.map Grid.ofRows
private theorem box17503_4_gram123_left_eq : splitChild? row17503Orientation.signs box17503_4_gram123_run0 0 0 1 10 (55391853107820) false = box17503_4_gram123_left := by decide +kernel

private def box17503_4_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram123_run0 0 0 1 10 (55391853107820) true).map Grid.toRows)
private def box17503_4_gram123_right : Option (Grid 11) := box17503_4_gram123_rightRows.map Grid.ofRows
private theorem box17503_4_gram123_right_eq : splitChild? row17503Orientation.signs box17503_4_gram123_run0 0 0 1 10 (55391853107820) true = box17503_4_gram123_right := by decide +kernel

private def box17503_4_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram123_left.bind (run row17503Orientation.signs 5 0xa0414031438184a172a1))).map Grid.toRows)
private def box17503_4_gram124_run0 : Option (Grid 11) := box17503_4_gram124_run0Rows.map Grid.ofRows
private theorem box17503_4_gram124_run0_eq : (box17503_4_gram123_left.bind (run row17503Orientation.signs 5 0xa0414031438184a172a1)) = box17503_4_gram124_run0 := by decide +kernel

private theorem box17503_4_gram124_run : box17503_4_gram123_left.bind (run row17503Orientation.signs 5 0xa0414031438184a172a1) = box17503_4_gram124_run0 :=
  box17503_4_gram124_run0_eq

private def box17503_4_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram124_run0 0 0 8 10 (-157919275764190) false).map Grid.toRows)
private def box17503_4_gram124_left : Option (Grid 11) := box17503_4_gram124_leftRows.map Grid.ofRows
private theorem box17503_4_gram124_left_eq : splitChild? row17503Orientation.signs box17503_4_gram124_run0 0 0 8 10 (-157919275764190) false = box17503_4_gram124_left := by decide +kernel

private def box17503_4_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram124_run0 0 0 8 10 (-157919275764190) true).map Grid.toRows)
private def box17503_4_gram124_right : Option (Grid 11) := box17503_4_gram124_rightRows.map Grid.ofRows
private theorem box17503_4_gram124_right_eq : splitChild? row17503Orientation.signs box17503_4_gram124_run0 0 0 8 10 (-157919275764190) true = box17503_4_gram124_right := by decide +kernel

private def box17503_4_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram124_left.bind (run row17503Orientation.signs 8 0x927692a172a1a25121305120321021a951a87296927697a192a172a1a9802130321021a950a8927697a190a1a0414031a98090a14381a9419041918484a1a081))).map Grid.toRows)
private def box17503_4_gram125_run0 : Option (Grid 11) := box17503_4_gram125_run0Rows.map Grid.ofRows
private theorem box17503_4_gram125_run0_eq : (box17503_4_gram124_left.bind (run row17503Orientation.signs 8 0x927692a172a1a25121305120321021a951a87296927697a192a172a1a9802130321021a950a8927697a190a1a0414031a98090a14381a9419041918484a1a081)) = box17503_4_gram125_run0 := by decide +kernel

private def box17503_4_gram125_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram125_run0.bind (run row17503Orientation.signs 8 0x927692a172a1a25121305120321021a951a87296927697a192a172a1a9802130321021a950a8927697a190a1a0414031))).map Grid.toRows)
private def box17503_4_gram125_run8 : Option (Grid 11) := box17503_4_gram125_run8Rows.map Grid.ofRows
private theorem box17503_4_gram125_run8_eq : (box17503_4_gram125_run0.bind (run row17503Orientation.signs 8 0x927692a172a1a25121305120321021a951a87296927697a192a172a1a9802130321021a950a8927697a190a1a0414031)) = box17503_4_gram125_run8 := by decide +kernel

private def box17503_4_gram125_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram125_run8.bind (run row17503Orientation.signs 8 0x927692a172a1a25121305120321021a951a87296927697a192a172a1a9802130))).map Grid.toRows)
private def box17503_4_gram125_run16 : Option (Grid 11) := box17503_4_gram125_run16Rows.map Grid.ofRows
private theorem box17503_4_gram125_run16_eq : (box17503_4_gram125_run8.bind (run row17503Orientation.signs 8 0x927692a172a1a25121305120321021a951a87296927697a192a172a1a9802130)) = box17503_4_gram125_run16 := by decide +kernel

private def box17503_4_gram125_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram125_run16.bind (run row17503Orientation.signs 8 0x927692a172a1a25121305120321021a9))).map Grid.toRows)
private def box17503_4_gram125_run24 : Option (Grid 11) := box17503_4_gram125_run24Rows.map Grid.ofRows
private theorem box17503_4_gram125_run24_eq : (box17503_4_gram125_run16.bind (run row17503Orientation.signs 8 0x927692a172a1a25121305120321021a9)) = box17503_4_gram125_run24 := by decide +kernel

private theorem box17503_4_gram125_run : box17503_4_gram124_left.bind (run row17503Orientation.signs 32 0x927692a172a1a25121305120321021a951a87296927697a192a172a1a9802130321021a950a8927697a190a1a0414031a98090a14381a9419041918484a1a081) = box17503_4_gram125_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x927692a172a1a25121305120321021a951a87296927697a192a172a1a9802130321021a950a8927697a190a1a0414031a98090a14381a9419041918484a1a081 box17503_4_gram125_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x927692a172a1a25121305120321021a951a87296927697a192a172a1a9802130321021a950a8927697a190a1a0414031 box17503_4_gram125_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x927692a172a1a25121305120321021a951a87296927697a192a172a1a9802130 box17503_4_gram125_run16_eq (box17503_4_gram125_run24_eq)))

def box17503_4_gram125 : Tree 11 := .close 32 0x927692a172a1a25121305120321021a951a87296927697a192a172a1a9802130321021a950a8927697a190a1a0414031a98090a14381a9419041918484a1a081
private theorem box17503_4_gram125_checked : box17503_4_gram125.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram124_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram125_run (by decide +kernel)

private def box17503_4_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram124_right.bind (run row17503Orientation.signs 8 0x943292a142a1a251425121305120a210321021a94298927672a1a25151a897a19381a941512050a8918484a1a081))).map Grid.toRows)
private def box17503_4_gram126_run0 : Option (Grid 11) := box17503_4_gram126_run0Rows.map Grid.ofRows
private theorem box17503_4_gram126_run0_eq : (box17503_4_gram124_right.bind (run row17503Orientation.signs 8 0x943292a142a1a251425121305120a210321021a94298927672a1a25151a897a19381a941512050a8918484a1a081)) = box17503_4_gram126_run0 := by decide +kernel

private def box17503_4_gram126_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram126_run0.bind (run row17503Orientation.signs 8 0x943292a142a1a251425121305120a210321021a94298927672a1a25151a8))).map Grid.toRows)
private def box17503_4_gram126_run8 : Option (Grid 11) := box17503_4_gram126_run8Rows.map Grid.ofRows
private theorem box17503_4_gram126_run8_eq : (box17503_4_gram126_run0.bind (run row17503Orientation.signs 8 0x943292a142a1a251425121305120a210321021a94298927672a1a25151a8)) = box17503_4_gram126_run8 := by decide +kernel

private def box17503_4_gram126_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram126_run8.bind (run row17503Orientation.signs 7 0x943292a142a1a251425121305120))).map Grid.toRows)
private def box17503_4_gram126_run16 : Option (Grid 11) := box17503_4_gram126_run16Rows.map Grid.ofRows
private theorem box17503_4_gram126_run16_eq : (box17503_4_gram126_run8.bind (run row17503Orientation.signs 7 0x943292a142a1a251425121305120)) = box17503_4_gram126_run16 := by decide +kernel

private theorem box17503_4_gram126_run : box17503_4_gram124_right.bind (run row17503Orientation.signs 23 0x943292a142a1a251425121305120a210321021a94298927672a1a25151a897a19381a941512050a8918484a1a081) = box17503_4_gram126_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x943292a142a1a251425121305120a210321021a94298927672a1a25151a897a19381a941512050a8918484a1a081 box17503_4_gram126_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x943292a142a1a251425121305120a210321021a94298927672a1a25151a8 box17503_4_gram126_run8_eq (box17503_4_gram126_run16_eq))

def box17503_4_gram126 : Tree 11 := .close 23 0x943292a142a1a251425121305120a210321021a94298927672a1a25151a897a19381a941512050a8918484a1a081
private theorem box17503_4_gram126_checked : box17503_4_gram126.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram124_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram126_run (by decide +kernel)

def box17503_4_gram124 : Tree 11 := .split 5 0xa0414031438184a172a1 8 10 (-157919275764190) box17503_4_gram125 box17503_4_gram126
private theorem box17503_4_gram124_checked : box17503_4_gram124.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram123_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram124_run box17503_4_gram124_left_eq box17503_4_gram124_right_eq box17503_4_gram125_checked box17503_4_gram126_checked

private def box17503_4_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram123_right.bind (run row17503Orientation.signs 4 0x90839381918484a1))).map Grid.toRows)
private def box17503_4_gram127_run0 : Option (Grid 11) := box17503_4_gram127_run0Rows.map Grid.ofRows
private theorem box17503_4_gram127_run0_eq : (box17503_4_gram123_right.bind (run row17503Orientation.signs 4 0x90839381918484a1)) = box17503_4_gram127_run0 := by decide +kernel

private theorem box17503_4_gram127_run : box17503_4_gram123_right.bind (run row17503Orientation.signs 4 0x90839381918484a1) = box17503_4_gram127_run0 :=
  box17503_4_gram127_run0_eq

private def box17503_4_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram127_run0 0 0 8 10 (-157919275764190) false).map Grid.toRows)
private def box17503_4_gram127_left : Option (Grid 11) := box17503_4_gram127_leftRows.map Grid.ofRows
private theorem box17503_4_gram127_left_eq : splitChild? row17503Orientation.signs box17503_4_gram127_run0 0 0 8 10 (-157919275764190) false = box17503_4_gram127_left := by decide +kernel

private def box17503_4_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram127_run0 0 0 8 10 (-157919275764190) true).map Grid.toRows)
private def box17503_4_gram127_right : Option (Grid 11) := box17503_4_gram127_rightRows.map Grid.ofRows
private theorem box17503_4_gram127_right_eq : splitChild? row17503Orientation.signs box17503_4_gram127_run0 0 0 8 10 (-157919275764190) true = box17503_4_gram127_right := by decide +kernel

private def box17503_4_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram127_left.bind (run row17503Orientation.signs 8 0x54a172a190a121a0a980512053a850a890a1a341a04140314381a94151a8918484a1a081))).map Grid.toRows)
private def box17503_4_gram128_run0 : Option (Grid 11) := box17503_4_gram128_run0Rows.map Grid.ofRows
private theorem box17503_4_gram128_run0_eq : (box17503_4_gram127_left.bind (run row17503Orientation.signs 8 0x54a172a190a121a0a980512053a850a890a1a341a04140314381a94151a8918484a1a081)) = box17503_4_gram128_run0 := by decide +kernel

private def box17503_4_gram128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram128_run0.bind (run row17503Orientation.signs 8 0x54a172a190a121a0a980512053a850a890a1a341))).map Grid.toRows)
private def box17503_4_gram128_run8 : Option (Grid 11) := box17503_4_gram128_run8Rows.map Grid.ofRows
private theorem box17503_4_gram128_run8_eq : (box17503_4_gram128_run0.bind (run row17503Orientation.signs 8 0x54a172a190a121a0a980512053a850a890a1a341)) = box17503_4_gram128_run8 := by decide +kernel

private def box17503_4_gram128_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram128_run8.bind (run row17503Orientation.signs 2 0x54a172a1))).map Grid.toRows)
private def box17503_4_gram128_run16 : Option (Grid 11) := box17503_4_gram128_run16Rows.map Grid.ofRows
private theorem box17503_4_gram128_run16_eq : (box17503_4_gram128_run8.bind (run row17503Orientation.signs 2 0x54a172a1)) = box17503_4_gram128_run16 := by decide +kernel

private theorem box17503_4_gram128_run : box17503_4_gram127_left.bind (run row17503Orientation.signs 18 0x54a172a190a121a0a980512053a850a890a1a341a04140314381a94151a8918484a1a081) = box17503_4_gram128_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x54a172a190a121a0a980512053a850a890a1a341a04140314381a94151a8918484a1a081 box17503_4_gram128_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x54a172a190a121a0a980512053a850a890a1a341 box17503_4_gram128_run8_eq (box17503_4_gram128_run16_eq))

private def box17503_4_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram128_run16 0 0 1 8 (159150930339178) false).map Grid.toRows)
private def box17503_4_gram128_left : Option (Grid 11) := box17503_4_gram128_leftRows.map Grid.ofRows
private theorem box17503_4_gram128_left_eq : splitChild? row17503Orientation.signs box17503_4_gram128_run16 0 0 1 8 (159150930339178) false = box17503_4_gram128_left := by decide +kernel

private def box17503_4_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram128_run16 0 0 1 8 (159150930339178) true).map Grid.toRows)
private def box17503_4_gram128_right : Option (Grid 11) := box17503_4_gram128_rightRows.map Grid.ofRows
private theorem box17503_4_gram128_right_eq : splitChild? row17503Orientation.signs box17503_4_gram128_run16 0 0 1 8 (159150930339178) true = box17503_4_gram128_right := by decide +kernel

private def box17503_4_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram128_left.bind (run row17503Orientation.signs 8 0x907390a270929762905297a192a172a19081a25121a0a98051a8519872969276954397a192a190a170a193814381a0818031a980))).map Grid.toRows)
private def box17503_4_gram129_run0 : Option (Grid 11) := box17503_4_gram129_run0Rows.map Grid.ofRows
private theorem box17503_4_gram129_run0_eq : (box17503_4_gram128_left.bind (run row17503Orientation.signs 8 0x907390a270929762905297a192a172a19081a25121a0a98051a8519872969276954397a192a190a170a193814381a0818031a980)) = box17503_4_gram129_run0 := by decide +kernel

private def box17503_4_gram129_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram129_run0.bind (run row17503Orientation.signs 8 0x907390a270929762905297a192a172a19081a25121a0a98051a8519872969276954397a1))).map Grid.toRows)
private def box17503_4_gram129_run8 : Option (Grid 11) := box17503_4_gram129_run8Rows.map Grid.ofRows
private theorem box17503_4_gram129_run8_eq : (box17503_4_gram129_run0.bind (run row17503Orientation.signs 8 0x907390a270929762905297a192a172a19081a25121a0a98051a8519872969276954397a1)) = box17503_4_gram129_run8 := by decide +kernel

private def box17503_4_gram129_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram129_run8.bind (run row17503Orientation.signs 8 0x907390a270929762905297a192a172a19081a251))).map Grid.toRows)
private def box17503_4_gram129_run16 : Option (Grid 11) := box17503_4_gram129_run16Rows.map Grid.ofRows
private theorem box17503_4_gram129_run16_eq : (box17503_4_gram129_run8.bind (run row17503Orientation.signs 8 0x907390a270929762905297a192a172a19081a251)) = box17503_4_gram129_run16 := by decide +kernel

private def box17503_4_gram129_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram129_run16.bind (run row17503Orientation.signs 2 0x907390a2))).map Grid.toRows)
private def box17503_4_gram129_run24 : Option (Grid 11) := box17503_4_gram129_run24Rows.map Grid.ofRows
private theorem box17503_4_gram129_run24_eq : (box17503_4_gram129_run16.bind (run row17503Orientation.signs 2 0x907390a2)) = box17503_4_gram129_run24 := by decide +kernel

private theorem box17503_4_gram129_run : box17503_4_gram128_left.bind (run row17503Orientation.signs 26 0x907390a270929762905297a192a172a19081a25121a0a98051a8519872969276954397a192a190a170a193814381a0818031a980) = box17503_4_gram129_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x907390a270929762905297a192a172a19081a25121a0a98051a8519872969276954397a192a190a170a193814381a0818031a980 box17503_4_gram129_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x907390a270929762905297a192a172a19081a25121a0a98051a8519872969276954397a1 box17503_4_gram129_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x907390a270929762905297a192a172a19081a251 box17503_4_gram129_run16_eq (box17503_4_gram129_run24_eq)))

def box17503_4_gram129 : Tree 11 := .close 26 0x907390a270929762905297a192a172a19081a25121a0a98051a8519872969276954397a192a190a170a193814381a0818031a980
private theorem box17503_4_gram129_checked : box17503_4_gram129.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram128_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram129_run (by decide +kernel)

private def box17503_4_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram128_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0512051a850a89184a981a0818031))).map Grid.toRows)
private def box17503_4_gram130_run0 : Option (Grid 11) := box17503_4_gram130_run0Rows.map Grid.ofRows
private theorem box17503_4_gram130_run0_eq : (box17503_4_gram128_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0512051a850a89184a981a0818031)) = box17503_4_gram130_run0 := by decide +kernel

private def box17503_4_gram130_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram130_run0.bind (run row17503Orientation.signs 5 0x927697a192a172a1a251))).map Grid.toRows)
private def box17503_4_gram130_run8 : Option (Grid 11) := box17503_4_gram130_run8Rows.map Grid.ofRows
private theorem box17503_4_gram130_run8_eq : (box17503_4_gram130_run0.bind (run row17503Orientation.signs 5 0x927697a192a172a1a251)) = box17503_4_gram130_run8 := by decide +kernel

private theorem box17503_4_gram130_run : box17503_4_gram128_right.bind (run row17503Orientation.signs 13 0x927697a192a172a1a25121a0512051a850a89184a981a0818031) = box17503_4_gram130_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x927697a192a172a1a25121a0512051a850a89184a981a0818031 box17503_4_gram130_run0_eq (box17503_4_gram130_run8_eq)

def box17503_4_gram130 : Tree 11 := .close 13 0x927697a192a172a1a25121a0512051a850a89184a981a0818031
private theorem box17503_4_gram130_checked : box17503_4_gram130.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram128_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram130_run (by decide +kernel)

def box17503_4_gram128 : Tree 11 := .split 18 0x54a172a190a121a0a980512053a850a890a1a341a04140314381a94151a8918484a1a081 1 8 (159150930339178) box17503_4_gram129 box17503_4_gram130
private theorem box17503_4_gram128_checked : box17503_4_gram128.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram127_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram128_run box17503_4_gram128_left_eq box17503_4_gram128_right_eq box17503_4_gram129_checked box17503_4_gram130_checked

private def box17503_4_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram127_right.bind (run row17503Orientation.signs 8 0x72a1512050a8a081a0414031438184a1))).map Grid.toRows)
private def box17503_4_gram131_run0 : Option (Grid 11) := box17503_4_gram131_run0Rows.map Grid.ofRows
private theorem box17503_4_gram131_run0_eq : (box17503_4_gram127_right.bind (run row17503Orientation.signs 8 0x72a1512050a8a081a0414031438184a1)) = box17503_4_gram131_run0 := by decide +kernel

private theorem box17503_4_gram131_run : box17503_4_gram127_right.bind (run row17503Orientation.signs 8 0x72a1512050a8a081a0414031438184a1) = box17503_4_gram131_run0 :=
  box17503_4_gram131_run0_eq

private def box17503_4_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram131_run0 0 0 1 8 (159150930339178) false).map Grid.toRows)
private def box17503_4_gram131_left : Option (Grid 11) := box17503_4_gram131_leftRows.map Grid.ofRows
private theorem box17503_4_gram131_left_eq : splitChild? row17503Orientation.signs box17503_4_gram131_run0 0 0 1 8 (159150930339178) false = box17503_4_gram131_left := by decide +kernel

private def box17503_4_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram131_run0 0 0 1 8 (159150930339178) true).map Grid.toRows)
private def box17503_4_gram131_right : Option (Grid 11) := box17503_4_gram131_rightRows.map Grid.ofRows
private theorem box17503_4_gram131_right_eq : splitChild? row17503Orientation.signs box17503_4_gram131_run0 0 0 1 8 (159150930339178) true = box17503_4_gram131_right := by decide +kernel

private def box17503_4_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram131_left.bind (run row17503Orientation.signs 8 0x809490a2a082905292a14081a25121a0a98051a8927697a184a190a1a981a0818031))).map Grid.toRows)
private def box17503_4_gram132_run0 : Option (Grid 11) := box17503_4_gram132_run0Rows.map Grid.ofRows
private theorem box17503_4_gram132_run0_eq : (box17503_4_gram131_left.bind (run row17503Orientation.signs 8 0x809490a2a082905292a14081a25121a0a98051a8927697a184a190a1a981a0818031)) = box17503_4_gram132_run0 := by decide +kernel

private def box17503_4_gram132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram132_run0.bind (run row17503Orientation.signs 8 0x809490a2a082905292a14081a25121a0a980))).map Grid.toRows)
private def box17503_4_gram132_run8 : Option (Grid 11) := box17503_4_gram132_run8Rows.map Grid.ofRows
private theorem box17503_4_gram132_run8_eq : (box17503_4_gram132_run0.bind (run row17503Orientation.signs 8 0x809490a2a082905292a14081a25121a0a980)) = box17503_4_gram132_run8 := by decide +kernel

private def box17503_4_gram132_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram132_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_4_gram132_run16 : Option (Grid 11) := box17503_4_gram132_run16Rows.map Grid.ofRows
private theorem box17503_4_gram132_run16_eq : (box17503_4_gram132_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_4_gram132_run16 := by decide +kernel

private theorem box17503_4_gram132_run : box17503_4_gram131_left.bind (run row17503Orientation.signs 17 0x809490a2a082905292a14081a25121a0a98051a8927697a184a190a1a981a0818031) = box17503_4_gram132_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x809490a2a082905292a14081a25121a0a98051a8927697a184a190a1a981a0818031 box17503_4_gram132_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a2a082905292a14081a25121a0a980 box17503_4_gram132_run8_eq (box17503_4_gram132_run16_eq))

def box17503_4_gram132 : Tree 11 := .close 17 0x809490a2a082905292a14081a25121a0a98051a8927697a184a190a1a981a0818031
private theorem box17503_4_gram132_checked : box17503_4_gram132.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram131_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram132_run (by decide +kernel)

private def box17503_4_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram131_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a051a8a981a0818031))).map Grid.toRows)
private def box17503_4_gram133_run0 : Option (Grid 11) := box17503_4_gram133_run0Rows.map Grid.ofRows
private theorem box17503_4_gram133_run0_eq : (box17503_4_gram131_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a051a8a981a0818031)) = box17503_4_gram133_run0 := by decide +kernel

private def box17503_4_gram133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram133_run0.bind (run row17503Orientation.signs 2 0x927697a1))).map Grid.toRows)
private def box17503_4_gram133_run8 : Option (Grid 11) := box17503_4_gram133_run8Rows.map Grid.ofRows
private theorem box17503_4_gram133_run8_eq : (box17503_4_gram133_run0.bind (run row17503Orientation.signs 2 0x927697a1)) = box17503_4_gram133_run8 := by decide +kernel

private theorem box17503_4_gram133_run : box17503_4_gram131_right.bind (run row17503Orientation.signs 10 0x927697a192a172a1a25121a051a8a981a0818031) = box17503_4_gram133_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x927697a192a172a1a25121a051a8a981a0818031 box17503_4_gram133_run0_eq (box17503_4_gram133_run8_eq)

def box17503_4_gram133 : Tree 11 := .close 10 0x927697a192a172a1a25121a051a8a981a0818031
private theorem box17503_4_gram133_checked : box17503_4_gram133.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram131_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram133_run (by decide +kernel)

def box17503_4_gram131 : Tree 11 := .split 8 0x72a1512050a8a081a0414031438184a1 1 8 (159150930339178) box17503_4_gram132 box17503_4_gram133
private theorem box17503_4_gram131_checked : box17503_4_gram131.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram127_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram131_run box17503_4_gram131_left_eq box17503_4_gram131_right_eq box17503_4_gram132_checked box17503_4_gram133_checked

def box17503_4_gram127 : Tree 11 := .split 4 0x90839381918484a1 8 10 (-157919275764190) box17503_4_gram128 box17503_4_gram131
private theorem box17503_4_gram127_checked : box17503_4_gram127.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram123_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram127_run box17503_4_gram127_left_eq box17503_4_gram127_right_eq box17503_4_gram128_checked box17503_4_gram131_checked

def box17503_4_gram123 : Tree 11 := .split 1 0x8031 1 10 (55391853107820) box17503_4_gram124 box17503_4_gram127
private theorem box17503_4_gram123_checked : box17503_4_gram123.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram122_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram123_run box17503_4_gram123_left_eq box17503_4_gram123_right_eq box17503_4_gram124_checked box17503_4_gram127_checked

private def box17503_4_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram122_right.bind (run row17503Orientation.signs 8 0x321021a0a04140314381904191a884a140a1a08184318031))).map Grid.toRows)
private def box17503_4_gram134_run0 : Option (Grid 11) := box17503_4_gram134_run0Rows.map Grid.ofRows
private theorem box17503_4_gram134_run0_eq : (box17503_4_gram122_right.bind (run row17503Orientation.signs 8 0x321021a0a04140314381904191a884a140a1a08184318031)) = box17503_4_gram134_run0 := by decide +kernel

private def box17503_4_gram134_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram134_run0.bind (run row17503Orientation.signs 4 0x321021a0a0414031))).map Grid.toRows)
private def box17503_4_gram134_run8 : Option (Grid 11) := box17503_4_gram134_run8Rows.map Grid.ofRows
private theorem box17503_4_gram134_run8_eq : (box17503_4_gram134_run0.bind (run row17503Orientation.signs 4 0x321021a0a0414031)) = box17503_4_gram134_run8 := by decide +kernel

private theorem box17503_4_gram134_run : box17503_4_gram122_right.bind (run row17503Orientation.signs 12 0x321021a0a04140314381904191a884a140a1a08184318031) = box17503_4_gram134_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x321021a0a04140314381904191a884a140a1a08184318031 box17503_4_gram134_run0_eq (box17503_4_gram134_run8_eq)

private def box17503_4_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram134_run8 0 0 1 10 (55391853107820) false).map Grid.toRows)
private def box17503_4_gram134_left : Option (Grid 11) := box17503_4_gram134_leftRows.map Grid.ofRows
private theorem box17503_4_gram134_left_eq : splitChild? row17503Orientation.signs box17503_4_gram134_run8 0 0 1 10 (55391853107820) false = box17503_4_gram134_left := by decide +kernel

private def box17503_4_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram134_run8 0 0 1 10 (55391853107820) true).map Grid.toRows)
private def box17503_4_gram134_right : Option (Grid 11) := box17503_4_gram134_rightRows.map Grid.ofRows
private theorem box17503_4_gram134_right_eq : splitChild? row17503Orientation.signs box17503_4_gram134_run8 0 0 1 10 (55391853107820) true = box17503_4_gram134_right := by decide +kernel

private def box17503_4_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram134_left.bind (run row17503Orientation.signs 8 0xa2515120a21021a9927697a172a121a0a98051a850a8908484a190a140a1a941a041))).map Grid.toRows)
private def box17503_4_gram135_run0 : Option (Grid 11) := box17503_4_gram135_run0Rows.map Grid.ofRows
private theorem box17503_4_gram135_run0_eq : (box17503_4_gram134_left.bind (run row17503Orientation.signs 8 0xa2515120a21021a9927697a172a121a0a98051a850a8908484a190a140a1a941a041)) = box17503_4_gram135_run0 := by decide +kernel

private def box17503_4_gram135_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram135_run0.bind (run row17503Orientation.signs 8 0xa2515120a21021a9927697a172a121a0a980))).map Grid.toRows)
private def box17503_4_gram135_run8 : Option (Grid 11) := box17503_4_gram135_run8Rows.map Grid.ofRows
private theorem box17503_4_gram135_run8_eq : (box17503_4_gram135_run0.bind (run row17503Orientation.signs 8 0xa2515120a21021a9927697a172a121a0a980)) = box17503_4_gram135_run8 := by decide +kernel

private def box17503_4_gram135_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram135_run8.bind (run row17503Orientation.signs 1 0xa251))).map Grid.toRows)
private def box17503_4_gram135_run16 : Option (Grid 11) := box17503_4_gram135_run16Rows.map Grid.ofRows
private theorem box17503_4_gram135_run16_eq : (box17503_4_gram135_run8.bind (run row17503Orientation.signs 1 0xa251)) = box17503_4_gram135_run16 := by decide +kernel

private theorem box17503_4_gram135_run : box17503_4_gram134_left.bind (run row17503Orientation.signs 17 0xa2515120a21021a9927697a172a121a0a98051a850a8908484a190a140a1a941a041) = box17503_4_gram135_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa2515120a21021a9927697a172a121a0a98051a850a8908484a190a140a1a941a041 box17503_4_gram135_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa2515120a21021a9927697a172a121a0a980 box17503_4_gram135_run8_eq (box17503_4_gram135_run16_eq))

def box17503_4_gram135 : Tree 11 := .close 17 0xa2515120a21021a9927697a172a121a0a98051a850a8908484a190a140a1a941a041
private theorem box17503_4_gram135_checked : box17503_4_gram135.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram134_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram135_run (by decide +kernel)

private def box17503_4_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram134_right.bind (run row17503Orientation.signs 8 0xa2515120a21021a99276a28597a172a1823121a0a98051a850a8908484a190a140a1a081a941))).map Grid.toRows)
private def box17503_4_gram136_run0 : Option (Grid 11) := box17503_4_gram136_run0Rows.map Grid.ofRows
private theorem box17503_4_gram136_run0_eq : (box17503_4_gram134_right.bind (run row17503Orientation.signs 8 0xa2515120a21021a99276a28597a172a1823121a0a98051a850a8908484a190a140a1a081a941)) = box17503_4_gram136_run0 := by decide +kernel

private def box17503_4_gram136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram136_run0.bind (run row17503Orientation.signs 8 0xa2515120a21021a99276a28597a172a1823121a0a980))).map Grid.toRows)
private def box17503_4_gram136_run8 : Option (Grid 11) := box17503_4_gram136_run8Rows.map Grid.ofRows
private theorem box17503_4_gram136_run8_eq : (box17503_4_gram136_run0.bind (run row17503Orientation.signs 8 0xa2515120a21021a99276a28597a172a1823121a0a980)) = box17503_4_gram136_run8 := by decide +kernel

private def box17503_4_gram136_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram136_run8.bind (run row17503Orientation.signs 3 0xa2515120a210))).map Grid.toRows)
private def box17503_4_gram136_run16 : Option (Grid 11) := box17503_4_gram136_run16Rows.map Grid.ofRows
private theorem box17503_4_gram136_run16_eq : (box17503_4_gram136_run8.bind (run row17503Orientation.signs 3 0xa2515120a210)) = box17503_4_gram136_run16 := by decide +kernel

private theorem box17503_4_gram136_run : box17503_4_gram134_right.bind (run row17503Orientation.signs 19 0xa2515120a21021a99276a28597a172a1823121a0a98051a850a8908484a190a140a1a081a941) = box17503_4_gram136_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa2515120a21021a99276a28597a172a1823121a0a98051a850a8908484a190a140a1a081a941 box17503_4_gram136_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa2515120a21021a99276a28597a172a1823121a0a980 box17503_4_gram136_run8_eq (box17503_4_gram136_run16_eq))

def box17503_4_gram136 : Tree 11 := .close 19 0xa2515120a21021a99276a28597a172a1823121a0a98051a850a8908484a190a140a1a081a941
private theorem box17503_4_gram136_checked : box17503_4_gram136.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram134_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram136_run (by decide +kernel)

def box17503_4_gram134 : Tree 11 := .split 12 0x321021a0a04140314381904191a884a140a1a08184318031 1 10 (55391853107820) box17503_4_gram135 box17503_4_gram136
private theorem box17503_4_gram134_checked : box17503_4_gram134.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram122_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram134_run box17503_4_gram134_left_eq box17503_4_gram134_right_eq box17503_4_gram135_checked box17503_4_gram136_checked

def box17503_4_gram122 : Tree 11 := .split 2 0xa28582a5 1 8 (171556306646228) box17503_4_gram123 box17503_4_gram134
private theorem box17503_4_gram122_checked : box17503_4_gram122.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram118_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram122_run box17503_4_gram122_left_eq box17503_4_gram122_right_eq box17503_4_gram123_checked box17503_4_gram134_checked

def box17503_4_gram118 : Tree 11 := .split 0 0x0 8 10 (-170735203596236) box17503_4_gram119 box17503_4_gram122
private theorem box17503_4_gram118_checked : box17503_4_gram118.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram117_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram118_run box17503_4_gram118_left_eq box17503_4_gram118_right_eq box17503_4_gram119_checked box17503_4_gram122_checked

private theorem box17503_4_gram137_run : box17503_4_gram117_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram117_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram117_right

private def box17503_4_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram117_right 0 0 8 10 (-170735203596236) false).map Grid.toRows)
private def box17503_4_gram137_left : Option (Grid 11) := box17503_4_gram137_leftRows.map Grid.ofRows
private theorem box17503_4_gram137_left_eq : splitChild? row17503Orientation.signs box17503_4_gram117_right 0 0 8 10 (-170735203596236) false = box17503_4_gram137_left := by decide +kernel

private def box17503_4_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram117_right 0 0 8 10 (-170735203596236) true).map Grid.toRows)
private def box17503_4_gram137_right : Option (Grid 11) := box17503_4_gram137_rightRows.map Grid.ofRows
private theorem box17503_4_gram137_right_eq : splitChild? row17503Orientation.signs box17503_4_gram117_right 0 0 8 10 (-170735203596236) true = box17503_4_gram137_right := by decide +kernel

private def box17503_4_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram137_left.bind (run row17503Orientation.signs 3 0xa94191a884a1))).map Grid.toRows)
private def box17503_4_gram138_run0 : Option (Grid 11) := box17503_4_gram138_run0Rows.map Grid.ofRows
private theorem box17503_4_gram138_run0_eq : (box17503_4_gram137_left.bind (run row17503Orientation.signs 3 0xa94191a884a1)) = box17503_4_gram138_run0 := by decide +kernel

private theorem box17503_4_gram138_run : box17503_4_gram137_left.bind (run row17503Orientation.signs 3 0xa94191a884a1) = box17503_4_gram138_run0 :=
  box17503_4_gram138_run0_eq

private def box17503_4_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram138_run0 0 0 1 8 (171556306646228) false).map Grid.toRows)
private def box17503_4_gram138_left : Option (Grid 11) := box17503_4_gram138_leftRows.map Grid.ofRows
private theorem box17503_4_gram138_left_eq : splitChild? row17503Orientation.signs box17503_4_gram138_run0 0 0 1 8 (171556306646228) false = box17503_4_gram138_left := by decide +kernel

private def box17503_4_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram138_run0 0 0 1 8 (171556306646228) true).map Grid.toRows)
private def box17503_4_gram138_right : Option (Grid 11) := box17503_4_gram138_rightRows.map Grid.ofRows
private theorem box17503_4_gram138_right_eq : splitChild? row17503Orientation.signs box17503_4_gram138_run0 0 0 1 8 (171556306646228) true = box17503_4_gram138_right := by decide +kernel

private def box17503_4_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram138_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312180321082a5a27121a0729697a192a1a041403121a071834381a041403187a184a14381a0818031))).map Grid.toRows)
private def box17503_4_gram139_run0 : Option (Grid 11) := box17503_4_gram139_run0Rows.map Grid.ofRows
private theorem box17503_4_gram139_run0_eq : (box17503_4_gram138_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312180321082a5a27121a0729697a192a1a041403121a071834381a041403187a184a14381a0818031)) = box17503_4_gram139_run0 := by decide +kernel

private def box17503_4_gram139_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram139_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312180321082a5a27121a0729697a192a1a041403121a07183))).map Grid.toRows)
private def box17503_4_gram139_run8 : Option (Grid 11) := box17503_4_gram139_run8Rows.map Grid.ofRows
private theorem box17503_4_gram139_run8_eq : (box17503_4_gram139_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312180321082a5a27121a0729697a192a1a041403121a07183)) = box17503_4_gram139_run8 := by decide +kernel

private def box17503_4_gram139_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram139_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312180321082a5a271))).map Grid.toRows)
private def box17503_4_gram139_run16 : Option (Grid 11) := box17503_4_gram139_run16Rows.map Grid.ofRows
private theorem box17503_4_gram139_run16_eq : (box17503_4_gram139_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312180321082a5a271)) = box17503_4_gram139_run16 := by decide +kernel

private def box17503_4_gram139_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram139_run16.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_4_gram139_run24 : Option (Grid 11) := box17503_4_gram139_run24Rows.map Grid.ofRows
private theorem box17503_4_gram139_run24_eq : (box17503_4_gram139_run16.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_4_gram139_run24 := by decide +kernel

private theorem box17503_4_gram139_run : box17503_4_gram138_left.bind (run row17503Orientation.signs 25 0x21a77296a28592a182312180321082a5a27121a0729697a192a1a041403121a071834381a041403187a184a14381a0818031) = box17503_4_gram139_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x21a77296a28592a182312180321082a5a27121a0729697a192a1a041403121a071834381a041403187a184a14381a0818031 box17503_4_gram139_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x21a77296a28592a182312180321082a5a27121a0729697a192a1a041403121a07183 box17503_4_gram139_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x21a77296a28592a182312180321082a5a271 box17503_4_gram139_run16_eq (box17503_4_gram139_run24_eq)))

def box17503_4_gram139 : Tree 11 := .close 25 0x21a77296a28592a182312180321082a5a27121a0729697a192a1a041403121a071834381a041403187a184a14381a0818031
private theorem box17503_4_gram139_checked : box17503_4_gram139.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram138_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram139_run (by decide +kernel)

private def box17503_4_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram138_right.bind (run row17503Orientation.signs 2 0xa0848431))).map Grid.toRows)
private def box17503_4_gram140_run0 : Option (Grid 11) := box17503_4_gram140_run0Rows.map Grid.ofRows
private theorem box17503_4_gram140_run0_eq : (box17503_4_gram138_right.bind (run row17503Orientation.signs 2 0xa0848431)) = box17503_4_gram140_run0 := by decide +kernel

private theorem box17503_4_gram140_run : box17503_4_gram138_right.bind (run row17503Orientation.signs 2 0xa0848431) = box17503_4_gram140_run0 :=
  box17503_4_gram140_run0_eq

def box17503_4_gram140 : Tree 11 := .close 2 0xa0848431
private theorem box17503_4_gram140_checked : box17503_4_gram140.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram138_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram140_run (by decide +kernel)

def box17503_4_gram138 : Tree 11 := .split 3 0xa94191a884a1 1 8 (171556306646228) box17503_4_gram139 box17503_4_gram140
private theorem box17503_4_gram138_checked : box17503_4_gram138.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram137_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram138_run box17503_4_gram138_left_eq box17503_4_gram138_right_eq box17503_4_gram139_checked box17503_4_gram140_checked

private theorem box17503_4_gram141_run : box17503_4_gram137_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram137_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram137_right

private def box17503_4_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram137_right 0 0 1 8 (171556306646228) false).map Grid.toRows)
private def box17503_4_gram141_left : Option (Grid 11) := box17503_4_gram141_leftRows.map Grid.ofRows
private theorem box17503_4_gram141_left_eq : splitChild? row17503Orientation.signs box17503_4_gram137_right 0 0 1 8 (171556306646228) false = box17503_4_gram141_left := by decide +kernel

private def box17503_4_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram137_right 0 0 1 8 (171556306646228) true).map Grid.toRows)
private def box17503_4_gram141_right : Option (Grid 11) := box17503_4_gram141_rightRows.map Grid.ofRows
private theorem box17503_4_gram141_right_eq : splitChild? row17503Orientation.signs box17503_4_gram137_right 0 0 1 8 (171556306646228) true = box17503_4_gram141_right := by decide +kernel

private def box17503_4_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram141_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_4_gram142_run0 : Option (Grid 11) := box17503_4_gram142_run0Rows.map Grid.ofRows
private theorem box17503_4_gram142_run0_eq : (box17503_4_gram141_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_4_gram142_run0 := by decide +kernel

private theorem box17503_4_gram142_run : box17503_4_gram141_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_4_gram142_run0 :=
  box17503_4_gram142_run0_eq

private def box17503_4_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram142_run0 0 0 1 10 (81023708771912) false).map Grid.toRows)
private def box17503_4_gram142_left : Option (Grid 11) := box17503_4_gram142_leftRows.map Grid.ofRows
private theorem box17503_4_gram142_left_eq : splitChild? row17503Orientation.signs box17503_4_gram142_run0 0 0 1 10 (81023708771912) false = box17503_4_gram142_left := by decide +kernel

private def box17503_4_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram142_run0 0 0 1 10 (81023708771912) true).map Grid.toRows)
private def box17503_4_gram142_right : Option (Grid 11) := box17503_4_gram142_rightRows.map Grid.ofRows
private theorem box17503_4_gram142_right_eq : splitChild? row17503Orientation.signs box17503_4_gram142_run0 0 0 1 10 (81023708771912) true = box17503_4_gram142_right := by decide +kernel

private def box17503_4_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram142_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_4_gram143_run0 : Option (Grid 11) := box17503_4_gram143_run0Rows.map Grid.ofRows
private theorem box17503_4_gram143_run0_eq : (box17503_4_gram142_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_4_gram143_run0 := by decide +kernel

private theorem box17503_4_gram143_run : box17503_4_gram142_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_4_gram143_run0 :=
  box17503_4_gram143_run0_eq

private def box17503_4_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram143_run0 0 0 8 10 (-157919275764190) false).map Grid.toRows)
private def box17503_4_gram143_left : Option (Grid 11) := box17503_4_gram143_leftRows.map Grid.ofRows
private theorem box17503_4_gram143_left_eq : splitChild? row17503Orientation.signs box17503_4_gram143_run0 0 0 8 10 (-157919275764190) false = box17503_4_gram143_left := by decide +kernel

private def box17503_4_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram143_run0 0 0 8 10 (-157919275764190) true).map Grid.toRows)
private def box17503_4_gram143_right : Option (Grid 11) := box17503_4_gram143_rightRows.map Grid.ofRows
private theorem box17503_4_gram143_right_eq : splitChild? row17503Orientation.signs box17503_4_gram143_run0 0 0 8 10 (-157919275764190) true = box17503_4_gram143_right := by decide +kernel

private def box17503_4_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram143_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a2713210729697a192a1a94121a091a8a081))).map Grid.toRows)
private def box17503_4_gram144_run0 : Option (Grid 11) := box17503_4_gram144_run0Rows.map Grid.ofRows
private theorem box17503_4_gram144_run0_eq : (box17503_4_gram143_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a2713210729697a192a1a94121a091a8a081)) = box17503_4_gram144_run0 := by decide +kernel

private def box17503_4_gram144_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram144_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a271))).map Grid.toRows)
private def box17503_4_gram144_run8 : Option (Grid 11) := box17503_4_gram144_run8Rows.map Grid.ofRows
private theorem box17503_4_gram144_run8_eq : (box17503_4_gram144_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a271)) = box17503_4_gram144_run8 := by decide +kernel

private theorem box17503_4_gram144_run : box17503_4_gram143_left.bind (run row17503Orientation.signs 16 0x21a77296a28592a18231218082a5a2713210729697a192a1a94121a091a8a081) = box17503_4_gram144_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x21a77296a28592a18231218082a5a2713210729697a192a1a94121a091a8a081 box17503_4_gram144_run0_eq (box17503_4_gram144_run8_eq)

def box17503_4_gram144 : Tree 11 := .close 16 0x21a77296a28592a18231218082a5a2713210729697a192a1a94121a091a8a081
private theorem box17503_4_gram144_checked : box17503_4_gram144.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram143_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram144_run (by decide +kernel)

private def box17503_4_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram143_right.bind (run row17503Orientation.signs 3 0x9083938191a8))).map Grid.toRows)
private def box17503_4_gram145_run0 : Option (Grid 11) := box17503_4_gram145_run0Rows.map Grid.ofRows
private theorem box17503_4_gram145_run0_eq : (box17503_4_gram143_right.bind (run row17503Orientation.signs 3 0x9083938191a8)) = box17503_4_gram145_run0 := by decide +kernel

private theorem box17503_4_gram145_run : box17503_4_gram143_right.bind (run row17503Orientation.signs 3 0x9083938191a8) = box17503_4_gram145_run0 :=
  box17503_4_gram145_run0_eq

private def box17503_4_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram145_run0 0 0 1 8 (159150930339178) false).map Grid.toRows)
private def box17503_4_gram145_left : Option (Grid 11) := box17503_4_gram145_leftRows.map Grid.ofRows
private theorem box17503_4_gram145_left_eq : splitChild? row17503Orientation.signs box17503_4_gram145_run0 0 0 1 8 (159150930339178) false = box17503_4_gram145_left := by decide +kernel

private def box17503_4_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram145_run0 0 0 1 8 (159150930339178) true).map Grid.toRows)
private def box17503_4_gram145_right : Option (Grid 11) := box17503_4_gram145_rightRows.map Grid.ofRows
private theorem box17503_4_gram145_right_eq : splitChild? row17503Orientation.signs box17503_4_gram145_run0 0 0 1 8 (159150930339178) true = box17503_4_gram145_right := by decide +kernel

private def box17503_4_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram145_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0a980512051a850a890a1a981a0818031))).map Grid.toRows)
private def box17503_4_gram146_run0 : Option (Grid 11) := box17503_4_gram146_run0Rows.map Grid.ofRows
private theorem box17503_4_gram146_run0_eq : (box17503_4_gram145_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0a980512051a850a890a1a981a0818031)) = box17503_4_gram146_run0 := by decide +kernel

private def box17503_4_gram146_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram146_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0))).map Grid.toRows)
private def box17503_4_gram146_run8 : Option (Grid 11) := box17503_4_gram146_run8Rows.map Grid.ofRows
private theorem box17503_4_gram146_run8_eq : (box17503_4_gram146_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0)) = box17503_4_gram146_run8 := by decide +kernel

private theorem box17503_4_gram146_run : box17503_4_gram145_left.bind (run row17503Orientation.signs 16 0x21a77296a28597a192a1a25182a021a0a980512051a850a890a1a981a0818031) = box17503_4_gram146_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x21a77296a28597a192a1a25182a021a0a980512051a850a890a1a981a0818031 box17503_4_gram146_run0_eq (box17503_4_gram146_run8_eq)

def box17503_4_gram146 : Tree 11 := .close 16 0x21a77296a28597a192a1a25182a021a0a980512051a850a890a1a981a0818031
private theorem box17503_4_gram146_checked : box17503_4_gram146.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram145_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram146_run (by decide +kernel)

private def box17503_4_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram145_right.bind (run row17503Orientation.signs 8 0x72a5a285824375a142a1a271a2514251752121a0321051a851987296954397a154a192a193814381a941a041403121a0512053a891a851a850a884a14381a08184318031))).map Grid.toRows)
private def box17503_4_gram147_run0 : Option (Grid 11) := box17503_4_gram147_run0Rows.map Grid.ofRows
private theorem box17503_4_gram147_run0_eq : (box17503_4_gram145_right.bind (run row17503Orientation.signs 8 0x72a5a285824375a142a1a271a2514251752121a0321051a851987296954397a154a192a193814381a941a041403121a0512053a891a851a850a884a14381a08184318031)) = box17503_4_gram147_run0 := by decide +kernel

private def box17503_4_gram147_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram147_run0.bind (run row17503Orientation.signs 8 0x72a5a285824375a142a1a271a2514251752121a0321051a851987296954397a154a192a193814381a941a041403121a0512053a8))).map Grid.toRows)
private def box17503_4_gram147_run8 : Option (Grid 11) := box17503_4_gram147_run8Rows.map Grid.ofRows
private theorem box17503_4_gram147_run8_eq : (box17503_4_gram147_run0.bind (run row17503Orientation.signs 8 0x72a5a285824375a142a1a271a2514251752121a0321051a851987296954397a154a192a193814381a941a041403121a0512053a8)) = box17503_4_gram147_run8 := by decide +kernel

private def box17503_4_gram147_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram147_run8.bind (run row17503Orientation.signs 8 0x72a5a285824375a142a1a271a2514251752121a0321051a851987296954397a154a192a1))).map Grid.toRows)
private def box17503_4_gram147_run16 : Option (Grid 11) := box17503_4_gram147_run16Rows.map Grid.ofRows
private theorem box17503_4_gram147_run16_eq : (box17503_4_gram147_run8.bind (run row17503Orientation.signs 8 0x72a5a285824375a142a1a271a2514251752121a0321051a851987296954397a154a192a1)) = box17503_4_gram147_run16 := by decide +kernel

private def box17503_4_gram147_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram147_run16.bind (run row17503Orientation.signs 8 0x72a5a285824375a142a1a271a2514251752121a0))).map Grid.toRows)
private def box17503_4_gram147_run24 : Option (Grid 11) := box17503_4_gram147_run24Rows.map Grid.ofRows
private theorem box17503_4_gram147_run24_eq : (box17503_4_gram147_run16.bind (run row17503Orientation.signs 8 0x72a5a285824375a142a1a271a2514251752121a0)) = box17503_4_gram147_run24 := by decide +kernel

private def box17503_4_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram147_run24.bind (run row17503Orientation.signs 2 0x72a5a285))).map Grid.toRows)
private def box17503_4_gram147_run32 : Option (Grid 11) := box17503_4_gram147_run32Rows.map Grid.ofRows
private theorem box17503_4_gram147_run32_eq : (box17503_4_gram147_run24.bind (run row17503Orientation.signs 2 0x72a5a285)) = box17503_4_gram147_run32 := by decide +kernel

private theorem box17503_4_gram147_run : box17503_4_gram145_right.bind (run row17503Orientation.signs 34 0x72a5a285824375a142a1a271a2514251752121a0321051a851987296954397a154a192a193814381a941a041403121a0512053a891a851a850a884a14381a08184318031) = box17503_4_gram147_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x72a5a285824375a142a1a271a2514251752121a0321051a851987296954397a154a192a193814381a941a041403121a0512053a891a851a850a884a14381a08184318031 box17503_4_gram147_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x72a5a285824375a142a1a271a2514251752121a0321051a851987296954397a154a192a193814381a941a041403121a0512053a8 box17503_4_gram147_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x72a5a285824375a142a1a271a2514251752121a0321051a851987296954397a154a192a1 box17503_4_gram147_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x72a5a285824375a142a1a271a2514251752121a0 box17503_4_gram147_run24_eq (box17503_4_gram147_run32_eq))))

def box17503_4_gram147 : Tree 11 := .close 34 0x72a5a285824375a142a1a271a2514251752121a0321051a851987296954397a154a192a193814381a941a041403121a0512053a891a851a850a884a14381a08184318031
private theorem box17503_4_gram147_checked : box17503_4_gram147.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram145_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram147_run (by decide +kernel)

def box17503_4_gram145 : Tree 11 := .split 3 0x9083938191a8 1 8 (159150930339178) box17503_4_gram146 box17503_4_gram147
private theorem box17503_4_gram145_checked : box17503_4_gram145.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram143_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram145_run box17503_4_gram145_left_eq box17503_4_gram145_right_eq box17503_4_gram146_checked box17503_4_gram147_checked

def box17503_4_gram143 : Tree 11 := .split 4 0xa0414031438184a1 8 10 (-157919275764190) box17503_4_gram144 box17503_4_gram145
private theorem box17503_4_gram143_checked : box17503_4_gram143.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram142_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram143_run box17503_4_gram143_left_eq box17503_4_gram143_right_eq box17503_4_gram144_checked box17503_4_gram145_checked

private def box17503_4_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram142_right.bind (run row17503Orientation.signs 8 0xa041403197a14381a941904191a891a451a484a140a1a081))).map Grid.toRows)
private def box17503_4_gram148_run0 : Option (Grid 11) := box17503_4_gram148_run0Rows.map Grid.ofRows
private theorem box17503_4_gram148_run0_eq : (box17503_4_gram142_right.bind (run row17503Orientation.signs 8 0xa041403197a14381a941904191a891a451a484a140a1a081)) = box17503_4_gram148_run0 := by decide +kernel

private def box17503_4_gram148_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram148_run0.bind (run row17503Orientation.signs 4 0xa041403197a14381))).map Grid.toRows)
private def box17503_4_gram148_run8 : Option (Grid 11) := box17503_4_gram148_run8Rows.map Grid.ofRows
private theorem box17503_4_gram148_run8_eq : (box17503_4_gram148_run0.bind (run row17503Orientation.signs 4 0xa041403197a14381)) = box17503_4_gram148_run8 := by decide +kernel

private theorem box17503_4_gram148_run : box17503_4_gram142_right.bind (run row17503Orientation.signs 12 0xa041403197a14381a941904191a891a451a484a140a1a081) = box17503_4_gram148_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa041403197a14381a941904191a891a451a484a140a1a081 box17503_4_gram148_run0_eq (box17503_4_gram148_run8_eq)

private def box17503_4_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram148_run8 0 0 8 10 (-157919275764190) false).map Grid.toRows)
private def box17503_4_gram148_left : Option (Grid 11) := box17503_4_gram148_leftRows.map Grid.ofRows
private theorem box17503_4_gram148_left_eq : splitChild? row17503Orientation.signs box17503_4_gram148_run8 0 0 8 10 (-157919275764190) false = box17503_4_gram148_left := by decide +kernel

private def box17503_4_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram148_run8 0 0 8 10 (-157919275764190) true).map Grid.toRows)
private def box17503_4_gram148_right : Option (Grid 11) := box17503_4_gram148_rightRows.map Grid.ofRows
private theorem box17503_4_gram148_right_eq : splitChild? row17503Orientation.signs box17503_4_gram148_run8 0 0 8 10 (-157919275764190) true = box17503_4_gram148_right := by decide +kernel

private def box17503_4_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram148_left.bind (run row17503Orientation.signs 8 0x42a0428082408420427682a572a1a271403164a77296718397a187a174a192a172a14381a94142a021a091a871a47483718387a184a140a1a081))).map Grid.toRows)
private def box17503_4_gram149_run0 : Option (Grid 11) := box17503_4_gram149_run0Rows.map Grid.ofRows
private theorem box17503_4_gram149_run0_eq : (box17503_4_gram148_left.bind (run row17503Orientation.signs 8 0x42a0428082408420427682a572a1a271403164a77296718397a187a174a192a172a14381a94142a021a091a871a47483718387a184a140a1a081)) = box17503_4_gram149_run0 := by decide +kernel

private def box17503_4_gram149_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram149_run0.bind (run row17503Orientation.signs 8 0x42a0428082408420427682a572a1a271403164a77296718397a187a174a192a172a14381a94142a021a0))).map Grid.toRows)
private def box17503_4_gram149_run8 : Option (Grid 11) := box17503_4_gram149_run8Rows.map Grid.ofRows
private theorem box17503_4_gram149_run8_eq : (box17503_4_gram149_run0.bind (run row17503Orientation.signs 8 0x42a0428082408420427682a572a1a271403164a77296718397a187a174a192a172a14381a94142a021a0)) = box17503_4_gram149_run8 := by decide +kernel

private def box17503_4_gram149_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram149_run8.bind (run row17503Orientation.signs 8 0x42a0428082408420427682a572a1a271403164a77296718397a1))).map Grid.toRows)
private def box17503_4_gram149_run16 : Option (Grid 11) := box17503_4_gram149_run16Rows.map Grid.ofRows
private theorem box17503_4_gram149_run16_eq : (box17503_4_gram149_run8.bind (run row17503Orientation.signs 8 0x42a0428082408420427682a572a1a271403164a77296718397a1)) = box17503_4_gram149_run16 := by decide +kernel

private def box17503_4_gram149_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram149_run16.bind (run row17503Orientation.signs 5 0x42a04280824084204276))).map Grid.toRows)
private def box17503_4_gram149_run24 : Option (Grid 11) := box17503_4_gram149_run24Rows.map Grid.ofRows
private theorem box17503_4_gram149_run24_eq : (box17503_4_gram149_run16.bind (run row17503Orientation.signs 5 0x42a04280824084204276)) = box17503_4_gram149_run24 := by decide +kernel

private theorem box17503_4_gram149_run : box17503_4_gram148_left.bind (run row17503Orientation.signs 29 0x42a0428082408420427682a572a1a271403164a77296718397a187a174a192a172a14381a94142a021a091a871a47483718387a184a140a1a081) = box17503_4_gram149_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x42a0428082408420427682a572a1a271403164a77296718397a187a174a192a172a14381a94142a021a091a871a47483718387a184a140a1a081 box17503_4_gram149_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x42a0428082408420427682a572a1a271403164a77296718397a187a174a192a172a14381a94142a021a0 box17503_4_gram149_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x42a0428082408420427682a572a1a271403164a77296718397a1 box17503_4_gram149_run16_eq (box17503_4_gram149_run24_eq)))

def box17503_4_gram149 : Tree 11 := .close 29 0x42a0428082408420427682a572a1a271403164a77296718397a187a174a192a172a14381a94142a021a091a871a47483718387a184a140a1a081
private theorem box17503_4_gram149_checked : box17503_4_gram149.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram148_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram149_run (by decide +kernel)

private def box17503_4_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram148_right.bind (run row17503Orientation.signs 7 0xa385504354a1a94153a891a851a8))).map Grid.toRows)
private def box17503_4_gram150_run0 : Option (Grid 11) := box17503_4_gram150_run0Rows.map Grid.ofRows
private theorem box17503_4_gram150_run0_eq : (box17503_4_gram148_right.bind (run row17503Orientation.signs 7 0xa385504354a1a94153a891a851a8)) = box17503_4_gram150_run0 := by decide +kernel

private theorem box17503_4_gram150_run : box17503_4_gram148_right.bind (run row17503Orientation.signs 7 0xa385504354a1a94153a891a851a8) = box17503_4_gram150_run0 :=
  box17503_4_gram150_run0_eq

private def box17503_4_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram150_run0 0 0 1 8 (159150930339178) false).map Grid.toRows)
private def box17503_4_gram150_left : Option (Grid 11) := box17503_4_gram150_leftRows.map Grid.ofRows
private theorem box17503_4_gram150_left_eq : splitChild? row17503Orientation.signs box17503_4_gram150_run0 0 0 1 8 (159150930339178) false = box17503_4_gram150_left := by decide +kernel

private def box17503_4_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram150_run0 0 0 1 8 (159150930339178) true).map Grid.toRows)
private def box17503_4_gram150_right : Option (Grid 11) := box17503_4_gram150_rightRows.map Grid.ofRows
private theorem box17503_4_gram150_right_eq : splitChild? row17503Orientation.signs box17503_4_gram150_run0 0 0 1 8 (159150930339178) true = box17503_4_gram150_right := by decide +kernel

private def box17503_4_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram150_left.bind (run row17503Orientation.signs 8 0xa291a251a921a98021305120321021a932a850a8927682a572a1a0819081a251a041403121a051a8519871a4954374a154a190a1a3814381a341a0414031512053a851a850a8748387a184a1a38193814381a0818031))).map Grid.toRows)
private def box17503_4_gram151_run0 : Option (Grid 11) := box17503_4_gram151_run0Rows.map Grid.ofRows
private theorem box17503_4_gram151_run0_eq : (box17503_4_gram150_left.bind (run row17503Orientation.signs 8 0xa291a251a921a98021305120321021a932a850a8927682a572a1a0819081a251a041403121a051a8519871a4954374a154a190a1a3814381a341a0414031512053a851a850a8748387a184a1a38193814381a0818031)) = box17503_4_gram151_run0 := by decide +kernel

private def box17503_4_gram151_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram151_run0.bind (run row17503Orientation.signs 8 0xa291a251a921a98021305120321021a932a850a8927682a572a1a0819081a251a041403121a051a8519871a4954374a154a190a1a3814381a341a0414031512053a851a850a8))).map Grid.toRows)
private def box17503_4_gram151_run8 : Option (Grid 11) := box17503_4_gram151_run8Rows.map Grid.ofRows
private theorem box17503_4_gram151_run8_eq : (box17503_4_gram151_run0.bind (run row17503Orientation.signs 8 0xa291a251a921a98021305120321021a932a850a8927682a572a1a0819081a251a041403121a051a8519871a4954374a154a190a1a3814381a341a0414031512053a851a850a8)) = box17503_4_gram151_run8 := by decide +kernel

private def box17503_4_gram151_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram151_run8.bind (run row17503Orientation.signs 8 0xa291a251a921a98021305120321021a932a850a8927682a572a1a0819081a251a041403121a051a8519871a4954374a154a190a1a381))).map Grid.toRows)
private def box17503_4_gram151_run16 : Option (Grid 11) := box17503_4_gram151_run16Rows.map Grid.ofRows
private theorem box17503_4_gram151_run16_eq : (box17503_4_gram151_run8.bind (run row17503Orientation.signs 8 0xa291a251a921a98021305120321021a932a850a8927682a572a1a0819081a251a041403121a051a8519871a4954374a154a190a1a381)) = box17503_4_gram151_run16 := by decide +kernel

private def box17503_4_gram151_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram151_run16.bind (run row17503Orientation.signs 8 0xa291a251a921a98021305120321021a932a850a8927682a572a1a0819081a251a041403121a0))).map Grid.toRows)
private def box17503_4_gram151_run24 : Option (Grid 11) := box17503_4_gram151_run24Rows.map Grid.ofRows
private theorem box17503_4_gram151_run24_eq : (box17503_4_gram151_run16.bind (run row17503Orientation.signs 8 0xa291a251a921a98021305120321021a932a850a8927682a572a1a0819081a251a041403121a0)) = box17503_4_gram151_run24 := by decide +kernel

private def box17503_4_gram151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram151_run24.bind (run row17503Orientation.signs 8 0xa291a251a921a98021305120321021a932a850a89276))).map Grid.toRows)
private def box17503_4_gram151_run32 : Option (Grid 11) := box17503_4_gram151_run32Rows.map Grid.ofRows
private theorem box17503_4_gram151_run32_eq : (box17503_4_gram151_run24.bind (run row17503Orientation.signs 8 0xa291a251a921a98021305120321021a932a850a89276)) = box17503_4_gram151_run32 := by decide +kernel

private def box17503_4_gram151_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram151_run32.bind (run row17503Orientation.signs 3 0xa291a251a921))).map Grid.toRows)
private def box17503_4_gram151_run40 : Option (Grid 11) := box17503_4_gram151_run40Rows.map Grid.ofRows
private theorem box17503_4_gram151_run40_eq : (box17503_4_gram151_run32.bind (run row17503Orientation.signs 3 0xa291a251a921)) = box17503_4_gram151_run40 := by decide +kernel

private theorem box17503_4_gram151_run : box17503_4_gram150_left.bind (run row17503Orientation.signs 43 0xa291a251a921a98021305120321021a932a850a8927682a572a1a0819081a251a041403121a051a8519871a4954374a154a190a1a3814381a341a0414031512053a851a850a8748387a184a1a38193814381a0818031) = box17503_4_gram151_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0xa291a251a921a98021305120321021a932a850a8927682a572a1a0819081a251a041403121a051a8519871a4954374a154a190a1a3814381a341a0414031512053a851a850a8748387a184a1a38193814381a0818031 box17503_4_gram151_run0_eq (run_from_eq row17503Orientation.signs 8 27 0xa291a251a921a98021305120321021a932a850a8927682a572a1a0819081a251a041403121a051a8519871a4954374a154a190a1a3814381a341a0414031512053a851a850a8 box17503_4_gram151_run8_eq (run_from_eq row17503Orientation.signs 8 19 0xa291a251a921a98021305120321021a932a850a8927682a572a1a0819081a251a041403121a051a8519871a4954374a154a190a1a381 box17503_4_gram151_run16_eq (run_from_eq row17503Orientation.signs 8 11 0xa291a251a921a98021305120321021a932a850a8927682a572a1a0819081a251a041403121a0 box17503_4_gram151_run24_eq (run_from_eq row17503Orientation.signs 8 3 0xa291a251a921a98021305120321021a932a850a89276 box17503_4_gram151_run32_eq (box17503_4_gram151_run40_eq)))))

def box17503_4_gram151 : Tree 11 := .close 43 0xa291a251a921a98021305120321021a932a850a8927682a572a1a0819081a251a041403121a051a8519871a4954374a154a190a1a3814381a341a0414031512053a851a850a8748387a184a1a38193814381a0818031
private theorem box17503_4_gram151_checked : box17503_4_gram151.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram150_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram151_run (by decide +kernel)

private def box17503_4_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram150_right.bind (run row17503Orientation.signs 8 0x21a77296a285824397a192a142a1a271a25142a021a03210519872967183954397a187a154a192a19381a941a041403121a053a891a851a871a47483718387a184a140a1a3814381a08184318031))).map Grid.toRows)
private def box17503_4_gram152_run0 : Option (Grid 11) := box17503_4_gram152_run0Rows.map Grid.ofRows
private theorem box17503_4_gram152_run0_eq : (box17503_4_gram150_right.bind (run row17503Orientation.signs 8 0x21a77296a285824397a192a142a1a271a25142a021a03210519872967183954397a187a154a192a19381a941a041403121a053a891a851a871a47483718387a184a140a1a3814381a08184318031)) = box17503_4_gram152_run0 := by decide +kernel

private def box17503_4_gram152_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram152_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824397a192a142a1a271a25142a021a03210519872967183954397a187a154a192a19381a941a041403121a053a891a851a871a474837183))).map Grid.toRows)
private def box17503_4_gram152_run8 : Option (Grid 11) := box17503_4_gram152_run8Rows.map Grid.ofRows
private theorem box17503_4_gram152_run8_eq : (box17503_4_gram152_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824397a192a142a1a271a25142a021a03210519872967183954397a187a154a192a19381a941a041403121a053a891a851a871a474837183)) = box17503_4_gram152_run8 := by decide +kernel

private def box17503_4_gram152_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram152_run8.bind (run row17503Orientation.signs 8 0x21a77296a285824397a192a142a1a271a25142a021a03210519872967183954397a187a154a192a19381a941a041))).map Grid.toRows)
private def box17503_4_gram152_run16 : Option (Grid 11) := box17503_4_gram152_run16Rows.map Grid.ofRows
private theorem box17503_4_gram152_run16_eq : (box17503_4_gram152_run8.bind (run row17503Orientation.signs 8 0x21a77296a285824397a192a142a1a271a25142a021a03210519872967183954397a187a154a192a19381a941a041)) = box17503_4_gram152_run16 := by decide +kernel

private def box17503_4_gram152_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram152_run16.bind (run row17503Orientation.signs 8 0x21a77296a285824397a192a142a1a271a25142a021a03210519872967183))).map Grid.toRows)
private def box17503_4_gram152_run24 : Option (Grid 11) := box17503_4_gram152_run24Rows.map Grid.ofRows
private theorem box17503_4_gram152_run24_eq : (box17503_4_gram152_run16.bind (run row17503Orientation.signs 8 0x21a77296a285824397a192a142a1a271a25142a021a03210519872967183)) = box17503_4_gram152_run24 := by decide +kernel

private def box17503_4_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram152_run24.bind (run row17503Orientation.signs 7 0x21a77296a285824397a192a142a1))).map Grid.toRows)
private def box17503_4_gram152_run32 : Option (Grid 11) := box17503_4_gram152_run32Rows.map Grid.ofRows
private theorem box17503_4_gram152_run32_eq : (box17503_4_gram152_run24.bind (run row17503Orientation.signs 7 0x21a77296a285824397a192a142a1)) = box17503_4_gram152_run32 := by decide +kernel

private theorem box17503_4_gram152_run : box17503_4_gram150_right.bind (run row17503Orientation.signs 39 0x21a77296a285824397a192a142a1a271a25142a021a03210519872967183954397a187a154a192a19381a941a041403121a053a891a851a871a47483718387a184a140a1a3814381a08184318031) = box17503_4_gram152_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x21a77296a285824397a192a142a1a271a25142a021a03210519872967183954397a187a154a192a19381a941a041403121a053a891a851a871a47483718387a184a140a1a3814381a08184318031 box17503_4_gram152_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x21a77296a285824397a192a142a1a271a25142a021a03210519872967183954397a187a154a192a19381a941a041403121a053a891a851a871a474837183 box17503_4_gram152_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x21a77296a285824397a192a142a1a271a25142a021a03210519872967183954397a187a154a192a19381a941a041 box17503_4_gram152_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x21a77296a285824397a192a142a1a271a25142a021a03210519872967183 box17503_4_gram152_run24_eq (box17503_4_gram152_run32_eq))))

def box17503_4_gram152 : Tree 11 := .close 39 0x21a77296a285824397a192a142a1a271a25142a021a03210519872967183954397a187a154a192a19381a941a041403121a053a891a851a871a47483718387a184a140a1a3814381a08184318031
private theorem box17503_4_gram152_checked : box17503_4_gram152.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram150_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram152_run (by decide +kernel)

def box17503_4_gram150 : Tree 11 := .split 7 0xa385504354a1a94153a891a851a8 1 8 (159150930339178) box17503_4_gram151 box17503_4_gram152
private theorem box17503_4_gram150_checked : box17503_4_gram150.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram148_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram150_run box17503_4_gram150_left_eq box17503_4_gram150_right_eq box17503_4_gram151_checked box17503_4_gram152_checked

def box17503_4_gram148 : Tree 11 := .split 12 0xa041403197a14381a941904191a891a451a484a140a1a081 8 10 (-157919275764190) box17503_4_gram149 box17503_4_gram150
private theorem box17503_4_gram148_checked : box17503_4_gram148.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram142_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram148_run box17503_4_gram148_left_eq box17503_4_gram148_right_eq box17503_4_gram149_checked box17503_4_gram150_checked

def box17503_4_gram142 : Tree 11 := .split 1 0x8031 1 10 (81023708771912) box17503_4_gram143 box17503_4_gram148
private theorem box17503_4_gram142_checked : box17503_4_gram142.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram141_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram142_run box17503_4_gram142_left_eq box17503_4_gram142_right_eq box17503_4_gram143_checked box17503_4_gram148_checked

private def box17503_4_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram141_right.bind (run row17503Orientation.signs 8 0x321021a0a0414031438191a884a1a08184318031))).map Grid.toRows)
private def box17503_4_gram153_run0 : Option (Grid 11) := box17503_4_gram153_run0Rows.map Grid.ofRows
private theorem box17503_4_gram153_run0_eq : (box17503_4_gram141_right.bind (run row17503Orientation.signs 8 0x321021a0a0414031438191a884a1a08184318031)) = box17503_4_gram153_run0 := by decide +kernel

private def box17503_4_gram153_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram153_run0.bind (run row17503Orientation.signs 2 0x321021a0))).map Grid.toRows)
private def box17503_4_gram153_run8 : Option (Grid 11) := box17503_4_gram153_run8Rows.map Grid.ofRows
private theorem box17503_4_gram153_run8_eq : (box17503_4_gram153_run0.bind (run row17503Orientation.signs 2 0x321021a0)) = box17503_4_gram153_run8 := by decide +kernel

private theorem box17503_4_gram153_run : box17503_4_gram141_right.bind (run row17503Orientation.signs 10 0x321021a0a0414031438191a884a1a08184318031) = box17503_4_gram153_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x321021a0a0414031438191a884a1a08184318031 box17503_4_gram153_run0_eq (box17503_4_gram153_run8_eq)

private def box17503_4_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram153_run8 0 0 1 10 (81023708771912) false).map Grid.toRows)
private def box17503_4_gram153_left : Option (Grid 11) := box17503_4_gram153_leftRows.map Grid.ofRows
private theorem box17503_4_gram153_left_eq : splitChild? row17503Orientation.signs box17503_4_gram153_run8 0 0 1 10 (81023708771912) false = box17503_4_gram153_left := by decide +kernel

private def box17503_4_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram153_run8 0 0 1 10 (81023708771912) true).map Grid.toRows)
private def box17503_4_gram153_right : Option (Grid 11) := box17503_4_gram153_rightRows.map Grid.ofRows
private theorem box17503_4_gram153_right_eq : splitChild? row17503Orientation.signs box17503_4_gram153_run8 0 0 1 10 (81023708771912) true = box17503_4_gram153_right := by decide +kernel

private def box17503_4_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram153_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a271823121a03210729697a192a1a941a04121a0))).map Grid.toRows)
private def box17503_4_gram154_run0 : Option (Grid 11) := box17503_4_gram154_run0Rows.map Grid.ofRows
private theorem box17503_4_gram154_run0_eq : (box17503_4_gram153_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a271823121a03210729697a192a1a941a04121a0)) = box17503_4_gram154_run0 := by decide +kernel

private def box17503_4_gram154_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram154_run0.bind (run row17503Orientation.signs 6 0x21a77296a28592a1a2718231))).map Grid.toRows)
private def box17503_4_gram154_run8 : Option (Grid 11) := box17503_4_gram154_run8Rows.map Grid.ofRows
private theorem box17503_4_gram154_run8_eq : (box17503_4_gram154_run0.bind (run row17503Orientation.signs 6 0x21a77296a28592a1a2718231)) = box17503_4_gram154_run8 := by decide +kernel

private theorem box17503_4_gram154_run : box17503_4_gram153_left.bind (run row17503Orientation.signs 14 0x21a77296a28592a1a271823121a03210729697a192a1a941a04121a0) = box17503_4_gram154_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x21a77296a28592a1a271823121a03210729697a192a1a941a04121a0 box17503_4_gram154_run0_eq (box17503_4_gram154_run8_eq)

def box17503_4_gram154 : Tree 11 := .close 14 0x21a77296a28592a1a271823121a03210729697a192a1a941a04121a0
private theorem box17503_4_gram154_checked : box17503_4_gram154.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram153_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram154_run (by decide +kernel)

private def box17503_4_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram153_right.bind (run row17503Orientation.signs 8 0x832132802130321032a821a7729682a5a28597a192a1a941823121a0a310a21091a891a4a081))).map Grid.toRows)
private def box17503_4_gram155_run0 : Option (Grid 11) := box17503_4_gram155_run0Rows.map Grid.ofRows
private theorem box17503_4_gram155_run0_eq : (box17503_4_gram153_right.bind (run row17503Orientation.signs 8 0x832132802130321032a821a7729682a5a28597a192a1a941823121a0a310a21091a891a4a081)) = box17503_4_gram155_run0 := by decide +kernel

private def box17503_4_gram155_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram155_run0.bind (run row17503Orientation.signs 8 0x832132802130321032a821a7729682a5a28597a192a1))).map Grid.toRows)
private def box17503_4_gram155_run8 : Option (Grid 11) := box17503_4_gram155_run8Rows.map Grid.ofRows
private theorem box17503_4_gram155_run8_eq : (box17503_4_gram155_run0.bind (run row17503Orientation.signs 8 0x832132802130321032a821a7729682a5a28597a192a1)) = box17503_4_gram155_run8 := by decide +kernel

private def box17503_4_gram155_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram155_run8.bind (run row17503Orientation.signs 3 0x832132802130))).map Grid.toRows)
private def box17503_4_gram155_run16 : Option (Grid 11) := box17503_4_gram155_run16Rows.map Grid.ofRows
private theorem box17503_4_gram155_run16_eq : (box17503_4_gram155_run8.bind (run row17503Orientation.signs 3 0x832132802130)) = box17503_4_gram155_run16 := by decide +kernel

private theorem box17503_4_gram155_run : box17503_4_gram153_right.bind (run row17503Orientation.signs 19 0x832132802130321032a821a7729682a5a28597a192a1a941823121a0a310a21091a891a4a081) = box17503_4_gram155_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x832132802130321032a821a7729682a5a28597a192a1a941823121a0a310a21091a891a4a081 box17503_4_gram155_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x832132802130321032a821a7729682a5a28597a192a1 box17503_4_gram155_run8_eq (box17503_4_gram155_run16_eq))

def box17503_4_gram155 : Tree 11 := .close 19 0x832132802130321032a821a7729682a5a28597a192a1a941823121a0a310a21091a891a4a081
private theorem box17503_4_gram155_checked : box17503_4_gram155.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram153_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram155_run (by decide +kernel)

def box17503_4_gram153 : Tree 11 := .split 10 0x321021a0a0414031438191a884a1a08184318031 1 10 (81023708771912) box17503_4_gram154 box17503_4_gram155
private theorem box17503_4_gram153_checked : box17503_4_gram153.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram141_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram153_run box17503_4_gram153_left_eq box17503_4_gram153_right_eq box17503_4_gram154_checked box17503_4_gram155_checked

def box17503_4_gram141 : Tree 11 := .split 0 0x0 1 8 (171556306646228) box17503_4_gram142 box17503_4_gram153
private theorem box17503_4_gram141_checked : box17503_4_gram141.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram137_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram141_run box17503_4_gram141_left_eq box17503_4_gram141_right_eq box17503_4_gram142_checked box17503_4_gram153_checked

def box17503_4_gram137 : Tree 11 := .split 0 0x0 8 10 (-170735203596236) box17503_4_gram138 box17503_4_gram141
private theorem box17503_4_gram137_checked : box17503_4_gram137.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram117_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram137_run box17503_4_gram137_left_eq box17503_4_gram137_right_eq box17503_4_gram138_checked box17503_4_gram141_checked

def box17503_4_gram117 : Tree 11 := .split 1 0x8431 1 10 (68207780939866) box17503_4_gram118 box17503_4_gram137
theorem box17503_4_gram117_checked : box17503_4_gram117.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram81_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram117_run box17503_4_gram117_left_eq box17503_4_gram117_right_eq box17503_4_gram118_checked box17503_4_gram137_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
