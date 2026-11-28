module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

/-! # Gram checks for row 36647 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_10_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram124_left.bind (run row36647Orientation.signs 3 0x619491549564))).map Grid.toRows)
private def box36647_10_gram125_run0 : Option (Grid 11) := box36647_10_gram125_run0Rows.map Grid.ofRows
private theorem box36647_10_gram125_run0_eq : (box36647_10_gram124_left.bind (run row36647Orientation.signs 3 0x619491549564)) = box36647_10_gram125_run0 := by decide +kernel

private theorem box36647_10_gram125_run : box36647_10_gram124_left.bind (run row36647Orientation.signs 3 0x619491549564) = box36647_10_gram125_run0 :=
  box36647_10_gram125_run0_eq

private def box36647_10_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram125_run0 0 0 5 6 (73693011649733) false).map Grid.toRows)
private def box36647_10_gram125_left : Option (Grid 11) := box36647_10_gram125_leftRows.map Grid.ofRows
private theorem box36647_10_gram125_left_eq : splitChild? row36647Orientation.signs box36647_10_gram125_run0 0 0 5 6 (73693011649733) false = box36647_10_gram125_left := by decide +kernel

private def box36647_10_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram125_run0 0 0 5 6 (73693011649733) true).map Grid.toRows)
private def box36647_10_gram125_right : Option (Grid 11) := box36647_10_gram125_rightRows.map Grid.ofRows
private theorem box36647_10_gram125_right_eq : splitChild? row36647Orientation.signs box36647_10_gram125_run0 0 0 5 6 (73693011649733) true = box36647_10_gram125_right := by decide +kernel

private def box36647_10_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram125_left.bind (run row36647Orientation.signs 4 0x61949154a2659564))).map Grid.toRows)
private def box36647_10_gram126_run0 : Option (Grid 11) := box36647_10_gram126_run0Rows.map Grid.ofRows
private theorem box36647_10_gram126_run0_eq : (box36647_10_gram125_left.bind (run row36647Orientation.signs 4 0x61949154a2659564)) = box36647_10_gram126_run0 := by decide +kernel

private theorem box36647_10_gram126_run : box36647_10_gram125_left.bind (run row36647Orientation.signs 4 0x61949154a2659564) = box36647_10_gram126_run0 :=
  box36647_10_gram126_run0_eq

private def box36647_10_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram126_run0 0 0 4 6 (-173895602054987) false).map Grid.toRows)
private def box36647_10_gram126_left : Option (Grid 11) := box36647_10_gram126_leftRows.map Grid.ofRows
private theorem box36647_10_gram126_left_eq : splitChild? row36647Orientation.signs box36647_10_gram126_run0 0 0 4 6 (-173895602054987) false = box36647_10_gram126_left := by decide +kernel

private def box36647_10_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram126_run0 0 0 4 6 (-173895602054987) true).map Grid.toRows)
private def box36647_10_gram126_right : Option (Grid 11) := box36647_10_gram126_rightRows.map Grid.ofRows
private theorem box36647_10_gram126_right_eq : splitChild? row36647Orientation.signs box36647_10_gram126_run0 0 0 4 6 (-173895602054987) true = box36647_10_gram126_right := by decide +kernel

private def box36647_10_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram126_left.bind (run row36647Orientation.signs 8 0x321031202165615221a6a49686946154))).map Grid.toRows)
private def box36647_10_gram127_run0 : Option (Grid 11) := box36647_10_gram127_run0Rows.map Grid.ofRows
private theorem box36647_10_gram127_run0_eq : (box36647_10_gram126_left.bind (run row36647Orientation.signs 8 0x321031202165615221a6a49686946154)) = box36647_10_gram127_run0 := by decide +kernel

private theorem box36647_10_gram127_run : box36647_10_gram126_left.bind (run row36647Orientation.signs 8 0x321031202165615221a6a49686946154) = box36647_10_gram127_run0 :=
  box36647_10_gram127_run0_eq

private def box36647_10_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram127_run0 0 0 4 5 (61167687849076) false).map Grid.toRows)
private def box36647_10_gram127_left : Option (Grid 11) := box36647_10_gram127_leftRows.map Grid.ofRows
private theorem box36647_10_gram127_left_eq : splitChild? row36647Orientation.signs box36647_10_gram127_run0 0 0 4 5 (61167687849076) false = box36647_10_gram127_left := by decide +kernel

private def box36647_10_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram127_run0 0 0 4 5 (61167687849076) true).map Grid.toRows)
private def box36647_10_gram127_right : Option (Grid 11) := box36647_10_gram127_rightRows.map Grid.ofRows
private theorem box36647_10_gram127_right_eq : splitChild? row36647Orientation.signs box36647_10_gram127_run0 0 0 4 5 (61167687849076) true = box36647_10_gram127_right := by decide +kernel

private def box36647_10_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram127_left.bind (run row36647Orientation.signs 2 0x42654251))).map Grid.toRows)
private def box36647_10_gram128_run0 : Option (Grid 11) := box36647_10_gram128_run0Rows.map Grid.ofRows
private theorem box36647_10_gram128_run0_eq : (box36647_10_gram127_left.bind (run row36647Orientation.signs 2 0x42654251)) = box36647_10_gram128_run0 := by decide +kernel

private theorem box36647_10_gram128_run : box36647_10_gram127_left.bind (run row36647Orientation.signs 2 0x42654251) = box36647_10_gram128_run0 :=
  box36647_10_gram128_run0_eq

private def box36647_10_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram128_run0 0 0 4 6 (-186420925855644) false).map Grid.toRows)
private def box36647_10_gram128_left : Option (Grid 11) := box36647_10_gram128_leftRows.map Grid.ofRows
private theorem box36647_10_gram128_left_eq : splitChild? row36647Orientation.signs box36647_10_gram128_run0 0 0 4 6 (-186420925855644) false = box36647_10_gram128_left := by decide +kernel

private def box36647_10_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram128_run0 0 0 4 6 (-186420925855644) true).map Grid.toRows)
private def box36647_10_gram128_right : Option (Grid 11) := box36647_10_gram128_rightRows.map Grid.ofRows
private theorem box36647_10_gram128_right_eq : splitChild? row36647Orientation.signs box36647_10_gram128_run0 0 0 4 6 (-186420925855644) true = box36647_10_gram128_right := by decide +kernel

private def box36647_10_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram128_left.bind (run row36647Orientation.signs 8 0x7254749286a4856492547495a46586949564))).map Grid.toRows)
private def box36647_10_gram129_run0 : Option (Grid 11) := box36647_10_gram129_run0Rows.map Grid.ofRows
private theorem box36647_10_gram129_run0_eq : (box36647_10_gram128_left.bind (run row36647Orientation.signs 8 0x7254749286a4856492547495a46586949564)) = box36647_10_gram129_run0 := by decide +kernel

private def box36647_10_gram129_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram129_run0.bind (run row36647Orientation.signs 1 0x7254))).map Grid.toRows)
private def box36647_10_gram129_run8 : Option (Grid 11) := box36647_10_gram129_run8Rows.map Grid.ofRows
private theorem box36647_10_gram129_run8_eq : (box36647_10_gram129_run0.bind (run row36647Orientation.signs 1 0x7254)) = box36647_10_gram129_run8 := by decide +kernel

private theorem box36647_10_gram129_run : box36647_10_gram128_left.bind (run row36647Orientation.signs 9 0x7254749286a4856492547495a46586949564) = box36647_10_gram129_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x7254749286a4856492547495a46586949564 box36647_10_gram129_run0_eq (box36647_10_gram129_run8_eq)

private def box36647_10_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram129_run8 0 0 5 6 (61167687849076) false).map Grid.toRows)
private def box36647_10_gram129_left : Option (Grid 11) := box36647_10_gram129_leftRows.map Grid.ofRows
private theorem box36647_10_gram129_left_eq : splitChild? row36647Orientation.signs box36647_10_gram129_run8 0 0 5 6 (61167687849076) false = box36647_10_gram129_left := by decide +kernel

private def box36647_10_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram129_run8 0 0 5 6 (61167687849076) true).map Grid.toRows)
private def box36647_10_gram129_right : Option (Grid 11) := box36647_10_gram129_rightRows.map Grid.ofRows
private theorem box36647_10_gram129_right_eq : splitChild? row36647Orientation.signs box36647_10_gram129_run8 0 0 5 6 (61167687849076) true = box36647_10_gram129_right := by decide +kernel

private def box36647_10_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram129_left.bind (run row36647Orientation.signs 8 0x72107254708387428041702181547154749285a682a681a686a49254725440515021a465a26542652165956485646154))).map Grid.toRows)
private def box36647_10_gram130_run0 : Option (Grid 11) := box36647_10_gram130_run0Rows.map Grid.ofRows
private theorem box36647_10_gram130_run0_eq : (box36647_10_gram129_left.bind (run row36647Orientation.signs 8 0x72107254708387428041702181547154749285a682a681a686a49254725440515021a465a26542652165956485646154)) = box36647_10_gram130_run0 := by decide +kernel

private def box36647_10_gram130_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram130_run0.bind (run row36647Orientation.signs 8 0x72107254708387428041702181547154749285a682a681a686a4925472544051))).map Grid.toRows)
private def box36647_10_gram130_run8 : Option (Grid 11) := box36647_10_gram130_run8Rows.map Grid.ofRows
private theorem box36647_10_gram130_run8_eq : (box36647_10_gram130_run0.bind (run row36647Orientation.signs 8 0x72107254708387428041702181547154749285a682a681a686a4925472544051)) = box36647_10_gram130_run8 := by decide +kernel

private def box36647_10_gram130_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram130_run8.bind (run row36647Orientation.signs 8 0x72107254708387428041702181547154))).map Grid.toRows)
private def box36647_10_gram130_run16 : Option (Grid 11) := box36647_10_gram130_run16Rows.map Grid.ofRows
private theorem box36647_10_gram130_run16_eq : (box36647_10_gram130_run8.bind (run row36647Orientation.signs 8 0x72107254708387428041702181547154)) = box36647_10_gram130_run16 := by decide +kernel

private theorem box36647_10_gram130_run : box36647_10_gram129_left.bind (run row36647Orientation.signs 24 0x72107254708387428041702181547154749285a682a681a686a49254725440515021a465a26542652165956485646154) = box36647_10_gram130_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x72107254708387428041702181547154749285a682a681a686a49254725440515021a465a26542652165956485646154 box36647_10_gram130_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x72107254708387428041702181547154749285a682a681a686a4925472544051 box36647_10_gram130_run8_eq (box36647_10_gram130_run16_eq))

def box36647_10_gram130 : Tree 11 := .close 24 0x72107254708387428041702181547154749285a682a681a686a49254725440515021a465a26542652165956485646154
private theorem box36647_10_gram130_checked : box36647_10_gram130.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram129_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram130_run (by decide +kernel)

private def box36647_10_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram129_right.bind (run row36647Orientation.signs 8 0x706576945084708380737492807260724072874276517451405180417021712082a6865476547254815471547083749287425061804185a682a686a4925472548154749260524051502185a681a6a465a265426521657254615474926152))).map Grid.toRows)
private def box36647_10_gram131_run0 : Option (Grid 11) := box36647_10_gram131_run0Rows.map Grid.ofRows
private theorem box36647_10_gram131_run0_eq : (box36647_10_gram129_right.bind (run row36647Orientation.signs 8 0x706576945084708380737492807260724072874276517451405180417021712082a6865476547254815471547083749287425061804185a682a686a4925472548154749260524051502185a681a6a465a265426521657254615474926152)) = box36647_10_gram131_run0 := by decide +kernel

private def box36647_10_gram131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram131_run0.bind (run row36647Orientation.signs 8 0x706576945084708380737492807260724072874276517451405180417021712082a6865476547254815471547083749287425061804185a682a686a4925472548154749260524051502185a681a6))).map Grid.toRows)
private def box36647_10_gram131_run8 : Option (Grid 11) := box36647_10_gram131_run8Rows.map Grid.ofRows
private theorem box36647_10_gram131_run8_eq : (box36647_10_gram131_run0.bind (run row36647Orientation.signs 8 0x706576945084708380737492807260724072874276517451405180417021712082a6865476547254815471547083749287425061804185a682a686a4925472548154749260524051502185a681a6)) = box36647_10_gram131_run8 := by decide +kernel

private def box36647_10_gram131_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram131_run8.bind (run row36647Orientation.signs 8 0x706576945084708380737492807260724072874276517451405180417021712082a6865476547254815471547083749287425061804185a682a686a49254))).map Grid.toRows)
private def box36647_10_gram131_run16 : Option (Grid 11) := box36647_10_gram131_run16Rows.map Grid.ofRows
private theorem box36647_10_gram131_run16_eq : (box36647_10_gram131_run8.bind (run row36647Orientation.signs 8 0x706576945084708380737492807260724072874276517451405180417021712082a6865476547254815471547083749287425061804185a682a686a49254)) = box36647_10_gram131_run16 := by decide +kernel

private def box36647_10_gram131_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram131_run16.bind (run row36647Orientation.signs 8 0x706576945084708380737492807260724072874276517451405180417021712082a6865476547254815471547083))).map Grid.toRows)
private def box36647_10_gram131_run24 : Option (Grid 11) := box36647_10_gram131_run24Rows.map Grid.ofRows
private theorem box36647_10_gram131_run24_eq : (box36647_10_gram131_run16.bind (run row36647Orientation.signs 8 0x706576945084708380737492807260724072874276517451405180417021712082a6865476547254815471547083)) = box36647_10_gram131_run24 := by decide +kernel

private def box36647_10_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram131_run24.bind (run row36647Orientation.signs 8 0x706576945084708380737492807260724072874276517451405180417021))).map Grid.toRows)
private def box36647_10_gram131_run32 : Option (Grid 11) := box36647_10_gram131_run32Rows.map Grid.ofRows
private theorem box36647_10_gram131_run32_eq : (box36647_10_gram131_run24.bind (run row36647Orientation.signs 8 0x706576945084708380737492807260724072874276517451405180417021)) = box36647_10_gram131_run32 := by decide +kernel

private def box36647_10_gram131_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram131_run32.bind (run row36647Orientation.signs 7 0x7065769450847083807374928072))).map Grid.toRows)
private def box36647_10_gram131_run40 : Option (Grid 11) := box36647_10_gram131_run40Rows.map Grid.ofRows
private theorem box36647_10_gram131_run40_eq : (box36647_10_gram131_run32.bind (run row36647Orientation.signs 7 0x7065769450847083807374928072)) = box36647_10_gram131_run40 := by decide +kernel

private theorem box36647_10_gram131_run : box36647_10_gram129_right.bind (run row36647Orientation.signs 47 0x706576945084708380737492807260724072874276517451405180417021712082a6865476547254815471547083749287425061804185a682a686a4925472548154749260524051502185a681a6a465a265426521657254615474926152) = box36647_10_gram131_run40 :=
  run_from_eq row36647Orientation.signs 8 39 0x706576945084708380737492807260724072874276517451405180417021712082a6865476547254815471547083749287425061804185a682a686a4925472548154749260524051502185a681a6a465a265426521657254615474926152 box36647_10_gram131_run0_eq (run_from_eq row36647Orientation.signs 8 31 0x706576945084708380737492807260724072874276517451405180417021712082a6865476547254815471547083749287425061804185a682a686a4925472548154749260524051502185a681a6 box36647_10_gram131_run8_eq (run_from_eq row36647Orientation.signs 8 23 0x706576945084708380737492807260724072874276517451405180417021712082a6865476547254815471547083749287425061804185a682a686a49254 box36647_10_gram131_run16_eq (run_from_eq row36647Orientation.signs 8 15 0x706576945084708380737492807260724072874276517451405180417021712082a6865476547254815471547083 box36647_10_gram131_run24_eq (run_from_eq row36647Orientation.signs 8 7 0x706576945084708380737492807260724072874276517451405180417021 box36647_10_gram131_run32_eq (box36647_10_gram131_run40_eq)))))

def box36647_10_gram131 : Tree 11 := .close 47 0x706576945084708380737492807260724072874276517451405180417021712082a6865476547254815471547083749287425061804185a682a686a4925472548154749260524051502185a681a6a465a265426521657254615474926152
private theorem box36647_10_gram131_checked : box36647_10_gram131.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram129_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram131_run (by decide +kernel)

def box36647_10_gram129 : Tree 11 := .split 9 0x7254749286a4856492547495a46586949564 5 6 (61167687849076) box36647_10_gram130 box36647_10_gram131
private theorem box36647_10_gram129_checked : box36647_10_gram129.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram128_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram129_run box36647_10_gram129_left_eq box36647_10_gram129_right_eq box36647_10_gram130_checked box36647_10_gram131_checked

private def box36647_10_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram128_right.bind (run row36647Orientation.signs 8 0x3210328431844372321082a981a686a43184a9649864725482734372327081a6a47574928742a75170217254715474927254749282a686a4925472547495a4654265216595646154))).map Grid.toRows)
private def box36647_10_gram132_run0 : Option (Grid 11) := box36647_10_gram132_run0Rows.map Grid.ofRows
private theorem box36647_10_gram132_run0_eq : (box36647_10_gram128_right.bind (run row36647Orientation.signs 8 0x3210328431844372321082a981a686a43184a9649864725482734372327081a6a47574928742a75170217254715474927254749282a686a4925472547495a4654265216595646154)) = box36647_10_gram132_run0 := by decide +kernel

private def box36647_10_gram132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram132_run0.bind (run row36647Orientation.signs 8 0x3210328431844372321082a981a686a43184a9649864725482734372327081a6a47574928742a75170217254715474927254749282a686a4))).map Grid.toRows)
private def box36647_10_gram132_run8 : Option (Grid 11) := box36647_10_gram132_run8Rows.map Grid.ofRows
private theorem box36647_10_gram132_run8_eq : (box36647_10_gram132_run0.bind (run row36647Orientation.signs 8 0x3210328431844372321082a981a686a43184a9649864725482734372327081a6a47574928742a75170217254715474927254749282a686a4)) = box36647_10_gram132_run8 := by decide +kernel

private def box36647_10_gram132_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram132_run8.bind (run row36647Orientation.signs 8 0x3210328431844372321082a981a686a43184a9649864725482734372327081a6a47574928742a751))).map Grid.toRows)
private def box36647_10_gram132_run16 : Option (Grid 11) := box36647_10_gram132_run16Rows.map Grid.ofRows
private theorem box36647_10_gram132_run16_eq : (box36647_10_gram132_run8.bind (run row36647Orientation.signs 8 0x3210328431844372321082a981a686a43184a9649864725482734372327081a6a47574928742a751)) = box36647_10_gram132_run16 := by decide +kernel

private def box36647_10_gram132_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram132_run16.bind (run row36647Orientation.signs 8 0x3210328431844372321082a981a686a43184a96498647254))).map Grid.toRows)
private def box36647_10_gram132_run24 : Option (Grid 11) := box36647_10_gram132_run24Rows.map Grid.ofRows
private theorem box36647_10_gram132_run24_eq : (box36647_10_gram132_run16.bind (run row36647Orientation.signs 8 0x3210328431844372321082a981a686a43184a96498647254)) = box36647_10_gram132_run24 := by decide +kernel

private def box36647_10_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram132_run24.bind (run row36647Orientation.signs 4 0x3210328431844372))).map Grid.toRows)
private def box36647_10_gram132_run32 : Option (Grid 11) := box36647_10_gram132_run32Rows.map Grid.ofRows
private theorem box36647_10_gram132_run32_eq : (box36647_10_gram132_run24.bind (run row36647Orientation.signs 4 0x3210328431844372)) = box36647_10_gram132_run32 := by decide +kernel

private theorem box36647_10_gram132_run : box36647_10_gram128_right.bind (run row36647Orientation.signs 36 0x3210328431844372321082a981a686a43184a9649864725482734372327081a6a47574928742a75170217254715474927254749282a686a4925472547495a4654265216595646154) = box36647_10_gram132_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x3210328431844372321082a981a686a43184a9649864725482734372327081a6a47574928742a75170217254715474927254749282a686a4925472547495a4654265216595646154 box36647_10_gram132_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x3210328431844372321082a981a686a43184a9649864725482734372327081a6a47574928742a75170217254715474927254749282a686a4 box36647_10_gram132_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x3210328431844372321082a981a686a43184a9649864725482734372327081a6a47574928742a751 box36647_10_gram132_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x3210328431844372321082a981a686a43184a96498647254 box36647_10_gram132_run24_eq (box36647_10_gram132_run32_eq))))

def box36647_10_gram132 : Tree 11 := .close 36 0x3210328431844372321082a981a686a43184a9649864725482734372327081a6a47574928742a75170217254715474927254749282a686a4925472547495a4654265216595646154
private theorem box36647_10_gram132_checked : box36647_10_gram132.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram128_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram132_run (by decide +kernel)

def box36647_10_gram128 : Tree 11 := .split 2 0x42654251 4 6 (-186420925855644) box36647_10_gram129 box36647_10_gram132
private theorem box36647_10_gram128_checked : box36647_10_gram128.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram127_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram128_run box36647_10_gram128_left_eq box36647_10_gram128_right_eq box36647_10_gram129_checked box36647_10_gram132_checked

private def box36647_10_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram127_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_10_gram133_run0 : Option (Grid 11) := box36647_10_gram133_run0Rows.map Grid.ofRows
private theorem box36647_10_gram133_run0_eq : (box36647_10_gram127_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_10_gram133_run0 := by decide +kernel

private theorem box36647_10_gram133_run : box36647_10_gram127_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_10_gram133_run0 :=
  box36647_10_gram133_run0_eq

private def box36647_10_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram133_run0 0 0 4 6 (-186420925855644) false).map Grid.toRows)
private def box36647_10_gram133_left : Option (Grid 11) := box36647_10_gram133_leftRows.map Grid.ofRows
private theorem box36647_10_gram133_left_eq : splitChild? row36647Orientation.signs box36647_10_gram133_run0 0 0 4 6 (-186420925855644) false = box36647_10_gram133_left := by decide +kernel

private def box36647_10_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram133_run0 0 0 4 6 (-186420925855644) true).map Grid.toRows)
private def box36647_10_gram133_right : Option (Grid 11) := box36647_10_gram133_rightRows.map Grid.ofRows
private theorem box36647_10_gram133_right_eq : splitChild? row36647Orientation.signs box36647_10_gram133_run0 0 0 4 6 (-186420925855644) true = box36647_10_gram133_right := by decide +kernel

private def box36647_10_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram133_left.bind (run row36647Orientation.signs 3 0x749586949564))).map Grid.toRows)
private def box36647_10_gram134_run0 : Option (Grid 11) := box36647_10_gram134_run0Rows.map Grid.ofRows
private theorem box36647_10_gram134_run0_eq : (box36647_10_gram133_left.bind (run row36647Orientation.signs 3 0x749586949564)) = box36647_10_gram134_run0 := by decide +kernel

private theorem box36647_10_gram134_run : box36647_10_gram133_left.bind (run row36647Orientation.signs 3 0x749586949564) = box36647_10_gram134_run0 :=
  box36647_10_gram134_run0_eq

private def box36647_10_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram134_run0 0 0 5 6 (61167687849076) false).map Grid.toRows)
private def box36647_10_gram134_left : Option (Grid 11) := box36647_10_gram134_leftRows.map Grid.ofRows
private theorem box36647_10_gram134_left_eq : splitChild? row36647Orientation.signs box36647_10_gram134_run0 0 0 5 6 (61167687849076) false = box36647_10_gram134_left := by decide +kernel

private def box36647_10_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram134_run0 0 0 5 6 (61167687849076) true).map Grid.toRows)
private def box36647_10_gram134_right : Option (Grid 11) := box36647_10_gram134_rightRows.map Grid.ofRows
private theorem box36647_10_gram134_right_eq : splitChild? row36647Orientation.signs box36647_10_gram134_run0 0 0 5 6 (61167687849076) true = box36647_10_gram134_right := by decide +kernel

private def box36647_10_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram134_left.bind (run row36647Orientation.signs 8 0x7210715470837492874282a980a998647254749290a1904186a4a9649254725491547492a0626052504240515021a465a26592654265a165216595646154))).map Grid.toRows)
private def box36647_10_gram135_run0 : Option (Grid 11) := box36647_10_gram135_run0Rows.map Grid.ofRows
private theorem box36647_10_gram135_run0_eq : (box36647_10_gram134_left.bind (run row36647Orientation.signs 8 0x7210715470837492874282a980a998647254749290a1904186a4a9649254725491547492a0626052504240515021a465a26592654265a165216595646154)) = box36647_10_gram135_run0 := by decide +kernel

private def box36647_10_gram135_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram135_run0.bind (run row36647Orientation.signs 8 0x7210715470837492874282a980a998647254749290a1904186a4a9649254725491547492a0626052504240515021))).map Grid.toRows)
private def box36647_10_gram135_run8 : Option (Grid 11) := box36647_10_gram135_run8Rows.map Grid.ofRows
private theorem box36647_10_gram135_run8_eq : (box36647_10_gram135_run0.bind (run row36647Orientation.signs 8 0x7210715470837492874282a980a998647254749290a1904186a4a9649254725491547492a0626052504240515021)) = box36647_10_gram135_run8 := by decide +kernel

private def box36647_10_gram135_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram135_run8.bind (run row36647Orientation.signs 8 0x7210715470837492874282a980a998647254749290a1904186a4a9649254))).map Grid.toRows)
private def box36647_10_gram135_run16 : Option (Grid 11) := box36647_10_gram135_run16Rows.map Grid.ofRows
private theorem box36647_10_gram135_run16_eq : (box36647_10_gram135_run8.bind (run row36647Orientation.signs 8 0x7210715470837492874282a980a998647254749290a1904186a4a9649254)) = box36647_10_gram135_run16 := by decide +kernel

private def box36647_10_gram135_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram135_run16.bind (run row36647Orientation.signs 7 0x7210715470837492874282a980a9))).map Grid.toRows)
private def box36647_10_gram135_run24 : Option (Grid 11) := box36647_10_gram135_run24Rows.map Grid.ofRows
private theorem box36647_10_gram135_run24_eq : (box36647_10_gram135_run16.bind (run row36647Orientation.signs 7 0x7210715470837492874282a980a9)) = box36647_10_gram135_run24 := by decide +kernel

private theorem box36647_10_gram135_run : box36647_10_gram134_left.bind (run row36647Orientation.signs 31 0x7210715470837492874282a980a998647254749290a1904186a4a9649254725491547492a0626052504240515021a465a26592654265a165216595646154) = box36647_10_gram135_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x7210715470837492874282a980a998647254749290a1904186a4a9649254725491547492a0626052504240515021a465a26592654265a165216595646154 box36647_10_gram135_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x7210715470837492874282a980a998647254749290a1904186a4a9649254725491547492a0626052504240515021 box36647_10_gram135_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x7210715470837492874282a980a998647254749290a1904186a4a9649254 box36647_10_gram135_run16_eq (box36647_10_gram135_run24_eq)))

def box36647_10_gram135 : Tree 11 := .close 31 0x7210715470837492874282a980a998647254749290a1904186a4a9649254725491547492a0626052504240515021a465a26592654265a165216595646154
private theorem box36647_10_gram135_checked : box36647_10_gram135.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram134_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram135_run (by decide +kernel)

private def box36647_10_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram134_right.bind (run row36647Orientation.signs 8 0x9574749274517120725470837492874272547492804182a681a686a492547254405150217495a465a2654265a1652165956461546152))).map Grid.toRows)
private def box36647_10_gram136_run0 : Option (Grid 11) := box36647_10_gram136_run0Rows.map Grid.ofRows
private theorem box36647_10_gram136_run0_eq : (box36647_10_gram134_right.bind (run row36647Orientation.signs 8 0x9574749274517120725470837492874272547492804182a681a686a492547254405150217495a465a2654265a1652165956461546152)) = box36647_10_gram136_run0 := by decide +kernel

private def box36647_10_gram136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram136_run0.bind (run row36647Orientation.signs 8 0x9574749274517120725470837492874272547492804182a681a686a492547254405150217495))).map Grid.toRows)
private def box36647_10_gram136_run8 : Option (Grid 11) := box36647_10_gram136_run8Rows.map Grid.ofRows
private theorem box36647_10_gram136_run8_eq : (box36647_10_gram136_run0.bind (run row36647Orientation.signs 8 0x9574749274517120725470837492874272547492804182a681a686a492547254405150217495)) = box36647_10_gram136_run8 := by decide +kernel

private def box36647_10_gram136_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram136_run8.bind (run row36647Orientation.signs 8 0x95747492745171207254708374928742725474928041))).map Grid.toRows)
private def box36647_10_gram136_run16 : Option (Grid 11) := box36647_10_gram136_run16Rows.map Grid.ofRows
private theorem box36647_10_gram136_run16_eq : (box36647_10_gram136_run8.bind (run row36647Orientation.signs 8 0x95747492745171207254708374928742725474928041)) = box36647_10_gram136_run16 := by decide +kernel

private def box36647_10_gram136_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram136_run16.bind (run row36647Orientation.signs 3 0x957474927451))).map Grid.toRows)
private def box36647_10_gram136_run24 : Option (Grid 11) := box36647_10_gram136_run24Rows.map Grid.ofRows
private theorem box36647_10_gram136_run24_eq : (box36647_10_gram136_run16.bind (run row36647Orientation.signs 3 0x957474927451)) = box36647_10_gram136_run24 := by decide +kernel

private theorem box36647_10_gram136_run : box36647_10_gram134_right.bind (run row36647Orientation.signs 27 0x9574749274517120725470837492874272547492804182a681a686a492547254405150217495a465a2654265a1652165956461546152) = box36647_10_gram136_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x9574749274517120725470837492874272547492804182a681a686a492547254405150217495a465a2654265a1652165956461546152 box36647_10_gram136_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x9574749274517120725470837492874272547492804182a681a686a492547254405150217495 box36647_10_gram136_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x95747492745171207254708374928742725474928041 box36647_10_gram136_run16_eq (box36647_10_gram136_run24_eq)))

def box36647_10_gram136 : Tree 11 := .close 27 0x9574749274517120725470837492874272547492804182a681a686a492547254405150217495a465a2654265a1652165956461546152
private theorem box36647_10_gram136_checked : box36647_10_gram136.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram134_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram136_run (by decide +kernel)

def box36647_10_gram134 : Tree 11 := .split 3 0x749586949564 5 6 (61167687849076) box36647_10_gram135 box36647_10_gram136
private theorem box36647_10_gram134_checked : box36647_10_gram134.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram133_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram134_run box36647_10_gram134_left_eq box36647_10_gram134_right_eq box36647_10_gram135_checked box36647_10_gram136_checked

private def box36647_10_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram133_right.bind (run row36647Orientation.signs 8 0x705470834052745180415041712040a870838073a05287425042804182a940a881a6a96498648273807387427021327082a9a47586a4a9647154827374928742a75170213270a47572547154827374928742a751702182a9986472547154749282a686a4a96492547254a0525042405150217495a4654265a165216595646154))).map Grid.toRows)
private def box36647_10_gram137_run0 : Option (Grid 11) := box36647_10_gram137_run0Rows.map Grid.ofRows
private theorem box36647_10_gram137_run0_eq : (box36647_10_gram133_right.bind (run row36647Orientation.signs 8 0x705470834052745180415041712040a870838073a05287425042804182a940a881a6a96498648273807387427021327082a9a47586a4a9647154827374928742a75170213270a47572547154827374928742a751702182a9986472547154749282a686a4a96492547254a0525042405150217495a4654265a165216595646154)) = box36647_10_gram137_run0 := by decide +kernel

private def box36647_10_gram137_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram137_run0.bind (run row36647Orientation.signs 8 0x705470834052745180415041712040a870838073a05287425042804182a940a881a6a96498648273807387427021327082a9a47586a4a9647154827374928742a75170213270a47572547154827374928742a751702182a9986472547154749282a686a4a96492547254a05250424051))).map Grid.toRows)
private def box36647_10_gram137_run8 : Option (Grid 11) := box36647_10_gram137_run8Rows.map Grid.ofRows
private theorem box36647_10_gram137_run8_eq : (box36647_10_gram137_run0.bind (run row36647Orientation.signs 8 0x705470834052745180415041712040a870838073a05287425042804182a940a881a6a96498648273807387427021327082a9a47586a4a9647154827374928742a75170213270a47572547154827374928742a751702182a9986472547154749282a686a4a96492547254a05250424051)) = box36647_10_gram137_run8 := by decide +kernel

private def box36647_10_gram137_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram137_run8.bind (run row36647Orientation.signs 8 0x705470834052745180415041712040a870838073a05287425042804182a940a881a6a96498648273807387427021327082a9a47586a4a9647154827374928742a75170213270a47572547154827374928742a751702182a99864725471547492))).map Grid.toRows)
private def box36647_10_gram137_run16 : Option (Grid 11) := box36647_10_gram137_run16Rows.map Grid.ofRows
private theorem box36647_10_gram137_run16_eq : (box36647_10_gram137_run8.bind (run row36647Orientation.signs 8 0x705470834052745180415041712040a870838073a05287425042804182a940a881a6a96498648273807387427021327082a9a47586a4a9647154827374928742a75170213270a47572547154827374928742a751702182a99864725471547492)) = box36647_10_gram137_run16 := by decide +kernel

private def box36647_10_gram137_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram137_run16.bind (run row36647Orientation.signs 8 0x705470834052745180415041712040a870838073a05287425042804182a940a881a6a96498648273807387427021327082a9a47586a4a9647154827374928742a75170213270a4757254715482737492))).map Grid.toRows)
private def box36647_10_gram137_run24 : Option (Grid 11) := box36647_10_gram137_run24Rows.map Grid.ofRows
private theorem box36647_10_gram137_run24_eq : (box36647_10_gram137_run16.bind (run row36647Orientation.signs 8 0x705470834052745180415041712040a870838073a05287425042804182a940a881a6a96498648273807387427021327082a9a47586a4a9647154827374928742a75170213270a4757254715482737492)) = box36647_10_gram137_run24 := by decide +kernel

private def box36647_10_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram137_run24.bind (run row36647Orientation.signs 8 0x705470834052745180415041712040a870838073a05287425042804182a940a881a6a96498648273807387427021327082a9a47586a4a9647154827374928742))).map Grid.toRows)
private def box36647_10_gram137_run32 : Option (Grid 11) := box36647_10_gram137_run32Rows.map Grid.ofRows
private theorem box36647_10_gram137_run32_eq : (box36647_10_gram137_run24.bind (run row36647Orientation.signs 8 0x705470834052745180415041712040a870838073a05287425042804182a940a881a6a96498648273807387427021327082a9a47586a4a9647154827374928742)) = box36647_10_gram137_run32 := by decide +kernel

private def box36647_10_gram137_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram137_run32.bind (run row36647Orientation.signs 8 0x705470834052745180415041712040a870838073a05287425042804182a940a881a6a964986482738073874270213270))).map Grid.toRows)
private def box36647_10_gram137_run40 : Option (Grid 11) := box36647_10_gram137_run40Rows.map Grid.ofRows
private theorem box36647_10_gram137_run40_eq : (box36647_10_gram137_run32.bind (run row36647Orientation.signs 8 0x705470834052745180415041712040a870838073a05287425042804182a940a881a6a964986482738073874270213270)) = box36647_10_gram137_run40 := by decide +kernel

private def box36647_10_gram137_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram137_run40.bind (run row36647Orientation.signs 8 0x705470834052745180415041712040a870838073a05287425042804182a940a8))).map Grid.toRows)
private def box36647_10_gram137_run48 : Option (Grid 11) := box36647_10_gram137_run48Rows.map Grid.ofRows
private theorem box36647_10_gram137_run48_eq : (box36647_10_gram137_run40.bind (run row36647Orientation.signs 8 0x705470834052745180415041712040a870838073a05287425042804182a940a8)) = box36647_10_gram137_run48 := by decide +kernel

private def box36647_10_gram137_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram137_run48.bind (run row36647Orientation.signs 8 0x705470834052745180415041712040a8))).map Grid.toRows)
private def box36647_10_gram137_run56 : Option (Grid 11) := box36647_10_gram137_run56Rows.map Grid.ofRows
private theorem box36647_10_gram137_run56_eq : (box36647_10_gram137_run48.bind (run row36647Orientation.signs 8 0x705470834052745180415041712040a8)) = box36647_10_gram137_run56 := by decide +kernel

private theorem box36647_10_gram137_run : box36647_10_gram133_right.bind (run row36647Orientation.signs 64 0x705470834052745180415041712040a870838073a05287425042804182a940a881a6a96498648273807387427021327082a9a47586a4a9647154827374928742a75170213270a47572547154827374928742a751702182a9986472547154749282a686a4a96492547254a0525042405150217495a4654265a165216595646154) = box36647_10_gram137_run56 :=
  run_from_eq row36647Orientation.signs 8 56 0x705470834052745180415041712040a870838073a05287425042804182a940a881a6a96498648273807387427021327082a9a47586a4a9647154827374928742a75170213270a47572547154827374928742a751702182a9986472547154749282a686a4a96492547254a0525042405150217495a4654265a165216595646154 box36647_10_gram137_run0_eq (run_from_eq row36647Orientation.signs 8 48 0x705470834052745180415041712040a870838073a05287425042804182a940a881a6a96498648273807387427021327082a9a47586a4a9647154827374928742a75170213270a47572547154827374928742a751702182a9986472547154749282a686a4a96492547254a05250424051 box36647_10_gram137_run8_eq (run_from_eq row36647Orientation.signs 8 40 0x705470834052745180415041712040a870838073a05287425042804182a940a881a6a96498648273807387427021327082a9a47586a4a9647154827374928742a75170213270a47572547154827374928742a751702182a99864725471547492 box36647_10_gram137_run16_eq (run_from_eq row36647Orientation.signs 8 32 0x705470834052745180415041712040a870838073a05287425042804182a940a881a6a96498648273807387427021327082a9a47586a4a9647154827374928742a75170213270a4757254715482737492 box36647_10_gram137_run24_eq (run_from_eq row36647Orientation.signs 8 24 0x705470834052745180415041712040a870838073a05287425042804182a940a881a6a96498648273807387427021327082a9a47586a4a9647154827374928742 box36647_10_gram137_run32_eq (run_from_eq row36647Orientation.signs 8 16 0x705470834052745180415041712040a870838073a05287425042804182a940a881a6a964986482738073874270213270 box36647_10_gram137_run40_eq (run_from_eq row36647Orientation.signs 8 8 0x705470834052745180415041712040a870838073a05287425042804182a940a8 box36647_10_gram137_run48_eq (box36647_10_gram137_run56_eq)))))))

def box36647_10_gram137 : Tree 11 := .close 64 0x705470834052745180415041712040a870838073a05287425042804182a940a881a6a96498648273807387427021327082a9a47586a4a9647154827374928742a75170213270a47572547154827374928742a751702182a9986472547154749282a686a4a96492547254a0525042405150217495a4654265a165216595646154
private theorem box36647_10_gram137_checked : box36647_10_gram137.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram133_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram137_run (by decide +kernel)

def box36647_10_gram133 : Tree 11 := .split 1 0x4251 4 6 (-186420925855644) box36647_10_gram134 box36647_10_gram137
private theorem box36647_10_gram133_checked : box36647_10_gram133.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram127_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram133_run box36647_10_gram133_left_eq box36647_10_gram133_right_eq box36647_10_gram134_checked box36647_10_gram137_checked

def box36647_10_gram127 : Tree 11 := .split 8 0x321031202165615221a6a49686946154 4 5 (61167687849076) box36647_10_gram128 box36647_10_gram133
private theorem box36647_10_gram127_checked : box36647_10_gram127.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram126_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram127_run box36647_10_gram127_left_eq box36647_10_gram127_right_eq box36647_10_gram128_checked box36647_10_gram133_checked

private def box36647_10_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram126_right.bind (run row36647Orientation.signs 5 0x426542a621a695646154))).map Grid.toRows)
private def box36647_10_gram138_run0 : Option (Grid 11) := box36647_10_gram138_run0Rows.map Grid.ofRows
private theorem box36647_10_gram138_run0_eq : (box36647_10_gram126_right.bind (run row36647Orientation.signs 5 0x426542a621a695646154)) = box36647_10_gram138_run0 := by decide +kernel

private theorem box36647_10_gram138_run : box36647_10_gram126_right.bind (run row36647Orientation.signs 5 0x426542a621a695646154) = box36647_10_gram138_run0 :=
  box36647_10_gram138_run0_eq

private def box36647_10_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram138_run0 0 0 4 5 (61167687849076) false).map Grid.toRows)
private def box36647_10_gram138_left : Option (Grid 11) := box36647_10_gram138_leftRows.map Grid.ofRows
private theorem box36647_10_gram138_left_eq : splitChild? row36647Orientation.signs box36647_10_gram138_run0 0 0 4 5 (61167687849076) false = box36647_10_gram138_left := by decide +kernel

private def box36647_10_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram138_run0 0 0 4 5 (61167687849076) true).map Grid.toRows)
private def box36647_10_gram138_right : Option (Grid 11) := box36647_10_gram138_rightRows.map Grid.ofRows
private theorem box36647_10_gram138_right_eq : splitChild? row36647Orientation.signs box36647_10_gram138_run0 0 0 4 5 (61167687849076) true = box36647_10_gram138_right := by decide +kernel

private def box36647_10_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram138_left.bind (run row36647Orientation.signs 8 0x40755074705470838792749280929842904182a982a6a2654265a9649864926491649254725491547492a462a4526452615240526542405150214265216586a4869492546154a462a45265424251))).map Grid.toRows)
private def box36647_10_gram139_run0 : Option (Grid 11) := box36647_10_gram139_run0Rows.map Grid.ofRows
private theorem box36647_10_gram139_run0_eq : (box36647_10_gram138_left.bind (run row36647Orientation.signs 8 0x40755074705470838792749280929842904182a982a6a2654265a9649864926491649254725491547492a462a4526452615240526542405150214265216586a4869492546154a462a45265424251)) = box36647_10_gram139_run0 := by decide +kernel

private def box36647_10_gram139_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram139_run0.bind (run row36647Orientation.signs 8 0x40755074705470838792749280929842904182a982a6a2654265a9649864926491649254725491547492a462a45264526152405265424051502142652165))).map Grid.toRows)
private def box36647_10_gram139_run8 : Option (Grid 11) := box36647_10_gram139_run8Rows.map Grid.ofRows
private theorem box36647_10_gram139_run8_eq : (box36647_10_gram139_run0.bind (run row36647Orientation.signs 8 0x40755074705470838792749280929842904182a982a6a2654265a9649864926491649254725491547492a462a45264526152405265424051502142652165)) = box36647_10_gram139_run8 := by decide +kernel

private def box36647_10_gram139_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram139_run8.bind (run row36647Orientation.signs 8 0x40755074705470838792749280929842904182a982a6a2654265a9649864926491649254725491547492a462a452))).map Grid.toRows)
private def box36647_10_gram139_run16 : Option (Grid 11) := box36647_10_gram139_run16Rows.map Grid.ofRows
private theorem box36647_10_gram139_run16_eq : (box36647_10_gram139_run8.bind (run row36647Orientation.signs 8 0x40755074705470838792749280929842904182a982a6a2654265a9649864926491649254725491547492a462a452)) = box36647_10_gram139_run16 := by decide +kernel

private def box36647_10_gram139_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram139_run16.bind (run row36647Orientation.signs 8 0x40755074705470838792749280929842904182a982a6a2654265a9649864))).map Grid.toRows)
private def box36647_10_gram139_run24 : Option (Grid 11) := box36647_10_gram139_run24Rows.map Grid.ofRows
private theorem box36647_10_gram139_run24_eq : (box36647_10_gram139_run16.bind (run row36647Orientation.signs 8 0x40755074705470838792749280929842904182a982a6a2654265a9649864)) = box36647_10_gram139_run24 := by decide +kernel

private def box36647_10_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram139_run24.bind (run row36647Orientation.signs 7 0x4075507470547083879274928092))).map Grid.toRows)
private def box36647_10_gram139_run32 : Option (Grid 11) := box36647_10_gram139_run32Rows.map Grid.ofRows
private theorem box36647_10_gram139_run32_eq : (box36647_10_gram139_run24.bind (run row36647Orientation.signs 7 0x4075507470547083879274928092)) = box36647_10_gram139_run32 := by decide +kernel

private theorem box36647_10_gram139_run : box36647_10_gram138_left.bind (run row36647Orientation.signs 39 0x40755074705470838792749280929842904182a982a6a2654265a9649864926491649254725491547492a462a4526452615240526542405150214265216586a4869492546154a462a45265424251) = box36647_10_gram139_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x40755074705470838792749280929842904182a982a6a2654265a9649864926491649254725491547492a462a4526452615240526542405150214265216586a4869492546154a462a45265424251 box36647_10_gram139_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x40755074705470838792749280929842904182a982a6a2654265a9649864926491649254725491547492a462a45264526152405265424051502142652165 box36647_10_gram139_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x40755074705470838792749280929842904182a982a6a2654265a9649864926491649254725491547492a462a452 box36647_10_gram139_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x40755074705470838792749280929842904182a982a6a2654265a9649864 box36647_10_gram139_run24_eq (box36647_10_gram139_run32_eq))))

def box36647_10_gram139 : Tree 11 := .close 39 0x40755074705470838792749280929842904182a982a6a2654265a9649864926491649254725491547492a462a4526452615240526542405150214265216586a4869492546154a462a45265424251
private theorem box36647_10_gram139_checked : box36647_10_gram139.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram138_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram139_run (by decide +kernel)

private def box36647_10_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram138_right.bind (run row36647Orientation.signs 2 0x54624251))).map Grid.toRows)
private def box36647_10_gram140_run0 : Option (Grid 11) := box36647_10_gram140_run0Rows.map Grid.ofRows
private theorem box36647_10_gram140_run0_eq : (box36647_10_gram138_right.bind (run row36647Orientation.signs 2 0x54624251)) = box36647_10_gram140_run0 := by decide +kernel

private theorem box36647_10_gram140_run : box36647_10_gram138_right.bind (run row36647Orientation.signs 2 0x54624251) = box36647_10_gram140_run0 :=
  box36647_10_gram140_run0_eq

def box36647_10_gram140 : Tree 11 := .close 2 0x54624251
private theorem box36647_10_gram140_checked : box36647_10_gram140.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram138_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram140_run (by decide +kernel)

def box36647_10_gram138 : Tree 11 := .split 5 0x426542a621a695646154 4 5 (61167687849076) box36647_10_gram139 box36647_10_gram140
private theorem box36647_10_gram138_checked : box36647_10_gram138.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram126_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram138_run box36647_10_gram138_left_eq box36647_10_gram138_right_eq box36647_10_gram139_checked box36647_10_gram140_checked

def box36647_10_gram126 : Tree 11 := .split 4 0x61949154a2659564 4 6 (-173895602054987) box36647_10_gram127 box36647_10_gram138
private theorem box36647_10_gram126_checked : box36647_10_gram126.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram125_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram126_run box36647_10_gram126_left_eq box36647_10_gram126_right_eq box36647_10_gram127_checked box36647_10_gram138_checked

private def box36647_10_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram125_right.bind (run row36647Orientation.signs 3 0x615221a6a265))).map Grid.toRows)
private def box36647_10_gram141_run0 : Option (Grid 11) := box36647_10_gram141_run0Rows.map Grid.ofRows
private theorem box36647_10_gram141_run0_eq : (box36647_10_gram125_right.bind (run row36647Orientation.signs 3 0x615221a6a265)) = box36647_10_gram141_run0 := by decide +kernel

private theorem box36647_10_gram141_run : box36647_10_gram125_right.bind (run row36647Orientation.signs 3 0x615221a6a265) = box36647_10_gram141_run0 :=
  box36647_10_gram141_run0_eq

private def box36647_10_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram141_run0 0 0 4 6 (-173895602054987) false).map Grid.toRows)
private def box36647_10_gram141_left : Option (Grid 11) := box36647_10_gram141_leftRows.map Grid.ofRows
private theorem box36647_10_gram141_left_eq : splitChild? row36647Orientation.signs box36647_10_gram141_run0 0 0 4 6 (-173895602054987) false = box36647_10_gram141_left := by decide +kernel

private def box36647_10_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram141_run0 0 0 4 6 (-173895602054987) true).map Grid.toRows)
private def box36647_10_gram141_right : Option (Grid 11) := box36647_10_gram141_rightRows.map Grid.ofRows
private theorem box36647_10_gram141_right_eq : splitChild? row36647Orientation.signs box36647_10_gram141_run0 0 0 4 6 (-173895602054987) true = box36647_10_gram141_right := by decide +kernel

private def box36647_10_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram141_left.bind (run row36647Orientation.signs 7 0x425121a661949154a49686949564))).map Grid.toRows)
private def box36647_10_gram142_run0 : Option (Grid 11) := box36647_10_gram142_run0Rows.map Grid.ofRows
private theorem box36647_10_gram142_run0_eq : (box36647_10_gram141_left.bind (run row36647Orientation.signs 7 0x425121a661949154a49686949564)) = box36647_10_gram142_run0 := by decide +kernel

private theorem box36647_10_gram142_run : box36647_10_gram141_left.bind (run row36647Orientation.signs 7 0x425121a661949154a49686949564) = box36647_10_gram142_run0 :=
  box36647_10_gram142_run0_eq

private def box36647_10_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram142_run0 0 0 5 6 (86218335450390) false).map Grid.toRows)
private def box36647_10_gram142_left : Option (Grid 11) := box36647_10_gram142_leftRows.map Grid.ofRows
private theorem box36647_10_gram142_left_eq : splitChild? row36647Orientation.signs box36647_10_gram142_run0 0 0 5 6 (86218335450390) false = box36647_10_gram142_left := by decide +kernel

private def box36647_10_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram142_run0 0 0 5 6 (86218335450390) true).map Grid.toRows)
private def box36647_10_gram142_right : Option (Grid 11) := box36647_10_gram142_rightRows.map Grid.ofRows
private theorem box36647_10_gram142_right_eq : splitChild? row36647Orientation.signs box36647_10_gram142_run0 0 0 5 6 (86218335450390) true = box36647_10_gram142_right := by decide +kernel

private def box36647_10_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram142_left.bind (run row36647Orientation.signs 3 0xa26521656152))).map Grid.toRows)
private def box36647_10_gram143_run0 : Option (Grid 11) := box36647_10_gram143_run0Rows.map Grid.ofRows
private theorem box36647_10_gram143_run0_eq : (box36647_10_gram142_left.bind (run row36647Orientation.signs 3 0xa26521656152)) = box36647_10_gram143_run0 := by decide +kernel

private theorem box36647_10_gram143_run : box36647_10_gram142_left.bind (run row36647Orientation.signs 3 0xa26521656152) = box36647_10_gram143_run0 :=
  box36647_10_gram143_run0_eq

private def box36647_10_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram143_run0 0 0 4 5 (61167687849076) false).map Grid.toRows)
private def box36647_10_gram143_left : Option (Grid 11) := box36647_10_gram143_leftRows.map Grid.ofRows
private theorem box36647_10_gram143_left_eq : splitChild? row36647Orientation.signs box36647_10_gram143_run0 0 0 4 5 (61167687849076) false = box36647_10_gram143_left := by decide +kernel

private def box36647_10_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram143_run0 0 0 4 5 (61167687849076) true).map Grid.toRows)
private def box36647_10_gram143_right : Option (Grid 11) := box36647_10_gram143_rightRows.map Grid.ofRows
private theorem box36647_10_gram143_right_eq : splitChild? row36647Orientation.signs box36647_10_gram143_run0 0 0 4 5 (61167687849076) true = box36647_10_gram143_right := by decide +kernel

private def box36647_10_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram143_left.bind (run row36647Orientation.signs 8 0x40519154a4525021a46542652165956461544251))).map Grid.toRows)
private def box36647_10_gram144_run0 : Option (Grid 11) := box36647_10_gram144_run0Rows.map Grid.ofRows
private theorem box36647_10_gram144_run0_eq : (box36647_10_gram143_left.bind (run row36647Orientation.signs 8 0x40519154a4525021a46542652165956461544251)) = box36647_10_gram144_run0 := by decide +kernel

private def box36647_10_gram144_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram144_run0.bind (run row36647Orientation.signs 2 0x40519154))).map Grid.toRows)
private def box36647_10_gram144_run8 : Option (Grid 11) := box36647_10_gram144_run8Rows.map Grid.ofRows
private theorem box36647_10_gram144_run8_eq : (box36647_10_gram144_run0.bind (run row36647Orientation.signs 2 0x40519154)) = box36647_10_gram144_run8 := by decide +kernel

private theorem box36647_10_gram144_run : box36647_10_gram143_left.bind (run row36647Orientation.signs 10 0x40519154a4525021a46542652165956461544251) = box36647_10_gram144_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x40519154a4525021a46542652165956461544251 box36647_10_gram144_run0_eq (box36647_10_gram144_run8_eq)

private def box36647_10_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram144_run8 0 0 4 6 (-186420925855644) false).map Grid.toRows)
private def box36647_10_gram144_left : Option (Grid 11) := box36647_10_gram144_leftRows.map Grid.ofRows
private theorem box36647_10_gram144_left_eq : splitChild? row36647Orientation.signs box36647_10_gram144_run8 0 0 4 6 (-186420925855644) false = box36647_10_gram144_left := by decide +kernel

private def box36647_10_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram144_run8 0 0 4 6 (-186420925855644) true).map Grid.toRows)
private def box36647_10_gram144_right : Option (Grid 11) := box36647_10_gram144_rightRows.map Grid.ofRows
private theorem box36647_10_gram144_right_eq : splitChild? row36647Orientation.signs box36647_10_gram144_run8 0 0 4 6 (-186420925855644) true = box36647_10_gram144_right := by decide +kernel

private def box36647_10_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram144_left.bind (run row36647Orientation.signs 8 0x9465957474517120725470837492874280419254725481544051502185a682a681a67495216586a4869495646154))).map Grid.toRows)
private def box36647_10_gram145_run0 : Option (Grid 11) := box36647_10_gram145_run0Rows.map Grid.ofRows
private theorem box36647_10_gram145_run0_eq : (box36647_10_gram144_left.bind (run row36647Orientation.signs 8 0x9465957474517120725470837492874280419254725481544051502185a682a681a67495216586a4869495646154)) = box36647_10_gram145_run0 := by decide +kernel

private def box36647_10_gram145_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram145_run0.bind (run row36647Orientation.signs 8 0x9465957474517120725470837492874280419254725481544051502185a6))).map Grid.toRows)
private def box36647_10_gram145_run8 : Option (Grid 11) := box36647_10_gram145_run8Rows.map Grid.ofRows
private theorem box36647_10_gram145_run8_eq : (box36647_10_gram145_run0.bind (run row36647Orientation.signs 8 0x9465957474517120725470837492874280419254725481544051502185a6)) = box36647_10_gram145_run8 := by decide +kernel

private def box36647_10_gram145_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram145_run8.bind (run row36647Orientation.signs 7 0x9465957474517120725470837492))).map Grid.toRows)
private def box36647_10_gram145_run16 : Option (Grid 11) := box36647_10_gram145_run16Rows.map Grid.ofRows
private theorem box36647_10_gram145_run16_eq : (box36647_10_gram145_run8.bind (run row36647Orientation.signs 7 0x9465957474517120725470837492)) = box36647_10_gram145_run16 := by decide +kernel

private theorem box36647_10_gram145_run : box36647_10_gram144_left.bind (run row36647Orientation.signs 23 0x9465957474517120725470837492874280419254725481544051502185a682a681a67495216586a4869495646154) = box36647_10_gram145_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x9465957474517120725470837492874280419254725481544051502185a682a681a67495216586a4869495646154 box36647_10_gram145_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x9465957474517120725470837492874280419254725481544051502185a6 box36647_10_gram145_run8_eq (box36647_10_gram145_run16_eq))

def box36647_10_gram145 : Tree 11 := .close 23 0x9465957474517120725470837492874280419254725481544051502185a682a681a67495216586a4869495646154
private theorem box36647_10_gram145_checked : box36647_10_gram145.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram144_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram145_run (by decide +kernel)

private def box36647_10_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram144_right.bind (run row36647Orientation.signs 8 0x874287323270873082a974958065a964986492548254725470547083a4526052874286a14051954185418041502185a682a681a621a674954265a16586a48194956491646154))).map Grid.toRows)
private def box36647_10_gram146_run0 : Option (Grid 11) := box36647_10_gram146_run0Rows.map Grid.ofRows
private theorem box36647_10_gram146_run0_eq : (box36647_10_gram144_right.bind (run row36647Orientation.signs 8 0x874287323270873082a974958065a964986492548254725470547083a4526052874286a14051954185418041502185a682a681a621a674954265a16586a48194956491646154)) = box36647_10_gram146_run0 := by decide +kernel

private def box36647_10_gram146_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram146_run0.bind (run row36647Orientation.signs 8 0x874287323270873082a974958065a964986492548254725470547083a4526052874286a14051954185418041502185a682a681a621a6))).map Grid.toRows)
private def box36647_10_gram146_run8 : Option (Grid 11) := box36647_10_gram146_run8Rows.map Grid.ofRows
private theorem box36647_10_gram146_run8_eq : (box36647_10_gram146_run0.bind (run row36647Orientation.signs 8 0x874287323270873082a974958065a964986492548254725470547083a4526052874286a14051954185418041502185a682a681a621a6)) = box36647_10_gram146_run8 := by decide +kernel

private def box36647_10_gram146_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram146_run8.bind (run row36647Orientation.signs 8 0x874287323270873082a974958065a964986492548254725470547083a4526052874286a14051))).map Grid.toRows)
private def box36647_10_gram146_run16 : Option (Grid 11) := box36647_10_gram146_run16Rows.map Grid.ofRows
private theorem box36647_10_gram146_run16_eq : (box36647_10_gram146_run8.bind (run row36647Orientation.signs 8 0x874287323270873082a974958065a964986492548254725470547083a4526052874286a14051)) = box36647_10_gram146_run16 := by decide +kernel

private def box36647_10_gram146_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram146_run16.bind (run row36647Orientation.signs 8 0x874287323270873082a974958065a964986492548254))).map Grid.toRows)
private def box36647_10_gram146_run24 : Option (Grid 11) := box36647_10_gram146_run24Rows.map Grid.ofRows
private theorem box36647_10_gram146_run24_eq : (box36647_10_gram146_run16.bind (run row36647Orientation.signs 8 0x874287323270873082a974958065a964986492548254)) = box36647_10_gram146_run24 := by decide +kernel

private def box36647_10_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram146_run24.bind (run row36647Orientation.signs 3 0x874287323270))).map Grid.toRows)
private def box36647_10_gram146_run32 : Option (Grid 11) := box36647_10_gram146_run32Rows.map Grid.ofRows
private theorem box36647_10_gram146_run32_eq : (box36647_10_gram146_run24.bind (run row36647Orientation.signs 3 0x874287323270)) = box36647_10_gram146_run32 := by decide +kernel

private theorem box36647_10_gram146_run : box36647_10_gram144_right.bind (run row36647Orientation.signs 35 0x874287323270873082a974958065a964986492548254725470547083a4526052874286a14051954185418041502185a682a681a621a674954265a16586a48194956491646154) = box36647_10_gram146_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x874287323270873082a974958065a964986492548254725470547083a4526052874286a14051954185418041502185a682a681a621a674954265a16586a48194956491646154 box36647_10_gram146_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x874287323270873082a974958065a964986492548254725470547083a4526052874286a14051954185418041502185a682a681a621a6 box36647_10_gram146_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x874287323270873082a974958065a964986492548254725470547083a4526052874286a14051 box36647_10_gram146_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x874287323270873082a974958065a964986492548254 box36647_10_gram146_run24_eq (box36647_10_gram146_run32_eq))))

def box36647_10_gram146 : Tree 11 := .close 35 0x874287323270873082a974958065a964986492548254725470547083a4526052874286a14051954185418041502185a682a681a621a674954265a16586a48194956491646154
private theorem box36647_10_gram146_checked : box36647_10_gram146.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram144_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram146_run (by decide +kernel)

def box36647_10_gram144 : Tree 11 := .split 10 0x40519154a4525021a46542652165956461544251 4 6 (-186420925855644) box36647_10_gram145 box36647_10_gram146
private theorem box36647_10_gram144_checked : box36647_10_gram144.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram143_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram144_run box36647_10_gram144_left_eq box36647_10_gram144_right_eq box36647_10_gram145_checked box36647_10_gram146_checked

private def box36647_10_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram143_right.bind (run row36647Orientation.signs 2 0x61544251))).map Grid.toRows)
private def box36647_10_gram147_run0 : Option (Grid 11) := box36647_10_gram147_run0Rows.map Grid.ofRows
private theorem box36647_10_gram147_run0_eq : (box36647_10_gram143_right.bind (run row36647Orientation.signs 2 0x61544251)) = box36647_10_gram147_run0 := by decide +kernel

private theorem box36647_10_gram147_run : box36647_10_gram143_right.bind (run row36647Orientation.signs 2 0x61544251) = box36647_10_gram147_run0 :=
  box36647_10_gram147_run0_eq

private def box36647_10_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram147_run0 0 0 4 6 (-186420925855644) false).map Grid.toRows)
private def box36647_10_gram147_left : Option (Grid 11) := box36647_10_gram147_leftRows.map Grid.ofRows
private theorem box36647_10_gram147_left_eq : splitChild? row36647Orientation.signs box36647_10_gram147_run0 0 0 4 6 (-186420925855644) false = box36647_10_gram147_left := by decide +kernel

private def box36647_10_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram147_run0 0 0 4 6 (-186420925855644) true).map Grid.toRows)
private def box36647_10_gram147_right : Option (Grid 11) := box36647_10_gram147_rightRows.map Grid.ofRows
private theorem box36647_10_gram147_right_eq : splitChild? row36647Orientation.signs box36647_10_gram147_run0 0 0 4 6 (-186420925855644) true = box36647_10_gram147_right := by decide +kernel

private def box36647_10_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram147_left.bind (run row36647Orientation.signs 8 0x659495747492745171209254725470547083749240728742405142a69254725470837492a45287425061804182a642a681a686a492547254a45260524051502142a67495a465a1652165869495646154))).map Grid.toRows)
private def box36647_10_gram148_run0 : Option (Grid 11) := box36647_10_gram148_run0Rows.map Grid.ofRows
private theorem box36647_10_gram148_run0_eq : (box36647_10_gram147_left.bind (run row36647Orientation.signs 8 0x659495747492745171209254725470547083749240728742405142a69254725470837492a45287425061804182a642a681a686a492547254a45260524051502142a67495a465a1652165869495646154)) = box36647_10_gram148_run0 := by decide +kernel

private def box36647_10_gram148_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram148_run0.bind (run row36647Orientation.signs 8 0x659495747492745171209254725470547083749240728742405142a69254725470837492a45287425061804182a642a681a686a492547254a452605240515021))).map Grid.toRows)
private def box36647_10_gram148_run8 : Option (Grid 11) := box36647_10_gram148_run8Rows.map Grid.ofRows
private theorem box36647_10_gram148_run8_eq : (box36647_10_gram148_run0.bind (run row36647Orientation.signs 8 0x659495747492745171209254725470547083749240728742405142a69254725470837492a45287425061804182a642a681a686a492547254a452605240515021)) = box36647_10_gram148_run8 := by decide +kernel

private def box36647_10_gram148_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram148_run8.bind (run row36647Orientation.signs 8 0x659495747492745171209254725470547083749240728742405142a69254725470837492a45287425061804182a642a6))).map Grid.toRows)
private def box36647_10_gram148_run16 : Option (Grid 11) := box36647_10_gram148_run16Rows.map Grid.ofRows
private theorem box36647_10_gram148_run16_eq : (box36647_10_gram148_run8.bind (run row36647Orientation.signs 8 0x659495747492745171209254725470547083749240728742405142a69254725470837492a45287425061804182a642a6)) = box36647_10_gram148_run16 := by decide +kernel

private def box36647_10_gram148_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram148_run16.bind (run row36647Orientation.signs 8 0x659495747492745171209254725470547083749240728742405142a692547254))).map Grid.toRows)
private def box36647_10_gram148_run24 : Option (Grid 11) := box36647_10_gram148_run24Rows.map Grid.ofRows
private theorem box36647_10_gram148_run24_eq : (box36647_10_gram148_run16.bind (run row36647Orientation.signs 8 0x659495747492745171209254725470547083749240728742405142a692547254)) = box36647_10_gram148_run24 := by decide +kernel

private def box36647_10_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram148_run24.bind (run row36647Orientation.signs 8 0x65949574749274517120925472547054))).map Grid.toRows)
private def box36647_10_gram148_run32 : Option (Grid 11) := box36647_10_gram148_run32Rows.map Grid.ofRows
private theorem box36647_10_gram148_run32_eq : (box36647_10_gram148_run24.bind (run row36647Orientation.signs 8 0x65949574749274517120925472547054)) = box36647_10_gram148_run32 := by decide +kernel

private theorem box36647_10_gram148_run : box36647_10_gram147_left.bind (run row36647Orientation.signs 40 0x659495747492745171209254725470547083749240728742405142a69254725470837492a45287425061804182a642a681a686a492547254a45260524051502142a67495a465a1652165869495646154) = box36647_10_gram148_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x659495747492745171209254725470547083749240728742405142a69254725470837492a45287425061804182a642a681a686a492547254a45260524051502142a67495a465a1652165869495646154 box36647_10_gram148_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x659495747492745171209254725470547083749240728742405142a69254725470837492a45287425061804182a642a681a686a492547254a452605240515021 box36647_10_gram148_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x659495747492745171209254725470547083749240728742405142a69254725470837492a45287425061804182a642a6 box36647_10_gram148_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x659495747492745171209254725470547083749240728742405142a692547254 box36647_10_gram148_run24_eq (box36647_10_gram148_run32_eq))))

def box36647_10_gram148 : Tree 11 := .close 40 0x659495747492745171209254725470547083749240728742405142a69254725470837492a45287425061804182a642a681a686a492547254a45260524051502142a67495a465a1652165869495646154
private theorem box36647_10_gram148_checked : box36647_10_gram148.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram147_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram148_run (by decide +kernel)

private def box36647_10_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram147_right.bind (run row36647Orientation.signs 1 0x6541))).map Grid.toRows)
private def box36647_10_gram149_run0 : Option (Grid 11) := box36647_10_gram149_run0Rows.map Grid.ofRows
private theorem box36647_10_gram149_run0_eq : (box36647_10_gram147_right.bind (run row36647Orientation.signs 1 0x6541)) = box36647_10_gram149_run0 := by decide +kernel

private theorem box36647_10_gram149_run : box36647_10_gram147_right.bind (run row36647Orientation.signs 1 0x6541) = box36647_10_gram149_run0 :=
  box36647_10_gram149_run0_eq

def box36647_10_gram149 : Tree 11 := .close 1 0x6541
private theorem box36647_10_gram149_checked : box36647_10_gram149.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram147_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram149_run (by decide +kernel)

def box36647_10_gram147 : Tree 11 := .split 2 0x61544251 4 6 (-186420925855644) box36647_10_gram148 box36647_10_gram149
private theorem box36647_10_gram147_checked : box36647_10_gram147.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram143_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram147_run box36647_10_gram147_left_eq box36647_10_gram147_right_eq box36647_10_gram148_checked box36647_10_gram149_checked

def box36647_10_gram143 : Tree 11 := .split 3 0xa26521656152 4 5 (61167687849076) box36647_10_gram144 box36647_10_gram147
private theorem box36647_10_gram143_checked : box36647_10_gram143.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram142_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram143_run box36647_10_gram143_left_eq box36647_10_gram143_right_eq box36647_10_gram144_checked box36647_10_gram147_checked

private def box36647_10_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram142_right.bind (run row36647Orientation.signs 5 0x6152215442a6a465a265))).map Grid.toRows)
private def box36647_10_gram150_run0 : Option (Grid 11) := box36647_10_gram150_run0Rows.map Grid.ofRows
private theorem box36647_10_gram150_run0_eq : (box36647_10_gram142_right.bind (run row36647Orientation.signs 5 0x6152215442a6a465a265)) = box36647_10_gram150_run0 := by decide +kernel

private theorem box36647_10_gram150_run : box36647_10_gram142_right.bind (run row36647Orientation.signs 5 0x6152215442a6a465a265) = box36647_10_gram150_run0 :=
  box36647_10_gram150_run0_eq

private def box36647_10_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram150_run0 0 0 4 5 (61167687849076) false).map Grid.toRows)
private def box36647_10_gram150_left : Option (Grid 11) := box36647_10_gram150_leftRows.map Grid.ofRows
private theorem box36647_10_gram150_left_eq : splitChild? row36647Orientation.signs box36647_10_gram150_run0 0 0 4 5 (61167687849076) false = box36647_10_gram150_left := by decide +kernel

private def box36647_10_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram150_run0 0 0 4 5 (61167687849076) true).map Grid.toRows)
private def box36647_10_gram150_right : Option (Grid 11) := box36647_10_gram150_rightRows.map Grid.ofRows
private theorem box36647_10_gram150_right_eq : splitChild? row36647Orientation.signs box36647_10_gram150_run0 0 0 4 5 (61167687849076) true = box36647_10_gram150_right := by decide +kernel

private def box36647_10_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram150_left.bind (run row36647Orientation.signs 4 0x42a66154a4524251))).map Grid.toRows)
private def box36647_10_gram151_run0 : Option (Grid 11) := box36647_10_gram151_run0Rows.map Grid.ofRows
private theorem box36647_10_gram151_run0_eq : (box36647_10_gram150_left.bind (run row36647Orientation.signs 4 0x42a66154a4524251)) = box36647_10_gram151_run0 := by decide +kernel

private theorem box36647_10_gram151_run : box36647_10_gram150_left.bind (run row36647Orientation.signs 4 0x42a66154a4524251) = box36647_10_gram151_run0 :=
  box36647_10_gram151_run0_eq

private def box36647_10_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram151_run0 0 0 4 6 (-186420925855644) false).map Grid.toRows)
private def box36647_10_gram151_left : Option (Grid 11) := box36647_10_gram151_leftRows.map Grid.ofRows
private theorem box36647_10_gram151_left_eq : splitChild? row36647Orientation.signs box36647_10_gram151_run0 0 0 4 6 (-186420925855644) false = box36647_10_gram151_left := by decide +kernel

private def box36647_10_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram151_run0 0 0 4 6 (-186420925855644) true).map Grid.toRows)
private def box36647_10_gram151_right : Option (Grid 11) := box36647_10_gram151_rightRows.map Grid.ofRows
private theorem box36647_10_gram151_right_eq : splitChild? row36647Orientation.signs box36647_10_gram151_run0 0 0 4 6 (-186420925855644) true = box36647_10_gram151_right := by decide +kernel

private def box36647_10_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram151_left.bind (run row36647Orientation.signs 8 0x721072a5a76571657065769476547083749280726052a742874274517021502171209254725471542154708374928742804182a642a681a686a492547254a4524051502142a67495a465a1652165869495646154a452))).map Grid.toRows)
private def box36647_10_gram152_run0 : Option (Grid 11) := box36647_10_gram152_run0Rows.map Grid.ofRows
private theorem box36647_10_gram152_run0_eq : (box36647_10_gram151_left.bind (run row36647Orientation.signs 8 0x721072a5a76571657065769476547083749280726052a742874274517021502171209254725471542154708374928742804182a642a681a686a492547254a4524051502142a67495a465a1652165869495646154a452)) = box36647_10_gram152_run0 := by decide +kernel

private def box36647_10_gram152_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram152_run0.bind (run row36647Orientation.signs 8 0x721072a5a76571657065769476547083749280726052a742874274517021502171209254725471542154708374928742804182a642a681a686a492547254a4524051502142a6))).map Grid.toRows)
private def box36647_10_gram152_run8 : Option (Grid 11) := box36647_10_gram152_run8Rows.map Grid.ofRows
private theorem box36647_10_gram152_run8_eq : (box36647_10_gram152_run0.bind (run row36647Orientation.signs 8 0x721072a5a76571657065769476547083749280726052a742874274517021502171209254725471542154708374928742804182a642a681a686a492547254a4524051502142a6)) = box36647_10_gram152_run8 := by decide +kernel

private def box36647_10_gram152_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram152_run8.bind (run row36647Orientation.signs 8 0x721072a5a76571657065769476547083749280726052a742874274517021502171209254725471542154708374928742804182a642a6))).map Grid.toRows)
private def box36647_10_gram152_run16 : Option (Grid 11) := box36647_10_gram152_run16Rows.map Grid.ofRows
private theorem box36647_10_gram152_run16_eq : (box36647_10_gram152_run8.bind (run row36647Orientation.signs 8 0x721072a5a76571657065769476547083749280726052a742874274517021502171209254725471542154708374928742804182a642a6)) = box36647_10_gram152_run16 := by decide +kernel

private def box36647_10_gram152_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram152_run16.bind (run row36647Orientation.signs 8 0x721072a5a76571657065769476547083749280726052a7428742745170215021712092547254))).map Grid.toRows)
private def box36647_10_gram152_run24 : Option (Grid 11) := box36647_10_gram152_run24Rows.map Grid.ofRows
private theorem box36647_10_gram152_run24_eq : (box36647_10_gram152_run16.bind (run row36647Orientation.signs 8 0x721072a5a76571657065769476547083749280726052a7428742745170215021712092547254)) = box36647_10_gram152_run24 := by decide +kernel

private def box36647_10_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram152_run24.bind (run row36647Orientation.signs 8 0x721072a5a76571657065769476547083749280726052))).map Grid.toRows)
private def box36647_10_gram152_run32 : Option (Grid 11) := box36647_10_gram152_run32Rows.map Grid.ofRows
private theorem box36647_10_gram152_run32_eq : (box36647_10_gram152_run24.bind (run row36647Orientation.signs 8 0x721072a5a76571657065769476547083749280726052)) = box36647_10_gram152_run32 := by decide +kernel

private def box36647_10_gram152_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram152_run32.bind (run row36647Orientation.signs 3 0x721072a5a765))).map Grid.toRows)
private def box36647_10_gram152_run40 : Option (Grid 11) := box36647_10_gram152_run40Rows.map Grid.ofRows
private theorem box36647_10_gram152_run40_eq : (box36647_10_gram152_run32.bind (run row36647Orientation.signs 3 0x721072a5a765)) = box36647_10_gram152_run40 := by decide +kernel

private theorem box36647_10_gram152_run : box36647_10_gram151_left.bind (run row36647Orientation.signs 43 0x721072a5a76571657065769476547083749280726052a742874274517021502171209254725471542154708374928742804182a642a681a686a492547254a4524051502142a67495a465a1652165869495646154a452) = box36647_10_gram152_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x721072a5a76571657065769476547083749280726052a742874274517021502171209254725471542154708374928742804182a642a681a686a492547254a4524051502142a67495a465a1652165869495646154a452 box36647_10_gram152_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x721072a5a76571657065769476547083749280726052a742874274517021502171209254725471542154708374928742804182a642a681a686a492547254a4524051502142a6 box36647_10_gram152_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x721072a5a76571657065769476547083749280726052a742874274517021502171209254725471542154708374928742804182a642a6 box36647_10_gram152_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x721072a5a76571657065769476547083749280726052a7428742745170215021712092547254 box36647_10_gram152_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x721072a5a76571657065769476547083749280726052 box36647_10_gram152_run32_eq (box36647_10_gram152_run40_eq)))))

def box36647_10_gram152 : Tree 11 := .close 43 0x721072a5a76571657065769476547083749280726052a742874274517021502171209254725471542154708374928742804182a642a681a686a492547254a4524051502142a67495a465a1652165869495646154a452
private theorem box36647_10_gram152_checked : box36647_10_gram152.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram151_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram152_run (by decide +kernel)

private def box36647_10_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram151_right.bind (run row36647Orientation.signs 1 0x6541))).map Grid.toRows)
private def box36647_10_gram153_run0 : Option (Grid 11) := box36647_10_gram153_run0Rows.map Grid.ofRows
private theorem box36647_10_gram153_run0_eq : (box36647_10_gram151_right.bind (run row36647Orientation.signs 1 0x6541)) = box36647_10_gram153_run0 := by decide +kernel

private theorem box36647_10_gram153_run : box36647_10_gram151_right.bind (run row36647Orientation.signs 1 0x6541) = box36647_10_gram153_run0 :=
  box36647_10_gram153_run0_eq

def box36647_10_gram153 : Tree 11 := .close 1 0x6541
private theorem box36647_10_gram153_checked : box36647_10_gram153.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram151_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram153_run (by decide +kernel)

def box36647_10_gram151 : Tree 11 := .split 4 0x42a66154a4524251 4 6 (-186420925855644) box36647_10_gram152 box36647_10_gram153
private theorem box36647_10_gram151_checked : box36647_10_gram151.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram150_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram151_run box36647_10_gram151_left_eq box36647_10_gram151_right_eq box36647_10_gram152_checked box36647_10_gram153_checked

private def box36647_10_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram150_right.bind (run row36647Orientation.signs 8 0x215442a6a452645242a6a452645242a66154a4524251))).map Grid.toRows)
private def box36647_10_gram154_run0 : Option (Grid 11) := box36647_10_gram154_run0Rows.map Grid.ofRows
private theorem box36647_10_gram154_run0_eq : (box36647_10_gram150_right.bind (run row36647Orientation.signs 8 0x215442a6a452645242a6a452645242a66154a4524251)) = box36647_10_gram154_run0 := by decide +kernel

private def box36647_10_gram154_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram154_run0.bind (run row36647Orientation.signs 3 0x215442a6a452))).map Grid.toRows)
private def box36647_10_gram154_run8 : Option (Grid 11) := box36647_10_gram154_run8Rows.map Grid.ofRows
private theorem box36647_10_gram154_run8_eq : (box36647_10_gram154_run0.bind (run row36647Orientation.signs 3 0x215442a6a452)) = box36647_10_gram154_run8 := by decide +kernel

private theorem box36647_10_gram154_run : box36647_10_gram150_right.bind (run row36647Orientation.signs 11 0x215442a6a452645242a6a452645242a66154a4524251) = box36647_10_gram154_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x215442a6a452645242a6a452645242a66154a4524251 box36647_10_gram154_run0_eq (box36647_10_gram154_run8_eq)

private def box36647_10_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram154_run8 0 0 4 6 (-188126258121976) false).map Grid.toRows)
private def box36647_10_gram154_left : Option (Grid 11) := box36647_10_gram154_leftRows.map Grid.ofRows
private theorem box36647_10_gram154_left_eq : splitChild? row36647Orientation.signs box36647_10_gram154_run8 0 0 4 6 (-188126258121976) false = box36647_10_gram154_left := by decide +kernel

private def box36647_10_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram154_run8 0 0 4 6 (-188126258121976) true).map Grid.toRows)
private def box36647_10_gram154_right : Option (Grid 11) := box36647_10_gram154_rightRows.map Grid.ofRows
private theorem box36647_10_gram154_right_eq : splitChild? row36647Orientation.signs box36647_10_gram154_run8 0 0 4 6 (-188126258121976) true = box36647_10_gram154_right := by decide +kernel

private def box36647_10_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram154_left.bind (run row36647Orientation.signs 8 0x6594957474927451712072a5925470547083a7428742804182a642a681a67495a16586a4869495646154a45240515021))).map Grid.toRows)
private def box36647_10_gram155_run0 : Option (Grid 11) := box36647_10_gram155_run0Rows.map Grid.ofRows
private theorem box36647_10_gram155_run0_eq : (box36647_10_gram154_left.bind (run row36647Orientation.signs 8 0x6594957474927451712072a5925470547083a7428742804182a642a681a67495a16586a4869495646154a45240515021)) = box36647_10_gram155_run0 := by decide +kernel

private def box36647_10_gram155_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram155_run0.bind (run row36647Orientation.signs 8 0x6594957474927451712072a5925470547083a7428742804182a642a681a67495))).map Grid.toRows)
private def box36647_10_gram155_run8 : Option (Grid 11) := box36647_10_gram155_run8Rows.map Grid.ofRows
private theorem box36647_10_gram155_run8_eq : (box36647_10_gram155_run0.bind (run row36647Orientation.signs 8 0x6594957474927451712072a5925470547083a7428742804182a642a681a67495)) = box36647_10_gram155_run8 := by decide +kernel

private def box36647_10_gram155_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram155_run8.bind (run row36647Orientation.signs 8 0x6594957474927451712072a592547054))).map Grid.toRows)
private def box36647_10_gram155_run16 : Option (Grid 11) := box36647_10_gram155_run16Rows.map Grid.ofRows
private theorem box36647_10_gram155_run16_eq : (box36647_10_gram155_run8.bind (run row36647Orientation.signs 8 0x6594957474927451712072a592547054)) = box36647_10_gram155_run16 := by decide +kernel

private theorem box36647_10_gram155_run : box36647_10_gram154_left.bind (run row36647Orientation.signs 24 0x6594957474927451712072a5925470547083a7428742804182a642a681a67495a16586a4869495646154a45240515021) = box36647_10_gram155_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x6594957474927451712072a5925470547083a7428742804182a642a681a67495a16586a4869495646154a45240515021 box36647_10_gram155_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x6594957474927451712072a5925470547083a7428742804182a642a681a67495 box36647_10_gram155_run8_eq (box36647_10_gram155_run16_eq))

def box36647_10_gram155 : Tree 11 := .close 24 0x6594957474927451712072a5925470547083a7428742804182a642a681a67495a16586a4869495646154a45240515021
private theorem box36647_10_gram155_checked : box36647_10_gram155.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram154_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram155_run (by decide +kernel)

private def box36647_10_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram154_right.bind (run row36647Orientation.signs 1 0x6541))).map Grid.toRows)
private def box36647_10_gram156_run0 : Option (Grid 11) := box36647_10_gram156_run0Rows.map Grid.ofRows
private theorem box36647_10_gram156_run0_eq : (box36647_10_gram154_right.bind (run row36647Orientation.signs 1 0x6541)) = box36647_10_gram156_run0 := by decide +kernel

private theorem box36647_10_gram156_run : box36647_10_gram154_right.bind (run row36647Orientation.signs 1 0x6541) = box36647_10_gram156_run0 :=
  box36647_10_gram156_run0_eq

def box36647_10_gram156 : Tree 11 := .close 1 0x6541
private theorem box36647_10_gram156_checked : box36647_10_gram156.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram154_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram156_run (by decide +kernel)

def box36647_10_gram154 : Tree 11 := .split 11 0x215442a6a452645242a6a452645242a66154a4524251 4 6 (-188126258121976) box36647_10_gram155 box36647_10_gram156
private theorem box36647_10_gram154_checked : box36647_10_gram154.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram150_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram154_run box36647_10_gram154_left_eq box36647_10_gram154_right_eq box36647_10_gram155_checked box36647_10_gram156_checked

def box36647_10_gram150 : Tree 11 := .split 5 0x6152215442a6a465a265 4 5 (61167687849076) box36647_10_gram151 box36647_10_gram154
private theorem box36647_10_gram150_checked : box36647_10_gram150.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram142_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram150_run box36647_10_gram150_left_eq box36647_10_gram150_right_eq box36647_10_gram151_checked box36647_10_gram154_checked

def box36647_10_gram142 : Tree 11 := .split 7 0x425121a661949154a49686949564 5 6 (86218335450390) box36647_10_gram143 box36647_10_gram150
private theorem box36647_10_gram142_checked : box36647_10_gram142.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram141_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram142_run box36647_10_gram142_left_eq box36647_10_gram142_right_eq box36647_10_gram143_checked box36647_10_gram150_checked

private def box36647_10_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram141_right.bind (run row36647Orientation.signs 8 0x6154546261526542425142a621a66194))).map Grid.toRows)
private def box36647_10_gram157_run0 : Option (Grid 11) := box36647_10_gram157_run0Rows.map Grid.ofRows
private theorem box36647_10_gram157_run0_eq : (box36647_10_gram141_right.bind (run row36647Orientation.signs 8 0x6154546261526542425142a621a66194)) = box36647_10_gram157_run0 := by decide +kernel

private theorem box36647_10_gram157_run : box36647_10_gram141_right.bind (run row36647Orientation.signs 8 0x6154546261526542425142a621a66194) = box36647_10_gram157_run0 :=
  box36647_10_gram157_run0_eq

def box36647_10_gram157 : Tree 11 := .close 8 0x6154546261526542425142a621a66194
private theorem box36647_10_gram157_checked : box36647_10_gram157.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram141_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram157_run (by decide +kernel)

def box36647_10_gram141 : Tree 11 := .split 3 0x615221a6a265 4 6 (-173895602054987) box36647_10_gram142 box36647_10_gram157
private theorem box36647_10_gram141_checked : box36647_10_gram141.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram125_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram141_run box36647_10_gram141_left_eq box36647_10_gram141_right_eq box36647_10_gram142_checked box36647_10_gram157_checked

def box36647_10_gram125 : Tree 11 := .split 3 0x619491549564 5 6 (73693011649733) box36647_10_gram126 box36647_10_gram141
theorem box36647_10_gram125_checked : box36647_10_gram125.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram124_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram125_run box36647_10_gram125_left_eq box36647_10_gram125_right_eq box36647_10_gram126_checked box36647_10_gram141_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
