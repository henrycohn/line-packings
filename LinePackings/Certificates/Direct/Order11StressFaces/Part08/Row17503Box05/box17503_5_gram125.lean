module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

/-! # Gram checks for row 17503 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_5_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram85_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_5_gram125_run0 : Option (Grid 11) := box17503_5_gram125_run0Rows.map Grid.ofRows
private theorem box17503_5_gram125_run0_eq : (box17503_5_gram85_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_5_gram125_run0 := by decide +kernel

private theorem box17503_5_gram125_run : box17503_5_gram85_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_5_gram125_run0 :=
  box17503_5_gram125_run0_eq

private def box17503_5_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram125_run0 0 0 1 10 (69117883029706) false).map Grid.toRows)
private def box17503_5_gram125_left : Option (Grid 11) := box17503_5_gram125_leftRows.map Grid.ofRows
private theorem box17503_5_gram125_left_eq : splitChild? row17503Orientation.signs box17503_5_gram125_run0 0 0 1 10 (69117883029706) false = box17503_5_gram125_left := by decide +kernel

private def box17503_5_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram125_run0 0 0 1 10 (69117883029706) true).map Grid.toRows)
private def box17503_5_gram125_right : Option (Grid 11) := box17503_5_gram125_rightRows.map Grid.ofRows
private theorem box17503_5_gram125_right_eq : splitChild? row17503Orientation.signs box17503_5_gram125_run0 0 0 1 10 (69117883029706) true = box17503_5_gram125_right := by decide +kernel

private theorem box17503_5_gram126_run : box17503_5_gram125_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram125_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram125_left

private def box17503_5_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram125_left 0 0 8 10 (-171261116067001) false).map Grid.toRows)
private def box17503_5_gram126_left : Option (Grid 11) := box17503_5_gram126_leftRows.map Grid.ofRows
private theorem box17503_5_gram126_left_eq : splitChild? row17503Orientation.signs box17503_5_gram125_left 0 0 8 10 (-171261116067001) false = box17503_5_gram126_left := by decide +kernel

private def box17503_5_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram125_left 0 0 8 10 (-171261116067001) true).map Grid.toRows)
private def box17503_5_gram126_right : Option (Grid 11) := box17503_5_gram126_rightRows.map Grid.ofRows
private theorem box17503_5_gram126_right_eq : splitChild? row17503Orientation.signs box17503_5_gram125_left 0 0 8 10 (-171261116067001) true = box17503_5_gram126_right := by decide +kernel

private def box17503_5_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram126_left.bind (run row17503Orientation.signs 5 0x90414031438191a884a1))).map Grid.toRows)
private def box17503_5_gram127_run0 : Option (Grid 11) := box17503_5_gram127_run0Rows.map Grid.ofRows
private theorem box17503_5_gram127_run0_eq : (box17503_5_gram126_left.bind (run row17503Orientation.signs 5 0x90414031438191a884a1)) = box17503_5_gram127_run0 := by decide +kernel

private theorem box17503_5_gram127_run : box17503_5_gram126_left.bind (run row17503Orientation.signs 5 0x90414031438191a884a1) = box17503_5_gram127_run0 :=
  box17503_5_gram127_run0_eq

private def box17503_5_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram127_run0 0 0 1 8 (172069478299726) false).map Grid.toRows)
private def box17503_5_gram127_left : Option (Grid 11) := box17503_5_gram127_leftRows.map Grid.ofRows
private theorem box17503_5_gram127_left_eq : splitChild? row17503Orientation.signs box17503_5_gram127_run0 0 0 1 8 (172069478299726) false = box17503_5_gram127_left := by decide +kernel

private def box17503_5_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram127_run0 0 0 1 8 (172069478299726) true).map Grid.toRows)
private def box17503_5_gram127_right : Option (Grid 11) := box17503_5_gram127_rightRows.map Grid.ofRows
private theorem box17503_5_gram127_right_eq : splitChild? row17503Orientation.signs box17503_5_gram127_run0 0 0 1 8 (172069478299726) true = box17503_5_gram127_right := by decide +kernel

private def box17503_5_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram127_left.bind (run row17503Orientation.signs 8 0x82312180321021a9927682a5a28572a1a27121a0729682a5a28597a192a1a271a980729682a592a190a1a271729697a192a1a98090a121a0a98090a1a0414031a98090a14381a041403184a1a9814381a0818031))).map Grid.toRows)
private def box17503_5_gram128_run0 : Option (Grid 11) := box17503_5_gram128_run0Rows.map Grid.ofRows
private theorem box17503_5_gram128_run0_eq : (box17503_5_gram127_left.bind (run row17503Orientation.signs 8 0x82312180321021a9927682a5a28572a1a27121a0729682a5a28597a192a1a271a980729682a592a190a1a271729697a192a1a98090a121a0a98090a1a0414031a98090a14381a041403184a1a9814381a0818031)) = box17503_5_gram128_run0 := by decide +kernel

private def box17503_5_gram128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram128_run0.bind (run row17503Orientation.signs 8 0x82312180321021a9927682a5a28572a1a27121a0729682a5a28597a192a1a271a980729682a592a190a1a271729697a192a1a98090a121a0a98090a1a0414031a98090a1))).map Grid.toRows)
private def box17503_5_gram128_run8 : Option (Grid 11) := box17503_5_gram128_run8Rows.map Grid.ofRows
private theorem box17503_5_gram128_run8_eq : (box17503_5_gram128_run0.bind (run row17503Orientation.signs 8 0x82312180321021a9927682a5a28572a1a27121a0729682a5a28597a192a1a271a980729682a592a190a1a271729697a192a1a98090a121a0a98090a1a0414031a98090a1)) = box17503_5_gram128_run8 := by decide +kernel

private def box17503_5_gram128_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram128_run8.bind (run row17503Orientation.signs 8 0x82312180321021a9927682a5a28572a1a27121a0729682a5a28597a192a1a271a980729682a592a190a1a271729697a192a1a980))).map Grid.toRows)
private def box17503_5_gram128_run16 : Option (Grid 11) := box17503_5_gram128_run16Rows.map Grid.ofRows
private theorem box17503_5_gram128_run16_eq : (box17503_5_gram128_run8.bind (run row17503Orientation.signs 8 0x82312180321021a9927682a5a28572a1a27121a0729682a5a28597a192a1a271a980729682a592a190a1a271729697a192a1a980)) = box17503_5_gram128_run16 := by decide +kernel

private def box17503_5_gram128_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram128_run16.bind (run row17503Orientation.signs 8 0x82312180321021a9927682a5a28572a1a27121a0729682a5a28597a192a1a271a9807296))).map Grid.toRows)
private def box17503_5_gram128_run24 : Option (Grid 11) := box17503_5_gram128_run24Rows.map Grid.ofRows
private theorem box17503_5_gram128_run24_eq : (box17503_5_gram128_run16.bind (run row17503Orientation.signs 8 0x82312180321021a9927682a5a28572a1a27121a0729682a5a28597a192a1a271a9807296)) = box17503_5_gram128_run24 := by decide +kernel

private def box17503_5_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram128_run24.bind (run row17503Orientation.signs 8 0x82312180321021a9927682a5a28572a1a27121a0))).map Grid.toRows)
private def box17503_5_gram128_run32 : Option (Grid 11) := box17503_5_gram128_run32Rows.map Grid.ofRows
private theorem box17503_5_gram128_run32_eq : (box17503_5_gram128_run24.bind (run row17503Orientation.signs 8 0x82312180321021a9927682a5a28572a1a27121a0)) = box17503_5_gram128_run32 := by decide +kernel

private def box17503_5_gram128_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram128_run32.bind (run row17503Orientation.signs 2 0x82312180))).map Grid.toRows)
private def box17503_5_gram128_run40 : Option (Grid 11) := box17503_5_gram128_run40Rows.map Grid.ofRows
private theorem box17503_5_gram128_run40_eq : (box17503_5_gram128_run32.bind (run row17503Orientation.signs 2 0x82312180)) = box17503_5_gram128_run40 := by decide +kernel

private theorem box17503_5_gram128_run : box17503_5_gram127_left.bind (run row17503Orientation.signs 42 0x82312180321021a9927682a5a28572a1a27121a0729682a5a28597a192a1a271a980729682a592a190a1a271729697a192a1a98090a121a0a98090a1a0414031a98090a14381a041403184a1a9814381a0818031) = box17503_5_gram128_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x82312180321021a9927682a5a28572a1a27121a0729682a5a28597a192a1a271a980729682a592a190a1a271729697a192a1a98090a121a0a98090a1a0414031a98090a14381a041403184a1a9814381a0818031 box17503_5_gram128_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x82312180321021a9927682a5a28572a1a27121a0729682a5a28597a192a1a271a980729682a592a190a1a271729697a192a1a98090a121a0a98090a1a0414031a98090a1 box17503_5_gram128_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x82312180321021a9927682a5a28572a1a27121a0729682a5a28597a192a1a271a980729682a592a190a1a271729697a192a1a980 box17503_5_gram128_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x82312180321021a9927682a5a28572a1a27121a0729682a5a28597a192a1a271a9807296 box17503_5_gram128_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x82312180321021a9927682a5a28572a1a27121a0 box17503_5_gram128_run32_eq (box17503_5_gram128_run40_eq)))))

def box17503_5_gram128 : Tree 11 := .close 42 0x82312180321021a9927682a5a28572a1a27121a0729682a5a28597a192a1a271a980729682a592a190a1a271729697a192a1a98090a121a0a98090a1a0414031a98090a14381a041403184a1a9814381a0818031
private theorem box17503_5_gram128_checked : box17503_5_gram128.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram127_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram128_run (by decide +kernel)

private def box17503_5_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram127_right.bind (run row17503Orientation.signs 2 0xa0848431))).map Grid.toRows)
private def box17503_5_gram129_run0 : Option (Grid 11) := box17503_5_gram129_run0Rows.map Grid.ofRows
private theorem box17503_5_gram129_run0_eq : (box17503_5_gram127_right.bind (run row17503Orientation.signs 2 0xa0848431)) = box17503_5_gram129_run0 := by decide +kernel

private theorem box17503_5_gram129_run : box17503_5_gram127_right.bind (run row17503Orientation.signs 2 0xa0848431) = box17503_5_gram129_run0 :=
  box17503_5_gram129_run0_eq

def box17503_5_gram129 : Tree 11 := .close 2 0xa0848431
private theorem box17503_5_gram129_checked : box17503_5_gram129.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram127_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram129_run (by decide +kernel)

def box17503_5_gram127 : Tree 11 := .split 5 0x90414031438191a884a1 1 8 (172069478299726) box17503_5_gram128 box17503_5_gram129
private theorem box17503_5_gram127_checked : box17503_5_gram127.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram126_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram127_run box17503_5_gram127_left_eq box17503_5_gram127_right_eq box17503_5_gram128_checked box17503_5_gram129_checked

private def box17503_5_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram126_right.bind (run row17503Orientation.signs 2 0xa28582a5))).map Grid.toRows)
private def box17503_5_gram130_run0 : Option (Grid 11) := box17503_5_gram130_run0Rows.map Grid.ofRows
private theorem box17503_5_gram130_run0_eq : (box17503_5_gram126_right.bind (run row17503Orientation.signs 2 0xa28582a5)) = box17503_5_gram130_run0 := by decide +kernel

private theorem box17503_5_gram130_run : box17503_5_gram126_right.bind (run row17503Orientation.signs 2 0xa28582a5) = box17503_5_gram130_run0 :=
  box17503_5_gram130_run0_eq

private def box17503_5_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram130_run0 0 0 1 8 (172069478299726) false).map Grid.toRows)
private def box17503_5_gram130_left : Option (Grid 11) := box17503_5_gram130_leftRows.map Grid.ofRows
private theorem box17503_5_gram130_left_eq : splitChild? row17503Orientation.signs box17503_5_gram130_run0 0 0 1 8 (172069478299726) false = box17503_5_gram130_left := by decide +kernel

private def box17503_5_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram130_run0 0 0 1 8 (172069478299726) true).map Grid.toRows)
private def box17503_5_gram130_right : Option (Grid 11) := box17503_5_gram130_rightRows.map Grid.ofRows
private theorem box17503_5_gram130_right_eq : splitChild? row17503Orientation.signs box17503_5_gram130_run0 0 0 1 8 (172069478299726) true = box17503_5_gram130_right := by decide +kernel

private def box17503_5_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram130_left.bind (run row17503Orientation.signs 4 0x4031438184a18031))).map Grid.toRows)
private def box17503_5_gram131_run0 : Option (Grid 11) := box17503_5_gram131_run0Rows.map Grid.ofRows
private theorem box17503_5_gram131_run0_eq : (box17503_5_gram130_left.bind (run row17503Orientation.signs 4 0x4031438184a18031)) = box17503_5_gram131_run0 := by decide +kernel

private theorem box17503_5_gram131_run : box17503_5_gram130_left.bind (run row17503Orientation.signs 4 0x4031438184a18031) = box17503_5_gram131_run0 :=
  box17503_5_gram131_run0_eq

private def box17503_5_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram131_run0 0 0 8 10 (-158493211937339) false).map Grid.toRows)
private def box17503_5_gram131_left : Option (Grid 11) := box17503_5_gram131_leftRows.map Grid.ofRows
private theorem box17503_5_gram131_left_eq : splitChild? row17503Orientation.signs box17503_5_gram131_run0 0 0 8 10 (-158493211937339) false = box17503_5_gram131_left := by decide +kernel

private def box17503_5_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram131_run0 0 0 8 10 (-158493211937339) true).map Grid.toRows)
private def box17503_5_gram131_right : Option (Grid 11) := box17503_5_gram131_rightRows.map Grid.ofRows
private theorem box17503_5_gram131_right_eq : splitChild? row17503Orientation.signs box17503_5_gram131_run0 0 0 8 10 (-158493211937339) true = box17503_5_gram131_right := by decide +kernel

private def box17503_5_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram131_left.bind (run row17503Orientation.signs 7 0x403190839381438191a884a1a081))).map Grid.toRows)
private def box17503_5_gram132_run0 : Option (Grid 11) := box17503_5_gram132_run0Rows.map Grid.ofRows
private theorem box17503_5_gram132_run0_eq : (box17503_5_gram131_left.bind (run row17503Orientation.signs 7 0x403190839381438191a884a1a081)) = box17503_5_gram132_run0 := by decide +kernel

private theorem box17503_5_gram132_run : box17503_5_gram131_left.bind (run row17503Orientation.signs 7 0x403190839381438191a884a1a081) = box17503_5_gram132_run0 :=
  box17503_5_gram132_run0_eq

private def box17503_5_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram132_run0 0 0 1 10 (56349978900044) false).map Grid.toRows)
private def box17503_5_gram132_left : Option (Grid 11) := box17503_5_gram132_leftRows.map Grid.ofRows
private theorem box17503_5_gram132_left_eq : splitChild? row17503Orientation.signs box17503_5_gram132_run0 0 0 1 10 (56349978900044) false = box17503_5_gram132_left := by decide +kernel

private def box17503_5_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram132_run0 0 0 1 10 (56349978900044) true).map Grid.toRows)
private def box17503_5_gram132_right : Option (Grid 11) := box17503_5_gram132_rightRows.map Grid.ofRows
private theorem box17503_5_gram132_right_eq : splitChild? row17503Orientation.signs box17503_5_gram132_run0 0 0 1 10 (56349978900044) true = box17503_5_gram132_right := by decide +kernel

private def box17503_5_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram132_left.bind (run row17503Orientation.signs 8 0xa073a09270929762a0529052703292a172a1a271a25121305120321021a951a87296927697a192a172a1a9802130321021a9927697a172a190a121a0a98050a890a1a0414031a98090a14381a980918484a190a1a981a381a341a041))).map Grid.toRows)
private def box17503_5_gram133_run0 : Option (Grid 11) := box17503_5_gram133_run0Rows.map Grid.ofRows
private theorem box17503_5_gram133_run0_eq : (box17503_5_gram132_left.bind (run row17503Orientation.signs 8 0xa073a09270929762a0529052703292a172a1a271a25121305120321021a951a87296927697a192a172a1a9802130321021a9927697a172a190a121a0a98050a890a1a0414031a98090a14381a980918484a190a1a981a381a341a041)) = box17503_5_gram133_run0 := by decide +kernel

private def box17503_5_gram133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram133_run0.bind (run row17503Orientation.signs 8 0xa073a09270929762a0529052703292a172a1a271a25121305120321021a951a87296927697a192a172a1a9802130321021a9927697a172a190a121a0a98050a890a1a0414031a98090a14381))).map Grid.toRows)
private def box17503_5_gram133_run8 : Option (Grid 11) := box17503_5_gram133_run8Rows.map Grid.ofRows
private theorem box17503_5_gram133_run8_eq : (box17503_5_gram133_run0.bind (run row17503Orientation.signs 8 0xa073a09270929762a0529052703292a172a1a271a25121305120321021a951a87296927697a192a172a1a9802130321021a9927697a172a190a121a0a98050a890a1a0414031a98090a14381)) = box17503_5_gram133_run8 := by decide +kernel

private def box17503_5_gram133_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram133_run8.bind (run row17503Orientation.signs 8 0xa073a09270929762a0529052703292a172a1a271a25121305120321021a951a87296927697a192a172a1a9802130321021a9927697a172a190a121a0))).map Grid.toRows)
private def box17503_5_gram133_run16 : Option (Grid 11) := box17503_5_gram133_run16Rows.map Grid.ofRows
private theorem box17503_5_gram133_run16_eq : (box17503_5_gram133_run8.bind (run row17503Orientation.signs 8 0xa073a09270929762a0529052703292a172a1a271a25121305120321021a951a87296927697a192a172a1a9802130321021a9927697a172a190a121a0)) = box17503_5_gram133_run16 := by decide +kernel

private def box17503_5_gram133_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram133_run16.bind (run row17503Orientation.signs 8 0xa073a09270929762a0529052703292a172a1a271a25121305120321021a951a87296927697a192a172a1a980))).map Grid.toRows)
private def box17503_5_gram133_run24 : Option (Grid 11) := box17503_5_gram133_run24Rows.map Grid.ofRows
private theorem box17503_5_gram133_run24_eq : (box17503_5_gram133_run16.bind (run row17503Orientation.signs 8 0xa073a09270929762a0529052703292a172a1a271a25121305120321021a951a87296927697a192a172a1a980)) = box17503_5_gram133_run24 := by decide +kernel

private def box17503_5_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram133_run24.bind (run row17503Orientation.signs 8 0xa073a09270929762a0529052703292a172a1a271a251213051203210))).map Grid.toRows)
private def box17503_5_gram133_run32 : Option (Grid 11) := box17503_5_gram133_run32Rows.map Grid.ofRows
private theorem box17503_5_gram133_run32_eq : (box17503_5_gram133_run24.bind (run row17503Orientation.signs 8 0xa073a09270929762a0529052703292a172a1a271a251213051203210)) = box17503_5_gram133_run32 := by decide +kernel

private def box17503_5_gram133_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram133_run32.bind (run row17503Orientation.signs 6 0xa073a09270929762a0529052))).map Grid.toRows)
private def box17503_5_gram133_run40 : Option (Grid 11) := box17503_5_gram133_run40Rows.map Grid.ofRows
private theorem box17503_5_gram133_run40_eq : (box17503_5_gram133_run32.bind (run row17503Orientation.signs 6 0xa073a09270929762a0529052)) = box17503_5_gram133_run40 := by decide +kernel

private theorem box17503_5_gram133_run : box17503_5_gram132_left.bind (run row17503Orientation.signs 46 0xa073a09270929762a0529052703292a172a1a271a25121305120321021a951a87296927697a192a172a1a9802130321021a9927697a172a190a121a0a98050a890a1a0414031a98090a14381a980918484a190a1a981a381a341a041) = box17503_5_gram133_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0xa073a09270929762a0529052703292a172a1a271a25121305120321021a951a87296927697a192a172a1a9802130321021a9927697a172a190a121a0a98050a890a1a0414031a98090a14381a980918484a190a1a981a381a341a041 box17503_5_gram133_run0_eq (run_from_eq row17503Orientation.signs 8 30 0xa073a09270929762a0529052703292a172a1a271a25121305120321021a951a87296927697a192a172a1a9802130321021a9927697a172a190a121a0a98050a890a1a0414031a98090a14381 box17503_5_gram133_run8_eq (run_from_eq row17503Orientation.signs 8 22 0xa073a09270929762a0529052703292a172a1a271a25121305120321021a951a87296927697a192a172a1a9802130321021a9927697a172a190a121a0 box17503_5_gram133_run16_eq (run_from_eq row17503Orientation.signs 8 14 0xa073a09270929762a0529052703292a172a1a271a25121305120321021a951a87296927697a192a172a1a980 box17503_5_gram133_run24_eq (run_from_eq row17503Orientation.signs 8 6 0xa073a09270929762a0529052703292a172a1a271a251213051203210 box17503_5_gram133_run32_eq (box17503_5_gram133_run40_eq)))))

def box17503_5_gram133 : Tree 11 := .close 46 0xa073a09270929762a0529052703292a172a1a271a25121305120321021a951a87296927697a192a172a1a9802130321021a9927697a172a190a121a0a98050a890a1a0414031a98090a14381a980918484a190a1a981a381a341a041
private theorem box17503_5_gram133_checked : box17503_5_gram133.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram132_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram133_run (by decide +kernel)

private def box17503_5_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram132_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_5_gram134_run0 : Option (Grid 11) := box17503_5_gram134_run0Rows.map Grid.ofRows
private theorem box17503_5_gram134_run0_eq : (box17503_5_gram132_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_5_gram134_run0 := by decide +kernel

private theorem box17503_5_gram134_run : box17503_5_gram132_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_5_gram134_run0 :=
  box17503_5_gram134_run0_eq

private def box17503_5_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram134_run0 0 0 1 8 (159705755286427) false).map Grid.toRows)
private def box17503_5_gram134_left : Option (Grid 11) := box17503_5_gram134_leftRows.map Grid.ofRows
private theorem box17503_5_gram134_left_eq : splitChild? row17503Orientation.signs box17503_5_gram134_run0 0 0 1 8 (159705755286427) false = box17503_5_gram134_left := by decide +kernel

private def box17503_5_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram134_run0 0 0 1 8 (159705755286427) true).map Grid.toRows)
private def box17503_5_gram134_right : Option (Grid 11) := box17503_5_gram134_rightRows.map Grid.ofRows
private theorem box17503_5_gram134_right_eq : splitChild? row17503Orientation.signs box17503_5_gram134_run0 0 0 1 8 (159705755286427) true = box17503_5_gram134_right := by decide +kernel

private def box17503_5_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram134_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a980512051a850a8918484a190a1a0818031a980))).map Grid.toRows)
private def box17503_5_gram135_run0 : Option (Grid 11) := box17503_5_gram135_run0Rows.map Grid.ofRows
private theorem box17503_5_gram135_run0_eq : (box17503_5_gram134_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a980512051a850a8918484a190a1a0818031a980)) = box17503_5_gram135_run0 := by decide +kernel

private def box17503_5_gram135_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram135_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a9805120))).map Grid.toRows)
private def box17503_5_gram135_run8 : Option (Grid 11) := box17503_5_gram135_run8Rows.map Grid.ofRows
private theorem box17503_5_gram135_run8_eq : (box17503_5_gram135_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a9805120)) = box17503_5_gram135_run8 := by decide +kernel

private theorem box17503_5_gram135_run : box17503_5_gram134_left.bind (run row17503Orientation.signs 16 0x927697a192a172a1a25121a0a980512051a850a8918484a190a1a0818031a980) = box17503_5_gram135_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x927697a192a172a1a25121a0a980512051a850a8918484a190a1a0818031a980 box17503_5_gram135_run0_eq (box17503_5_gram135_run8_eq)

def box17503_5_gram135 : Tree 11 := .close 16 0x927697a192a172a1a25121a0a980512051a850a8918484a190a1a0818031a980
private theorem box17503_5_gram135_checked : box17503_5_gram135.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram134_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram135_run (by decide +kernel)

private def box17503_5_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram134_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a980512091a851a850a8908484a190a140a1a981a08184318031))).map Grid.toRows)
private def box17503_5_gram136_run0 : Option (Grid 11) := box17503_5_gram136_run0Rows.map Grid.ofRows
private theorem box17503_5_gram136_run0_eq : (box17503_5_gram134_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a980512091a851a850a8908484a190a140a1a981a08184318031)) = box17503_5_gram136_run0 := by decide +kernel

private def box17503_5_gram136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram136_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a980512091a851a850a8))).map Grid.toRows)
private def box17503_5_gram136_run8 : Option (Grid 11) := box17503_5_gram136_run8Rows.map Grid.ofRows
private theorem box17503_5_gram136_run8_eq : (box17503_5_gram136_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a980512091a851a850a8)) = box17503_5_gram136_run8 := by decide +kernel

private def box17503_5_gram136_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram136_run8.bind (run row17503Orientation.signs 3 0x927697a192a1))).map Grid.toRows)
private def box17503_5_gram136_run16 : Option (Grid 11) := box17503_5_gram136_run16Rows.map Grid.ofRows
private theorem box17503_5_gram136_run16_eq : (box17503_5_gram136_run8.bind (run row17503Orientation.signs 3 0x927697a192a1)) = box17503_5_gram136_run16 := by decide +kernel

private theorem box17503_5_gram136_run : box17503_5_gram134_right.bind (run row17503Orientation.signs 19 0x927697a192a172a1a25121a0a980512091a851a850a8908484a190a140a1a981a08184318031) = box17503_5_gram136_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x927697a192a172a1a25121a0a980512091a851a850a8908484a190a140a1a981a08184318031 box17503_5_gram136_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x927697a192a172a1a25121a0a980512091a851a850a8 box17503_5_gram136_run8_eq (box17503_5_gram136_run16_eq))

def box17503_5_gram136 : Tree 11 := .close 19 0x927697a192a172a1a25121a0a980512091a851a850a8908484a190a140a1a981a08184318031
private theorem box17503_5_gram136_checked : box17503_5_gram136.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram134_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram136_run (by decide +kernel)

def box17503_5_gram134 : Tree 11 := .split 1 0xa041 1 8 (159705755286427) box17503_5_gram135 box17503_5_gram136
private theorem box17503_5_gram134_checked : box17503_5_gram134.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram132_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram134_run box17503_5_gram134_left_eq box17503_5_gram134_right_eq box17503_5_gram135_checked box17503_5_gram136_checked

def box17503_5_gram132 : Tree 11 := .split 7 0x403190839381438191a884a1a081 1 10 (56349978900044) box17503_5_gram133 box17503_5_gram134
private theorem box17503_5_gram132_checked : box17503_5_gram132.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram131_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram132_run box17503_5_gram132_left_eq box17503_5_gram132_right_eq box17503_5_gram133_checked box17503_5_gram134_checked

private theorem box17503_5_gram137_run : box17503_5_gram131_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram131_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram131_right

private def box17503_5_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram131_right 0 0 1 10 (56349978900044) false).map Grid.toRows)
private def box17503_5_gram137_left : Option (Grid 11) := box17503_5_gram137_leftRows.map Grid.ofRows
private theorem box17503_5_gram137_left_eq : splitChild? row17503Orientation.signs box17503_5_gram131_right 0 0 1 10 (56349978900044) false = box17503_5_gram137_left := by decide +kernel

private def box17503_5_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram131_right 0 0 1 10 (56349978900044) true).map Grid.toRows)
private def box17503_5_gram137_right : Option (Grid 11) := box17503_5_gram137_rightRows.map Grid.ofRows
private theorem box17503_5_gram137_right_eq : splitChild? row17503Orientation.signs box17503_5_gram131_right 0 0 1 10 (56349978900044) true = box17503_5_gram137_right := by decide +kernel

private def box17503_5_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram137_left.bind (run row17503Orientation.signs 8 0xa192a94242a1a2514251a92121305120321021a94298927654a172a1a25151a897a1a941512050a8918484a1a081a041))).map Grid.toRows)
private def box17503_5_gram138_run0 : Option (Grid 11) := box17503_5_gram138_run0Rows.map Grid.ofRows
private theorem box17503_5_gram138_run0_eq : (box17503_5_gram137_left.bind (run row17503Orientation.signs 8 0xa192a94242a1a2514251a92121305120321021a94298927654a172a1a25151a897a1a941512050a8918484a1a081a041)) = box17503_5_gram138_run0 := by decide +kernel

private def box17503_5_gram138_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram138_run0.bind (run row17503Orientation.signs 8 0xa192a94242a1a2514251a92121305120321021a94298927654a172a1a25151a8))).map Grid.toRows)
private def box17503_5_gram138_run8 : Option (Grid 11) := box17503_5_gram138_run8Rows.map Grid.ofRows
private theorem box17503_5_gram138_run8_eq : (box17503_5_gram138_run0.bind (run row17503Orientation.signs 8 0xa192a94242a1a2514251a92121305120321021a94298927654a172a1a25151a8)) = box17503_5_gram138_run8 := by decide +kernel

private def box17503_5_gram138_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram138_run8.bind (run row17503Orientation.signs 8 0xa192a94242a1a2514251a92121305120))).map Grid.toRows)
private def box17503_5_gram138_run16 : Option (Grid 11) := box17503_5_gram138_run16Rows.map Grid.ofRows
private theorem box17503_5_gram138_run16_eq : (box17503_5_gram138_run8.bind (run row17503Orientation.signs 8 0xa192a94242a1a2514251a92121305120)) = box17503_5_gram138_run16 := by decide +kernel

private theorem box17503_5_gram138_run : box17503_5_gram137_left.bind (run row17503Orientation.signs 24 0xa192a94242a1a2514251a92121305120321021a94298927654a172a1a25151a897a1a941512050a8918484a1a081a041) = box17503_5_gram138_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa192a94242a1a2514251a92121305120321021a94298927654a172a1a25151a897a1a941512050a8918484a1a081a041 box17503_5_gram138_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa192a94242a1a2514251a92121305120321021a94298927654a172a1a25151a8 box17503_5_gram138_run8_eq (box17503_5_gram138_run16_eq))

def box17503_5_gram138 : Tree 11 := .close 24 0xa192a94242a1a2514251a92121305120321021a94298927654a172a1a25151a897a1a941512050a8918484a1a081a041
private theorem box17503_5_gram138_checked : box17503_5_gram138.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram137_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram138_run (by decide +kernel)

private def box17503_5_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram137_right.bind (run row17503Orientation.signs 8 0x512050a8a0414031908393814381918484a1a081))).map Grid.toRows)
private def box17503_5_gram139_run0 : Option (Grid 11) := box17503_5_gram139_run0Rows.map Grid.ofRows
private theorem box17503_5_gram139_run0_eq : (box17503_5_gram137_right.bind (run row17503Orientation.signs 8 0x512050a8a0414031908393814381918484a1a081)) = box17503_5_gram139_run0 := by decide +kernel

private def box17503_5_gram139_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram139_run0.bind (run row17503Orientation.signs 2 0x512050a8))).map Grid.toRows)
private def box17503_5_gram139_run8 : Option (Grid 11) := box17503_5_gram139_run8Rows.map Grid.ofRows
private theorem box17503_5_gram139_run8_eq : (box17503_5_gram139_run0.bind (run row17503Orientation.signs 2 0x512050a8)) = box17503_5_gram139_run8 := by decide +kernel

private theorem box17503_5_gram139_run : box17503_5_gram137_right.bind (run row17503Orientation.signs 10 0x512050a8a0414031908393814381918484a1a081) = box17503_5_gram139_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x512050a8a0414031908393814381918484a1a081 box17503_5_gram139_run0_eq (box17503_5_gram139_run8_eq)

private def box17503_5_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram139_run8 0 0 1 8 (159705755286427) false).map Grid.toRows)
private def box17503_5_gram139_left : Option (Grid 11) := box17503_5_gram139_leftRows.map Grid.ofRows
private theorem box17503_5_gram139_left_eq : splitChild? row17503Orientation.signs box17503_5_gram139_run8 0 0 1 8 (159705755286427) false = box17503_5_gram139_left := by decide +kernel

private def box17503_5_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram139_run8 0 0 1 8 (159705755286427) true).map Grid.toRows)
private def box17503_5_gram139_right : Option (Grid 11) := box17503_5_gram139_rightRows.map Grid.ofRows
private theorem box17503_5_gram139_right_eq : splitChild? row17503Orientation.signs box17503_5_gram139_run8 0 0 1 8 (159705755286427) true = box17503_5_gram139_right := by decide +kernel

private def box17503_5_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram139_left.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a25121a0a98051a8918484a1a0818031))).map Grid.toRows)
private def box17503_5_gram140_run0 : Option (Grid 11) := box17503_5_gram140_run0Rows.map Grid.ofRows
private theorem box17503_5_gram140_run0_eq : (box17503_5_gram139_left.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a25121a0a98051a8918484a1a0818031)) = box17503_5_gram140_run0 := by decide +kernel

private def box17503_5_gram140_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram140_run0.bind (run row17503Orientation.signs 5 0x9276976297a192a172a1))).map Grid.toRows)
private def box17503_5_gram140_run8 : Option (Grid 11) := box17503_5_gram140_run8Rows.map Grid.ofRows
private theorem box17503_5_gram140_run8_eq : (box17503_5_gram140_run0.bind (run row17503Orientation.signs 5 0x9276976297a192a172a1)) = box17503_5_gram140_run8 := by decide +kernel

private theorem box17503_5_gram140_run : box17503_5_gram139_left.bind (run row17503Orientation.signs 13 0x9276976297a192a172a1a25121a0a98051a8918484a1a0818031) = box17503_5_gram140_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x9276976297a192a172a1a25121a0a98051a8918484a1a0818031 box17503_5_gram140_run0_eq (box17503_5_gram140_run8_eq)

def box17503_5_gram140 : Tree 11 := .close 13 0x9276976297a192a172a1a25121a0a98051a8918484a1a0818031
private theorem box17503_5_gram140_checked : box17503_5_gram140.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram139_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram140_run (by decide +kernel)

private def box17503_5_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram139_right.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0a980512051a850a8918490a1a981a0818031))).map Grid.toRows)
private def box17503_5_gram141_run0 : Option (Grid 11) := box17503_5_gram141_run0Rows.map Grid.ofRows
private theorem box17503_5_gram141_run0_eq : (box17503_5_gram139_right.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0a980512051a850a8918490a1a981a0818031)) = box17503_5_gram141_run0 := by decide +kernel

private def box17503_5_gram141_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram141_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0a980))).map Grid.toRows)
private def box17503_5_gram141_run8 : Option (Grid 11) := box17503_5_gram141_run8Rows.map Grid.ofRows
private theorem box17503_5_gram141_run8_eq : (box17503_5_gram141_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0a980)) = box17503_5_gram141_run8 := by decide +kernel

private def box17503_5_gram141_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram141_run8.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_5_gram141_run16 : Option (Grid 11) := box17503_5_gram141_run16Rows.map Grid.ofRows
private theorem box17503_5_gram141_run16_eq : (box17503_5_gram141_run8.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_5_gram141_run16 := by decide +kernel

private theorem box17503_5_gram141_run : box17503_5_gram139_right.bind (run row17503Orientation.signs 17 0x21a77296a28597a192a1a25182a021a0a980512051a850a8918490a1a981a0818031) = box17503_5_gram141_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x21a77296a28597a192a1a25182a021a0a980512051a850a8918490a1a981a0818031 box17503_5_gram141_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x21a77296a28597a192a1a25182a021a0a980 box17503_5_gram141_run8_eq (box17503_5_gram141_run16_eq))

def box17503_5_gram141 : Tree 11 := .close 17 0x21a77296a28597a192a1a25182a021a0a980512051a850a8918490a1a981a0818031
private theorem box17503_5_gram141_checked : box17503_5_gram141.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram139_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram141_run (by decide +kernel)

def box17503_5_gram139 : Tree 11 := .split 10 0x512050a8a0414031908393814381918484a1a081 1 8 (159705755286427) box17503_5_gram140 box17503_5_gram141
private theorem box17503_5_gram139_checked : box17503_5_gram139.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram137_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram139_run box17503_5_gram139_left_eq box17503_5_gram139_right_eq box17503_5_gram140_checked box17503_5_gram141_checked

def box17503_5_gram137 : Tree 11 := .split 0 0x0 1 10 (56349978900044) box17503_5_gram138 box17503_5_gram139
private theorem box17503_5_gram137_checked : box17503_5_gram137.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram131_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram137_run box17503_5_gram137_left_eq box17503_5_gram137_right_eq box17503_5_gram138_checked box17503_5_gram139_checked

def box17503_5_gram131 : Tree 11 := .split 4 0x4031438184a18031 8 10 (-158493211937339) box17503_5_gram132 box17503_5_gram137
private theorem box17503_5_gram131_checked : box17503_5_gram131.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram130_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram131_run box17503_5_gram131_left_eq box17503_5_gram131_right_eq box17503_5_gram132_checked box17503_5_gram137_checked

private def box17503_5_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram130_right.bind (run row17503Orientation.signs 8 0xa04140314381904191a884a140a1a08184318031))).map Grid.toRows)
private def box17503_5_gram142_run0 : Option (Grid 11) := box17503_5_gram142_run0Rows.map Grid.ofRows
private theorem box17503_5_gram142_run0_eq : (box17503_5_gram130_right.bind (run row17503Orientation.signs 8 0xa04140314381904191a884a140a1a08184318031)) = box17503_5_gram142_run0 := by decide +kernel

private def box17503_5_gram142_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram142_run0.bind (run row17503Orientation.signs 2 0xa0414031))).map Grid.toRows)
private def box17503_5_gram142_run8 : Option (Grid 11) := box17503_5_gram142_run8Rows.map Grid.ofRows
private theorem box17503_5_gram142_run8_eq : (box17503_5_gram142_run0.bind (run row17503Orientation.signs 2 0xa0414031)) = box17503_5_gram142_run8 := by decide +kernel

private theorem box17503_5_gram142_run : box17503_5_gram130_right.bind (run row17503Orientation.signs 10 0xa04140314381904191a884a140a1a08184318031) = box17503_5_gram142_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa04140314381904191a884a140a1a08184318031 box17503_5_gram142_run0_eq (box17503_5_gram142_run8_eq)

private def box17503_5_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram142_run8 0 0 8 10 (-158493211937339) false).map Grid.toRows)
private def box17503_5_gram142_left : Option (Grid 11) := box17503_5_gram142_leftRows.map Grid.ofRows
private theorem box17503_5_gram142_left_eq : splitChild? row17503Orientation.signs box17503_5_gram142_run8 0 0 8 10 (-158493211937339) false = box17503_5_gram142_left := by decide +kernel

private def box17503_5_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram142_run8 0 0 8 10 (-158493211937339) true).map Grid.toRows)
private def box17503_5_gram142_right : Option (Grid 11) := box17503_5_gram142_rightRows.map Grid.ofRows
private theorem box17503_5_gram142_right_eq : splitChild? row17503Orientation.signs box17503_5_gram142_run8 0 0 8 10 (-158493211937339) true = box17503_5_gram142_right := by decide +kernel

private def box17503_5_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram142_left.bind (run row17503Orientation.signs 8 0xa271a251512021a97296927697a192a172a121a0a98051a850a8908484a190a140a1a981a081))).map Grid.toRows)
private def box17503_5_gram143_run0 : Option (Grid 11) := box17503_5_gram143_run0Rows.map Grid.ofRows
private theorem box17503_5_gram143_run0_eq : (box17503_5_gram142_left.bind (run row17503Orientation.signs 8 0xa271a251512021a97296927697a192a172a121a0a98051a850a8908484a190a140a1a981a081)) = box17503_5_gram143_run0 := by decide +kernel

private def box17503_5_gram143_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram143_run0.bind (run row17503Orientation.signs 8 0xa271a251512021a97296927697a192a172a121a0a980))).map Grid.toRows)
private def box17503_5_gram143_run8 : Option (Grid 11) := box17503_5_gram143_run8Rows.map Grid.ofRows
private theorem box17503_5_gram143_run8_eq : (box17503_5_gram143_run0.bind (run row17503Orientation.signs 8 0xa271a251512021a97296927697a192a172a121a0a980)) = box17503_5_gram143_run8 := by decide +kernel

private def box17503_5_gram143_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram143_run8.bind (run row17503Orientation.signs 3 0xa271a2515120))).map Grid.toRows)
private def box17503_5_gram143_run16 : Option (Grid 11) := box17503_5_gram143_run16Rows.map Grid.ofRows
private theorem box17503_5_gram143_run16_eq : (box17503_5_gram143_run8.bind (run row17503Orientation.signs 3 0xa271a2515120)) = box17503_5_gram143_run16 := by decide +kernel

private theorem box17503_5_gram143_run : box17503_5_gram142_left.bind (run row17503Orientation.signs 19 0xa271a251512021a97296927697a192a172a121a0a98051a850a8908484a190a140a1a981a081) = box17503_5_gram143_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa271a251512021a97296927697a192a172a121a0a98051a850a8908484a190a140a1a981a081 box17503_5_gram143_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa271a251512021a97296927697a192a172a121a0a980 box17503_5_gram143_run8_eq (box17503_5_gram143_run16_eq))

def box17503_5_gram143 : Tree 11 := .close 19 0xa271a251512021a97296927697a192a172a121a0a98051a850a8908484a190a140a1a981a081
private theorem box17503_5_gram143_checked : box17503_5_gram143.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram142_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram143_run (by decide +kernel)

private def box17503_5_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram142_right.bind (run row17503Orientation.signs 3 0x321021a091a8))).map Grid.toRows)
private def box17503_5_gram144_run0 : Option (Grid 11) := box17503_5_gram144_run0Rows.map Grid.ofRows
private theorem box17503_5_gram144_run0_eq : (box17503_5_gram142_right.bind (run row17503Orientation.signs 3 0x321021a091a8)) = box17503_5_gram144_run0 := by decide +kernel

private theorem box17503_5_gram144_run : box17503_5_gram142_right.bind (run row17503Orientation.signs 3 0x321021a091a8) = box17503_5_gram144_run0 :=
  box17503_5_gram144_run0_eq

private def box17503_5_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram144_run0 0 0 1 10 (56349978900044) false).map Grid.toRows)
private def box17503_5_gram144_left : Option (Grid 11) := box17503_5_gram144_leftRows.map Grid.ofRows
private theorem box17503_5_gram144_left_eq : splitChild? row17503Orientation.signs box17503_5_gram144_run0 0 0 1 10 (56349978900044) false = box17503_5_gram144_left := by decide +kernel

private def box17503_5_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram144_run0 0 0 1 10 (56349978900044) true).map Grid.toRows)
private def box17503_5_gram144_right : Option (Grid 11) := box17503_5_gram144_rightRows.map Grid.ofRows
private theorem box17503_5_gram144_right_eq : splitChild? row17503Orientation.signs box17503_5_gram144_run0 0 0 1 10 (56349978900044) true = box17503_5_gram144_right := by decide +kernel

private def box17503_5_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram144_left.bind (run row17503Orientation.signs 8 0x83212130321032a82198927682a572a1a271a25121a05120a31051a850a8729697a192a1a941a04121a0))).map Grid.toRows)
private def box17503_5_gram145_run0 : Option (Grid 11) := box17503_5_gram145_run0Rows.map Grid.ofRows
private theorem box17503_5_gram145_run0_eq : (box17503_5_gram144_left.bind (run row17503Orientation.signs 8 0x83212130321032a82198927682a572a1a271a25121a05120a31051a850a8729697a192a1a941a04121a0)) = box17503_5_gram145_run0 := by decide +kernel

private def box17503_5_gram145_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram145_run0.bind (run row17503Orientation.signs 8 0x83212130321032a82198927682a572a1a271a25121a05120a310))).map Grid.toRows)
private def box17503_5_gram145_run8 : Option (Grid 11) := box17503_5_gram145_run8Rows.map Grid.ofRows
private theorem box17503_5_gram145_run8_eq : (box17503_5_gram145_run0.bind (run row17503Orientation.signs 8 0x83212130321032a82198927682a572a1a271a25121a05120a310)) = box17503_5_gram145_run8 := by decide +kernel

private def box17503_5_gram145_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram145_run8.bind (run row17503Orientation.signs 5 0x83212130321032a82198))).map Grid.toRows)
private def box17503_5_gram145_run16 : Option (Grid 11) := box17503_5_gram145_run16Rows.map Grid.ofRows
private theorem box17503_5_gram145_run16_eq : (box17503_5_gram145_run8.bind (run row17503Orientation.signs 5 0x83212130321032a82198)) = box17503_5_gram145_run16 := by decide +kernel

private theorem box17503_5_gram145_run : box17503_5_gram144_left.bind (run row17503Orientation.signs 21 0x83212130321032a82198927682a572a1a271a25121a05120a31051a850a8729697a192a1a941a04121a0) = box17503_5_gram145_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x83212130321032a82198927682a572a1a271a25121a05120a31051a850a8729697a192a1a941a04121a0 box17503_5_gram145_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x83212130321032a82198927682a572a1a271a25121a05120a310 box17503_5_gram145_run8_eq (box17503_5_gram145_run16_eq))

def box17503_5_gram145 : Tree 11 := .close 21 0x83212130321032a82198927682a572a1a271a25121a05120a31051a850a8729697a192a1a941a04121a0
private theorem box17503_5_gram145_checked : box17503_5_gram145.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram144_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram145_run (by decide +kernel)

private def box17503_5_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram144_right.bind (run row17503Orientation.signs 8 0x752121a0512021a972969276a28597a175a192a172a1a941823121a0512091a851a850a8a081))).map Grid.toRows)
private def box17503_5_gram146_run0 : Option (Grid 11) := box17503_5_gram146_run0Rows.map Grid.ofRows
private theorem box17503_5_gram146_run0_eq : (box17503_5_gram144_right.bind (run row17503Orientation.signs 8 0x752121a0512021a972969276a28597a175a192a172a1a941823121a0512091a851a850a8a081)) = box17503_5_gram146_run0 := by decide +kernel

private def box17503_5_gram146_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram146_run0.bind (run row17503Orientation.signs 8 0x752121a0512021a972969276a28597a175a192a172a1))).map Grid.toRows)
private def box17503_5_gram146_run8 : Option (Grid 11) := box17503_5_gram146_run8Rows.map Grid.ofRows
private theorem box17503_5_gram146_run8_eq : (box17503_5_gram146_run0.bind (run row17503Orientation.signs 8 0x752121a0512021a972969276a28597a175a192a172a1)) = box17503_5_gram146_run8 := by decide +kernel

private def box17503_5_gram146_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram146_run8.bind (run row17503Orientation.signs 3 0x752121a05120))).map Grid.toRows)
private def box17503_5_gram146_run16 : Option (Grid 11) := box17503_5_gram146_run16Rows.map Grid.ofRows
private theorem box17503_5_gram146_run16_eq : (box17503_5_gram146_run8.bind (run row17503Orientation.signs 3 0x752121a05120)) = box17503_5_gram146_run16 := by decide +kernel

private theorem box17503_5_gram146_run : box17503_5_gram144_right.bind (run row17503Orientation.signs 19 0x752121a0512021a972969276a28597a175a192a172a1a941823121a0512091a851a850a8a081) = box17503_5_gram146_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x752121a0512021a972969276a28597a175a192a172a1a941823121a0512091a851a850a8a081 box17503_5_gram146_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x752121a0512021a972969276a28597a175a192a172a1 box17503_5_gram146_run8_eq (box17503_5_gram146_run16_eq))

def box17503_5_gram146 : Tree 11 := .close 19 0x752121a0512021a972969276a28597a175a192a172a1a941823121a0512091a851a850a8a081
private theorem box17503_5_gram146_checked : box17503_5_gram146.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram144_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram146_run (by decide +kernel)

def box17503_5_gram144 : Tree 11 := .split 3 0x321021a091a8 1 10 (56349978900044) box17503_5_gram145 box17503_5_gram146
private theorem box17503_5_gram144_checked : box17503_5_gram144.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram142_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram144_run box17503_5_gram144_left_eq box17503_5_gram144_right_eq box17503_5_gram145_checked box17503_5_gram146_checked

def box17503_5_gram142 : Tree 11 := .split 10 0xa04140314381904191a884a140a1a08184318031 8 10 (-158493211937339) box17503_5_gram143 box17503_5_gram144
private theorem box17503_5_gram142_checked : box17503_5_gram142.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram130_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram142_run box17503_5_gram142_left_eq box17503_5_gram142_right_eq box17503_5_gram143_checked box17503_5_gram144_checked

def box17503_5_gram130 : Tree 11 := .split 2 0xa28582a5 1 8 (172069478299726) box17503_5_gram131 box17503_5_gram142
private theorem box17503_5_gram130_checked : box17503_5_gram130.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram126_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram130_run box17503_5_gram130_left_eq box17503_5_gram130_right_eq box17503_5_gram131_checked box17503_5_gram142_checked

def box17503_5_gram126 : Tree 11 := .split 0 0x0 8 10 (-171261116067001) box17503_5_gram127 box17503_5_gram130
private theorem box17503_5_gram126_checked : box17503_5_gram126.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram125_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram126_run box17503_5_gram126_left_eq box17503_5_gram126_right_eq box17503_5_gram127_checked box17503_5_gram130_checked

private theorem box17503_5_gram147_run : box17503_5_gram125_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram125_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram125_right

private def box17503_5_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram125_right 0 0 8 10 (-171261116067001) false).map Grid.toRows)
private def box17503_5_gram147_left : Option (Grid 11) := box17503_5_gram147_leftRows.map Grid.ofRows
private theorem box17503_5_gram147_left_eq : splitChild? row17503Orientation.signs box17503_5_gram125_right 0 0 8 10 (-171261116067001) false = box17503_5_gram147_left := by decide +kernel

private def box17503_5_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram125_right 0 0 8 10 (-171261116067001) true).map Grid.toRows)
private def box17503_5_gram147_right : Option (Grid 11) := box17503_5_gram147_rightRows.map Grid.ofRows
private theorem box17503_5_gram147_right_eq : splitChild? row17503Orientation.signs box17503_5_gram125_right 0 0 8 10 (-171261116067001) true = box17503_5_gram147_right := by decide +kernel

private def box17503_5_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram147_left.bind (run row17503Orientation.signs 3 0xa94191a884a1))).map Grid.toRows)
private def box17503_5_gram148_run0 : Option (Grid 11) := box17503_5_gram148_run0Rows.map Grid.ofRows
private theorem box17503_5_gram148_run0_eq : (box17503_5_gram147_left.bind (run row17503Orientation.signs 3 0xa94191a884a1)) = box17503_5_gram148_run0 := by decide +kernel

private theorem box17503_5_gram148_run : box17503_5_gram147_left.bind (run row17503Orientation.signs 3 0xa94191a884a1) = box17503_5_gram148_run0 :=
  box17503_5_gram148_run0_eq

private def box17503_5_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram148_run0 0 0 1 8 (172069478299726) false).map Grid.toRows)
private def box17503_5_gram148_left : Option (Grid 11) := box17503_5_gram148_leftRows.map Grid.ofRows
private theorem box17503_5_gram148_left_eq : splitChild? row17503Orientation.signs box17503_5_gram148_run0 0 0 1 8 (172069478299726) false = box17503_5_gram148_left := by decide +kernel

private def box17503_5_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram148_run0 0 0 1 8 (172069478299726) true).map Grid.toRows)
private def box17503_5_gram148_right : Option (Grid 11) := box17503_5_gram148_rightRows.map Grid.ofRows
private theorem box17503_5_gram148_right_eq : splitChild? row17503Orientation.signs box17503_5_gram148_run0 0 0 1 8 (172069478299726) true = box17503_5_gram148_right := by decide +kernel

private def box17503_5_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram148_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a2718231218082a5a2713210729697a192a121a0718387a1a04140314381a0818031))).map Grid.toRows)
private def box17503_5_gram149_run0 : Option (Grid 11) := box17503_5_gram149_run0Rows.map Grid.ofRows
private theorem box17503_5_gram149_run0_eq : (box17503_5_gram148_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a2718231218082a5a2713210729697a192a121a0718387a1a04140314381a0818031)) = box17503_5_gram149_run0 := by decide +kernel

private def box17503_5_gram149_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram149_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a2718231218082a5a2713210729697a192a1))).map Grid.toRows)
private def box17503_5_gram149_run8 : Option (Grid 11) := box17503_5_gram149_run8Rows.map Grid.ofRows
private theorem box17503_5_gram149_run8_eq : (box17503_5_gram149_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a2718231218082a5a2713210729697a192a1)) = box17503_5_gram149_run8 := by decide +kernel

private def box17503_5_gram149_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram149_run8.bind (run row17503Orientation.signs 5 0x21a77296a28592a1a271))).map Grid.toRows)
private def box17503_5_gram149_run16 : Option (Grid 11) := box17503_5_gram149_run16Rows.map Grid.ofRows
private theorem box17503_5_gram149_run16_eq : (box17503_5_gram149_run8.bind (run row17503Orientation.signs 5 0x21a77296a28592a1a271)) = box17503_5_gram149_run16 := by decide +kernel

private theorem box17503_5_gram149_run : box17503_5_gram148_left.bind (run row17503Orientation.signs 21 0x21a77296a28592a1a2718231218082a5a2713210729697a192a121a0718387a1a04140314381a0818031) = box17503_5_gram149_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x21a77296a28592a1a2718231218082a5a2713210729697a192a121a0718387a1a04140314381a0818031 box17503_5_gram149_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x21a77296a28592a1a2718231218082a5a2713210729697a192a1 box17503_5_gram149_run8_eq (box17503_5_gram149_run16_eq))

def box17503_5_gram149 : Tree 11 := .close 21 0x21a77296a28592a1a2718231218082a5a2713210729697a192a121a0718387a1a04140314381a0818031
private theorem box17503_5_gram149_checked : box17503_5_gram149.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram148_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram149_run (by decide +kernel)

private def box17503_5_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram148_right.bind (run row17503Orientation.signs 2 0xa0848431))).map Grid.toRows)
private def box17503_5_gram150_run0 : Option (Grid 11) := box17503_5_gram150_run0Rows.map Grid.ofRows
private theorem box17503_5_gram150_run0_eq : (box17503_5_gram148_right.bind (run row17503Orientation.signs 2 0xa0848431)) = box17503_5_gram150_run0 := by decide +kernel

private theorem box17503_5_gram150_run : box17503_5_gram148_right.bind (run row17503Orientation.signs 2 0xa0848431) = box17503_5_gram150_run0 :=
  box17503_5_gram150_run0_eq

def box17503_5_gram150 : Tree 11 := .close 2 0xa0848431
private theorem box17503_5_gram150_checked : box17503_5_gram150.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram148_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram150_run (by decide +kernel)

def box17503_5_gram148 : Tree 11 := .split 3 0xa94191a884a1 1 8 (172069478299726) box17503_5_gram149 box17503_5_gram150
private theorem box17503_5_gram148_checked : box17503_5_gram148.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram147_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram148_run box17503_5_gram148_left_eq box17503_5_gram148_right_eq box17503_5_gram149_checked box17503_5_gram150_checked

private def box17503_5_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram147_right.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_5_gram151_run0 : Option (Grid 11) := box17503_5_gram151_run0Rows.map Grid.ofRows
private theorem box17503_5_gram151_run0_eq : (box17503_5_gram147_right.bind (run row17503Orientation.signs 1 0xa285)) = box17503_5_gram151_run0 := by decide +kernel

private theorem box17503_5_gram151_run : box17503_5_gram147_right.bind (run row17503Orientation.signs 1 0xa285) = box17503_5_gram151_run0 :=
  box17503_5_gram151_run0_eq

private def box17503_5_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram151_run0 0 0 1 8 (172069478299726) false).map Grid.toRows)
private def box17503_5_gram151_left : Option (Grid 11) := box17503_5_gram151_leftRows.map Grid.ofRows
private theorem box17503_5_gram151_left_eq : splitChild? row17503Orientation.signs box17503_5_gram151_run0 0 0 1 8 (172069478299726) false = box17503_5_gram151_left := by decide +kernel

private def box17503_5_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram151_run0 0 0 1 8 (172069478299726) true).map Grid.toRows)
private def box17503_5_gram151_right : Option (Grid 11) := box17503_5_gram151_rightRows.map Grid.ofRows
private theorem box17503_5_gram151_right_eq : splitChild? row17503Orientation.signs box17503_5_gram151_run0 0 0 1 8 (172069478299726) true = box17503_5_gram151_right := by decide +kernel

private def box17503_5_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram151_left.bind (run row17503Orientation.signs 3 0x403143818031))).map Grid.toRows)
private def box17503_5_gram152_run0 : Option (Grid 11) := box17503_5_gram152_run0Rows.map Grid.ofRows
private theorem box17503_5_gram152_run0_eq : (box17503_5_gram151_left.bind (run row17503Orientation.signs 3 0x403143818031)) = box17503_5_gram152_run0 := by decide +kernel

private theorem box17503_5_gram152_run : box17503_5_gram151_left.bind (run row17503Orientation.signs 3 0x403143818031) = box17503_5_gram152_run0 :=
  box17503_5_gram152_run0_eq

private def box17503_5_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram152_run0 0 0 1 10 (81885787159368) false).map Grid.toRows)
private def box17503_5_gram152_left : Option (Grid 11) := box17503_5_gram152_leftRows.map Grid.ofRows
private theorem box17503_5_gram152_left_eq : splitChild? row17503Orientation.signs box17503_5_gram152_run0 0 0 1 10 (81885787159368) false = box17503_5_gram152_left := by decide +kernel

private def box17503_5_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram152_run0 0 0 1 10 (81885787159368) true).map Grid.toRows)
private def box17503_5_gram152_right : Option (Grid 11) := box17503_5_gram152_rightRows.map Grid.ofRows
private theorem box17503_5_gram152_right_eq : splitChild? row17503Orientation.signs box17503_5_gram152_run0 0 0 1 10 (81885787159368) true = box17503_5_gram152_right := by decide +kernel

private def box17503_5_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram152_left.bind (run row17503Orientation.signs 5 0xa04140314381904184a1))).map Grid.toRows)
private def box17503_5_gram153_run0 : Option (Grid 11) := box17503_5_gram153_run0Rows.map Grid.ofRows
private theorem box17503_5_gram153_run0_eq : (box17503_5_gram152_left.bind (run row17503Orientation.signs 5 0xa04140314381904184a1)) = box17503_5_gram153_run0 := by decide +kernel

private theorem box17503_5_gram153_run : box17503_5_gram152_left.bind (run row17503Orientation.signs 5 0xa04140314381904184a1) = box17503_5_gram153_run0 :=
  box17503_5_gram153_run0_eq

private def box17503_5_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram153_run0 0 0 8 10 (-158493211937339) false).map Grid.toRows)
private def box17503_5_gram153_left : Option (Grid 11) := box17503_5_gram153_leftRows.map Grid.ofRows
private theorem box17503_5_gram153_left_eq : splitChild? row17503Orientation.signs box17503_5_gram153_run0 0 0 8 10 (-158493211937339) false = box17503_5_gram153_left := by decide +kernel

private def box17503_5_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram153_run0 0 0 8 10 (-158493211937339) true).map Grid.toRows)
private def box17503_5_gram153_right : Option (Grid 11) := box17503_5_gram153_rightRows.map Grid.ofRows
private theorem box17503_5_gram153_right_eq : splitChild? row17503Orientation.signs box17503_5_gram153_run0 0 0 8 10 (-158493211937339) true = box17503_5_gram153_right := by decide +kernel

private def box17503_5_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram153_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a18231218082a5718387a1a2713210729671a497a174a192a1a94121a091a8748387a184a1a081))).map Grid.toRows)
private def box17503_5_gram154_run0 : Option (Grid 11) := box17503_5_gram154_run0Rows.map Grid.ofRows
private theorem box17503_5_gram154_run0_eq : (box17503_5_gram153_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a18231218082a5718387a1a2713210729671a497a174a192a1a94121a091a8748387a184a1a081)) = box17503_5_gram154_run0 := by decide +kernel

private def box17503_5_gram154_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram154_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a18231218082a5718387a1a2713210729671a497a174a1))).map Grid.toRows)
private def box17503_5_gram154_run8 : Option (Grid 11) := box17503_5_gram154_run8Rows.map Grid.ofRows
private theorem box17503_5_gram154_run8_eq : (box17503_5_gram154_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a18231218082a5718387a1a2713210729671a497a174a1)) = box17503_5_gram154_run8 := by decide +kernel

private def box17503_5_gram154_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram154_run8.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a18231218082a5))).map Grid.toRows)
private def box17503_5_gram154_run16 : Option (Grid 11) := box17503_5_gram154_run16Rows.map Grid.ofRows
private theorem box17503_5_gram154_run16_eq : (box17503_5_gram154_run8.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a18231218082a5)) = box17503_5_gram154_run16 := by decide +kernel

private theorem box17503_5_gram154_run : box17503_5_gram153_left.bind (run row17503Orientation.signs 24 0x21a77296a28597a192a18231218082a5718387a1a2713210729671a497a174a192a1a94121a091a8748387a184a1a081) = box17503_5_gram154_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x21a77296a28597a192a18231218082a5718387a1a2713210729671a497a174a192a1a94121a091a8748387a184a1a081 box17503_5_gram154_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x21a77296a28597a192a18231218082a5718387a1a2713210729671a497a174a1 box17503_5_gram154_run8_eq (box17503_5_gram154_run16_eq))

def box17503_5_gram154 : Tree 11 := .close 24 0x21a77296a28597a192a18231218082a5718387a1a2713210729671a497a174a192a1a94121a091a8748387a184a1a081
private theorem box17503_5_gram154_checked : box17503_5_gram154.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram153_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram154_run (by decide +kernel)

private def box17503_5_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram153_right.bind (run row17503Orientation.signs 2 0xa94191a8))).map Grid.toRows)
private def box17503_5_gram155_run0 : Option (Grid 11) := box17503_5_gram155_run0Rows.map Grid.ofRows
private theorem box17503_5_gram155_run0_eq : (box17503_5_gram153_right.bind (run row17503Orientation.signs 2 0xa94191a8)) = box17503_5_gram155_run0 := by decide +kernel

private theorem box17503_5_gram155_run : box17503_5_gram153_right.bind (run row17503Orientation.signs 2 0xa94191a8) = box17503_5_gram155_run0 :=
  box17503_5_gram155_run0_eq

private def box17503_5_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram155_run0 0 0 1 8 (159705755286427) false).map Grid.toRows)
private def box17503_5_gram155_left : Option (Grid 11) := box17503_5_gram155_leftRows.map Grid.ofRows
private theorem box17503_5_gram155_left_eq : splitChild? row17503Orientation.signs box17503_5_gram155_run0 0 0 1 8 (159705755286427) false = box17503_5_gram155_left := by decide +kernel

private def box17503_5_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram155_run0 0 0 1 8 (159705755286427) true).map Grid.toRows)
private def box17503_5_gram155_right : Option (Grid 11) := box17503_5_gram155_rightRows.map Grid.ofRows
private theorem box17503_5_gram155_right_eq : splitChild? row17503Orientation.signs box17503_5_gram155_run0 0 0 1 8 (159705755286427) true = box17503_5_gram155_right := by decide +kernel

private def box17503_5_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram155_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0a980512051a850a890a1a0818031))).map Grid.toRows)
private def box17503_5_gram156_run0 : Option (Grid 11) := box17503_5_gram156_run0Rows.map Grid.ofRows
private theorem box17503_5_gram156_run0_eq : (box17503_5_gram155_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0a980512051a850a890a1a0818031)) = box17503_5_gram156_run0 := by decide +kernel

private def box17503_5_gram156_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram156_run0.bind (run row17503Orientation.signs 7 0x21a77296a28597a192a1a25182a0))).map Grid.toRows)
private def box17503_5_gram156_run8 : Option (Grid 11) := box17503_5_gram156_run8Rows.map Grid.ofRows
private theorem box17503_5_gram156_run8_eq : (box17503_5_gram156_run0.bind (run row17503Orientation.signs 7 0x21a77296a28597a192a1a25182a0)) = box17503_5_gram156_run8 := by decide +kernel

private theorem box17503_5_gram156_run : box17503_5_gram155_left.bind (run row17503Orientation.signs 15 0x21a77296a28597a192a1a25182a021a0a980512051a850a890a1a0818031) = box17503_5_gram156_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x21a77296a28597a192a1a25182a021a0a980512051a850a890a1a0818031 box17503_5_gram156_run0_eq (box17503_5_gram156_run8_eq)

def box17503_5_gram156 : Tree 11 := .close 15 0x21a77296a28597a192a1a25182a021a0a980512051a850a890a1a0818031
private theorem box17503_5_gram156_checked : box17503_5_gram156.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram155_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram156_run (by decide +kernel)

private def box17503_5_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram155_right.bind (run row17503Orientation.signs 8 0x927672a5a285824375a192a142a1a271a251752142a021a0321051a851987296954397a154a192a19381a941a041403121a0512053a891a851a850a8a3814381a081408184318031))).map Grid.toRows)
private def box17503_5_gram157_run0 : Option (Grid 11) := box17503_5_gram157_run0Rows.map Grid.ofRows
private theorem box17503_5_gram157_run0_eq : (box17503_5_gram155_right.bind (run row17503Orientation.signs 8 0x927672a5a285824375a192a142a1a271a251752142a021a0321051a851987296954397a154a192a19381a941a041403121a0512053a891a851a850a8a3814381a081408184318031)) = box17503_5_gram157_run0 := by decide +kernel

private def box17503_5_gram157_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram157_run0.bind (run row17503Orientation.signs 8 0x927672a5a285824375a192a142a1a271a251752142a021a0321051a851987296954397a154a192a19381a941a041403121a0512053a891a8))).map Grid.toRows)
private def box17503_5_gram157_run8 : Option (Grid 11) := box17503_5_gram157_run8Rows.map Grid.ofRows
private theorem box17503_5_gram157_run8_eq : (box17503_5_gram157_run0.bind (run row17503Orientation.signs 8 0x927672a5a285824375a192a142a1a271a251752142a021a0321051a851987296954397a154a192a19381a941a041403121a0512053a891a8)) = box17503_5_gram157_run8 := by decide +kernel

private def box17503_5_gram157_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram157_run8.bind (run row17503Orientation.signs 8 0x927672a5a285824375a192a142a1a271a251752142a021a0321051a851987296954397a154a192a1))).map Grid.toRows)
private def box17503_5_gram157_run16 : Option (Grid 11) := box17503_5_gram157_run16Rows.map Grid.ofRows
private theorem box17503_5_gram157_run16_eq : (box17503_5_gram157_run8.bind (run row17503Orientation.signs 8 0x927672a5a285824375a192a142a1a271a251752142a021a0321051a851987296954397a154a192a1)) = box17503_5_gram157_run16 := by decide +kernel

private def box17503_5_gram157_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram157_run16.bind (run row17503Orientation.signs 8 0x927672a5a285824375a192a142a1a271a251752142a021a0))).map Grid.toRows)
private def box17503_5_gram157_run24 : Option (Grid 11) := box17503_5_gram157_run24Rows.map Grid.ofRows
private theorem box17503_5_gram157_run24_eq : (box17503_5_gram157_run16.bind (run row17503Orientation.signs 8 0x927672a5a285824375a192a142a1a271a251752142a021a0)) = box17503_5_gram157_run24 := by decide +kernel

private def box17503_5_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram157_run24.bind (run row17503Orientation.signs 4 0x927672a5a2858243))).map Grid.toRows)
private def box17503_5_gram157_run32 : Option (Grid 11) := box17503_5_gram157_run32Rows.map Grid.ofRows
private theorem box17503_5_gram157_run32_eq : (box17503_5_gram157_run24.bind (run row17503Orientation.signs 4 0x927672a5a2858243)) = box17503_5_gram157_run32 := by decide +kernel

private theorem box17503_5_gram157_run : box17503_5_gram155_right.bind (run row17503Orientation.signs 36 0x927672a5a285824375a192a142a1a271a251752142a021a0321051a851987296954397a154a192a19381a941a041403121a0512053a891a851a850a8a3814381a081408184318031) = box17503_5_gram157_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x927672a5a285824375a192a142a1a271a251752142a021a0321051a851987296954397a154a192a19381a941a041403121a0512053a891a851a850a8a3814381a081408184318031 box17503_5_gram157_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x927672a5a285824375a192a142a1a271a251752142a021a0321051a851987296954397a154a192a19381a941a041403121a0512053a891a8 box17503_5_gram157_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x927672a5a285824375a192a142a1a271a251752142a021a0321051a851987296954397a154a192a1 box17503_5_gram157_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x927672a5a285824375a192a142a1a271a251752142a021a0 box17503_5_gram157_run24_eq (box17503_5_gram157_run32_eq))))

def box17503_5_gram157 : Tree 11 := .close 36 0x927672a5a285824375a192a142a1a271a251752142a021a0321051a851987296954397a154a192a19381a941a041403121a0512053a891a851a850a8a3814381a081408184318031
private theorem box17503_5_gram157_checked : box17503_5_gram157.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram155_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram157_run (by decide +kernel)

def box17503_5_gram155 : Tree 11 := .split 2 0xa94191a8 1 8 (159705755286427) box17503_5_gram156 box17503_5_gram157
private theorem box17503_5_gram155_checked : box17503_5_gram155.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram153_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram155_run box17503_5_gram155_left_eq box17503_5_gram155_right_eq box17503_5_gram156_checked box17503_5_gram157_checked

def box17503_5_gram153 : Tree 11 := .split 5 0xa04140314381904184a1 8 10 (-158493211937339) box17503_5_gram154 box17503_5_gram155
private theorem box17503_5_gram153_checked : box17503_5_gram153.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram152_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram153_run box17503_5_gram153_left_eq box17503_5_gram153_right_eq box17503_5_gram154_checked box17503_5_gram155_checked

private def box17503_5_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram152_right.bind (run row17503Orientation.signs 8 0xa041403174834381904191a891a451a487a184a140a1a081))).map Grid.toRows)
private def box17503_5_gram158_run0 : Option (Grid 11) := box17503_5_gram158_run0Rows.map Grid.ofRows
private theorem box17503_5_gram158_run0_eq : (box17503_5_gram152_right.bind (run row17503Orientation.signs 8 0xa041403174834381904191a891a451a487a184a140a1a081)) = box17503_5_gram158_run0 := by decide +kernel

private def box17503_5_gram158_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram158_run0.bind (run row17503Orientation.signs 4 0xa041403174834381))).map Grid.toRows)
private def box17503_5_gram158_run8 : Option (Grid 11) := box17503_5_gram158_run8Rows.map Grid.ofRows
private theorem box17503_5_gram158_run8_eq : (box17503_5_gram158_run0.bind (run row17503Orientation.signs 4 0xa041403174834381)) = box17503_5_gram158_run8 := by decide +kernel

private theorem box17503_5_gram158_run : box17503_5_gram152_right.bind (run row17503Orientation.signs 12 0xa041403174834381904191a891a451a487a184a140a1a081) = box17503_5_gram158_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa041403174834381904191a891a451a487a184a140a1a081 box17503_5_gram158_run0_eq (box17503_5_gram158_run8_eq)

private def box17503_5_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram158_run8 0 0 8 10 (-158493211937339) false).map Grid.toRows)
private def box17503_5_gram158_left : Option (Grid 11) := box17503_5_gram158_leftRows.map Grid.ofRows
private theorem box17503_5_gram158_left_eq : splitChild? row17503Orientation.signs box17503_5_gram158_run8 0 0 8 10 (-158493211937339) false = box17503_5_gram158_left := by decide +kernel

private def box17503_5_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram158_run8 0 0 8 10 (-158493211937339) true).map Grid.toRows)
private def box17503_5_gram158_right : Option (Grid 11) := box17503_5_gram158_rightRows.map Grid.ofRows
private theorem box17503_5_gram158_right_eq : splitChild? row17503Orientation.signs box17503_5_gram158_run8 0 0 8 10 (-158493211937339) true = box17503_5_gram158_right := by decide +kernel

private def box17503_5_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram158_left.bind (run row17503Orientation.signs 8 0x842142802130842032a8427682a572a1a371a2714031321064a77296a385718397a187a174a192a172a14381a94142a021a053a891a8a38571a47483718387a184a140a1a081))).map Grid.toRows)
private def box17503_5_gram159_run0 : Option (Grid 11) := box17503_5_gram159_run0Rows.map Grid.ofRows
private theorem box17503_5_gram159_run0_eq : (box17503_5_gram158_left.bind (run row17503Orientation.signs 8 0x842142802130842032a8427682a572a1a371a2714031321064a77296a385718397a187a174a192a172a14381a94142a021a053a891a8a38571a47483718387a184a140a1a081)) = box17503_5_gram159_run0 := by decide +kernel

private def box17503_5_gram159_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram159_run0.bind (run row17503Orientation.signs 8 0x842142802130842032a8427682a572a1a371a2714031321064a77296a385718397a187a174a192a172a14381a94142a021a053a891a8))).map Grid.toRows)
private def box17503_5_gram159_run8 : Option (Grid 11) := box17503_5_gram159_run8Rows.map Grid.ofRows
private theorem box17503_5_gram159_run8_eq : (box17503_5_gram159_run0.bind (run row17503Orientation.signs 8 0x842142802130842032a8427682a572a1a371a2714031321064a77296a385718397a187a174a192a172a14381a94142a021a053a891a8)) = box17503_5_gram159_run8 := by decide +kernel

private def box17503_5_gram159_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram159_run8.bind (run row17503Orientation.signs 8 0x842142802130842032a8427682a572a1a371a2714031321064a77296a385718397a187a174a1))).map Grid.toRows)
private def box17503_5_gram159_run16 : Option (Grid 11) := box17503_5_gram159_run16Rows.map Grid.ofRows
private theorem box17503_5_gram159_run16_eq : (box17503_5_gram159_run8.bind (run row17503Orientation.signs 8 0x842142802130842032a8427682a572a1a371a2714031321064a77296a385718397a187a174a1)) = box17503_5_gram159_run16 := by decide +kernel

private def box17503_5_gram159_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram159_run16.bind (run row17503Orientation.signs 8 0x842142802130842032a8427682a572a1a371a2714031))).map Grid.toRows)
private def box17503_5_gram159_run24 : Option (Grid 11) := box17503_5_gram159_run24Rows.map Grid.ofRows
private theorem box17503_5_gram159_run24_eq : (box17503_5_gram159_run16.bind (run row17503Orientation.signs 8 0x842142802130842032a8427682a572a1a371a2714031)) = box17503_5_gram159_run24 := by decide +kernel

private def box17503_5_gram159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram159_run24.bind (run row17503Orientation.signs 3 0x842142802130))).map Grid.toRows)
private def box17503_5_gram159_run32 : Option (Grid 11) := box17503_5_gram159_run32Rows.map Grid.ofRows
private theorem box17503_5_gram159_run32_eq : (box17503_5_gram159_run24.bind (run row17503Orientation.signs 3 0x842142802130)) = box17503_5_gram159_run32 := by decide +kernel

private theorem box17503_5_gram159_run : box17503_5_gram158_left.bind (run row17503Orientation.signs 35 0x842142802130842032a8427682a572a1a371a2714031321064a77296a385718397a187a174a192a172a14381a94142a021a053a891a8a38571a47483718387a184a140a1a081) = box17503_5_gram159_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x842142802130842032a8427682a572a1a371a2714031321064a77296a385718397a187a174a192a172a14381a94142a021a053a891a8a38571a47483718387a184a140a1a081 box17503_5_gram159_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x842142802130842032a8427682a572a1a371a2714031321064a77296a385718397a187a174a192a172a14381a94142a021a053a891a8 box17503_5_gram159_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x842142802130842032a8427682a572a1a371a2714031321064a77296a385718397a187a174a1 box17503_5_gram159_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x842142802130842032a8427682a572a1a371a2714031 box17503_5_gram159_run24_eq (box17503_5_gram159_run32_eq))))

def box17503_5_gram159 : Tree 11 := .close 35 0x842142802130842032a8427682a572a1a371a2714031321064a77296a385718397a187a174a192a172a14381a94142a021a053a891a8a38571a47483718387a184a140a1a081
private theorem box17503_5_gram159_checked : box17503_5_gram159.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram158_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram159_run (by decide +kernel)

private def box17503_5_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram158_right.bind (run row17503Orientation.signs 8 0x53a8a385a28554a190a1a94191a851a882a5a381))).map Grid.toRows)
private def box17503_5_gram160_run0 : Option (Grid 11) := box17503_5_gram160_run0Rows.map Grid.ofRows
private theorem box17503_5_gram160_run0_eq : (box17503_5_gram158_right.bind (run row17503Orientation.signs 8 0x53a8a385a28554a190a1a94191a851a882a5a381)) = box17503_5_gram160_run0 := by decide +kernel

private def box17503_5_gram160_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram160_run0.bind (run row17503Orientation.signs 2 0x53a8a385))).map Grid.toRows)
private def box17503_5_gram160_run8 : Option (Grid 11) := box17503_5_gram160_run8Rows.map Grid.ofRows
private theorem box17503_5_gram160_run8_eq : (box17503_5_gram160_run0.bind (run row17503Orientation.signs 2 0x53a8a385)) = box17503_5_gram160_run8 := by decide +kernel

private theorem box17503_5_gram160_run : box17503_5_gram158_right.bind (run row17503Orientation.signs 10 0x53a8a385a28554a190a1a94191a851a882a5a381) = box17503_5_gram160_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x53a8a385a28554a190a1a94191a851a882a5a381 box17503_5_gram160_run0_eq (box17503_5_gram160_run8_eq)

private def box17503_5_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram160_run8 0 0 1 8 (159705755286427) false).map Grid.toRows)
private def box17503_5_gram160_left : Option (Grid 11) := box17503_5_gram160_leftRows.map Grid.ofRows
private theorem box17503_5_gram160_left_eq : splitChild? row17503Orientation.signs box17503_5_gram160_run8 0 0 1 8 (159705755286427) false = box17503_5_gram160_left := by decide +kernel

private def box17503_5_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram160_run8 0 0 1 8 (159705755286427) true).map Grid.toRows)
private def box17503_5_gram160_right : Option (Grid 11) := box17503_5_gram160_rightRows.map Grid.ofRows
private theorem box17503_5_gram160_right_eq : splitChild? row17503Orientation.signs box17503_5_gram160_run8 0 0 1 8 (159705755286427) true = box17503_5_gram160_right := by decide +kernel

private def box17503_5_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram160_left.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a271a251725121a051a851987296954397a175a154a192a1a041403121a0a98051987183954387a154a1a3814381a341a041403153a851a8519871a4954384a174a17481a38193814381a08190818031))).map Grid.toRows)
private def box17503_5_gram161_run0 : Option (Grid 11) := box17503_5_gram161_run0Rows.map Grid.ofRows
private theorem box17503_5_gram161_run0_eq : (box17503_5_gram160_left.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a271a251725121a051a851987296954397a175a154a192a1a041403121a0a98051987183954387a154a1a3814381a341a041403153a851a8519871a4954384a174a17481a38193814381a08190818031)) = box17503_5_gram161_run0 := by decide +kernel

private def box17503_5_gram161_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram161_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a271a251725121a051a851987296954397a175a154a192a1a041403121a0a98051987183954387a154a1a3814381a341a041403153a851a8519871a4954384a1))).map Grid.toRows)
private def box17503_5_gram161_run8 : Option (Grid 11) := box17503_5_gram161_run8Rows.map Grid.ofRows
private theorem box17503_5_gram161_run8_eq : (box17503_5_gram161_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a271a251725121a051a851987296954397a175a154a192a1a041403121a0a98051987183954387a154a1a3814381a341a041403153a851a8519871a4954384a1)) = box17503_5_gram161_run8 := by decide +kernel

private def box17503_5_gram161_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram161_run8.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a271a251725121a051a851987296954397a175a154a192a1a041403121a0a98051987183954387a154a1a3814381a341))).map Grid.toRows)
private def box17503_5_gram161_run16 : Option (Grid 11) := box17503_5_gram161_run16Rows.map Grid.ofRows
private theorem box17503_5_gram161_run16_eq : (box17503_5_gram161_run8.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a271a251725121a051a851987296954397a175a154a192a1a041403121a0a98051987183954387a154a1a3814381a341)) = box17503_5_gram161_run16 := by decide +kernel

private def box17503_5_gram161_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram161_run16.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a271a251725121a051a851987296954397a175a154a192a1a041403121a0a980))).map Grid.toRows)
private def box17503_5_gram161_run24 : Option (Grid 11) := box17503_5_gram161_run24Rows.map Grid.ofRows
private theorem box17503_5_gram161_run24_eq : (box17503_5_gram161_run16.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a271a251725121a051a851987296954397a175a154a192a1a041403121a0a980)) = box17503_5_gram161_run24 := by decide +kernel

private def box17503_5_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram161_run24.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a271a251725121a051a8519872969543))).map Grid.toRows)
private def box17503_5_gram161_run32 : Option (Grid 11) := box17503_5_gram161_run32Rows.map Grid.ofRows
private theorem box17503_5_gram161_run32_eq : (box17503_5_gram161_run24.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a271a251725121a051a8519872969543)) = box17503_5_gram161_run32 := by decide +kernel

private def box17503_5_gram161_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram161_run32.bind (run row17503Orientation.signs 5 0x312021a932a8927682a5))).map Grid.toRows)
private def box17503_5_gram161_run40 : Option (Grid 11) := box17503_5_gram161_run40Rows.map Grid.ofRows
private theorem box17503_5_gram161_run40_eq : (box17503_5_gram161_run32.bind (run row17503Orientation.signs 5 0x312021a932a8927682a5)) = box17503_5_gram161_run40 := by decide +kernel

private theorem box17503_5_gram161_run : box17503_5_gram160_left.bind (run row17503Orientation.signs 45 0x312021a932a8927682a5a271a251725121a051a851987296954397a175a154a192a1a041403121a0a98051987183954387a154a1a3814381a341a041403153a851a8519871a4954384a174a17481a38193814381a08190818031) = box17503_5_gram161_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x312021a932a8927682a5a271a251725121a051a851987296954397a175a154a192a1a041403121a0a98051987183954387a154a1a3814381a341a041403153a851a8519871a4954384a174a17481a38193814381a08190818031 box17503_5_gram161_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x312021a932a8927682a5a271a251725121a051a851987296954397a175a154a192a1a041403121a0a98051987183954387a154a1a3814381a341a041403153a851a8519871a4954384a1 box17503_5_gram161_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x312021a932a8927682a5a271a251725121a051a851987296954397a175a154a192a1a041403121a0a98051987183954387a154a1a3814381a341 box17503_5_gram161_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x312021a932a8927682a5a271a251725121a051a851987296954397a175a154a192a1a041403121a0a980 box17503_5_gram161_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x312021a932a8927682a5a271a251725121a051a8519872969543 box17503_5_gram161_run32_eq (box17503_5_gram161_run40_eq)))))

def box17503_5_gram161 : Tree 11 := .close 45 0x312021a932a8927682a5a271a251725121a051a851987296954397a175a154a192a1a041403121a0a98051987183954387a154a1a3814381a341a041403153a851a8519871a4954384a174a17481a38193814381a08190818031
private theorem box17503_5_gram161_checked : box17503_5_gram161.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram160_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram161_run (by decide +kernel)

private def box17503_5_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram160_right.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a03210519872967183954397a187a154a192a14381a941a041403121a091a851a8519871a474837183954387a184a193814381a081408184318031))).map Grid.toRows)
private def box17503_5_gram162_run0 : Option (Grid 11) := box17503_5_gram162_run0Rows.map Grid.ofRows
private theorem box17503_5_gram162_run0_eq : (box17503_5_gram160_right.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a03210519872967183954397a187a154a192a14381a941a041403121a091a851a8519871a474837183954387a184a193814381a081408184318031)) = box17503_5_gram162_run0 := by decide +kernel

private def box17503_5_gram162_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram162_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a03210519872967183954397a187a154a192a14381a941a041403121a091a851a8519871a4748371839543))).map Grid.toRows)
private def box17503_5_gram162_run8 : Option (Grid 11) := box17503_5_gram162_run8Rows.map Grid.ofRows
private theorem box17503_5_gram162_run8_eq : (box17503_5_gram162_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a03210519872967183954397a187a154a192a14381a941a041403121a091a851a8519871a4748371839543)) = box17503_5_gram162_run8 := by decide +kernel

private def box17503_5_gram162_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram162_run8.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a03210519872967183954397a187a154a192a14381a941a0414031))).map Grid.toRows)
private def box17503_5_gram162_run16 : Option (Grid 11) := box17503_5_gram162_run16Rows.map Grid.ofRows
private theorem box17503_5_gram162_run16_eq : (box17503_5_gram162_run8.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a03210519872967183954397a187a154a192a14381a941a0414031)) = box17503_5_gram162_run16 := by decide +kernel

private def box17503_5_gram162_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram162_run16.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a032105198729671839543))).map Grid.toRows)
private def box17503_5_gram162_run24 : Option (Grid 11) := box17503_5_gram162_run24Rows.map Grid.ofRows
private theorem box17503_5_gram162_run24_eq : (box17503_5_gram162_run16.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a032105198729671839543)) = box17503_5_gram162_run24 := by decide +kernel

private def box17503_5_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram162_run24.bind (run row17503Orientation.signs 7 0x21a77296a285824392a142a1a271))).map Grid.toRows)
private def box17503_5_gram162_run32 : Option (Grid 11) := box17503_5_gram162_run32Rows.map Grid.ofRows
private theorem box17503_5_gram162_run32_eq : (box17503_5_gram162_run24.bind (run row17503Orientation.signs 7 0x21a77296a285824392a142a1a271)) = box17503_5_gram162_run32 := by decide +kernel

private theorem box17503_5_gram162_run : box17503_5_gram160_right.bind (run row17503Orientation.signs 39 0x21a77296a285824392a142a1a271a25142a021a03210519872967183954397a187a154a192a14381a941a041403121a091a851a8519871a474837183954387a184a193814381a081408184318031) = box17503_5_gram162_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x21a77296a285824392a142a1a271a25142a021a03210519872967183954397a187a154a192a14381a941a041403121a091a851a8519871a474837183954387a184a193814381a081408184318031 box17503_5_gram162_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x21a77296a285824392a142a1a271a25142a021a03210519872967183954397a187a154a192a14381a941a041403121a091a851a8519871a4748371839543 box17503_5_gram162_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x21a77296a285824392a142a1a271a25142a021a03210519872967183954397a187a154a192a14381a941a0414031 box17503_5_gram162_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x21a77296a285824392a142a1a271a25142a021a032105198729671839543 box17503_5_gram162_run24_eq (box17503_5_gram162_run32_eq))))

def box17503_5_gram162 : Tree 11 := .close 39 0x21a77296a285824392a142a1a271a25142a021a03210519872967183954397a187a154a192a14381a941a041403121a091a851a8519871a474837183954387a184a193814381a081408184318031
private theorem box17503_5_gram162_checked : box17503_5_gram162.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram160_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram162_run (by decide +kernel)

def box17503_5_gram160 : Tree 11 := .split 10 0x53a8a385a28554a190a1a94191a851a882a5a381 1 8 (159705755286427) box17503_5_gram161 box17503_5_gram162
private theorem box17503_5_gram160_checked : box17503_5_gram160.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram158_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram160_run box17503_5_gram160_left_eq box17503_5_gram160_right_eq box17503_5_gram161_checked box17503_5_gram162_checked

def box17503_5_gram158 : Tree 11 := .split 12 0xa041403174834381904191a891a451a487a184a140a1a081 8 10 (-158493211937339) box17503_5_gram159 box17503_5_gram160
private theorem box17503_5_gram158_checked : box17503_5_gram158.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram152_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram158_run box17503_5_gram158_left_eq box17503_5_gram158_right_eq box17503_5_gram159_checked box17503_5_gram160_checked

def box17503_5_gram152 : Tree 11 := .split 3 0x403143818031 1 10 (81885787159368) box17503_5_gram153 box17503_5_gram158
private theorem box17503_5_gram152_checked : box17503_5_gram152.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram151_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram152_run box17503_5_gram152_left_eq box17503_5_gram152_right_eq box17503_5_gram153_checked box17503_5_gram158_checked

private def box17503_5_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram151_right.bind (run row17503Orientation.signs 7 0xa0414031438191a884a1a0818431))).map Grid.toRows)
private def box17503_5_gram163_run0 : Option (Grid 11) := box17503_5_gram163_run0Rows.map Grid.ofRows
private theorem box17503_5_gram163_run0_eq : (box17503_5_gram151_right.bind (run row17503Orientation.signs 7 0xa0414031438191a884a1a0818431)) = box17503_5_gram163_run0 := by decide +kernel

private theorem box17503_5_gram163_run : box17503_5_gram151_right.bind (run row17503Orientation.signs 7 0xa0414031438191a884a1a0818431) = box17503_5_gram163_run0 :=
  box17503_5_gram163_run0_eq

private def box17503_5_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram163_run0 0 0 1 10 (81885787159368) false).map Grid.toRows)
private def box17503_5_gram163_left : Option (Grid 11) := box17503_5_gram163_leftRows.map Grid.ofRows
private theorem box17503_5_gram163_left_eq : splitChild? row17503Orientation.signs box17503_5_gram163_run0 0 0 1 10 (81885787159368) false = box17503_5_gram163_left := by decide +kernel

private def box17503_5_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram163_run0 0 0 1 10 (81885787159368) true).map Grid.toRows)
private def box17503_5_gram163_right : Option (Grid 11) := box17503_5_gram163_rightRows.map Grid.ofRows
private theorem box17503_5_gram163_right_eq : splitChild? row17503Orientation.signs box17503_5_gram163_run0 0 0 1 10 (81885787159368) true = box17503_5_gram163_right := by decide +kernel

private def box17503_5_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram163_left.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a28592a172a1a271823121a03210729697a192a1a941a04121a0))).map Grid.toRows)
private def box17503_5_gram164_run0 : Option (Grid 11) := box17503_5_gram164_run0Rows.map Grid.ofRows
private theorem box17503_5_gram164_run0_eq : (box17503_5_gram163_left.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a28592a172a1a271823121a03210729697a192a1a941a04121a0)) = box17503_5_gram164_run0 := by decide +kernel

private def box17503_5_gram164_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram164_run0.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a28592a172a1a2718231))).map Grid.toRows)
private def box17503_5_gram164_run8 : Option (Grid 11) := box17503_5_gram164_run8Rows.map Grid.ofRows
private theorem box17503_5_gram164_run8_eq : (box17503_5_gram164_run0.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a28592a172a1a2718231)) = box17503_5_gram164_run8 := by decide +kernel

private def box17503_5_gram164_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram164_run8.bind (run row17503Orientation.signs 2 0x219821a7))).map Grid.toRows)
private def box17503_5_gram164_run16 : Option (Grid 11) := box17503_5_gram164_run16Rows.map Grid.ofRows
private theorem box17503_5_gram164_run16_eq : (box17503_5_gram164_run8.bind (run row17503Orientation.signs 2 0x219821a7)) = box17503_5_gram164_run16 := by decide +kernel

private theorem box17503_5_gram164_run : box17503_5_gram163_left.bind (run row17503Orientation.signs 18 0x219821a77296927682a5a28592a172a1a271823121a03210729697a192a1a941a04121a0) = box17503_5_gram164_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x219821a77296927682a5a28592a172a1a271823121a03210729697a192a1a941a04121a0 box17503_5_gram164_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x219821a77296927682a5a28592a172a1a2718231 box17503_5_gram164_run8_eq (box17503_5_gram164_run16_eq))

def box17503_5_gram164 : Tree 11 := .close 18 0x219821a77296927682a5a28592a172a1a271823121a03210729697a192a1a941a04121a0
private theorem box17503_5_gram164_checked : box17503_5_gram164.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram163_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram164_run (by decide +kernel)

private def box17503_5_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram163_right.bind (run row17503Orientation.signs 8 0x83212130321032a821a7729682a5a285a38497a192a1823121a0a310a210321091a4a081a94121a0))).map Grid.toRows)
private def box17503_5_gram165_run0 : Option (Grid 11) := box17503_5_gram165_run0Rows.map Grid.ofRows
private theorem box17503_5_gram165_run0_eq : (box17503_5_gram163_right.bind (run row17503Orientation.signs 8 0x83212130321032a821a7729682a5a285a38497a192a1823121a0a310a210321091a4a081a94121a0)) = box17503_5_gram165_run0 := by decide +kernel

private def box17503_5_gram165_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram165_run0.bind (run row17503Orientation.signs 8 0x83212130321032a821a7729682a5a285a38497a192a18231))).map Grid.toRows)
private def box17503_5_gram165_run8 : Option (Grid 11) := box17503_5_gram165_run8Rows.map Grid.ofRows
private theorem box17503_5_gram165_run8_eq : (box17503_5_gram165_run0.bind (run row17503Orientation.signs 8 0x83212130321032a821a7729682a5a285a38497a192a18231)) = box17503_5_gram165_run8 := by decide +kernel

private def box17503_5_gram165_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram165_run8.bind (run row17503Orientation.signs 4 0x83212130321032a8))).map Grid.toRows)
private def box17503_5_gram165_run16 : Option (Grid 11) := box17503_5_gram165_run16Rows.map Grid.ofRows
private theorem box17503_5_gram165_run16_eq : (box17503_5_gram165_run8.bind (run row17503Orientation.signs 4 0x83212130321032a8)) = box17503_5_gram165_run16 := by decide +kernel

private theorem box17503_5_gram165_run : box17503_5_gram163_right.bind (run row17503Orientation.signs 20 0x83212130321032a821a7729682a5a285a38497a192a1823121a0a310a210321091a4a081a94121a0) = box17503_5_gram165_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x83212130321032a821a7729682a5a285a38497a192a1823121a0a310a210321091a4a081a94121a0 box17503_5_gram165_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x83212130321032a821a7729682a5a285a38497a192a18231 box17503_5_gram165_run8_eq (box17503_5_gram165_run16_eq))

def box17503_5_gram165 : Tree 11 := .close 20 0x83212130321032a821a7729682a5a285a38497a192a1823121a0a310a210321091a4a081a94121a0
private theorem box17503_5_gram165_checked : box17503_5_gram165.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram163_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram165_run (by decide +kernel)

def box17503_5_gram163 : Tree 11 := .split 7 0xa0414031438191a884a1a0818431 1 10 (81885787159368) box17503_5_gram164 box17503_5_gram165
private theorem box17503_5_gram163_checked : box17503_5_gram163.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram151_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram163_run box17503_5_gram163_left_eq box17503_5_gram163_right_eq box17503_5_gram164_checked box17503_5_gram165_checked

def box17503_5_gram151 : Tree 11 := .split 1 0xa285 1 8 (172069478299726) box17503_5_gram152 box17503_5_gram163
private theorem box17503_5_gram151_checked : box17503_5_gram151.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram147_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram151_run box17503_5_gram151_left_eq box17503_5_gram151_right_eq box17503_5_gram152_checked box17503_5_gram163_checked

def box17503_5_gram147 : Tree 11 := .split 0 0x0 8 10 (-171261116067001) box17503_5_gram148 box17503_5_gram151
private theorem box17503_5_gram147_checked : box17503_5_gram147.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram125_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram147_run box17503_5_gram147_left_eq box17503_5_gram147_right_eq box17503_5_gram148_checked box17503_5_gram151_checked

def box17503_5_gram125 : Tree 11 := .split 1 0x8431 1 10 (69117883029706) box17503_5_gram126 box17503_5_gram147
theorem box17503_5_gram125_checked : box17503_5_gram125.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram85_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram125_run box17503_5_gram125_left_eq box17503_5_gram125_right_eq box17503_5_gram126_checked box17503_5_gram147_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
