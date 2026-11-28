module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_9_gram944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram902_right.bind (run row17503Orientation.signs 8 0x91a4a371a94191a891a4718387a1a981a031))).map Grid.toRows)
private def box17503_9_gram944_run0 : Option (Grid 11) := box17503_9_gram944_run0Rows.map Grid.ofRows
private theorem box17503_9_gram944_run0_eq : (box17503_9_gram902_right.bind (run row17503Orientation.signs 8 0x91a4a371a94191a891a4718387a1a981a031)) = box17503_9_gram944_run0 := by decide +kernel

private def box17503_9_gram944_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram944_run0.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_9_gram944_run8 : Option (Grid 11) := box17503_9_gram944_run8Rows.map Grid.ofRows
private theorem box17503_9_gram944_run8_eq : (box17503_9_gram944_run0.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_9_gram944_run8 := by decide +kernel

private theorem box17503_9_gram944_run : box17503_9_gram902_right.bind (run row17503Orientation.signs 9 0x91a4a371a94191a891a4718387a1a981a031) = box17503_9_gram944_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x91a4a371a94191a891a4718387a1a981a031 box17503_9_gram944_run0_eq (box17503_9_gram944_run8_eq)

private def box17503_9_gram944_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram944_run8 0 0 8 10 (-123071375937893) false).map Grid.toRows)
private def box17503_9_gram944_left : Option (Grid 11) := box17503_9_gram944_leftRows.map Grid.ofRows
private theorem box17503_9_gram944_left_eq : splitChild? row17503Orientation.signs box17503_9_gram944_run8 0 0 8 10 (-123071375937893) false = box17503_9_gram944_left := by decide +kernel

private def box17503_9_gram944_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram944_run8 0 0 8 10 (-123071375937893) true).map Grid.toRows)
private def box17503_9_gram944_right : Option (Grid 11) := box17503_9_gram944_rightRows.map Grid.ofRows
private theorem box17503_9_gram944_right_eq : splitChild? row17503Orientation.signs box17503_9_gram944_run8 0 0 8 10 (-123071375937893) true = box17503_9_gram944_right := by decide +kernel

private def box17503_9_gram945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram944_left.bind (run row17503Orientation.signs 8 0x813081a980a5a08591a45043506240a143919381a081608186716571a941a031803181a961a9519891a4a1946194608495a354a343919381a371a941648075a893a853a891a886a791a4718387a184a140a1a981a081))).map Grid.toRows)
private def box17503_9_gram945_run0 : Option (Grid 11) := box17503_9_gram945_run0Rows.map Grid.ofRows
private theorem box17503_9_gram945_run0_eq : (box17503_9_gram944_left.bind (run row17503Orientation.signs 8 0x813081a980a5a08591a45043506240a143919381a081608186716571a941a031803181a961a9519891a4a1946194608495a354a343919381a371a941648075a893a853a891a886a791a4718387a184a140a1a981a081)) = box17503_9_gram945_run0 := by decide +kernel

private def box17503_9_gram945_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram945_run0.bind (run row17503Orientation.signs 8 0x813081a980a5a08591a45043506240a143919381a081608186716571a941a031803181a961a9519891a4a1946194608495a354a343919381a371a941648075a893a853a891a8))).map Grid.toRows)
private def box17503_9_gram945_run8 : Option (Grid 11) := box17503_9_gram945_run8Rows.map Grid.ofRows
private theorem box17503_9_gram945_run8_eq : (box17503_9_gram945_run0.bind (run row17503Orientation.signs 8 0x813081a980a5a08591a45043506240a143919381a081608186716571a941a031803181a961a9519891a4a1946194608495a354a343919381a371a941648075a893a853a891a8)) = box17503_9_gram945_run8 := by decide +kernel

private def box17503_9_gram945_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram945_run8.bind (run row17503Orientation.signs 8 0x813081a980a5a08591a45043506240a143919381a081608186716571a941a031803181a961a9519891a4a1946194608495a354a34391))).map Grid.toRows)
private def box17503_9_gram945_run16 : Option (Grid 11) := box17503_9_gram945_run16Rows.map Grid.ofRows
private theorem box17503_9_gram945_run16_eq : (box17503_9_gram945_run8.bind (run row17503Orientation.signs 8 0x813081a980a5a08591a45043506240a143919381a081608186716571a941a031803181a961a9519891a4a1946194608495a354a34391)) = box17503_9_gram945_run16 := by decide +kernel

private def box17503_9_gram945_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram945_run16.bind (run row17503Orientation.signs 8 0x813081a980a5a08591a45043506240a143919381a081608186716571a941a031803181a961a9))).map Grid.toRows)
private def box17503_9_gram945_run24 : Option (Grid 11) := box17503_9_gram945_run24Rows.map Grid.ofRows
private theorem box17503_9_gram945_run24_eq : (box17503_9_gram945_run16.bind (run row17503Orientation.signs 8 0x813081a980a5a08591a45043506240a143919381a081608186716571a941a031803181a961a9)) = box17503_9_gram945_run24 := by decide +kernel

private def box17503_9_gram945_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram945_run24.bind (run row17503Orientation.signs 8 0x813081a980a5a08591a45043506240a143919381a081))).map Grid.toRows)
private def box17503_9_gram945_run32 : Option (Grid 11) := box17503_9_gram945_run32Rows.map Grid.ofRows
private theorem box17503_9_gram945_run32_eq : (box17503_9_gram945_run24.bind (run row17503Orientation.signs 8 0x813081a980a5a08591a45043506240a143919381a081)) = box17503_9_gram945_run32 := by decide +kernel

private def box17503_9_gram945_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram945_run32.bind (run row17503Orientation.signs 3 0x813081a980a5))).map Grid.toRows)
private def box17503_9_gram945_run40 : Option (Grid 11) := box17503_9_gram945_run40Rows.map Grid.ofRows
private theorem box17503_9_gram945_run40_eq : (box17503_9_gram945_run32.bind (run row17503Orientation.signs 3 0x813081a980a5)) = box17503_9_gram945_run40 := by decide +kernel

private theorem box17503_9_gram945_run : box17503_9_gram944_left.bind (run row17503Orientation.signs 43 0x813081a980a5a08591a45043506240a143919381a081608186716571a941a031803181a961a9519891a4a1946194608495a354a343919381a371a941648075a893a853a891a886a791a4718387a184a140a1a981a081) = box17503_9_gram945_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x813081a980a5a08591a45043506240a143919381a081608186716571a941a031803181a961a9519891a4a1946194608495a354a343919381a371a941648075a893a853a891a886a791a4718387a184a140a1a981a081 box17503_9_gram945_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x813081a980a5a08591a45043506240a143919381a081608186716571a941a031803181a961a9519891a4a1946194608495a354a343919381a371a941648075a893a853a891a8 box17503_9_gram945_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x813081a980a5a08591a45043506240a143919381a081608186716571a941a031803181a961a9519891a4a1946194608495a354a34391 box17503_9_gram945_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x813081a980a5a08591a45043506240a143919381a081608186716571a941a031803181a961a9 box17503_9_gram945_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x813081a980a5a08591a45043506240a143919381a081 box17503_9_gram945_run32_eq (box17503_9_gram945_run40_eq)))))

def box17503_9_gram945 : Tree 11 := .close 43 0x813081a980a5a08591a45043506240a143919381a081608186716571a941a031803181a961a9519891a4a1946194608495a354a343919381a371a941648075a893a853a891a886a791a4718387a184a140a1a981a081
private theorem box17503_9_gram945_checked : box17503_9_gram945.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram944_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram945_run (by decide +kernel)

private def box17503_9_gram946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram944_right.bind (run row17503Orientation.signs 7 0x51a454a1903153a851a851a49381))).map Grid.toRows)
private def box17503_9_gram946_run0 : Option (Grid 11) := box17503_9_gram946_run0Rows.map Grid.ofRows
private theorem box17503_9_gram946_run0_eq : (box17503_9_gram944_right.bind (run row17503Orientation.signs 7 0x51a454a1903153a851a851a49381)) = box17503_9_gram946_run0 := by decide +kernel

private theorem box17503_9_gram946_run : box17503_9_gram944_right.bind (run row17503Orientation.signs 7 0x51a454a1903153a851a851a49381) = box17503_9_gram946_run0 :=
  box17503_9_gram946_run0_eq

private def box17503_9_gram946_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram946_run0 0 0 1 8 (125347651575098) false).map Grid.toRows)
private def box17503_9_gram946_left : Option (Grid 11) := box17503_9_gram946_leftRows.map Grid.ofRows
private theorem box17503_9_gram946_left_eq : splitChild? row17503Orientation.signs box17503_9_gram946_run0 0 0 1 8 (125347651575098) false = box17503_9_gram946_left := by decide +kernel

private def box17503_9_gram946_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram946_run0 0 0 1 8 (125347651575098) true).map Grid.toRows)
private def box17503_9_gram946_right : Option (Grid 11) := box17503_9_gram946_rightRows.map Grid.ofRows
private theorem box17503_9_gram946_right_eq : splitChild? row17503Orientation.signs box17503_9_gram946_run0 0 0 1 8 (125347651575098) true = box17503_9_gram946_right := by decide +kernel

private def box17503_9_gram947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram946_left.bind (run row17503Orientation.signs 6 0x93814381508384a1a0818031))).map Grid.toRows)
private def box17503_9_gram947_run0 : Option (Grid 11) := box17503_9_gram947_run0Rows.map Grid.ofRows
private theorem box17503_9_gram947_run0_eq : (box17503_9_gram946_left.bind (run row17503Orientation.signs 6 0x93814381508384a1a0818031)) = box17503_9_gram947_run0 := by decide +kernel

private theorem box17503_9_gram947_run : box17503_9_gram946_left.bind (run row17503Orientation.signs 6 0x93814381508384a1a0818031) = box17503_9_gram947_run0 :=
  box17503_9_gram947_run0_eq

private def box17503_9_gram947_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram947_run0 0 0 1 10 (185942216481569) false).map Grid.toRows)
private def box17503_9_gram947_left : Option (Grid 11) := box17503_9_gram947_leftRows.map Grid.ofRows
private theorem box17503_9_gram947_left_eq : splitChild? row17503Orientation.signs box17503_9_gram947_run0 0 0 1 10 (185942216481569) false = box17503_9_gram947_left := by decide +kernel

private def box17503_9_gram947_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram947_run0 0 0 1 10 (185942216481569) true).map Grid.toRows)
private def box17503_9_gram947_right : Option (Grid 11) := box17503_9_gram947_rightRows.map Grid.ofRows
private theorem box17503_9_gram947_right_eq : splitChild? row17503Orientation.signs box17503_9_gram947_run0 0 0 1 10 (185942216481569) true = box17503_9_gram947_right := by decide +kernel

private def box17503_9_gram948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram947_left.bind (run row17503Orientation.signs 6 0x86a791a484a140a1a941a031))).map Grid.toRows)
private def box17503_9_gram948_run0 : Option (Grid 11) := box17503_9_gram948_run0Rows.map Grid.ofRows
private theorem box17503_9_gram948_run0_eq : (box17503_9_gram947_left.bind (run row17503Orientation.signs 6 0x86a791a484a140a1a941a031)) = box17503_9_gram948_run0 := by decide +kernel

private theorem box17503_9_gram948_run : box17503_9_gram947_left.bind (run row17503Orientation.signs 6 0x86a791a484a140a1a941a031) = box17503_9_gram948_run0 :=
  box17503_9_gram948_run0_eq

private def box17503_9_gram948_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram948_run0 0 0 8 10 (-110497207829158) false).map Grid.toRows)
private def box17503_9_gram948_left : Option (Grid 11) := box17503_9_gram948_leftRows.map Grid.ofRows
private theorem box17503_9_gram948_left_eq : splitChild? row17503Orientation.signs box17503_9_gram948_run0 0 0 8 10 (-110497207829158) false = box17503_9_gram948_left := by decide +kernel

private def box17503_9_gram948_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram948_run0 0 0 8 10 (-110497207829158) true).map Grid.toRows)
private def box17503_9_gram948_right : Option (Grid 11) := box17503_9_gram948_rightRows.map Grid.ofRows
private theorem box17503_9_gram948_right_eq : splitChild? row17503Orientation.signs box17503_9_gram948_run0 0 0 8 10 (-110497207829158) true = box17503_9_gram948_right := by decide +kernel

private def box17503_9_gram949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram948_left.bind (run row17503Orientation.signs 8 0x5420509842964096609454a392a3a253906292716480321095a853a860846052978143819081a371a941215091a851a850a8519886a7a28591a495a3718387a184a140a1a981a081))).map Grid.toRows)
private def box17503_9_gram949_run0 : Option (Grid 11) := box17503_9_gram949_run0Rows.map Grid.ofRows
private theorem box17503_9_gram949_run0_eq : (box17503_9_gram948_left.bind (run row17503Orientation.signs 8 0x5420509842964096609454a392a3a253906292716480321095a853a860846052978143819081a371a941215091a851a850a8519886a7a28591a495a3718387a184a140a1a981a081)) = box17503_9_gram949_run0 := by decide +kernel

private def box17503_9_gram949_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram949_run0.bind (run row17503Orientation.signs 8 0x5420509842964096609454a392a3a253906292716480321095a853a860846052978143819081a371a941215091a851a850a8519886a7a285))).map Grid.toRows)
private def box17503_9_gram949_run8 : Option (Grid 11) := box17503_9_gram949_run8Rows.map Grid.ofRows
private theorem box17503_9_gram949_run8_eq : (box17503_9_gram949_run0.bind (run row17503Orientation.signs 8 0x5420509842964096609454a392a3a253906292716480321095a853a860846052978143819081a371a941215091a851a850a8519886a7a285)) = box17503_9_gram949_run8 := by decide +kernel

private def box17503_9_gram949_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram949_run8.bind (run row17503Orientation.signs 8 0x5420509842964096609454a392a3a253906292716480321095a853a860846052978143819081a371))).map Grid.toRows)
private def box17503_9_gram949_run16 : Option (Grid 11) := box17503_9_gram949_run16Rows.map Grid.ofRows
private theorem box17503_9_gram949_run16_eq : (box17503_9_gram949_run8.bind (run row17503Orientation.signs 8 0x5420509842964096609454a392a3a253906292716480321095a853a860846052978143819081a371)) = box17503_9_gram949_run16 := by decide +kernel

private def box17503_9_gram949_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram949_run16.bind (run row17503Orientation.signs 8 0x5420509842964096609454a392a3a2539062927164803210))).map Grid.toRows)
private def box17503_9_gram949_run24 : Option (Grid 11) := box17503_9_gram949_run24Rows.map Grid.ofRows
private theorem box17503_9_gram949_run24_eq : (box17503_9_gram949_run16.bind (run row17503Orientation.signs 8 0x5420509842964096609454a392a3a2539062927164803210)) = box17503_9_gram949_run24 := by decide +kernel

private def box17503_9_gram949_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram949_run24.bind (run row17503Orientation.signs 4 0x5420509842964096))).map Grid.toRows)
private def box17503_9_gram949_run32 : Option (Grid 11) := box17503_9_gram949_run32Rows.map Grid.ofRows
private theorem box17503_9_gram949_run32_eq : (box17503_9_gram949_run24.bind (run row17503Orientation.signs 4 0x5420509842964096)) = box17503_9_gram949_run32 := by decide +kernel

private theorem box17503_9_gram949_run : box17503_9_gram948_left.bind (run row17503Orientation.signs 36 0x5420509842964096609454a392a3a253906292716480321095a853a860846052978143819081a371a941215091a851a850a8519886a7a28591a495a3718387a184a140a1a981a081) = box17503_9_gram949_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x5420509842964096609454a392a3a253906292716480321095a853a860846052978143819081a371a941215091a851a850a8519886a7a28591a495a3718387a184a140a1a981a081 box17503_9_gram949_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x5420509842964096609454a392a3a253906292716480321095a853a860846052978143819081a371a941215091a851a850a8519886a7a285 box17503_9_gram949_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x5420509842964096609454a392a3a253906292716480321095a853a860846052978143819081a371 box17503_9_gram949_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x5420509842964096609454a392a3a2539062927164803210 box17503_9_gram949_run24_eq (box17503_9_gram949_run32_eq))))

def box17503_9_gram949 : Tree 11 := .close 36 0x5420509842964096609454a392a3a253906292716480321095a853a860846052978143819081a371a941215091a851a850a8519886a7a28591a495a3718387a184a140a1a981a081
private theorem box17503_9_gram949_checked : box17503_9_gram949.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram948_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram949_run (by decide +kernel)

private def box17503_9_gram950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram948_right.bind (run row17503Orientation.signs 5 0x61946480605291a850a8))).map Grid.toRows)
private def box17503_9_gram950_run0 : Option (Grid 11) := box17503_9_gram950_run0Rows.map Grid.ofRows
private theorem box17503_9_gram950_run0_eq : (box17503_9_gram948_right.bind (run row17503Orientation.signs 5 0x61946480605291a850a8)) = box17503_9_gram950_run0 := by decide +kernel

private theorem box17503_9_gram950_run : box17503_9_gram948_right.bind (run row17503Orientation.signs 5 0x61946480605291a850a8) = box17503_9_gram950_run0 :=
  box17503_9_gram950_run0_eq

private def box17503_9_gram950_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram950_run0 0 0 1 8 (113152862739230) false).map Grid.toRows)
private def box17503_9_gram950_left : Option (Grid 11) := box17503_9_gram950_leftRows.map Grid.ofRows
private theorem box17503_9_gram950_left_eq : splitChild? row17503Orientation.signs box17503_9_gram950_run0 0 0 1 8 (113152862739230) false = box17503_9_gram950_left := by decide +kernel

private def box17503_9_gram950_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram950_run0 0 0 1 8 (113152862739230) true).map Grid.toRows)
private def box17503_9_gram950_right : Option (Grid 11) := box17503_9_gram950_rightRows.map Grid.ofRows
private theorem box17503_9_gram950_right_eq : splitChild? row17503Orientation.signs box17503_9_gram950_run0 0 0 1 8 (113152862739230) true = box17503_9_gram950_right := by decide +kernel

private def box17503_9_gram951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram950_left.bind (run row17503Orientation.signs 8 0x90626052908192712150652051a850a8519891a4608495a3a94384a140a19781a38193814381a08186718031))).map Grid.toRows)
private def box17503_9_gram951_run0 : Option (Grid 11) := box17503_9_gram951_run0Rows.map Grid.ofRows
private theorem box17503_9_gram951_run0_eq : (box17503_9_gram950_left.bind (run row17503Orientation.signs 8 0x90626052908192712150652051a850a8519891a4608495a3a94384a140a19781a38193814381a08186718031)) = box17503_9_gram951_run0 := by decide +kernel

private def box17503_9_gram951_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram951_run0.bind (run row17503Orientation.signs 8 0x90626052908192712150652051a850a8519891a4608495a3a94384a1))).map Grid.toRows)
private def box17503_9_gram951_run8 : Option (Grid 11) := box17503_9_gram951_run8Rows.map Grid.ofRows
private theorem box17503_9_gram951_run8_eq : (box17503_9_gram951_run0.bind (run row17503Orientation.signs 8 0x90626052908192712150652051a850a8519891a4608495a3a94384a1)) = box17503_9_gram951_run8 := by decide +kernel

private def box17503_9_gram951_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram951_run8.bind (run row17503Orientation.signs 6 0x906260529081927121506520))).map Grid.toRows)
private def box17503_9_gram951_run16 : Option (Grid 11) := box17503_9_gram951_run16Rows.map Grid.ofRows
private theorem box17503_9_gram951_run16_eq : (box17503_9_gram951_run8.bind (run row17503Orientation.signs 6 0x906260529081927121506520)) = box17503_9_gram951_run16 := by decide +kernel

private theorem box17503_9_gram951_run : box17503_9_gram950_left.bind (run row17503Orientation.signs 22 0x90626052908192712150652051a850a8519891a4608495a3a94384a140a19781a38193814381a08186718031) = box17503_9_gram951_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x90626052908192712150652051a850a8519891a4608495a3a94384a140a19781a38193814381a08186718031 box17503_9_gram951_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x90626052908192712150652051a850a8519891a4608495a3a94384a1 box17503_9_gram951_run8_eq (box17503_9_gram951_run16_eq))

def box17503_9_gram951 : Tree 11 := .close 22 0x90626052908192712150652051a850a8519891a4608495a3a94384a140a19781a38193814381a08186718031
private theorem box17503_9_gram951_checked : box17503_9_gram951.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram950_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram951_run (by decide +kernel)

private def box17503_9_gram952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram950_right.bind (run row17503Orientation.signs 8 0x90626052908192712150652091a851a850a8519891a4608495a3a94384a140a19781a38193814381a08186718031))).map Grid.toRows)
private def box17503_9_gram952_run0 : Option (Grid 11) := box17503_9_gram952_run0Rows.map Grid.ofRows
private theorem box17503_9_gram952_run0_eq : (box17503_9_gram950_right.bind (run row17503Orientation.signs 8 0x90626052908192712150652091a851a850a8519891a4608495a3a94384a140a19781a38193814381a08186718031)) = box17503_9_gram952_run0 := by decide +kernel

private def box17503_9_gram952_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram952_run0.bind (run row17503Orientation.signs 8 0x90626052908192712150652091a851a850a8519891a4608495a3a94384a1))).map Grid.toRows)
private def box17503_9_gram952_run8 : Option (Grid 11) := box17503_9_gram952_run8Rows.map Grid.ofRows
private theorem box17503_9_gram952_run8_eq : (box17503_9_gram952_run0.bind (run row17503Orientation.signs 8 0x90626052908192712150652091a851a850a8519891a4608495a3a94384a1)) = box17503_9_gram952_run8 := by decide +kernel

private def box17503_9_gram952_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram952_run8.bind (run row17503Orientation.signs 7 0x90626052908192712150652091a8))).map Grid.toRows)
private def box17503_9_gram952_run16 : Option (Grid 11) := box17503_9_gram952_run16Rows.map Grid.ofRows
private theorem box17503_9_gram952_run16_eq : (box17503_9_gram952_run8.bind (run row17503Orientation.signs 7 0x90626052908192712150652091a8)) = box17503_9_gram952_run16 := by decide +kernel

private theorem box17503_9_gram952_run : box17503_9_gram950_right.bind (run row17503Orientation.signs 23 0x90626052908192712150652091a851a850a8519891a4608495a3a94384a140a19781a38193814381a08186718031) = box17503_9_gram952_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x90626052908192712150652091a851a850a8519891a4608495a3a94384a140a19781a38193814381a08186718031 box17503_9_gram952_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x90626052908192712150652091a851a850a8519891a4608495a3a94384a1 box17503_9_gram952_run8_eq (box17503_9_gram952_run16_eq))

def box17503_9_gram952 : Tree 11 := .close 23 0x90626052908192712150652091a851a850a8519891a4608495a3a94384a140a19781a38193814381a08186718031
private theorem box17503_9_gram952_checked : box17503_9_gram952.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram950_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram952_run (by decide +kernel)

def box17503_9_gram950 : Tree 11 := .split 5 0x61946480605291a850a8 1 8 (113152862739230) box17503_9_gram951 box17503_9_gram952
private theorem box17503_9_gram950_checked : box17503_9_gram950.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram948_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram950_run box17503_9_gram950_left_eq box17503_9_gram950_right_eq box17503_9_gram951_checked box17503_9_gram952_checked

def box17503_9_gram948 : Tree 11 := .split 6 0x86a791a484a140a1a941a031 8 10 (-110497207829158) box17503_9_gram949 box17503_9_gram950
private theorem box17503_9_gram948_checked : box17503_9_gram948.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram947_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram948_run box17503_9_gram948_left_eq box17503_9_gram948_right_eq box17503_9_gram949_checked box17503_9_gram950_checked

private def box17503_9_gram953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram947_right.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a390626052938143819081a3719271a94164802150652053a891a850a8519886a791a451a4608495a354a397837183867387a184a140a1a981a081a371a031))).map Grid.toRows)
private def box17503_9_gram953_run0 : Option (Grid 11) := box17503_9_gram953_run0Rows.map Grid.ofRows
private theorem box17503_9_gram953_run0_eq : (box17503_9_gram947_right.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a390626052938143819081a3719271a94164802150652053a891a850a8519886a791a451a4608495a354a397837183867387a184a140a1a981a081a371a031)) = box17503_9_gram953_run0 := by decide +kernel

private def box17503_9_gram953_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram953_run0.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a390626052938143819081a3719271a94164802150652053a891a850a8519886a791a451a4608495a354a397837183))).map Grid.toRows)
private def box17503_9_gram953_run8 : Option (Grid 11) := box17503_9_gram953_run8Rows.map Grid.ofRows
private theorem box17503_9_gram953_run8_eq : (box17503_9_gram953_run0.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a390626052938143819081a3719271a94164802150652053a891a850a8519886a791a451a4608495a354a397837183)) = box17503_9_gram953_run8 := by decide +kernel

private def box17503_9_gram953_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram953_run8.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a390626052938143819081a3719271a94164802150652053a891a850a85198))).map Grid.toRows)
private def box17503_9_gram953_run16 : Option (Grid 11) := box17503_9_gram953_run16Rows.map Grid.ofRows
private theorem box17503_9_gram953_run16_eq : (box17503_9_gram953_run8.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a390626052938143819081a3719271a94164802150652053a891a850a85198)) = box17503_9_gram953_run16 := by decide +kernel

private def box17503_9_gram953_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram953_run16.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a390626052938143819081a3719271))).map Grid.toRows)
private def box17503_9_gram953_run24 : Option (Grid 11) := box17503_9_gram953_run24Rows.map Grid.ofRows
private theorem box17503_9_gram953_run24_eq : (box17503_9_gram953_run16.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a390626052938143819081a3719271)) = box17503_9_gram953_run24 := by decide +kernel

private def box17503_9_gram953_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram953_run24.bind (run row17503Orientation.signs 6 0x5420509842964096609495a3))).map Grid.toRows)
private def box17503_9_gram953_run32 : Option (Grid 11) := box17503_9_gram953_run32Rows.map Grid.ofRows
private theorem box17503_9_gram953_run32_eq : (box17503_9_gram953_run24.bind (run row17503Orientation.signs 6 0x5420509842964096609495a3)) = box17503_9_gram953_run32 := by decide +kernel

private theorem box17503_9_gram953_run : box17503_9_gram947_right.bind (run row17503Orientation.signs 38 0x5420509842964096609495a354a390626052938143819081a3719271a94164802150652053a891a850a8519886a791a451a4608495a354a397837183867387a184a140a1a981a081a371a031) = box17503_9_gram953_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x5420509842964096609495a354a390626052938143819081a3719271a94164802150652053a891a850a8519886a791a451a4608495a354a397837183867387a184a140a1a981a081a371a031 box17503_9_gram953_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x5420509842964096609495a354a390626052938143819081a3719271a94164802150652053a891a850a8519886a791a451a4608495a354a397837183 box17503_9_gram953_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x5420509842964096609495a354a390626052938143819081a3719271a94164802150652053a891a850a85198 box17503_9_gram953_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x5420509842964096609495a354a390626052938143819081a3719271 box17503_9_gram953_run24_eq (box17503_9_gram953_run32_eq))))

def box17503_9_gram953 : Tree 11 := .close 38 0x5420509842964096609495a354a390626052938143819081a3719271a94164802150652053a891a850a8519886a791a451a4608495a354a397837183867387a184a140a1a981a081a371a031
private theorem box17503_9_gram953_checked : box17503_9_gram953.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram947_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram953_run (by decide +kernel)

def box17503_9_gram947 : Tree 11 := .split 6 0x93814381508384a1a0818031 1 10 (185942216481569) box17503_9_gram948 box17503_9_gram953
private theorem box17503_9_gram947_checked : box17503_9_gram947.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram946_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram947_run box17503_9_gram947_left_eq box17503_9_gram947_right_eq box17503_9_gram948_checked box17503_9_gram953_checked

private def box17503_9_gram954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram946_right.bind (run row17503Orientation.signs 8 0x931091a490629381608186719271a94190312150519891a46194608495a36052849197819381a941648091a861a850a886a750a454a3718387a184a154a140a14381a0818031))).map Grid.toRows)
private def box17503_9_gram954_run0 : Option (Grid 11) := box17503_9_gram954_run0Rows.map Grid.ofRows
private theorem box17503_9_gram954_run0_eq : (box17503_9_gram946_right.bind (run row17503Orientation.signs 8 0x931091a490629381608186719271a94190312150519891a46194608495a36052849197819381a941648091a861a850a886a750a454a3718387a184a154a140a14381a0818031)) = box17503_9_gram954_run0 := by decide +kernel

private def box17503_9_gram954_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram954_run0.bind (run row17503Orientation.signs 8 0x931091a490629381608186719271a94190312150519891a46194608495a36052849197819381a941648091a861a850a886a750a454a3))).map Grid.toRows)
private def box17503_9_gram954_run8 : Option (Grid 11) := box17503_9_gram954_run8Rows.map Grid.ofRows
private theorem box17503_9_gram954_run8_eq : (box17503_9_gram954_run0.bind (run row17503Orientation.signs 8 0x931091a490629381608186719271a94190312150519891a46194608495a36052849197819381a941648091a861a850a886a750a454a3)) = box17503_9_gram954_run8 := by decide +kernel

private def box17503_9_gram954_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram954_run8.bind (run row17503Orientation.signs 8 0x931091a490629381608186719271a94190312150519891a46194608495a36052849197819381))).map Grid.toRows)
private def box17503_9_gram954_run16 : Option (Grid 11) := box17503_9_gram954_run16Rows.map Grid.ofRows
private theorem box17503_9_gram954_run16_eq : (box17503_9_gram954_run8.bind (run row17503Orientation.signs 8 0x931091a490629381608186719271a94190312150519891a46194608495a36052849197819381)) = box17503_9_gram954_run16 := by decide +kernel

private def box17503_9_gram954_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram954_run16.bind (run row17503Orientation.signs 8 0x931091a490629381608186719271a941903121505198))).map Grid.toRows)
private def box17503_9_gram954_run24 : Option (Grid 11) := box17503_9_gram954_run24Rows.map Grid.ofRows
private theorem box17503_9_gram954_run24_eq : (box17503_9_gram954_run16.bind (run row17503Orientation.signs 8 0x931091a490629381608186719271a941903121505198)) = box17503_9_gram954_run24 := by decide +kernel

private def box17503_9_gram954_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram954_run24.bind (run row17503Orientation.signs 3 0x931091a49062))).map Grid.toRows)
private def box17503_9_gram954_run32 : Option (Grid 11) := box17503_9_gram954_run32Rows.map Grid.ofRows
private theorem box17503_9_gram954_run32_eq : (box17503_9_gram954_run24.bind (run row17503Orientation.signs 3 0x931091a49062)) = box17503_9_gram954_run32 := by decide +kernel

private theorem box17503_9_gram954_run : box17503_9_gram946_right.bind (run row17503Orientation.signs 35 0x931091a490629381608186719271a94190312150519891a46194608495a36052849197819381a941648091a861a850a886a750a454a3718387a184a154a140a14381a0818031) = box17503_9_gram954_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x931091a490629381608186719271a94190312150519891a46194608495a36052849197819381a941648091a861a850a886a750a454a3718387a184a154a140a14381a0818031 box17503_9_gram954_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x931091a490629381608186719271a94190312150519891a46194608495a36052849197819381a941648091a861a850a886a750a454a3 box17503_9_gram954_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x931091a490629381608186719271a94190312150519891a46194608495a36052849197819381 box17503_9_gram954_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x931091a490629381608186719271a941903121505198 box17503_9_gram954_run24_eq (box17503_9_gram954_run32_eq))))

def box17503_9_gram954 : Tree 11 := .close 35 0x931091a490629381608186719271a94190312150519891a46194608495a36052849197819381a941648091a861a850a886a750a454a3718387a184a154a140a14381a0818031
private theorem box17503_9_gram954_checked : box17503_9_gram954.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram946_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram954_run (by decide +kernel)

def box17503_9_gram946 : Tree 11 := .split 7 0x51a454a1903153a851a851a49381 1 8 (125347651575098) box17503_9_gram947 box17503_9_gram954
private theorem box17503_9_gram946_checked : box17503_9_gram946.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram944_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram946_run box17503_9_gram946_left_eq box17503_9_gram946_right_eq box17503_9_gram947_checked box17503_9_gram954_checked

def box17503_9_gram944 : Tree 11 := .split 9 0x91a4a371a94191a891a4718387a1a981a031 8 10 (-123071375937893) box17503_9_gram945 box17503_9_gram946
theorem box17503_9_gram944_checked : box17503_9_gram944.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram902_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram944_run box17503_9_gram944_left_eq box17503_9_gram944_right_eq box17503_9_gram945_checked box17503_9_gram946_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
