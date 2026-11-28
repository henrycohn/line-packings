module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram2521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2481_right.bind (run row17503Orientation.signs 5 0x93819183938191a49183))).map Grid.toRows)
private def box17503_14_gram2521_run0 : Option (Grid 11) := box17503_14_gram2521_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2521_run0_eq : (box17503_14_gram2481_right.bind (run row17503Orientation.signs 5 0x93819183938191a49183)) = box17503_14_gram2521_run0 := by decide +kernel

private theorem box17503_14_gram2521_run : box17503_14_gram2481_right.bind (run row17503Orientation.signs 5 0x93819183938191a49183) = box17503_14_gram2521_run0 :=
  box17503_14_gram2521_run0_eq

private def box17503_14_gram2521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2521_run0 0 0 1 10 (163680793849423) false).map Grid.toRows)
private def box17503_14_gram2521_left : Option (Grid 11) := box17503_14_gram2521_leftRows.map Grid.ofRows
private theorem box17503_14_gram2521_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2521_run0 0 0 1 10 (163680793849423) false = box17503_14_gram2521_left := by decide +kernel

private def box17503_14_gram2521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2521_run0 0 0 1 10 (163680793849423) true).map Grid.toRows)
private def box17503_14_gram2521_right : Option (Grid 11) := box17503_14_gram2521_rightRows.map Grid.ofRows
private theorem box17503_14_gram2521_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2521_run0 0 0 1 10 (163680793849423) true = box17503_14_gram2521_right := by decide +kernel

private def box17503_14_gram2522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2521_left.bind (run row17503Orientation.signs 7 0x91a451a4918354a151a8a371a941))).map Grid.toRows)
private def box17503_14_gram2522_run0 : Option (Grid 11) := box17503_14_gram2522_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2522_run0_eq : (box17503_14_gram2521_left.bind (run row17503Orientation.signs 7 0x91a451a4918354a151a8a371a941)) = box17503_14_gram2522_run0 := by decide +kernel

private theorem box17503_14_gram2522_run : box17503_14_gram2521_left.bind (run row17503Orientation.signs 7 0x91a451a4918354a151a8a371a941) = box17503_14_gram2522_run0 :=
  box17503_14_gram2522_run0_eq

private def box17503_14_gram2522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2522_run0 0 0 8 10 (-15741129565987) false).map Grid.toRows)
private def box17503_14_gram2522_left : Option (Grid 11) := box17503_14_gram2522_leftRows.map Grid.ofRows
private theorem box17503_14_gram2522_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2522_run0 0 0 8 10 (-15741129565987) false = box17503_14_gram2522_left := by decide +kernel

private def box17503_14_gram2522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2522_run0 0 0 8 10 (-15741129565987) true).map Grid.toRows)
private def box17503_14_gram2522_right : Option (Grid 11) := box17503_14_gram2522_rightRows.map Grid.ofRows
private theorem box17503_14_gram2522_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2522_run0 0 0 8 10 (-15741129565987) true = box17503_14_gram2522_right := by decide +kernel

private def box17503_14_gram2523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2522_left.bind (run row17503Orientation.signs 4 0x51a454a195a851a8))).map Grid.toRows)
private def box17503_14_gram2523_run0 : Option (Grid 11) := box17503_14_gram2523_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2523_run0_eq : (box17503_14_gram2522_left.bind (run row17503Orientation.signs 4 0x51a454a195a851a8)) = box17503_14_gram2523_run0 := by decide +kernel

private theorem box17503_14_gram2523_run : box17503_14_gram2522_left.bind (run row17503Orientation.signs 4 0x51a454a195a851a8) = box17503_14_gram2523_run0 :=
  box17503_14_gram2523_run0_eq

private def box17503_14_gram2523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2523_run0 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram2523_left : Option (Grid 11) := box17503_14_gram2523_leftRows.map Grid.ofRows
private theorem box17503_14_gram2523_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2523_run0 0 0 1 8 (188687280159868) false = box17503_14_gram2523_left := by decide +kernel

private def box17503_14_gram2523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2523_run0 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram2523_right : Option (Grid 11) := box17503_14_gram2523_rightRows.map Grid.ofRows
private theorem box17503_14_gram2523_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2523_run0 0 0 1 8 (188687280159868) true = box17503_14_gram2523_right := by decide +kernel

private def box17503_14_gram2524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2523_left.bind (run row17503Orientation.signs 6 0x438193a8a381a94190318031))).map Grid.toRows)
private def box17503_14_gram2524_run0 : Option (Grid 11) := box17503_14_gram2524_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2524_run0_eq : (box17503_14_gram2523_left.bind (run row17503Orientation.signs 6 0x438193a8a381a94190318031)) = box17503_14_gram2524_run0 := by decide +kernel

private theorem box17503_14_gram2524_run : box17503_14_gram2523_left.bind (run row17503Orientation.signs 6 0x438193a8a381a94190318031) = box17503_14_gram2524_run0 :=
  box17503_14_gram2524_run0_eq

private def box17503_14_gram2524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2524_run0 0 0 1 10 (157516641170946) false).map Grid.toRows)
private def box17503_14_gram2524_left : Option (Grid 11) := box17503_14_gram2524_leftRows.map Grid.ofRows
private theorem box17503_14_gram2524_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2524_run0 0 0 1 10 (157516641170946) false = box17503_14_gram2524_left := by decide +kernel

private def box17503_14_gram2524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2524_run0 0 0 1 10 (157516641170946) true).map Grid.toRows)
private def box17503_14_gram2524_right : Option (Grid 11) := box17503_14_gram2524_rightRows.map Grid.ofRows
private theorem box17503_14_gram2524_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2524_run0 0 0 1 10 (157516641170946) true = box17503_14_gram2524_right := by decide +kernel

private def box17503_14_gram2525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2524_left.bind (run row17503Orientation.signs 8 0x409880944093905240a143819541a04184909180913093a890a840989184a94390524381849092859052954182a0928554a15081a251954182a0215051a4918354a15081a2515031215093a890a851a4a94354a143815081503193a853a851a851a49184a94384a154a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram2525_run0 : Option (Grid 11) := box17503_14_gram2525_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2525_run0_eq : (box17503_14_gram2524_left.bind (run row17503Orientation.signs 8 0x409880944093905240a143819541a04184909180913093a890a840989184a94390524381849092859052954182a0928554a15081a251954182a0215051a4918354a15081a2515031215093a890a851a4a94354a143815081503193a853a851a851a49184a94384a154a140a1a381a081)) = box17503_14_gram2525_run0 := by decide +kernel

private def box17503_14_gram2525_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2525_run0.bind (run row17503Orientation.signs 8 0x409880944093905240a143819541a04184909180913093a890a840989184a94390524381849092859052954182a0928554a15081a251954182a0215051a4918354a15081a2515031215093a890a851a4a94354a143815081503193a853a851a8))).map Grid.toRows)
private def box17503_14_gram2525_run8 : Option (Grid 11) := box17503_14_gram2525_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2525_run8_eq : (box17503_14_gram2525_run0.bind (run row17503Orientation.signs 8 0x409880944093905240a143819541a04184909180913093a890a840989184a94390524381849092859052954182a0928554a15081a251954182a0215051a4918354a15081a2515031215093a890a851a4a94354a143815081503193a853a851a8)) = box17503_14_gram2525_run8 := by decide +kernel

private def box17503_14_gram2525_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2525_run8.bind (run row17503Orientation.signs 8 0x409880944093905240a143819541a04184909180913093a890a840989184a94390524381849092859052954182a0928554a15081a251954182a0215051a4918354a15081a2515031215093a890a851a4))).map Grid.toRows)
private def box17503_14_gram2525_run16 : Option (Grid 11) := box17503_14_gram2525_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2525_run16_eq : (box17503_14_gram2525_run8.bind (run row17503Orientation.signs 8 0x409880944093905240a143819541a04184909180913093a890a840989184a94390524381849092859052954182a0928554a15081a251954182a0215051a4918354a15081a2515031215093a890a851a4)) = box17503_14_gram2525_run16 := by decide +kernel

private def box17503_14_gram2525_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2525_run16.bind (run row17503Orientation.signs 8 0x409880944093905240a143819541a04184909180913093a890a840989184a94390524381849092859052954182a0928554a15081a251954182a0215051a49183))).map Grid.toRows)
private def box17503_14_gram2525_run24 : Option (Grid 11) := box17503_14_gram2525_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2525_run24_eq : (box17503_14_gram2525_run16.bind (run row17503Orientation.signs 8 0x409880944093905240a143819541a04184909180913093a890a840989184a94390524381849092859052954182a0928554a15081a251954182a0215051a49183)) = box17503_14_gram2525_run24 := by decide +kernel

private def box17503_14_gram2525_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2525_run24.bind (run row17503Orientation.signs 8 0x409880944093905240a143819541a04184909180913093a890a840989184a94390524381849092859052954182a09285))).map Grid.toRows)
private def box17503_14_gram2525_run32 : Option (Grid 11) := box17503_14_gram2525_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2525_run32_eq : (box17503_14_gram2525_run24.bind (run row17503Orientation.signs 8 0x409880944093905240a143819541a04184909180913093a890a840989184a94390524381849092859052954182a09285)) = box17503_14_gram2525_run32 := by decide +kernel

private def box17503_14_gram2525_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2525_run32.bind (run row17503Orientation.signs 8 0x409880944093905240a143819541a04184909180913093a890a840989184a943))).map Grid.toRows)
private def box17503_14_gram2525_run40 : Option (Grid 11) := box17503_14_gram2525_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2525_run40_eq : (box17503_14_gram2525_run32.bind (run row17503Orientation.signs 8 0x409880944093905240a143819541a04184909180913093a890a840989184a943)) = box17503_14_gram2525_run40 := by decide +kernel

private def box17503_14_gram2525_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2525_run40.bind (run row17503Orientation.signs 8 0x409880944093905240a143819541a041))).map Grid.toRows)
private def box17503_14_gram2525_run48 : Option (Grid 11) := box17503_14_gram2525_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2525_run48_eq : (box17503_14_gram2525_run40.bind (run row17503Orientation.signs 8 0x409880944093905240a143819541a041)) = box17503_14_gram2525_run48 := by decide +kernel

private theorem box17503_14_gram2525_run : box17503_14_gram2524_left.bind (run row17503Orientation.signs 56 0x409880944093905240a143819541a04184909180913093a890a840989184a94390524381849092859052954182a0928554a15081a251954182a0215051a4918354a15081a2515031215093a890a851a4a94354a143815081503193a853a851a851a49184a94384a154a140a1a381a081) = box17503_14_gram2525_run48 :=
  run_from_eq row17503Orientation.signs 8 48 0x409880944093905240a143819541a04184909180913093a890a840989184a94390524381849092859052954182a0928554a15081a251954182a0215051a4918354a15081a2515031215093a890a851a4a94354a143815081503193a853a851a851a49184a94384a154a140a1a381a081 box17503_14_gram2525_run0_eq (run_from_eq row17503Orientation.signs 8 40 0x409880944093905240a143819541a04184909180913093a890a840989184a94390524381849092859052954182a0928554a15081a251954182a0215051a4918354a15081a2515031215093a890a851a4a94354a143815081503193a853a851a8 box17503_14_gram2525_run8_eq (run_from_eq row17503Orientation.signs 8 32 0x409880944093905240a143819541a04184909180913093a890a840989184a94390524381849092859052954182a0928554a15081a251954182a0215051a4918354a15081a2515031215093a890a851a4 box17503_14_gram2525_run16_eq (run_from_eq row17503Orientation.signs 8 24 0x409880944093905240a143819541a04184909180913093a890a840989184a94390524381849092859052954182a0928554a15081a251954182a0215051a49183 box17503_14_gram2525_run24_eq (run_from_eq row17503Orientation.signs 8 16 0x409880944093905240a143819541a04184909180913093a890a840989184a94390524381849092859052954182a09285 box17503_14_gram2525_run32_eq (run_from_eq row17503Orientation.signs 8 8 0x409880944093905240a143819541a04184909180913093a890a840989184a943 box17503_14_gram2525_run40_eq (box17503_14_gram2525_run48_eq))))))

def box17503_14_gram2525 : Tree 11 := .close 56 0x409880944093905240a143819541a04184909180913093a890a840989184a94390524381849092859052954182a0928554a15081a251954182a0215051a4918354a15081a2515031215093a890a851a4a94354a143815081503193a853a851a851a49184a94384a154a140a1a381a081
private theorem box17503_14_gram2525_checked : box17503_14_gram2525.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2524_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2525_run (by decide +kernel)

private def box17503_14_gram2526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2524_right.bind (run row17503Orientation.signs 8 0x809440939052508143514051503195a893a8928551a4a943954354a15381438193a853a851a882a551a4a94384a1a381a251))).map Grid.toRows)
private def box17503_14_gram2526_run0 : Option (Grid 11) := box17503_14_gram2526_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2526_run0_eq : (box17503_14_gram2524_right.bind (run row17503Orientation.signs 8 0x809440939052508143514051503195a893a8928551a4a943954354a15381438193a853a851a882a551a4a94384a1a381a251)) = box17503_14_gram2526_run0 := by decide +kernel

private def box17503_14_gram2526_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2526_run0.bind (run row17503Orientation.signs 8 0x809440939052508143514051503195a893a8928551a4a943954354a15381438193a8))).map Grid.toRows)
private def box17503_14_gram2526_run8 : Option (Grid 11) := box17503_14_gram2526_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2526_run8_eq : (box17503_14_gram2526_run0.bind (run row17503Orientation.signs 8 0x809440939052508143514051503195a893a8928551a4a943954354a15381438193a8)) = box17503_14_gram2526_run8 := by decide +kernel

private def box17503_14_gram2526_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2526_run8.bind (run row17503Orientation.signs 8 0x809440939052508143514051503195a893a8))).map Grid.toRows)
private def box17503_14_gram2526_run16 : Option (Grid 11) := box17503_14_gram2526_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2526_run16_eq : (box17503_14_gram2526_run8.bind (run row17503Orientation.signs 8 0x809440939052508143514051503195a893a8)) = box17503_14_gram2526_run16 := by decide +kernel

private def box17503_14_gram2526_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2526_run16.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_14_gram2526_run24 : Option (Grid 11) := box17503_14_gram2526_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2526_run24_eq : (box17503_14_gram2526_run16.bind (run row17503Orientation.signs 1 0x8094)) = box17503_14_gram2526_run24 := by decide +kernel

private theorem box17503_14_gram2526_run : box17503_14_gram2524_right.bind (run row17503Orientation.signs 25 0x809440939052508143514051503195a893a8928551a4a943954354a15381438193a853a851a882a551a4a94384a1a381a251) = box17503_14_gram2526_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x809440939052508143514051503195a893a8928551a4a943954354a15381438193a853a851a882a551a4a94384a1a381a251 box17503_14_gram2526_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x809440939052508143514051503195a893a8928551a4a943954354a15381438193a8 box17503_14_gram2526_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x809440939052508143514051503195a893a8 box17503_14_gram2526_run16_eq (box17503_14_gram2526_run24_eq)))

def box17503_14_gram2526 : Tree 11 := .close 25 0x809440939052508143514051503195a893a8928551a4a943954354a15381438193a853a851a882a551a4a94384a1a381a251
private theorem box17503_14_gram2526_checked : box17503_14_gram2526.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2524_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2526_run (by decide +kernel)

def box17503_14_gram2524 : Tree 11 := .split 6 0x438193a8a381a94190318031 1 10 (157516641170946) box17503_14_gram2525 box17503_14_gram2526
private theorem box17503_14_gram2524_checked : box17503_14_gram2524.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2523_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2524_run box17503_14_gram2524_left_eq box17503_14_gram2524_right_eq box17503_14_gram2525_checked box17503_14_gram2526_checked

private def box17503_14_gram2527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2523_right.bind (run row17503Orientation.signs 1 0x8051))).map Grid.toRows)
private def box17503_14_gram2527_run0 : Option (Grid 11) := box17503_14_gram2527_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2527_run0_eq : (box17503_14_gram2523_right.bind (run row17503Orientation.signs 1 0x8051)) = box17503_14_gram2527_run0 := by decide +kernel

private theorem box17503_14_gram2527_run : box17503_14_gram2523_right.bind (run row17503Orientation.signs 1 0x8051) = box17503_14_gram2527_run0 :=
  box17503_14_gram2527_run0_eq

def box17503_14_gram2527 : Tree 11 := .close 1 0x8051
private theorem box17503_14_gram2527_checked : box17503_14_gram2527.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2523_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2527_run (by decide +kernel)

def box17503_14_gram2523 : Tree 11 := .split 4 0x51a454a195a851a8 1 8 (188687280159868) box17503_14_gram2524 box17503_14_gram2527
private theorem box17503_14_gram2523_checked : box17503_14_gram2523.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2522_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2523_run box17503_14_gram2523_left_eq box17503_14_gram2523_right_eq box17503_14_gram2524_checked box17503_14_gram2527_checked

private def box17503_14_gram2528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2522_right.bind (run row17503Orientation.signs 8 0x849090a884a5906254a1a05140519285a154605454a15081657140519541503151a882a551a4a154918354a1a25175a893a853a851a887a5a9419031))).map Grid.toRows)
private def box17503_14_gram2528_run0 : Option (Grid 11) := box17503_14_gram2528_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2528_run0_eq : (box17503_14_gram2522_right.bind (run row17503Orientation.signs 8 0x849090a884a5906254a1a05140519285a154605454a15081657140519541503151a882a551a4a154918354a1a25175a893a853a851a887a5a9419031)) = box17503_14_gram2528_run0 := by decide +kernel

private def box17503_14_gram2528_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2528_run0.bind (run row17503Orientation.signs 8 0x849090a884a5906254a1a05140519285a154605454a15081657140519541503151a882a551a4a154918354a1))).map Grid.toRows)
private def box17503_14_gram2528_run8 : Option (Grid 11) := box17503_14_gram2528_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2528_run8_eq : (box17503_14_gram2528_run0.bind (run row17503Orientation.signs 8 0x849090a884a5906254a1a05140519285a154605454a15081657140519541503151a882a551a4a154918354a1)) = box17503_14_gram2528_run8 := by decide +kernel

private def box17503_14_gram2528_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2528_run8.bind (run row17503Orientation.signs 8 0x849090a884a5906254a1a05140519285a154605454a1508165714051))).map Grid.toRows)
private def box17503_14_gram2528_run16 : Option (Grid 11) := box17503_14_gram2528_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2528_run16_eq : (box17503_14_gram2528_run8.bind (run row17503Orientation.signs 8 0x849090a884a5906254a1a05140519285a154605454a1508165714051)) = box17503_14_gram2528_run16 := by decide +kernel

private def box17503_14_gram2528_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2528_run16.bind (run row17503Orientation.signs 6 0x849090a884a5906254a1a051))).map Grid.toRows)
private def box17503_14_gram2528_run24 : Option (Grid 11) := box17503_14_gram2528_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2528_run24_eq : (box17503_14_gram2528_run16.bind (run row17503Orientation.signs 6 0x849090a884a5906254a1a051)) = box17503_14_gram2528_run24 := by decide +kernel

private theorem box17503_14_gram2528_run : box17503_14_gram2522_right.bind (run row17503Orientation.signs 30 0x849090a884a5906254a1a05140519285a154605454a15081657140519541503151a882a551a4a154918354a1a25175a893a853a851a887a5a9419031) = box17503_14_gram2528_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x849090a884a5906254a1a05140519285a154605454a15081657140519541503151a882a551a4a154918354a1a25175a893a853a851a887a5a9419031 box17503_14_gram2528_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x849090a884a5906254a1a05140519285a154605454a15081657140519541503151a882a551a4a154918354a1 box17503_14_gram2528_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x849090a884a5906254a1a05140519285a154605454a1508165714051 box17503_14_gram2528_run16_eq (box17503_14_gram2528_run24_eq)))

def box17503_14_gram2528 : Tree 11 := .close 30 0x849090a884a5906254a1a05140519285a154605454a15081657140519541503151a882a551a4a154918354a1a25175a893a853a851a887a5a9419031
private theorem box17503_14_gram2528_checked : box17503_14_gram2528.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2522_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2528_run (by decide +kernel)

def box17503_14_gram2522 : Tree 11 := .split 7 0x91a451a4918354a151a8a371a941 8 10 (-15741129565987) box17503_14_gram2523 box17503_14_gram2528
private theorem box17503_14_gram2522_checked : box17503_14_gram2522.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2521_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2522_run box17503_14_gram2522_left_eq box17503_14_gram2522_right_eq box17503_14_gram2523_checked box17503_14_gram2528_checked

private def box17503_14_gram2529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2521_right.bind (run row17503Orientation.signs 7 0x108551a4a18551a454a151a851a4))).map Grid.toRows)
private def box17503_14_gram2529_run0 : Option (Grid 11) := box17503_14_gram2529_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2529_run0_eq : (box17503_14_gram2521_right.bind (run row17503Orientation.signs 7 0x108551a4a18551a454a151a851a4)) = box17503_14_gram2529_run0 := by decide +kernel

private theorem box17503_14_gram2529_run : box17503_14_gram2521_right.bind (run row17503Orientation.signs 7 0x108551a4a18551a454a151a851a4) = box17503_14_gram2529_run0 :=
  box17503_14_gram2529_run0_eq

def box17503_14_gram2529 : Tree 11 := .close 7 0x108551a4a18551a454a151a851a4
private theorem box17503_14_gram2529_checked : box17503_14_gram2529.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2521_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2529_run (by decide +kernel)

def box17503_14_gram2521 : Tree 11 := .split 5 0x93819183938191a49183 1 10 (163680793849423) box17503_14_gram2522 box17503_14_gram2529
theorem box17503_14_gram2521_checked : box17503_14_gram2521.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2481_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2521_run box17503_14_gram2521_left_eq box17503_14_gram2521_right_eq box17503_14_gram2522_checked box17503_14_gram2529_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
