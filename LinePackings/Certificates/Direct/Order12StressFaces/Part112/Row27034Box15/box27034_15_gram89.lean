module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box15.Bounds

/-! # Gram checks for row 27034 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27034_15_gram89_run : box27034_15_gram9_right.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram9_right :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram9_right

private def box27034_15_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram9_right 0 0 0 6 (94575318472829) false).map Grid.toRows)
private def box27034_15_gram89_left : Option (Grid 12) := box27034_15_gram89_leftRows.map Grid.ofRows
private theorem box27034_15_gram89_left_eq : splitChild? row27034Orientation.signs box27034_15_gram9_right 0 0 0 6 (94575318472829) false = box27034_15_gram89_left := by decide +kernel

private def box27034_15_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram9_right 0 0 0 6 (94575318472829) true).map Grid.toRows)
private def box27034_15_gram89_right : Option (Grid 12) := box27034_15_gram89_rightRows.map Grid.ofRows
private theorem box27034_15_gram89_right_eq : splitChild? row27034Orientation.signs box27034_15_gram9_right 0 0 0 6 (94575318472829) true = box27034_15_gram89_right := by decide +kernel

private theorem box27034_15_gram90_run : box27034_15_gram89_left.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram89_left :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram89_left

private def box27034_15_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram89_left 0 0 0 11 (-22052852600705) false).map Grid.toRows)
private def box27034_15_gram90_left : Option (Grid 12) := box27034_15_gram90_leftRows.map Grid.ofRows
private theorem box27034_15_gram90_left_eq : splitChild? row27034Orientation.signs box27034_15_gram89_left 0 0 0 11 (-22052852600705) false = box27034_15_gram90_left := by decide +kernel

private def box27034_15_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram89_left 0 0 0 11 (-22052852600705) true).map Grid.toRows)
private def box27034_15_gram90_right : Option (Grid 12) := box27034_15_gram90_rightRows.map Grid.ofRows
private theorem box27034_15_gram90_right_eq : splitChild? row27034Orientation.signs box27034_15_gram89_left 0 0 0 11 (-22052852600705) true = box27034_15_gram90_right := by decide +kernel

private def box27034_15_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram90_left.bind (run row27034Orientation.signs 4 0x6320321021b0b410))).map Grid.toRows)
private def box27034_15_gram91_run0 : Option (Grid 12) := box27034_15_gram91_run0Rows.map Grid.ofRows
private theorem box27034_15_gram91_run0_eq : (box27034_15_gram90_left.bind (run row27034Orientation.signs 4 0x6320321021b0b410)) = box27034_15_gram91_run0 := by decide +kernel

private theorem box27034_15_gram91_run : box27034_15_gram90_left.bind (run row27034Orientation.signs 4 0x6320321021b0b410) = box27034_15_gram91_run0 :=
  box27034_15_gram91_run0_eq

private def box27034_15_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram91_run0 0 0 4 6 (-74831993377562) false).map Grid.toRows)
private def box27034_15_gram91_left : Option (Grid 12) := box27034_15_gram91_leftRows.map Grid.ofRows
private theorem box27034_15_gram91_left_eq : splitChild? row27034Orientation.signs box27034_15_gram91_run0 0 0 4 6 (-74831993377562) false = box27034_15_gram91_left := by decide +kernel

private def box27034_15_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram91_run0 0 0 4 6 (-74831993377562) true).map Grid.toRows)
private def box27034_15_gram91_right : Option (Grid 12) := box27034_15_gram91_rightRows.map Grid.ofRows
private theorem box27034_15_gram91_right_eq : splitChild? row27034Orientation.signs box27034_15_gram91_run0 0 0 4 6 (-74831993377562) true = box27034_15_gram91_right := by decide +kernel

private def box27034_15_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram91_left.bind (run row27034Orientation.signs 5 0x61436310614363406140))).map Grid.toRows)
private def box27034_15_gram92_run0 : Option (Grid 12) := box27034_15_gram92_run0Rows.map Grid.ofRows
private theorem box27034_15_gram92_run0_eq : (box27034_15_gram91_left.bind (run row27034Orientation.signs 5 0x61436310614363406140)) = box27034_15_gram92_run0 := by decide +kernel

private theorem box27034_15_gram92_run : box27034_15_gram91_left.bind (run row27034Orientation.signs 5 0x61436310614363406140) = box27034_15_gram92_run0 :=
  box27034_15_gram92_run0_eq

private def box27034_15_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram92_run0 0 0 0 6 (62225845213215) false).map Grid.toRows)
private def box27034_15_gram92_left : Option (Grid 12) := box27034_15_gram92_leftRows.map Grid.ofRows
private theorem box27034_15_gram92_left_eq : splitChild? row27034Orientation.signs box27034_15_gram92_run0 0 0 0 6 (62225845213215) false = box27034_15_gram92_left := by decide +kernel

private def box27034_15_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram92_run0 0 0 0 6 (62225845213215) true).map Grid.toRows)
private def box27034_15_gram92_right : Option (Grid 12) := box27034_15_gram92_rightRows.map Grid.ofRows
private theorem box27034_15_gram92_right_eq : splitChild? row27034Orientation.signs box27034_15_gram92_run0 0 0 0 6 (62225845213215) true = box27034_15_gram92_right := by decide +kernel

private def box27034_15_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram92_left.bind (run row27034Orientation.signs 21 0x93646310421050b12130b1206120321021303210213032102130321090624231b4604260216063406140))).map Grid.toRows)
private def box27034_15_gram93_run0 : Option (Grid 12) := box27034_15_gram93_run0Rows.map Grid.ofRows
private theorem box27034_15_gram93_run0_eq : (box27034_15_gram92_left.bind (run row27034Orientation.signs 21 0x93646310421050b12130b1206120321021303210213032102130321090624231b4604260216063406140)) = box27034_15_gram93_run0 := by decide +kernel

private theorem box27034_15_gram93_run : box27034_15_gram92_left.bind (run row27034Orientation.signs 21 0x93646310421050b12130b1206120321021303210213032102130321090624231b4604260216063406140) = box27034_15_gram93_run0 :=
  box27034_15_gram93_run0_eq

private def box27034_15_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram93_run0 0 0 0 11 (-45228023625719) false).map Grid.toRows)
private def box27034_15_gram93_left : Option (Grid 12) := box27034_15_gram93_leftRows.map Grid.ofRows
private theorem box27034_15_gram93_left_eq : splitChild? row27034Orientation.signs box27034_15_gram93_run0 0 0 0 11 (-45228023625719) false = box27034_15_gram93_left := by decide +kernel

private def box27034_15_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram93_run0 0 0 0 11 (-45228023625719) true).map Grid.toRows)
private def box27034_15_gram93_right : Option (Grid 12) := box27034_15_gram93_rightRows.map Grid.ofRows
private theorem box27034_15_gram93_right_eq : splitChild? row27034Orientation.signs box27034_15_gram93_run0 0 0 0 11 (-45228023625719) true = box27034_15_gram93_right := by decide +kernel

private def box27034_15_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram93_left.bind (run row27034Orientation.signs 32 0x6094906260426432423192b0b960b24032402140213063204210321092b6429690b4b96492b3b483b24021306420b3204210321090b6b9649364b483634242312130b320632032102140429692b6b964b483b340b240b320))).map Grid.toRows)
private def box27034_15_gram94_run0 : Option (Grid 12) := box27034_15_gram94_run0Rows.map Grid.ofRows
private theorem box27034_15_gram94_run0_eq : (box27034_15_gram93_left.bind (run row27034Orientation.signs 32 0x6094906260426432423192b0b960b24032402140213063204210321092b6429690b4b96492b3b483b24021306420b3204210321090b6b9649364b483634242312130b320632032102140429692b6b964b483b340b240b320)) = box27034_15_gram94_run0 := by decide +kernel

private def box27034_15_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram94_run0.bind (run row27034Orientation.signs 12 0x6094906260426432423192b0b960b2403240214021306320))).map Grid.toRows)
private def box27034_15_gram94_run32 : Option (Grid 12) := box27034_15_gram94_run32Rows.map Grid.ofRows
private theorem box27034_15_gram94_run32_eq : (box27034_15_gram94_run0.bind (run row27034Orientation.signs 12 0x6094906260426432423192b0b960b2403240214021306320)) = box27034_15_gram94_run32 := by decide +kernel

private theorem box27034_15_gram94_run : box27034_15_gram93_left.bind (run row27034Orientation.signs 44 0x6094906260426432423192b0b960b24032402140213063204210321092b6429690b4b96492b3b483b24021306420b3204210321090b6b9649364b483634242312130b320632032102140429692b6b964b483b340b240b320) = box27034_15_gram94_run32 :=
  run_from_eq row27034Orientation.signs 32 12 0x6094906260426432423192b0b960b24032402140213063204210321092b6429690b4b96492b3b483b24021306420b3204210321090b6b9649364b483634242312130b320632032102140429692b6b964b483b340b240b320 box27034_15_gram94_run0_eq (box27034_15_gram94_run32_eq)

def box27034_15_gram94 : Tree 12 := .close 44 0x6094906260426432423192b0b960b24032402140213063204210321092b6429690b4b96492b3b483b24021306420b3204210321090b6b9649364b483634242312130b320632032102140429692b6b964b483b340b240b320
private theorem box27034_15_gram94_checked : box27034_15_gram94.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram93_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram94_run (by decide +kernel)

private def box27034_15_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram93_right.bind (run row27034Orientation.signs 32 0x429692b364324231b240214021306320421032104296b96492b3b45021404296b96492b3504154b0b450b350b964506165b0b450506165b054b0506165b0b340b240506165b0b460))).map Grid.toRows)
private def box27034_15_gram95_run0 : Option (Grid 12) := box27034_15_gram95_run0Rows.map Grid.ofRows
private theorem box27034_15_gram95_run0_eq : (box27034_15_gram93_right.bind (run row27034Orientation.signs 32 0x429692b364324231b240214021306320421032104296b96492b3b45021404296b96492b3504154b0b450b350b964506165b0b450506165b054b0506165b0b340b240506165b0b460)) = box27034_15_gram95_run0 := by decide +kernel

private def box27034_15_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram95_run0.bind (run row27034Orientation.signs 4 0x429692b364324231))).map Grid.toRows)
private def box27034_15_gram95_run32 : Option (Grid 12) := box27034_15_gram95_run32Rows.map Grid.ofRows
private theorem box27034_15_gram95_run32_eq : (box27034_15_gram95_run0.bind (run row27034Orientation.signs 4 0x429692b364324231)) = box27034_15_gram95_run32 := by decide +kernel

private theorem box27034_15_gram95_run : box27034_15_gram93_right.bind (run row27034Orientation.signs 36 0x429692b364324231b240214021306320421032104296b96492b3b45021404296b96492b3504154b0b450b350b964506165b0b450506165b054b0506165b0b340b240506165b0b460) = box27034_15_gram95_run32 :=
  run_from_eq row27034Orientation.signs 32 4 0x429692b364324231b240214021306320421032104296b96492b3b45021404296b96492b3504154b0b450b350b964506165b0b450506165b054b0506165b0b340b240506165b0b460 box27034_15_gram95_run0_eq (box27034_15_gram95_run32_eq)

def box27034_15_gram95 : Tree 12 := .close 36 0x429692b364324231b240214021306320421032104296b96492b3b45021404296b96492b3504154b0b450b350b964506165b0b450506165b054b0506165b0b340b240506165b0b460
private theorem box27034_15_gram95_checked : box27034_15_gram95.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram93_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram95_run (by decide +kernel)

def box27034_15_gram93 : Tree 12 := .split 21 0x93646310421050b12130b1206120321021303210213032102130321090624231b4604260216063406140 0 11 (-45228023625719) box27034_15_gram94 box27034_15_gram95
private theorem box27034_15_gram93_checked : box27034_15_gram93.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram92_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram93_run box27034_15_gram93_left_eq box27034_15_gram93_right_eq box27034_15_gram94_checked box27034_15_gram95_checked

private def box27034_15_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram92_right.bind (run row27034Orientation.signs 1 0x4260))).map Grid.toRows)
private def box27034_15_gram96_run0 : Option (Grid 12) := box27034_15_gram96_run0Rows.map Grid.ofRows
private theorem box27034_15_gram96_run0_eq : (box27034_15_gram92_right.bind (run row27034Orientation.signs 1 0x4260)) = box27034_15_gram96_run0 := by decide +kernel

private theorem box27034_15_gram96_run : box27034_15_gram92_right.bind (run row27034Orientation.signs 1 0x4260) = box27034_15_gram96_run0 :=
  box27034_15_gram96_run0_eq

private def box27034_15_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram96_run0 0 0 0 11 (-45228023625719) false).map Grid.toRows)
private def box27034_15_gram96_left : Option (Grid 12) := box27034_15_gram96_leftRows.map Grid.ofRows
private theorem box27034_15_gram96_left_eq : splitChild? row27034Orientation.signs box27034_15_gram96_run0 0 0 0 11 (-45228023625719) false = box27034_15_gram96_left := by decide +kernel

private def box27034_15_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram96_run0 0 0 0 11 (-45228023625719) true).map Grid.toRows)
private def box27034_15_gram96_right : Option (Grid 12) := box27034_15_gram96_rightRows.map Grid.ofRows
private theorem box27034_15_gram96_right_eq : splitChild? row27034Orientation.signs box27034_15_gram96_run0 0 0 0 11 (-45228023625719) true = box27034_15_gram96_right := by decide +kernel

private def box27034_15_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram96_left.bind (run row27034Orientation.signs 3 0x42b0b460b260))).map Grid.toRows)
private def box27034_15_gram97_run0 : Option (Grid 12) := box27034_15_gram97_run0Rows.map Grid.ofRows
private theorem box27034_15_gram97_run0_eq : (box27034_15_gram96_left.bind (run row27034Orientation.signs 3 0x42b0b460b260)) = box27034_15_gram97_run0 := by decide +kernel

private theorem box27034_15_gram97_run : box27034_15_gram96_left.bind (run row27034Orientation.signs 3 0x42b0b460b260) = box27034_15_gram97_run0 :=
  box27034_15_gram97_run0_eq

private def box27034_15_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram97_run0 0 0 4 6 (-97309804089542) false).map Grid.toRows)
private def box27034_15_gram97_left : Option (Grid 12) := box27034_15_gram97_leftRows.map Grid.ofRows
private theorem box27034_15_gram97_left_eq : splitChild? row27034Orientation.signs box27034_15_gram97_run0 0 0 4 6 (-97309804089542) false = box27034_15_gram97_left := by decide +kernel

private def box27034_15_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram97_run0 0 0 4 6 (-97309804089542) true).map Grid.toRows)
private def box27034_15_gram97_right : Option (Grid 12) := box27034_15_gram97_rightRows.map Grid.ofRows
private theorem box27034_15_gram97_right_eq : splitChild? row27034Orientation.signs box27034_15_gram97_run0 0 0 4 6 (-97309804089542) true = box27034_15_gram97_right := by decide +kernel

private def box27034_15_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram97_left.bind (run row27034Orientation.signs 5 0x6420429692b6b964b460))).map Grid.toRows)
private def box27034_15_gram98_run0 : Option (Grid 12) := box27034_15_gram98_run0Rows.map Grid.ofRows
private theorem box27034_15_gram98_run0_eq : (box27034_15_gram97_left.bind (run row27034Orientation.signs 5 0x6420429692b6b964b460)) = box27034_15_gram98_run0 := by decide +kernel

private theorem box27034_15_gram98_run : box27034_15_gram97_left.bind (run row27034Orientation.signs 5 0x6420429692b6b964b460) = box27034_15_gram98_run0 :=
  box27034_15_gram98_run0_eq

def box27034_15_gram98 : Tree 12 := .close 5 0x6420429692b6b964b460
private theorem box27034_15_gram98_checked : box27034_15_gram98.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram97_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram98_run (by decide +kernel)

private def box27034_15_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram97_right.bind (run row27034Orientation.signs 14 0x6094906490b390629031b34092b690b6b96493649164b46063406140))).map Grid.toRows)
private def box27034_15_gram99_run0 : Option (Grid 12) := box27034_15_gram99_run0Rows.map Grid.ofRows
private theorem box27034_15_gram99_run0_eq : (box27034_15_gram97_right.bind (run row27034Orientation.signs 14 0x6094906490b390629031b34092b690b6b96493649164b46063406140)) = box27034_15_gram99_run0 := by decide +kernel

private theorem box27034_15_gram99_run : box27034_15_gram97_right.bind (run row27034Orientation.signs 14 0x6094906490b390629031b34092b690b6b96493649164b46063406140) = box27034_15_gram99_run0 :=
  box27034_15_gram99_run0_eq

def box27034_15_gram99 : Tree 12 := .close 14 0x6094906490b390629031b34092b690b6b96493649164b46063406140
private theorem box27034_15_gram99_checked : box27034_15_gram99.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram97_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram99_run (by decide +kernel)

def box27034_15_gram97 : Tree 12 := .split 3 0x42b0b460b260 4 6 (-97309804089542) box27034_15_gram98 box27034_15_gram99
private theorem box27034_15_gram97_checked : box27034_15_gram97.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram96_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram97_run box27034_15_gram97_left_eq box27034_15_gram97_right_eq box27034_15_gram98_checked box27034_15_gram99_checked

private def box27034_15_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram96_right.bind (run row27034Orientation.signs 3 0x42b0b460b260))).map Grid.toRows)
private def box27034_15_gram100_run0 : Option (Grid 12) := box27034_15_gram100_run0Rows.map Grid.ofRows
private theorem box27034_15_gram100_run0_eq : (box27034_15_gram96_right.bind (run row27034Orientation.signs 3 0x42b0b460b260)) = box27034_15_gram100_run0 := by decide +kernel

private theorem box27034_15_gram100_run : box27034_15_gram96_right.bind (run row27034Orientation.signs 3 0x42b0b460b260) = box27034_15_gram100_run0 :=
  box27034_15_gram100_run0_eq

private def box27034_15_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram100_run0 0 0 4 6 (-97309804089542) false).map Grid.toRows)
private def box27034_15_gram100_left : Option (Grid 12) := box27034_15_gram100_leftRows.map Grid.ofRows
private theorem box27034_15_gram100_left_eq : splitChild? row27034Orientation.signs box27034_15_gram100_run0 0 0 4 6 (-97309804089542) false = box27034_15_gram100_left := by decide +kernel

private def box27034_15_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram100_run0 0 0 4 6 (-97309804089542) true).map Grid.toRows)
private def box27034_15_gram100_right : Option (Grid 12) := box27034_15_gram100_rightRows.map Grid.ofRows
private theorem box27034_15_gram100_right_eq : splitChild? row27034Orientation.signs box27034_15_gram100_run0 0 0 4 6 (-97309804089542) true = box27034_15_gram100_right := by decide +kernel

private def box27034_15_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram100_left.bind (run row27034Orientation.signs 5 0x6420429692b6b964b460))).map Grid.toRows)
private def box27034_15_gram101_run0 : Option (Grid 12) := box27034_15_gram101_run0Rows.map Grid.ofRows
private theorem box27034_15_gram101_run0_eq : (box27034_15_gram100_left.bind (run row27034Orientation.signs 5 0x6420429692b6b964b460)) = box27034_15_gram101_run0 := by decide +kernel

private theorem box27034_15_gram101_run : box27034_15_gram100_left.bind (run row27034Orientation.signs 5 0x6420429692b6b964b460) = box27034_15_gram101_run0 :=
  box27034_15_gram101_run0_eq

def box27034_15_gram101 : Tree 12 := .close 5 0x6420429692b6b964b460
private theorem box27034_15_gram101_checked : box27034_15_gram101.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram100_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram101_run (by decide +kernel)

private def box27034_15_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram100_right.bind (run row27034Orientation.signs 10 0x609490b39062b34092b690b6b9649364b4606340))).map Grid.toRows)
private def box27034_15_gram102_run0 : Option (Grid 12) := box27034_15_gram102_run0Rows.map Grid.ofRows
private theorem box27034_15_gram102_run0_eq : (box27034_15_gram100_right.bind (run row27034Orientation.signs 10 0x609490b39062b34092b690b6b9649364b4606340)) = box27034_15_gram102_run0 := by decide +kernel

private theorem box27034_15_gram102_run : box27034_15_gram100_right.bind (run row27034Orientation.signs 10 0x609490b39062b34092b690b6b9649364b4606340) = box27034_15_gram102_run0 :=
  box27034_15_gram102_run0_eq

def box27034_15_gram102 : Tree 12 := .close 10 0x609490b39062b34092b690b6b9649364b4606340
private theorem box27034_15_gram102_checked : box27034_15_gram102.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram100_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram102_run (by decide +kernel)

def box27034_15_gram100 : Tree 12 := .split 3 0x42b0b460b260 4 6 (-97309804089542) box27034_15_gram101 box27034_15_gram102
private theorem box27034_15_gram100_checked : box27034_15_gram100.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram96_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram100_run box27034_15_gram100_left_eq box27034_15_gram100_right_eq box27034_15_gram101_checked box27034_15_gram102_checked

def box27034_15_gram96 : Tree 12 := .split 1 0x4260 0 11 (-45228023625719) box27034_15_gram97 box27034_15_gram100
private theorem box27034_15_gram96_checked : box27034_15_gram96.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram92_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram96_run box27034_15_gram96_left_eq box27034_15_gram96_right_eq box27034_15_gram97_checked box27034_15_gram100_checked

def box27034_15_gram92 : Tree 12 := .split 5 0x61436310614363406140 0 6 (62225845213215) box27034_15_gram93 box27034_15_gram96
private theorem box27034_15_gram92_checked : box27034_15_gram92.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram91_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram92_run box27034_15_gram92_left_eq box27034_15_gram92_right_eq box27034_15_gram93_checked box27034_15_gram96_checked

private def box27034_15_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram91_right.bind (run row27034Orientation.signs 19 0x9143934191439341914393419143934190412130914393413210914321606140936461436340))).map Grid.toRows)
private def box27034_15_gram103_run0 : Option (Grid 12) := box27034_15_gram103_run0Rows.map Grid.ofRows
private theorem box27034_15_gram103_run0_eq : (box27034_15_gram91_right.bind (run row27034Orientation.signs 19 0x9143934191439341914393419143934190412130914393413210914321606140936461436340)) = box27034_15_gram103_run0 := by decide +kernel

private theorem box27034_15_gram103_run : box27034_15_gram91_right.bind (run row27034Orientation.signs 19 0x9143934191439341914393419143934190412130914393413210914321606140936461436340) = box27034_15_gram103_run0 :=
  box27034_15_gram103_run0_eq

private def box27034_15_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram103_run0 0 0 0 6 (62225845213215) false).map Grid.toRows)
private def box27034_15_gram103_left : Option (Grid 12) := box27034_15_gram103_leftRows.map Grid.ofRows
private theorem box27034_15_gram103_left_eq : splitChild? row27034Orientation.signs box27034_15_gram103_run0 0 0 0 6 (62225845213215) false = box27034_15_gram103_left := by decide +kernel

private def box27034_15_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram103_run0 0 0 0 6 (62225845213215) true).map Grid.toRows)
private def box27034_15_gram103_right : Option (Grid 12) := box27034_15_gram103_rightRows.map Grid.ofRows
private theorem box27034_15_gram103_right_eq : splitChild? row27034Orientation.signs box27034_15_gram103_run0 0 0 0 6 (62225845213215) true = box27034_15_gram103_right := by decide +kernel

private def box27034_15_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram103_left.bind (run row27034Orientation.signs 15 0x906490626042643292314231903121306320321093649341216063406140))).map Grid.toRows)
private def box27034_15_gram104_run0 : Option (Grid 12) := box27034_15_gram104_run0Rows.map Grid.ofRows
private theorem box27034_15_gram104_run0_eq : (box27034_15_gram103_left.bind (run row27034Orientation.signs 15 0x906490626042643292314231903121306320321093649341216063406140)) = box27034_15_gram104_run0 := by decide +kernel

private theorem box27034_15_gram104_run : box27034_15_gram103_left.bind (run row27034Orientation.signs 15 0x906490626042643292314231903121306320321093649341216063406140) = box27034_15_gram104_run0 :=
  box27034_15_gram104_run0_eq

def box27034_15_gram104 : Tree 12 := .close 15 0x906490626042643292314231903121306320321093649341216063406140
private theorem box27034_15_gram104_checked : box27034_15_gram104.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram103_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram104_run (by decide +kernel)

private def box27034_15_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram103_right.bind (run row27034Orientation.signs 31 0x9341934091409043936293419031914090313210914393629062934192312130321091439341213032109143934121303210936491439341216063406140))).map Grid.toRows)
private def box27034_15_gram105_run0 : Option (Grid 12) := box27034_15_gram105_run0Rows.map Grid.ofRows
private theorem box27034_15_gram105_run0_eq : (box27034_15_gram103_right.bind (run row27034Orientation.signs 31 0x9341934091409043936293419031914090313210914393629062934192312130321091439341213032109143934121303210936491439341216063406140)) = box27034_15_gram105_run0 := by decide +kernel

private theorem box27034_15_gram105_run : box27034_15_gram103_right.bind (run row27034Orientation.signs 31 0x9341934091409043936293419031914090313210914393629062934192312130321091439341213032109143934121303210936491439341216063406140) = box27034_15_gram105_run0 :=
  box27034_15_gram105_run0_eq

def box27034_15_gram105 : Tree 12 := .close 31 0x9341934091409043936293419031914090313210914393629062934192312130321091439341213032109143934121303210936491439341216063406140
private theorem box27034_15_gram105_checked : box27034_15_gram105.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram103_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram105_run (by decide +kernel)

def box27034_15_gram103 : Tree 12 := .split 19 0x9143934191439341914393419143934190412130914393413210914321606140936461436340 0 6 (62225845213215) box27034_15_gram104 box27034_15_gram105
private theorem box27034_15_gram103_checked : box27034_15_gram103.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram91_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram103_run box27034_15_gram103_left_eq box27034_15_gram103_right_eq box27034_15_gram104_checked box27034_15_gram105_checked

def box27034_15_gram91 : Tree 12 := .split 4 0x6320321021b0b410 4 6 (-74831993377562) box27034_15_gram92 box27034_15_gram103
private theorem box27034_15_gram91_checked : box27034_15_gram91.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram90_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram91_run box27034_15_gram91_left_eq box27034_15_gram91_right_eq box27034_15_gram92_checked box27034_15_gram103_checked

private def box27034_15_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram90_right.bind (run row27034Orientation.signs 3 0xb430b130b410))).map Grid.toRows)
private def box27034_15_gram106_run0 : Option (Grid 12) := box27034_15_gram106_run0Rows.map Grid.ofRows
private theorem box27034_15_gram106_run0_eq : (box27034_15_gram90_right.bind (run row27034Orientation.signs 3 0xb430b130b410)) = box27034_15_gram106_run0 := by decide +kernel

private theorem box27034_15_gram106_run : box27034_15_gram90_right.bind (run row27034Orientation.signs 3 0xb430b130b410) = box27034_15_gram106_run0 :=
  box27034_15_gram106_run0_eq

private def box27034_15_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram106_run0 0 0 4 6 (-74831993377562) false).map Grid.toRows)
private def box27034_15_gram106_left : Option (Grid 12) := box27034_15_gram106_leftRows.map Grid.ofRows
private theorem box27034_15_gram106_left_eq : splitChild? row27034Orientation.signs box27034_15_gram106_run0 0 0 4 6 (-74831993377562) false = box27034_15_gram106_left := by decide +kernel

private def box27034_15_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram106_run0 0 0 4 6 (-74831993377562) true).map Grid.toRows)
private def box27034_15_gram106_right : Option (Grid 12) := box27034_15_gram106_rightRows.map Grid.ofRows
private theorem box27034_15_gram106_right_eq : splitChild? row27034Orientation.signs box27034_15_gram106_run0 0 0 4 6 (-74831993377562) true = box27034_15_gram106_right := by decide +kernel

private def box27034_15_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram106_left.bind (run row27034Orientation.signs 10 0x614365b06340631050b161b0b140b496b4606140))).map Grid.toRows)
private def box27034_15_gram107_run0 : Option (Grid 12) := box27034_15_gram107_run0Rows.map Grid.ofRows
private theorem box27034_15_gram107_run0_eq : (box27034_15_gram106_left.bind (run row27034Orientation.signs 10 0x614365b06340631050b161b0b140b496b4606140)) = box27034_15_gram107_run0 := by decide +kernel

private theorem box27034_15_gram107_run : box27034_15_gram106_left.bind (run row27034Orientation.signs 10 0x614365b06340631050b161b0b140b496b4606140) = box27034_15_gram107_run0 :=
  box27034_15_gram107_run0_eq

private def box27034_15_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram107_run0 0 0 0 6 (62225845213215) false).map Grid.toRows)
private def box27034_15_gram107_left : Option (Grid 12) := box27034_15_gram107_leftRows.map Grid.ofRows
private theorem box27034_15_gram107_left_eq : splitChild? row27034Orientation.signs box27034_15_gram107_run0 0 0 0 6 (62225845213215) false = box27034_15_gram107_left := by decide +kernel

private def box27034_15_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram107_run0 0 0 0 6 (62225845213215) true).map Grid.toRows)
private def box27034_15_gram107_right : Option (Grid 12) := box27034_15_gram107_rightRows.map Grid.ofRows
private theorem box27034_15_gram107_right_eq : splitChild? row27034Orientation.signs box27034_15_gram107_run0 0 0 0 6 (62225845213215) true = box27034_15_gram107_right := by decide +kernel

private def box27034_15_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram107_left.bind (run row27034Orientation.signs 28 0x429692b4b964b26492b364b0b45042103210b96493645041423164b054b0b450504154b0b34021303210506165b042b0b460b26021606140))).map Grid.toRows)
private def box27034_15_gram108_run0 : Option (Grid 12) := box27034_15_gram108_run0Rows.map Grid.ofRows
private theorem box27034_15_gram108_run0_eq : (box27034_15_gram107_left.bind (run row27034Orientation.signs 28 0x429692b4b964b26492b364b0b45042103210b96493645041423164b054b0b450504154b0b34021303210506165b042b0b460b26021606140)) = box27034_15_gram108_run0 := by decide +kernel

private theorem box27034_15_gram108_run : box27034_15_gram107_left.bind (run row27034Orientation.signs 28 0x429692b4b964b26492b364b0b45042103210b96493645041423164b054b0b450504154b0b34021303210506165b042b0b460b26021606140) = box27034_15_gram108_run0 :=
  box27034_15_gram108_run0_eq

def box27034_15_gram108 : Tree 12 := .close 28 0x429692b4b964b26492b364b0b45042103210b96493645041423164b054b0b450504154b0b34021303210506165b042b0b460b26021606140
private theorem box27034_15_gram108_checked : box27034_15_gram108.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram107_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram108_run (by decide +kernel)

private def box27034_15_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram107_right.bind (run row27034Orientation.signs 32 0x93b4b964504154b0b450504154b0b450b350504154b0b450504154b0b450504154b0b450504154b0b450504154b0b450504154b0b450504154b0b450504154b0504154b09364506163406140))).map Grid.toRows)
private def box27034_15_gram109_run0 : Option (Grid 12) := box27034_15_gram109_run0Rows.map Grid.ofRows
private theorem box27034_15_gram109_run0_eq : (box27034_15_gram107_right.bind (run row27034Orientation.signs 32 0x93b4b964504154b0b450504154b0b450b350504154b0b450504154b0b450504154b0b450504154b0b450504154b0b450504154b0b450504154b0b450504154b0504154b09364506163406140)) = box27034_15_gram109_run0 := by decide +kernel

private def box27034_15_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram109_run0.bind (run row27034Orientation.signs 6 0x93b4b964504154b0b4505041))).map Grid.toRows)
private def box27034_15_gram109_run32 : Option (Grid 12) := box27034_15_gram109_run32Rows.map Grid.ofRows
private theorem box27034_15_gram109_run32_eq : (box27034_15_gram109_run0.bind (run row27034Orientation.signs 6 0x93b4b964504154b0b4505041)) = box27034_15_gram109_run32 := by decide +kernel

private theorem box27034_15_gram109_run : box27034_15_gram107_right.bind (run row27034Orientation.signs 38 0x93b4b964504154b0b450504154b0b450b350504154b0b450504154b0b450504154b0b450504154b0b450504154b0b450504154b0b450504154b0b450504154b0504154b09364506163406140) = box27034_15_gram109_run32 :=
  run_from_eq row27034Orientation.signs 32 6 0x93b4b964504154b0b450504154b0b450b350504154b0b450504154b0b450504154b0b450504154b0b450504154b0b450504154b0b450504154b0b450504154b0504154b09364506163406140 box27034_15_gram109_run0_eq (box27034_15_gram109_run32_eq)

private def box27034_15_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram109_run32 0 0 0 11 (1122318424309) false).map Grid.toRows)
private def box27034_15_gram109_left : Option (Grid 12) := box27034_15_gram109_leftRows.map Grid.ofRows
private theorem box27034_15_gram109_left_eq : splitChild? row27034Orientation.signs box27034_15_gram109_run32 0 0 0 11 (1122318424309) false = box27034_15_gram109_left := by decide +kernel

private def box27034_15_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram109_run32 0 0 0 11 (1122318424309) true).map Grid.toRows)
private def box27034_15_gram109_right : Option (Grid 12) := box27034_15_gram109_rightRows.map Grid.ofRows
private theorem box27034_15_gram109_right_eq : splitChild? row27034Orientation.signs box27034_15_gram109_run32 0 0 0 11 (1122318424309) true = box27034_15_gram109_right := by decide +kernel

private def box27034_15_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram109_left.bind (run row27034Orientation.signs 17 0x402121402130429692b321433240429693b4b96492b342b032b0b260b450b350b340))).map Grid.toRows)
private def box27034_15_gram110_run0 : Option (Grid 12) := box27034_15_gram110_run0Rows.map Grid.ofRows
private theorem box27034_15_gram110_run0_eq : (box27034_15_gram109_left.bind (run row27034Orientation.signs 17 0x402121402130429692b321433240429693b4b96492b342b032b0b260b450b350b340)) = box27034_15_gram110_run0 := by decide +kernel

private theorem box27034_15_gram110_run : box27034_15_gram109_left.bind (run row27034Orientation.signs 17 0x402121402130429692b321433240429693b4b96492b342b032b0b260b450b350b340) = box27034_15_gram110_run0 :=
  box27034_15_gram110_run0_eq

def box27034_15_gram110 : Tree 12 := .close 17 0x402121402130429692b321433240429693b4b96492b342b032b0b260b450b350b340
private theorem box27034_15_gram110_checked : box27034_15_gram110.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram109_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram110_run (by decide +kernel)

private def box27034_15_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram109_right.bind (run row27034Orientation.signs 15 0x64b0b4506420429692b3504164b054b042b032b0b460b260b450b350b340))).map Grid.toRows)
private def box27034_15_gram111_run0 : Option (Grid 12) := box27034_15_gram111_run0Rows.map Grid.ofRows
private theorem box27034_15_gram111_run0_eq : (box27034_15_gram109_right.bind (run row27034Orientation.signs 15 0x64b0b4506420429692b3504164b054b042b032b0b460b260b450b350b340)) = box27034_15_gram111_run0 := by decide +kernel

private theorem box27034_15_gram111_run : box27034_15_gram109_right.bind (run row27034Orientation.signs 15 0x64b0b4506420429692b3504164b054b042b032b0b460b260b450b350b340) = box27034_15_gram111_run0 :=
  box27034_15_gram111_run0_eq

def box27034_15_gram111 : Tree 12 := .close 15 0x64b0b4506420429692b3504164b054b042b032b0b460b260b450b350b340
private theorem box27034_15_gram111_checked : box27034_15_gram111.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram109_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram111_run (by decide +kernel)

def box27034_15_gram109 : Tree 12 := .split 38 0x93b4b964504154b0b450504154b0b450b350504154b0b450504154b0b450504154b0b450504154b0b450504154b0b450504154b0b450504154b0b450504154b0504154b09364506163406140 0 11 (1122318424309) box27034_15_gram110 box27034_15_gram111
private theorem box27034_15_gram109_checked : box27034_15_gram109.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram107_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram109_run box27034_15_gram109_left_eq box27034_15_gram109_right_eq box27034_15_gram110_checked box27034_15_gram111_checked

def box27034_15_gram107 : Tree 12 := .split 10 0x614365b06340631050b161b0b140b496b4606140 0 6 (62225845213215) box27034_15_gram108 box27034_15_gram109
private theorem box27034_15_gram107_checked : box27034_15_gram107.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram106_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram107_run box27034_15_gram107_left_eq box27034_15_gram107_right_eq box27034_15_gram108_checked box27034_15_gram109_checked

private def box27034_15_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram106_right.bind (run row27034Orientation.signs 10 0x40b5504154b0b4515041546065b050b1b140b460))).map Grid.toRows)
private def box27034_15_gram112_run0 : Option (Grid 12) := box27034_15_gram112_run0Rows.map Grid.ofRows
private theorem box27034_15_gram112_run0_eq : (box27034_15_gram106_right.bind (run row27034Orientation.signs 10 0x40b5504154b0b4515041546065b050b1b140b460)) = box27034_15_gram112_run0 := by decide +kernel

private theorem box27034_15_gram112_run : box27034_15_gram106_right.bind (run row27034Orientation.signs 10 0x40b5504154b0b4515041546065b050b1b140b460) = box27034_15_gram112_run0 :=
  box27034_15_gram112_run0_eq

def box27034_15_gram112 : Tree 12 := .close 10 0x40b5504154b0b4515041546065b050b1b140b460
private theorem box27034_15_gram112_checked : box27034_15_gram112.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram106_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram112_run (by decide +kernel)

def box27034_15_gram106 : Tree 12 := .split 3 0xb430b130b410 4 6 (-74831993377562) box27034_15_gram107 box27034_15_gram112
private theorem box27034_15_gram106_checked : box27034_15_gram106.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram90_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram106_run box27034_15_gram106_left_eq box27034_15_gram106_right_eq box27034_15_gram107_checked box27034_15_gram112_checked

def box27034_15_gram90 : Tree 12 := .split 0 0x0 0 11 (-22052852600705) box27034_15_gram91 box27034_15_gram106
private theorem box27034_15_gram90_checked : box27034_15_gram90.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram89_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram90_run box27034_15_gram90_left_eq box27034_15_gram90_right_eq box27034_15_gram91_checked box27034_15_gram106_checked

private theorem box27034_15_gram113_run : box27034_15_gram89_right.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram89_right :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram89_right

private def box27034_15_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram89_right 0 0 0 11 (-22052852600705) false).map Grid.toRows)
private def box27034_15_gram113_left : Option (Grid 12) := box27034_15_gram113_leftRows.map Grid.ofRows
private theorem box27034_15_gram113_left_eq : splitChild? row27034Orientation.signs box27034_15_gram89_right 0 0 0 11 (-22052852600705) false = box27034_15_gram113_left := by decide +kernel

private def box27034_15_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram89_right 0 0 0 11 (-22052852600705) true).map Grid.toRows)
private def box27034_15_gram113_right : Option (Grid 12) := box27034_15_gram113_rightRows.map Grid.ofRows
private theorem box27034_15_gram113_right_eq : splitChild? row27034Orientation.signs box27034_15_gram89_right 0 0 0 11 (-22052852600705) true = box27034_15_gram113_right := by decide +kernel

private def box27034_15_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram113_left.bind (run row27034Orientation.signs 9 0x63104231614042302130321060b261b021b0))).map Grid.toRows)
private def box27034_15_gram114_run0 : Option (Grid 12) := box27034_15_gram114_run0Rows.map Grid.ofRows
private theorem box27034_15_gram114_run0_eq : (box27034_15_gram113_left.bind (run row27034Orientation.signs 9 0x63104231614042302130321060b261b021b0)) = box27034_15_gram114_run0 := by decide +kernel

private theorem box27034_15_gram114_run : box27034_15_gram113_left.bind (run row27034Orientation.signs 9 0x63104231614042302130321060b261b021b0) = box27034_15_gram114_run0 :=
  box27034_15_gram114_run0_eq

private def box27034_15_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram114_run0 0 0 4 6 (-74831993377562) false).map Grid.toRows)
private def box27034_15_gram114_left : Option (Grid 12) := box27034_15_gram114_leftRows.map Grid.ofRows
private theorem box27034_15_gram114_left_eq : splitChild? row27034Orientation.signs box27034_15_gram114_run0 0 0 4 6 (-74831993377562) false = box27034_15_gram114_left := by decide +kernel

private def box27034_15_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram114_run0 0 0 4 6 (-74831993377562) true).map Grid.toRows)
private def box27034_15_gram114_right : Option (Grid 12) := box27034_15_gram114_rightRows.map Grid.ofRows
private theorem box27034_15_gram114_right_eq : splitChild? row27034Orientation.signs box27034_15_gram114_run0 0 0 4 6 (-74831993377562) true = box27034_15_gram114_right := by decide +kernel

private def box27034_15_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram114_left.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_15_gram115_run0 : Option (Grid 12) := box27034_15_gram115_run0Rows.map Grid.ofRows
private theorem box27034_15_gram115_run0_eq : (box27034_15_gram114_left.bind (run row27034Orientation.signs 1 0x4296)) = box27034_15_gram115_run0 := by decide +kernel

private theorem box27034_15_gram115_run : box27034_15_gram114_left.bind (run row27034Orientation.signs 1 0x4296) = box27034_15_gram115_run0 :=
  box27034_15_gram115_run0_eq

private def box27034_15_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram115_run0 0 0 0 11 (-45228023625719) false).map Grid.toRows)
private def box27034_15_gram115_left : Option (Grid 12) := box27034_15_gram115_leftRows.map Grid.ofRows
private theorem box27034_15_gram115_left_eq : splitChild? row27034Orientation.signs box27034_15_gram115_run0 0 0 0 11 (-45228023625719) false = box27034_15_gram115_left := by decide +kernel

private def box27034_15_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram115_run0 0 0 0 11 (-45228023625719) true).map Grid.toRows)
private def box27034_15_gram115_right : Option (Grid 12) := box27034_15_gram115_rightRows.map Grid.ofRows
private theorem box27034_15_gram115_right_eq : splitChild? row27034Orientation.signs box27034_15_gram115_run0 0 0 0 11 (-45228023625719) true = box27034_15_gram115_right := by decide +kernel

private def box27034_15_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram115_left.bind (run row27034Orientation.signs 13 0x92b64296b26092b6b96460b2b460b26060b2b26060b2b410b210))).map Grid.toRows)
private def box27034_15_gram116_run0 : Option (Grid 12) := box27034_15_gram116_run0Rows.map Grid.ofRows
private theorem box27034_15_gram116_run0_eq : (box27034_15_gram115_left.bind (run row27034Orientation.signs 13 0x92b64296b26092b6b96460b2b460b26060b2b26060b2b410b210)) = box27034_15_gram116_run0 := by decide +kernel

private theorem box27034_15_gram116_run : box27034_15_gram115_left.bind (run row27034Orientation.signs 13 0x92b64296b26092b6b96460b2b460b26060b2b26060b2b410b210) = box27034_15_gram116_run0 :=
  box27034_15_gram116_run0_eq

private def box27034_15_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram116_run0 0 0 4 6 (-97309804089542) false).map Grid.toRows)
private def box27034_15_gram116_left : Option (Grid 12) := box27034_15_gram116_leftRows.map Grid.ofRows
private theorem box27034_15_gram116_left_eq : splitChild? row27034Orientation.signs box27034_15_gram116_run0 0 0 4 6 (-97309804089542) false = box27034_15_gram116_left := by decide +kernel

private def box27034_15_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram116_run0 0 0 4 6 (-97309804089542) true).map Grid.toRows)
private def box27034_15_gram116_right : Option (Grid 12) := box27034_15_gram116_rightRows.map Grid.ofRows
private theorem box27034_15_gram116_right_eq : splitChild? row27034Orientation.signs box27034_15_gram116_run0 0 0 4 6 (-97309804089542) true = box27034_15_gram116_right := by decide +kernel

private def box27034_15_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram116_left.bind (run row27034Orientation.signs 5 0x429692b4b964b4604260))).map Grid.toRows)
private def box27034_15_gram117_run0 : Option (Grid 12) := box27034_15_gram117_run0Rows.map Grid.ofRows
private theorem box27034_15_gram117_run0_eq : (box27034_15_gram116_left.bind (run row27034Orientation.signs 5 0x429692b4b964b4604260)) = box27034_15_gram117_run0 := by decide +kernel

private theorem box27034_15_gram117_run : box27034_15_gram116_left.bind (run row27034Orientation.signs 5 0x429692b4b964b4604260) = box27034_15_gram117_run0 :=
  box27034_15_gram117_run0_eq

def box27034_15_gram117 : Tree 12 := .close 5 0x429692b4b964b4604260
private theorem box27034_15_gram117_checked : box27034_15_gram117.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram116_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram117_run (by decide +kernel)

private def box27034_15_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram116_right.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_15_gram118_run0 : Option (Grid 12) := box27034_15_gram118_run0Rows.map Grid.ofRows
private theorem box27034_15_gram118_run0_eq : (box27034_15_gram116_right.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_15_gram118_run0 := by decide +kernel

private theorem box27034_15_gram118_run : box27034_15_gram116_right.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_15_gram118_run0 :=
  box27034_15_gram118_run0_eq

def box27034_15_gram118 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_15_gram118_checked : box27034_15_gram118.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram116_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram118_run (by decide +kernel)

def box27034_15_gram116 : Tree 12 := .split 13 0x92b64296b26092b6b96460b2b460b26060b2b26060b2b410b210 4 6 (-97309804089542) box27034_15_gram117 box27034_15_gram118
private theorem box27034_15_gram116_checked : box27034_15_gram116.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram115_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram116_run box27034_15_gram116_left_eq box27034_15_gram116_right_eq box27034_15_gram117_checked box27034_15_gram118_checked

private def box27034_15_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram115_right.bind (run row27034Orientation.signs 7 0x60b2b26060b2b26060b2b260b410))).map Grid.toRows)
private def box27034_15_gram119_run0 : Option (Grid 12) := box27034_15_gram119_run0Rows.map Grid.ofRows
private theorem box27034_15_gram119_run0_eq : (box27034_15_gram115_right.bind (run row27034Orientation.signs 7 0x60b2b26060b2b26060b2b260b410)) = box27034_15_gram119_run0 := by decide +kernel

private theorem box27034_15_gram119_run : box27034_15_gram115_right.bind (run row27034Orientation.signs 7 0x60b2b26060b2b26060b2b260b410) = box27034_15_gram119_run0 :=
  box27034_15_gram119_run0_eq

private def box27034_15_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram119_run0 0 0 4 6 (-97309804089542) false).map Grid.toRows)
private def box27034_15_gram119_left : Option (Grid 12) := box27034_15_gram119_leftRows.map Grid.ofRows
private theorem box27034_15_gram119_left_eq : splitChild? row27034Orientation.signs box27034_15_gram119_run0 0 0 4 6 (-97309804089542) false = box27034_15_gram119_left := by decide +kernel

private def box27034_15_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram119_run0 0 0 4 6 (-97309804089542) true).map Grid.toRows)
private def box27034_15_gram119_right : Option (Grid 12) := box27034_15_gram119_rightRows.map Grid.ofRows
private theorem box27034_15_gram119_right_eq : splitChild? row27034Orientation.signs box27034_15_gram119_run0 0 0 4 6 (-97309804089542) true = box27034_15_gram119_right := by decide +kernel

private def box27034_15_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram119_left.bind (run row27034Orientation.signs 6 0x6420429692b6b964b4604260))).map Grid.toRows)
private def box27034_15_gram120_run0 : Option (Grid 12) := box27034_15_gram120_run0Rows.map Grid.ofRows
private theorem box27034_15_gram120_run0_eq : (box27034_15_gram119_left.bind (run row27034Orientation.signs 6 0x6420429692b6b964b4604260)) = box27034_15_gram120_run0 := by decide +kernel

private theorem box27034_15_gram120_run : box27034_15_gram119_left.bind (run row27034Orientation.signs 6 0x6420429692b6b964b4604260) = box27034_15_gram120_run0 :=
  box27034_15_gram120_run0_eq

def box27034_15_gram120 : Tree 12 := .close 6 0x6420429692b6b964b4604260
private theorem box27034_15_gram120_checked : box27034_15_gram120.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram119_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram120_run (by decide +kernel)

private def box27034_15_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram119_right.bind (run row27034Orientation.signs 16 0x60949064906260429031642090b64296b964936492649164b460426063406140))).map Grid.toRows)
private def box27034_15_gram121_run0 : Option (Grid 12) := box27034_15_gram121_run0Rows.map Grid.ofRows
private theorem box27034_15_gram121_run0_eq : (box27034_15_gram119_right.bind (run row27034Orientation.signs 16 0x60949064906260429031642090b64296b964936492649164b460426063406140)) = box27034_15_gram121_run0 := by decide +kernel

private theorem box27034_15_gram121_run : box27034_15_gram119_right.bind (run row27034Orientation.signs 16 0x60949064906260429031642090b64296b964936492649164b460426063406140) = box27034_15_gram121_run0 :=
  box27034_15_gram121_run0_eq

def box27034_15_gram121 : Tree 12 := .close 16 0x60949064906260429031642090b64296b964936492649164b460426063406140
private theorem box27034_15_gram121_checked : box27034_15_gram121.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram119_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram121_run (by decide +kernel)

def box27034_15_gram119 : Tree 12 := .split 7 0x60b2b26060b2b26060b2b260b410 4 6 (-97309804089542) box27034_15_gram120 box27034_15_gram121
private theorem box27034_15_gram119_checked : box27034_15_gram119.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram115_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram119_run box27034_15_gram119_left_eq box27034_15_gram119_right_eq box27034_15_gram120_checked box27034_15_gram121_checked

def box27034_15_gram115 : Tree 12 := .split 1 0x4296 0 11 (-45228023625719) box27034_15_gram116 box27034_15_gram119
private theorem box27034_15_gram115_checked : box27034_15_gram115.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram114_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram115_run box27034_15_gram115_left_eq box27034_15_gram115_right_eq box27034_15_gram116_checked box27034_15_gram119_checked

private theorem box27034_15_gram122_run : box27034_15_gram114_right.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram114_right :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram114_right

private def box27034_15_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram114_right 0 0 0 11 (-45228023625719) false).map Grid.toRows)
private def box27034_15_gram122_left : Option (Grid 12) := box27034_15_gram122_leftRows.map Grid.ofRows
private theorem box27034_15_gram122_left_eq : splitChild? row27034Orientation.signs box27034_15_gram114_right 0 0 0 11 (-45228023625719) false = box27034_15_gram122_left := by decide +kernel

private def box27034_15_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram114_right 0 0 0 11 (-45228023625719) true).map Grid.toRows)
private def box27034_15_gram122_right : Option (Grid 12) := box27034_15_gram122_rightRows.map Grid.ofRows
private theorem box27034_15_gram122_right_eq : splitChild? row27034Orientation.signs box27034_15_gram114_right 0 0 0 11 (-45228023625719) true = box27034_15_gram122_right := by decide +kernel

private def box27034_15_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram122_left.bind (run row27034Orientation.signs 8 0x60b2b26060b2b26060b2b26060b2b260))).map Grid.toRows)
private def box27034_15_gram123_run0 : Option (Grid 12) := box27034_15_gram123_run0Rows.map Grid.ofRows
private theorem box27034_15_gram123_run0_eq : (box27034_15_gram122_left.bind (run row27034Orientation.signs 8 0x60b2b26060b2b26060b2b26060b2b260)) = box27034_15_gram123_run0 := by decide +kernel

private theorem box27034_15_gram123_run : box27034_15_gram122_left.bind (run row27034Orientation.signs 8 0x60b2b26060b2b26060b2b26060b2b260) = box27034_15_gram123_run0 :=
  box27034_15_gram123_run0_eq

private def box27034_15_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram123_run0 0 0 4 6 (-52354182665582) false).map Grid.toRows)
private def box27034_15_gram123_left : Option (Grid 12) := box27034_15_gram123_leftRows.map Grid.ofRows
private theorem box27034_15_gram123_left_eq : splitChild? row27034Orientation.signs box27034_15_gram123_run0 0 0 4 6 (-52354182665582) false = box27034_15_gram123_left := by decide +kernel

private def box27034_15_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram123_run0 0 0 4 6 (-52354182665582) true).map Grid.toRows)
private def box27034_15_gram123_right : Option (Grid 12) := box27034_15_gram123_rightRows.map Grid.ofRows
private theorem box27034_15_gram123_right_eq : splitChild? row27034Orientation.signs box27034_15_gram123_run0 0 0 4 6 (-52354182665582) true = box27034_15_gram123_right := by decide +kernel

private def box27034_15_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram123_left.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_15_gram124_run0 : Option (Grid 12) := box27034_15_gram124_run0Rows.map Grid.ofRows
private theorem box27034_15_gram124_run0_eq : (box27034_15_gram123_left.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_15_gram124_run0 := by decide +kernel

private theorem box27034_15_gram124_run : box27034_15_gram123_left.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_15_gram124_run0 :=
  box27034_15_gram124_run0_eq

def box27034_15_gram124 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_15_gram124_checked : box27034_15_gram124.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram123_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram124_run (by decide +kernel)

private def box27034_15_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram123_right.bind (run row27034Orientation.signs 18 0x91309310914390439062934190319264914360b29341b260426093649164906463406140))).map Grid.toRows)
private def box27034_15_gram125_run0 : Option (Grid 12) := box27034_15_gram125_run0Rows.map Grid.ofRows
private theorem box27034_15_gram125_run0_eq : (box27034_15_gram123_right.bind (run row27034Orientation.signs 18 0x91309310914390439062934190319264914360b29341b260426093649164906463406140)) = box27034_15_gram125_run0 := by decide +kernel

private theorem box27034_15_gram125_run : box27034_15_gram123_right.bind (run row27034Orientation.signs 18 0x91309310914390439062934190319264914360b29341b260426093649164906463406140) = box27034_15_gram125_run0 :=
  box27034_15_gram125_run0_eq

def box27034_15_gram125 : Tree 12 := .close 18 0x91309310914390439062934190319264914360b29341b260426093649164906463406140
private theorem box27034_15_gram125_checked : box27034_15_gram125.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram123_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram125_run (by decide +kernel)

def box27034_15_gram123 : Tree 12 := .split 8 0x60b2b26060b2b26060b2b26060b2b260 4 6 (-52354182665582) box27034_15_gram124 box27034_15_gram125
private theorem box27034_15_gram123_checked : box27034_15_gram123.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram122_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram123_run box27034_15_gram123_left_eq box27034_15_gram123_right_eq box27034_15_gram124_checked box27034_15_gram125_checked

private def box27034_15_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram122_right.bind (run row27034Orientation.signs 2 0x60b2b260))).map Grid.toRows)
private def box27034_15_gram126_run0 : Option (Grid 12) := box27034_15_gram126_run0Rows.map Grid.ofRows
private theorem box27034_15_gram126_run0_eq : (box27034_15_gram122_right.bind (run row27034Orientation.signs 2 0x60b2b260)) = box27034_15_gram126_run0 := by decide +kernel

private theorem box27034_15_gram126_run : box27034_15_gram122_right.bind (run row27034Orientation.signs 2 0x60b2b260) = box27034_15_gram126_run0 :=
  box27034_15_gram126_run0_eq

private def box27034_15_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram126_run0 0 0 4 6 (-52354182665582) false).map Grid.toRows)
private def box27034_15_gram126_left : Option (Grid 12) := box27034_15_gram126_leftRows.map Grid.ofRows
private theorem box27034_15_gram126_left_eq : splitChild? row27034Orientation.signs box27034_15_gram126_run0 0 0 4 6 (-52354182665582) false = box27034_15_gram126_left := by decide +kernel

private def box27034_15_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram126_run0 0 0 4 6 (-52354182665582) true).map Grid.toRows)
private def box27034_15_gram126_right : Option (Grid 12) := box27034_15_gram126_rightRows.map Grid.ofRows
private theorem box27034_15_gram126_right_eq : splitChild? row27034Orientation.signs box27034_15_gram126_run0 0 0 4 6 (-52354182665582) true = box27034_15_gram126_right := by decide +kernel

private def box27034_15_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram126_left.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_15_gram127_run0 : Option (Grid 12) := box27034_15_gram127_run0Rows.map Grid.ofRows
private theorem box27034_15_gram127_run0_eq : (box27034_15_gram126_left.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_15_gram127_run0 := by decide +kernel

private theorem box27034_15_gram127_run : box27034_15_gram126_left.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_15_gram127_run0 :=
  box27034_15_gram127_run0_eq

def box27034_15_gram127 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_15_gram127_checked : box27034_15_gram127.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram126_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram127_run (by decide +kernel)

private def box27034_15_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram126_right.bind (run row27034Orientation.signs 16 0x9341934091409043906293419031926491439341936491649064426063406140))).map Grid.toRows)
private def box27034_15_gram128_run0 : Option (Grid 12) := box27034_15_gram128_run0Rows.map Grid.ofRows
private theorem box27034_15_gram128_run0_eq : (box27034_15_gram126_right.bind (run row27034Orientation.signs 16 0x9341934091409043906293419031926491439341936491649064426063406140)) = box27034_15_gram128_run0 := by decide +kernel

private theorem box27034_15_gram128_run : box27034_15_gram126_right.bind (run row27034Orientation.signs 16 0x9341934091409043906293419031926491439341936491649064426063406140) = box27034_15_gram128_run0 :=
  box27034_15_gram128_run0_eq

def box27034_15_gram128 : Tree 12 := .close 16 0x9341934091409043906293419031926491439341936491649064426063406140
private theorem box27034_15_gram128_checked : box27034_15_gram128.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram126_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram128_run (by decide +kernel)

def box27034_15_gram126 : Tree 12 := .split 2 0x60b2b260 4 6 (-52354182665582) box27034_15_gram127 box27034_15_gram128
private theorem box27034_15_gram126_checked : box27034_15_gram126.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram122_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram126_run box27034_15_gram126_left_eq box27034_15_gram126_right_eq box27034_15_gram127_checked box27034_15_gram128_checked

def box27034_15_gram122 : Tree 12 := .split 0 0x0 0 11 (-45228023625719) box27034_15_gram123 box27034_15_gram126
private theorem box27034_15_gram122_checked : box27034_15_gram122.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram114_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram122_run box27034_15_gram122_left_eq box27034_15_gram122_right_eq box27034_15_gram123_checked box27034_15_gram126_checked

def box27034_15_gram114 : Tree 12 := .split 9 0x63104231614042302130321060b261b021b0 4 6 (-74831993377562) box27034_15_gram115 box27034_15_gram122
private theorem box27034_15_gram114_checked : box27034_15_gram114.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram113_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram114_run box27034_15_gram114_left_eq box27034_15_gram114_right_eq box27034_15_gram115_checked box27034_15_gram122_checked

private def box27034_15_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram113_right.bind (run row27034Orientation.signs 3 0x60b261b0b410))).map Grid.toRows)
private def box27034_15_gram129_run0 : Option (Grid 12) := box27034_15_gram129_run0Rows.map Grid.ofRows
private theorem box27034_15_gram129_run0_eq : (box27034_15_gram113_right.bind (run row27034Orientation.signs 3 0x60b261b0b410)) = box27034_15_gram129_run0 := by decide +kernel

private theorem box27034_15_gram129_run : box27034_15_gram113_right.bind (run row27034Orientation.signs 3 0x60b261b0b410) = box27034_15_gram129_run0 :=
  box27034_15_gram129_run0_eq

private def box27034_15_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram129_run0 0 0 4 6 (-74831993377562) false).map Grid.toRows)
private def box27034_15_gram129_left : Option (Grid 12) := box27034_15_gram129_leftRows.map Grid.ofRows
private theorem box27034_15_gram129_left_eq : splitChild? row27034Orientation.signs box27034_15_gram129_run0 0 0 4 6 (-74831993377562) false = box27034_15_gram129_left := by decide +kernel

private def box27034_15_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram129_run0 0 0 4 6 (-74831993377562) true).map Grid.toRows)
private def box27034_15_gram129_right : Option (Grid 12) := box27034_15_gram129_rightRows.map Grid.ofRows
private theorem box27034_15_gram129_right_eq : splitChild? row27034Orientation.signs box27034_15_gram129_run0 0 0 4 6 (-74831993377562) true = box27034_15_gram129_right := by decide +kernel

private def box27034_15_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram129_left.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_15_gram130_run0 : Option (Grid 12) := box27034_15_gram130_run0Rows.map Grid.ofRows
private theorem box27034_15_gram130_run0_eq : (box27034_15_gram129_left.bind (run row27034Orientation.signs 1 0x6140)) = box27034_15_gram130_run0 := by decide +kernel

private theorem box27034_15_gram130_run : box27034_15_gram129_left.bind (run row27034Orientation.signs 1 0x6140) = box27034_15_gram130_run0 :=
  box27034_15_gram130_run0_eq

private def box27034_15_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram130_run0 0 0 0 6 (126393423218903) false).map Grid.toRows)
private def box27034_15_gram130_left : Option (Grid 12) := box27034_15_gram130_leftRows.map Grid.ofRows
private theorem box27034_15_gram130_left_eq : splitChild? row27034Orientation.signs box27034_15_gram130_run0 0 0 0 6 (126393423218903) false = box27034_15_gram130_left := by decide +kernel

private def box27034_15_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram130_run0 0 0 0 6 (126393423218903) true).map Grid.toRows)
private def box27034_15_gram130_right : Option (Grid 12) := box27034_15_gram130_rightRows.map Grid.ofRows
private theorem box27034_15_gram130_right_eq : splitChild? row27034Orientation.signs box27034_15_gram130_run0 0 0 0 6 (126393423218903) true = box27034_15_gram130_right := by decide +kernel

private def box27034_15_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram130_left.bind (run row27034Orientation.signs 3 0x936463406310))).map Grid.toRows)
private def box27034_15_gram131_run0 : Option (Grid 12) := box27034_15_gram131_run0Rows.map Grid.ofRows
private theorem box27034_15_gram131_run0_eq : (box27034_15_gram130_left.bind (run row27034Orientation.signs 3 0x936463406310)) = box27034_15_gram131_run0 := by decide +kernel

private theorem box27034_15_gram131_run : box27034_15_gram130_left.bind (run row27034Orientation.signs 3 0x936463406310) = box27034_15_gram131_run0 :=
  box27034_15_gram131_run0_eq

private def box27034_15_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram131_run0 0 0 0 11 (1122318424309) false).map Grid.toRows)
private def box27034_15_gram131_left : Option (Grid 12) := box27034_15_gram131_leftRows.map Grid.ofRows
private theorem box27034_15_gram131_left_eq : splitChild? row27034Orientation.signs box27034_15_gram131_run0 0 0 0 11 (1122318424309) false = box27034_15_gram131_left := by decide +kernel

private def box27034_15_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram131_run0 0 0 0 11 (1122318424309) true).map Grid.toRows)
private def box27034_15_gram131_right : Option (Grid 12) := box27034_15_gram131_rightRows.map Grid.ofRows
private theorem box27034_15_gram131_right_eq : splitChild? row27034Orientation.signs box27034_15_gram131_run0 0 0 0 11 (1122318424309) true = box27034_15_gram131_right := by decide +kernel

private def box27034_15_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram131_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_15_gram132_run0 : Option (Grid 12) := box27034_15_gram132_run0Rows.map Grid.ofRows
private theorem box27034_15_gram132_run0_eq : (box27034_15_gram131_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_15_gram132_run0 := by decide +kernel

private theorem box27034_15_gram132_run : box27034_15_gram131_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_15_gram132_run0 :=
  box27034_15_gram132_run0_eq

private def box27034_15_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram132_run0 0 0 4 6 (-97309804089542) false).map Grid.toRows)
private def box27034_15_gram132_left : Option (Grid 12) := box27034_15_gram132_leftRows.map Grid.ofRows
private theorem box27034_15_gram132_left_eq : splitChild? row27034Orientation.signs box27034_15_gram132_run0 0 0 4 6 (-97309804089542) false = box27034_15_gram132_left := by decide +kernel

private def box27034_15_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram132_run0 0 0 4 6 (-97309804089542) true).map Grid.toRows)
private def box27034_15_gram132_right : Option (Grid 12) := box27034_15_gram132_rightRows.map Grid.ofRows
private theorem box27034_15_gram132_right_eq : splitChild? row27034Orientation.signs box27034_15_gram132_run0 0 0 4 6 (-97309804089542) true = box27034_15_gram132_right := by decide +kernel

private def box27034_15_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram132_left.bind (run row27034Orientation.signs 12 0x609490649062903192b690b6b96493649164b46063406140))).map Grid.toRows)
private def box27034_15_gram133_run0 : Option (Grid 12) := box27034_15_gram133_run0Rows.map Grid.ofRows
private theorem box27034_15_gram133_run0_eq : (box27034_15_gram132_left.bind (run row27034Orientation.signs 12 0x609490649062903192b690b6b96493649164b46063406140)) = box27034_15_gram133_run0 := by decide +kernel

private theorem box27034_15_gram133_run : box27034_15_gram132_left.bind (run row27034Orientation.signs 12 0x609490649062903192b690b6b96493649164b46063406140) = box27034_15_gram133_run0 :=
  box27034_15_gram133_run0_eq

def box27034_15_gram133 : Tree 12 := .close 12 0x609490649062903192b690b6b96493649164b46063406140
private theorem box27034_15_gram133_checked : box27034_15_gram133.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram132_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram133_run (by decide +kernel)

private def box27034_15_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram132_right.bind (run row27034Orientation.signs 5 0x64204296926442b0b460))).map Grid.toRows)
private def box27034_15_gram134_run0 : Option (Grid 12) := box27034_15_gram134_run0Rows.map Grid.ofRows
private theorem box27034_15_gram134_run0_eq : (box27034_15_gram132_right.bind (run row27034Orientation.signs 5 0x64204296926442b0b460)) = box27034_15_gram134_run0 := by decide +kernel

private theorem box27034_15_gram134_run : box27034_15_gram132_right.bind (run row27034Orientation.signs 5 0x64204296926442b0b460) = box27034_15_gram134_run0 :=
  box27034_15_gram134_run0_eq

def box27034_15_gram134 : Tree 12 := .close 5 0x64204296926442b0b460
private theorem box27034_15_gram134_checked : box27034_15_gram134.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram132_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram134_run (by decide +kernel)

def box27034_15_gram132 : Tree 12 := .split 1 0xb260 4 6 (-97309804089542) box27034_15_gram133 box27034_15_gram134
private theorem box27034_15_gram132_checked : box27034_15_gram132.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram131_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram132_run box27034_15_gram132_left_eq box27034_15_gram132_right_eq box27034_15_gram133_checked box27034_15_gram134_checked

private def box27034_15_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram131_right.bind (run row27034Orientation.signs 9 0x6420429692b3b96332b0b34042b0b460b260))).map Grid.toRows)
private def box27034_15_gram135_run0 : Option (Grid 12) := box27034_15_gram135_run0Rows.map Grid.ofRows
private theorem box27034_15_gram135_run0_eq : (box27034_15_gram131_right.bind (run row27034Orientation.signs 9 0x6420429692b3b96332b0b34042b0b460b260)) = box27034_15_gram135_run0 := by decide +kernel

private theorem box27034_15_gram135_run : box27034_15_gram131_right.bind (run row27034Orientation.signs 9 0x6420429692b3b96332b0b34042b0b460b260) = box27034_15_gram135_run0 :=
  box27034_15_gram135_run0_eq

def box27034_15_gram135 : Tree 12 := .close 9 0x6420429692b3b96332b0b34042b0b460b260
private theorem box27034_15_gram135_checked : box27034_15_gram135.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram131_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram135_run (by decide +kernel)

def box27034_15_gram131 : Tree 12 := .split 3 0x936463406310 0 11 (1122318424309) box27034_15_gram132 box27034_15_gram135
private theorem box27034_15_gram131_checked : box27034_15_gram131.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram130_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram131_run box27034_15_gram131_left_eq box27034_15_gram131_right_eq box27034_15_gram132_checked box27034_15_gram135_checked

private theorem box27034_15_gram136_run : box27034_15_gram130_right.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram130_right :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram130_right

private def box27034_15_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram130_right 0 0 0 11 (1122318424309) false).map Grid.toRows)
private def box27034_15_gram136_left : Option (Grid 12) := box27034_15_gram136_leftRows.map Grid.ofRows
private theorem box27034_15_gram136_left_eq : splitChild? row27034Orientation.signs box27034_15_gram130_right 0 0 0 11 (1122318424309) false = box27034_15_gram136_left := by decide +kernel

private def box27034_15_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram130_right 0 0 0 11 (1122318424309) true).map Grid.toRows)
private def box27034_15_gram136_right : Option (Grid 12) := box27034_15_gram136_rightRows.map Grid.ofRows
private theorem box27034_15_gram136_right_eq : splitChild? row27034Orientation.signs box27034_15_gram130_right 0 0 0 11 (1122318424309) true = box27034_15_gram136_right := by decide +kernel

private def box27034_15_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram136_left.bind (run row27034Orientation.signs 5 0x42b0b460b26060b2b260))).map Grid.toRows)
private def box27034_15_gram137_run0 : Option (Grid 12) := box27034_15_gram137_run0Rows.map Grid.ofRows
private theorem box27034_15_gram137_run0_eq : (box27034_15_gram136_left.bind (run row27034Orientation.signs 5 0x42b0b460b26060b2b260)) = box27034_15_gram137_run0 := by decide +kernel

private theorem box27034_15_gram137_run : box27034_15_gram136_left.bind (run row27034Orientation.signs 5 0x42b0b460b26060b2b260) = box27034_15_gram137_run0 :=
  box27034_15_gram137_run0_eq

private def box27034_15_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram137_run0 0 0 4 6 (-97309804089542) false).map Grid.toRows)
private def box27034_15_gram137_left : Option (Grid 12) := box27034_15_gram137_leftRows.map Grid.ofRows
private theorem box27034_15_gram137_left_eq : splitChild? row27034Orientation.signs box27034_15_gram137_run0 0 0 4 6 (-97309804089542) false = box27034_15_gram137_left := by decide +kernel

private def box27034_15_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram137_run0 0 0 4 6 (-97309804089542) true).map Grid.toRows)
private def box27034_15_gram137_right : Option (Grid 12) := box27034_15_gram137_rightRows.map Grid.ofRows
private theorem box27034_15_gram137_right_eq : splitChild? row27034Orientation.signs box27034_15_gram137_run0 0 0 4 6 (-97309804089542) true = box27034_15_gram137_right := by decide +kernel

private def box27034_15_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram137_left.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_15_gram138_run0 : Option (Grid 12) := box27034_15_gram138_run0Rows.map Grid.ofRows
private theorem box27034_15_gram138_run0_eq : (box27034_15_gram137_left.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_15_gram138_run0 := by decide +kernel

private theorem box27034_15_gram138_run : box27034_15_gram137_left.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_15_gram138_run0 :=
  box27034_15_gram138_run0_eq

def box27034_15_gram138 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_15_gram138_checked : box27034_15_gram138.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram137_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram138_run (by decide +kernel)

private def box27034_15_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram137_right.bind (run row27034Orientation.signs 4 0x4296926442b0b460))).map Grid.toRows)
private def box27034_15_gram139_run0 : Option (Grid 12) := box27034_15_gram139_run0Rows.map Grid.ofRows
private theorem box27034_15_gram139_run0_eq : (box27034_15_gram137_right.bind (run row27034Orientation.signs 4 0x4296926442b0b460)) = box27034_15_gram139_run0 := by decide +kernel

private theorem box27034_15_gram139_run : box27034_15_gram137_right.bind (run row27034Orientation.signs 4 0x4296926442b0b460) = box27034_15_gram139_run0 :=
  box27034_15_gram139_run0_eq

def box27034_15_gram139 : Tree 12 := .close 4 0x4296926442b0b460
private theorem box27034_15_gram139_checked : box27034_15_gram139.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram137_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram139_run (by decide +kernel)

def box27034_15_gram137 : Tree 12 := .split 5 0x42b0b460b26060b2b260 4 6 (-97309804089542) box27034_15_gram138 box27034_15_gram139
private theorem box27034_15_gram137_checked : box27034_15_gram137.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram136_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram137_run box27034_15_gram137_left_eq box27034_15_gram137_right_eq box27034_15_gram138_checked box27034_15_gram139_checked

private def box27034_15_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram136_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_15_gram140_run0 : Option (Grid 12) := box27034_15_gram140_run0Rows.map Grid.ofRows
private theorem box27034_15_gram140_run0_eq : (box27034_15_gram136_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_15_gram140_run0 := by decide +kernel

private theorem box27034_15_gram140_run : box27034_15_gram136_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_15_gram140_run0 :=
  box27034_15_gram140_run0_eq

private def box27034_15_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram140_run0 0 0 4 6 (-97309804089542) false).map Grid.toRows)
private def box27034_15_gram140_left : Option (Grid 12) := box27034_15_gram140_leftRows.map Grid.ofRows
private theorem box27034_15_gram140_left_eq : splitChild? row27034Orientation.signs box27034_15_gram140_run0 0 0 4 6 (-97309804089542) false = box27034_15_gram140_left := by decide +kernel

private def box27034_15_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram140_run0 0 0 4 6 (-97309804089542) true).map Grid.toRows)
private def box27034_15_gram140_right : Option (Grid 12) := box27034_15_gram140_rightRows.map Grid.ofRows
private theorem box27034_15_gram140_right_eq : splitChild? row27034Orientation.signs box27034_15_gram140_run0 0 0 4 6 (-97309804089542) true = box27034_15_gram140_right := by decide +kernel

private def box27034_15_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram140_left.bind (run row27034Orientation.signs 6 0x6420429692b6b96442b0b460))).map Grid.toRows)
private def box27034_15_gram141_run0 : Option (Grid 12) := box27034_15_gram141_run0Rows.map Grid.ofRows
private theorem box27034_15_gram141_run0_eq : (box27034_15_gram140_left.bind (run row27034Orientation.signs 6 0x6420429692b6b96442b0b460)) = box27034_15_gram141_run0 := by decide +kernel

private theorem box27034_15_gram141_run : box27034_15_gram140_left.bind (run row27034Orientation.signs 6 0x6420429692b6b96442b0b460) = box27034_15_gram141_run0 :=
  box27034_15_gram141_run0_eq

def box27034_15_gram141 : Tree 12 := .close 6 0x6420429692b6b96442b0b460
private theorem box27034_15_gram141_checked : box27034_15_gram141.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram140_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram141_run (by decide +kernel)

private def box27034_15_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram140_right.bind (run row27034Orientation.signs 5 0x64204296926442b0b460))).map Grid.toRows)
private def box27034_15_gram142_run0 : Option (Grid 12) := box27034_15_gram142_run0Rows.map Grid.ofRows
private theorem box27034_15_gram142_run0_eq : (box27034_15_gram140_right.bind (run row27034Orientation.signs 5 0x64204296926442b0b460)) = box27034_15_gram142_run0 := by decide +kernel

private theorem box27034_15_gram142_run : box27034_15_gram140_right.bind (run row27034Orientation.signs 5 0x64204296926442b0b460) = box27034_15_gram142_run0 :=
  box27034_15_gram142_run0_eq

def box27034_15_gram142 : Tree 12 := .close 5 0x64204296926442b0b460
private theorem box27034_15_gram142_checked : box27034_15_gram142.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram140_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram142_run (by decide +kernel)

def box27034_15_gram140 : Tree 12 := .split 1 0xb260 4 6 (-97309804089542) box27034_15_gram141 box27034_15_gram142
private theorem box27034_15_gram140_checked : box27034_15_gram140.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram136_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram140_run box27034_15_gram140_left_eq box27034_15_gram140_right_eq box27034_15_gram141_checked box27034_15_gram142_checked

def box27034_15_gram136 : Tree 12 := .split 0 0x0 0 11 (1122318424309) box27034_15_gram137 box27034_15_gram140
private theorem box27034_15_gram136_checked : box27034_15_gram136.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram130_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram136_run box27034_15_gram136_left_eq box27034_15_gram136_right_eq box27034_15_gram137_checked box27034_15_gram140_checked

def box27034_15_gram130 : Tree 12 := .split 1 0x6140 0 6 (126393423218903) box27034_15_gram131 box27034_15_gram136
private theorem box27034_15_gram130_checked : box27034_15_gram130.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram129_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram130_run box27034_15_gram130_left_eq box27034_15_gram130_right_eq box27034_15_gram131_checked box27034_15_gram136_checked

private def box27034_15_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram129_right.bind (run row27034Orientation.signs 1 0x9064))).map Grid.toRows)
private def box27034_15_gram143_run0 : Option (Grid 12) := box27034_15_gram143_run0Rows.map Grid.ofRows
private theorem box27034_15_gram143_run0_eq : (box27034_15_gram129_right.bind (run row27034Orientation.signs 1 0x9064)) = box27034_15_gram143_run0 := by decide +kernel

private theorem box27034_15_gram143_run : box27034_15_gram129_right.bind (run row27034Orientation.signs 1 0x9064) = box27034_15_gram143_run0 :=
  box27034_15_gram143_run0_eq

private def box27034_15_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram143_run0 0 0 0 6 (126393423218903) false).map Grid.toRows)
private def box27034_15_gram143_left : Option (Grid 12) := box27034_15_gram143_leftRows.map Grid.ofRows
private theorem box27034_15_gram143_left_eq : splitChild? row27034Orientation.signs box27034_15_gram143_run0 0 0 0 6 (126393423218903) false = box27034_15_gram143_left := by decide +kernel

private def box27034_15_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram143_run0 0 0 0 6 (126393423218903) true).map Grid.toRows)
private def box27034_15_gram143_right : Option (Grid 12) := box27034_15_gram143_rightRows.map Grid.ofRows
private theorem box27034_15_gram143_right_eq : splitChild? row27034Orientation.signs box27034_15_gram143_run0 0 0 0 6 (126393423218903) true = box27034_15_gram143_right := by decide +kernel

private def box27034_15_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram143_left.bind (run row27034Orientation.signs 13 0x9341916450b14260b14061409364614342b0b460b26063406310))).map Grid.toRows)
private def box27034_15_gram144_run0 : Option (Grid 12) := box27034_15_gram144_run0Rows.map Grid.ofRows
private theorem box27034_15_gram144_run0_eq : (box27034_15_gram143_left.bind (run row27034Orientation.signs 13 0x9341916450b14260b14061409364614342b0b460b26063406310)) = box27034_15_gram144_run0 := by decide +kernel

private theorem box27034_15_gram144_run : box27034_15_gram143_left.bind (run row27034Orientation.signs 13 0x9341916450b14260b14061409364614342b0b460b26063406310) = box27034_15_gram144_run0 :=
  box27034_15_gram144_run0_eq

private def box27034_15_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram144_run0 0 0 0 11 (1122318424309) false).map Grid.toRows)
private def box27034_15_gram144_left : Option (Grid 12) := box27034_15_gram144_leftRows.map Grid.ofRows
private theorem box27034_15_gram144_left_eq : splitChild? row27034Orientation.signs box27034_15_gram144_run0 0 0 0 11 (1122318424309) false = box27034_15_gram144_left := by decide +kernel

private def box27034_15_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram144_run0 0 0 0 11 (1122318424309) true).map Grid.toRows)
private def box27034_15_gram144_right : Option (Grid 12) := box27034_15_gram144_rightRows.map Grid.ofRows
private theorem box27034_15_gram144_right_eq : splitChild? row27034Orientation.signs box27034_15_gram144_run0 0 0 0 11 (1122318424309) true = box27034_15_gram144_right := by decide +kernel

private def box27034_15_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram144_left.bind (run row27034Orientation.signs 32 0x319493409053906293415341504154b0b450935095409264905391439062954193415341504195b064b054b093b042b0b450b350b94090b6b96492649143504154b093b042b0b450b350b940b964504154b0b450b451504154b054639062506165b0926450b142b0b260b340b140b430b130))).map Grid.toRows)
private def box27034_15_gram145_run0 : Option (Grid 12) := box27034_15_gram145_run0Rows.map Grid.ofRows
private theorem box27034_15_gram145_run0_eq : (box27034_15_gram144_left.bind (run row27034Orientation.signs 32 0x319493409053906293415341504154b0b450935095409264905391439062954193415341504195b064b054b093b042b0b450b350b94090b6b96492649143504154b093b042b0b450b350b940b964504154b0b450b451504154b054639062506165b0926450b142b0b260b340b140b430b130)) = box27034_15_gram145_run0 := by decide +kernel

private def box27034_15_gram145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram145_run0.bind (run row27034Orientation.signs 25 0x319493409053906293415341504154b0b450935095409264905391439062954193415341504195b064b054b093b042b0b450))).map Grid.toRows)
private def box27034_15_gram145_run32 : Option (Grid 12) := box27034_15_gram145_run32Rows.map Grid.ofRows
private theorem box27034_15_gram145_run32_eq : (box27034_15_gram145_run0.bind (run row27034Orientation.signs 25 0x319493409053906293415341504154b0b450935095409264905391439062954193415341504195b064b054b093b042b0b450)) = box27034_15_gram145_run32 := by decide +kernel

private theorem box27034_15_gram145_run : box27034_15_gram144_left.bind (run row27034Orientation.signs 57 0x319493409053906293415341504154b0b450935095409264905391439062954193415341504195b064b054b093b042b0b450b350b94090b6b96492649143504154b093b042b0b450b350b940b964504154b0b450b451504154b054639062506165b0926450b142b0b260b340b140b430b130) = box27034_15_gram145_run32 :=
  run_from_eq row27034Orientation.signs 32 25 0x319493409053906293415341504154b0b450935095409264905391439062954193415341504195b064b054b093b042b0b450b350b94090b6b96492649143504154b093b042b0b450b350b940b964504154b0b450b451504154b054639062506165b0926450b142b0b260b340b140b430b130 box27034_15_gram145_run0_eq (box27034_15_gram145_run32_eq)

def box27034_15_gram145 : Tree 12 := .close 57 0x319493409053906293415341504154b0b450935095409264905391439062954193415341504195b064b054b093b042b0b450b350b94090b6b96492649143504154b093b042b0b450b350b940b964504154b0b450b451504154b054639062506165b0926450b142b0b260b340b140b430b130
private theorem box27034_15_gram145_checked : box27034_15_gram145.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram144_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram145_run (by decide +kernel)

private def box27034_15_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram144_right.bind (run row27034Orientation.signs 10 0x64204296926464b042b0b450504154b0b460b430))).map Grid.toRows)
private def box27034_15_gram146_run0 : Option (Grid 12) := box27034_15_gram146_run0Rows.map Grid.ofRows
private theorem box27034_15_gram146_run0_eq : (box27034_15_gram144_right.bind (run row27034Orientation.signs 10 0x64204296926464b042b0b450504154b0b460b430)) = box27034_15_gram146_run0 := by decide +kernel

private theorem box27034_15_gram146_run : box27034_15_gram144_right.bind (run row27034Orientation.signs 10 0x64204296926464b042b0b450504154b0b460b430) = box27034_15_gram146_run0 :=
  box27034_15_gram146_run0_eq

def box27034_15_gram146 : Tree 12 := .close 10 0x64204296926464b042b0b450504154b0b460b430
private theorem box27034_15_gram146_checked : box27034_15_gram146.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram144_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram146_run (by decide +kernel)

def box27034_15_gram144 : Tree 12 := .split 13 0x9341916450b14260b14061409364614342b0b460b26063406310 0 11 (1122318424309) box27034_15_gram145 box27034_15_gram146
private theorem box27034_15_gram144_checked : box27034_15_gram144.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram143_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram144_run box27034_15_gram144_left_eq box27034_15_gram144_right_eq box27034_15_gram145_checked box27034_15_gram146_checked

private def box27034_15_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram143_right.bind (run row27034Orientation.signs 2 0x631061b0))).map Grid.toRows)
private def box27034_15_gram147_run0 : Option (Grid 12) := box27034_15_gram147_run0Rows.map Grid.ofRows
private theorem box27034_15_gram147_run0_eq : (box27034_15_gram143_right.bind (run row27034Orientation.signs 2 0x631061b0)) = box27034_15_gram147_run0 := by decide +kernel

private theorem box27034_15_gram147_run : box27034_15_gram143_right.bind (run row27034Orientation.signs 2 0x631061b0) = box27034_15_gram147_run0 :=
  box27034_15_gram147_run0_eq

private def box27034_15_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram147_run0 0 0 0 11 (1122318424309) false).map Grid.toRows)
private def box27034_15_gram147_left : Option (Grid 12) := box27034_15_gram147_leftRows.map Grid.ofRows
private theorem box27034_15_gram147_left_eq : splitChild? row27034Orientation.signs box27034_15_gram147_run0 0 0 0 11 (1122318424309) false = box27034_15_gram147_left := by decide +kernel

private def box27034_15_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram147_run0 0 0 0 11 (1122318424309) true).map Grid.toRows)
private def box27034_15_gram147_right : Option (Grid 12) := box27034_15_gram147_rightRows.map Grid.ofRows
private theorem box27034_15_gram147_right_eq : splitChild? row27034Orientation.signs box27034_15_gram147_run0 0 0 0 11 (1122318424309) true = box27034_15_gram147_right := by decide +kernel

private def box27034_15_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram147_left.bind (run row27034Orientation.signs 4 0x42b0b46060b2b260))).map Grid.toRows)
private def box27034_15_gram148_run0 : Option (Grid 12) := box27034_15_gram148_run0Rows.map Grid.ofRows
private theorem box27034_15_gram148_run0_eq : (box27034_15_gram147_left.bind (run row27034Orientation.signs 4 0x42b0b46060b2b260)) = box27034_15_gram148_run0 := by decide +kernel

private theorem box27034_15_gram148_run : box27034_15_gram147_left.bind (run row27034Orientation.signs 4 0x42b0b46060b2b260) = box27034_15_gram148_run0 :=
  box27034_15_gram148_run0_eq

private def box27034_15_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram148_run0 0 0 4 6 (-52354182665582) false).map Grid.toRows)
private def box27034_15_gram148_left : Option (Grid 12) := box27034_15_gram148_leftRows.map Grid.ofRows
private theorem box27034_15_gram148_left_eq : splitChild? row27034Orientation.signs box27034_15_gram148_run0 0 0 4 6 (-52354182665582) false = box27034_15_gram148_left := by decide +kernel

private def box27034_15_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram148_run0 0 0 4 6 (-52354182665582) true).map Grid.toRows)
private def box27034_15_gram148_right : Option (Grid 12) := box27034_15_gram148_rightRows.map Grid.ofRows
private theorem box27034_15_gram148_right_eq : splitChild? row27034Orientation.signs box27034_15_gram148_run0 0 0 4 6 (-52354182665582) true = box27034_15_gram148_right := by decide +kernel

private def box27034_15_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram148_left.bind (run row27034Orientation.signs 3 0x429692644260))).map Grid.toRows)
private def box27034_15_gram149_run0 : Option (Grid 12) := box27034_15_gram149_run0Rows.map Grid.ofRows
private theorem box27034_15_gram149_run0_eq : (box27034_15_gram148_left.bind (run row27034Orientation.signs 3 0x429692644260)) = box27034_15_gram149_run0 := by decide +kernel

private theorem box27034_15_gram149_run : box27034_15_gram148_left.bind (run row27034Orientation.signs 3 0x429692644260) = box27034_15_gram149_run0 :=
  box27034_15_gram149_run0_eq

def box27034_15_gram149 : Tree 12 := .close 3 0x429692644260
private theorem box27034_15_gram149_checked : box27034_15_gram149.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram148_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram149_run (by decide +kernel)

private def box27034_15_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram148_right.bind (run row27034Orientation.signs 15 0x934193409140914390439362906232109364926490644260216063406140))).map Grid.toRows)
private def box27034_15_gram150_run0 : Option (Grid 12) := box27034_15_gram150_run0Rows.map Grid.ofRows
private theorem box27034_15_gram150_run0_eq : (box27034_15_gram148_right.bind (run row27034Orientation.signs 15 0x934193409140914390439362906232109364926490644260216063406140)) = box27034_15_gram150_run0 := by decide +kernel

private theorem box27034_15_gram150_run : box27034_15_gram148_right.bind (run row27034Orientation.signs 15 0x934193409140914390439362906232109364926490644260216063406140) = box27034_15_gram150_run0 :=
  box27034_15_gram150_run0_eq

def box27034_15_gram150 : Tree 12 := .close 15 0x934193409140914390439362906232109364926490644260216063406140
private theorem box27034_15_gram150_checked : box27034_15_gram150.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram148_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram150_run (by decide +kernel)

def box27034_15_gram148 : Tree 12 := .split 4 0x42b0b46060b2b260 4 6 (-52354182665582) box27034_15_gram149 box27034_15_gram150
private theorem box27034_15_gram148_checked : box27034_15_gram148.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram147_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram148_run box27034_15_gram148_left_eq box27034_15_gram148_right_eq box27034_15_gram149_checked box27034_15_gram150_checked

private def box27034_15_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram147_right.bind (run row27034Orientation.signs 32 0x93419340914090439062934192b09053914393509540b964906295415341504195b054b0b94092649062504154b042b0b4509264504154b042b0b4509364504154b0504154b0b460b26060b250b16340b140b460b260b430b130b410))).map Grid.toRows)
private def box27034_15_gram151_run0 : Option (Grid 12) := box27034_15_gram151_run0Rows.map Grid.ofRows
private theorem box27034_15_gram151_run0_eq : (box27034_15_gram147_right.bind (run row27034Orientation.signs 32 0x93419340914090439062934192b09053914393509540b964906295415341504195b054b0b94092649062504154b042b0b4509264504154b042b0b4509364504154b0504154b0b460b26060b250b16340b140b460b260b430b130b410)) = box27034_15_gram151_run0 := by decide +kernel

private def box27034_15_gram151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram151_run0.bind (run row27034Orientation.signs 14 0x93419340914090439062934192b09053914393509540b96490629541))).map Grid.toRows)
private def box27034_15_gram151_run32 : Option (Grid 12) := box27034_15_gram151_run32Rows.map Grid.ofRows
private theorem box27034_15_gram151_run32_eq : (box27034_15_gram151_run0.bind (run row27034Orientation.signs 14 0x93419340914090439062934192b09053914393509540b96490629541)) = box27034_15_gram151_run32 := by decide +kernel

private theorem box27034_15_gram151_run : box27034_15_gram147_right.bind (run row27034Orientation.signs 46 0x93419340914090439062934192b09053914393509540b964906295415341504195b054b0b94092649062504154b042b0b4509264504154b042b0b4509364504154b0504154b0b460b26060b250b16340b140b460b260b430b130b410) = box27034_15_gram151_run32 :=
  run_from_eq row27034Orientation.signs 32 14 0x93419340914090439062934192b09053914393509540b964906295415341504195b054b0b94092649062504154b042b0b4509264504154b042b0b4509364504154b0504154b0b460b26060b250b16340b140b460b260b430b130b410 box27034_15_gram151_run0_eq (box27034_15_gram151_run32_eq)

def box27034_15_gram151 : Tree 12 := .close 46 0x93419340914090439062934192b09053914393509540b964906295415341504195b054b0b94092649062504154b042b0b4509264504154b042b0b4509364504154b0504154b0b460b26060b250b16340b140b460b260b430b130b410
private theorem box27034_15_gram151_checked : box27034_15_gram151.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram147_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram151_run (by decide +kernel)

def box27034_15_gram147 : Tree 12 := .split 2 0x631061b0 0 11 (1122318424309) box27034_15_gram148 box27034_15_gram151
private theorem box27034_15_gram147_checked : box27034_15_gram147.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram143_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram147_run box27034_15_gram147_left_eq box27034_15_gram147_right_eq box27034_15_gram148_checked box27034_15_gram151_checked

def box27034_15_gram143 : Tree 12 := .split 1 0x9064 0 6 (126393423218903) box27034_15_gram144 box27034_15_gram147
private theorem box27034_15_gram143_checked : box27034_15_gram143.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram129_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram143_run box27034_15_gram143_left_eq box27034_15_gram143_right_eq box27034_15_gram144_checked box27034_15_gram147_checked

def box27034_15_gram129 : Tree 12 := .split 3 0x60b261b0b410 4 6 (-74831993377562) box27034_15_gram130 box27034_15_gram143
private theorem box27034_15_gram129_checked : box27034_15_gram129.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram113_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram129_run box27034_15_gram129_left_eq box27034_15_gram129_right_eq box27034_15_gram130_checked box27034_15_gram143_checked

def box27034_15_gram113 : Tree 12 := .split 0 0x0 0 11 (-22052852600705) box27034_15_gram114 box27034_15_gram129
private theorem box27034_15_gram113_checked : box27034_15_gram113.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram89_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram113_run box27034_15_gram113_left_eq box27034_15_gram113_right_eq box27034_15_gram114_checked box27034_15_gram129_checked

def box27034_15_gram89 : Tree 12 := .split 0 0x0 0 6 (94575318472829) box27034_15_gram90 box27034_15_gram113
theorem box27034_15_gram89_checked : box27034_15_gram89.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram9_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram89_run box27034_15_gram89_left_eq box27034_15_gram89_right_eq box27034_15_gram90_checked box27034_15_gram113_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
