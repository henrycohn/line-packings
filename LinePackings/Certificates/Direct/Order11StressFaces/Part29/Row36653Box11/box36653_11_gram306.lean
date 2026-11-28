module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box11.Bounds

/-! # Gram checks for row 36653 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_11_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram305_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_11_gram306_run0 : Option (Grid 11) := box36653_11_gram306_run0Rows.map Grid.ofRows
private theorem box36653_11_gram306_run0_eq : (box36653_11_gram305_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_11_gram306_run0 := by decide +kernel

private theorem box36653_11_gram306_run : box36653_11_gram305_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_11_gram306_run0 :=
  box36653_11_gram306_run0_eq

private def box36653_11_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram306_run0 0 0 0 8 (49660330265026) false).map Grid.toRows)
private def box36653_11_gram306_left : Option (Grid 11) := box36653_11_gram306_leftRows.map Grid.ofRows
private theorem box36653_11_gram306_left_eq : splitChild? row36653Orientation.signs box36653_11_gram306_run0 0 0 0 8 (49660330265026) false = box36653_11_gram306_left := by decide +kernel

private def box36653_11_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram306_run0 0 0 0 8 (49660330265026) true).map Grid.toRows)
private def box36653_11_gram306_right : Option (Grid 11) := box36653_11_gram306_rightRows.map Grid.ofRows
private theorem box36653_11_gram306_right_eq : splitChild? row36653Orientation.signs box36653_11_gram306_run0 0 0 0 8 (49660330265026) true = box36653_11_gram306_right := by decide +kernel

private theorem box36653_11_gram307_run : box36653_11_gram306_left.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram306_left :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram306_left

private def box36653_11_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram306_left 0 0 5 8 (-49660330265027) false).map Grid.toRows)
private def box36653_11_gram307_left : Option (Grid 11) := box36653_11_gram307_leftRows.map Grid.ofRows
private theorem box36653_11_gram307_left_eq : splitChild? row36653Orientation.signs box36653_11_gram306_left 0 0 5 8 (-49660330265027) false = box36653_11_gram307_left := by decide +kernel

private def box36653_11_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram306_left 0 0 5 8 (-49660330265027) true).map Grid.toRows)
private def box36653_11_gram307_right : Option (Grid 11) := box36653_11_gram307_rightRows.map Grid.ofRows
private theorem box36653_11_gram307_right_eq : splitChild? row36653Orientation.signs box36653_11_gram306_left 0 0 5 8 (-49660330265027) true = box36653_11_gram307_right := by decide +kernel

private def box36653_11_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram307_left.bind (run row36653Orientation.signs 2 0xa2858250))).map Grid.toRows)
private def box36653_11_gram308_run0 : Option (Grid 11) := box36653_11_gram308_run0Rows.map Grid.ofRows
private theorem box36653_11_gram308_run0_eq : (box36653_11_gram307_left.bind (run row36653Orientation.signs 2 0xa2858250)) = box36653_11_gram308_run0 := by decide +kernel

private theorem box36653_11_gram308_run : box36653_11_gram307_left.bind (run row36653Orientation.signs 2 0xa2858250) = box36653_11_gram308_run0 :=
  box36653_11_gram308_run0_eq

private def box36653_11_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram308_run0 0 0 0 5 (124518222493661) false).map Grid.toRows)
private def box36653_11_gram308_left : Option (Grid 11) := box36653_11_gram308_leftRows.map Grid.ofRows
private theorem box36653_11_gram308_left_eq : splitChild? row36653Orientation.signs box36653_11_gram308_run0 0 0 0 5 (124518222493661) false = box36653_11_gram308_left := by decide +kernel

private def box36653_11_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram308_run0 0 0 0 5 (124518222493661) true).map Grid.toRows)
private def box36653_11_gram308_right : Option (Grid 11) := box36653_11_gram308_rightRows.map Grid.ofRows
private theorem box36653_11_gram308_right_eq : splitChild? row36653Orientation.signs box36653_11_gram308_run0 0 0 0 5 (124518222493661) true = box36653_11_gram308_right := by decide +kernel

private def box36653_11_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram308_left.bind (run row36653Orientation.signs 8 0x6541542121604230213061203210548642864365316561a46084653264a154a1405154a653a6a6856385a165618464536532532061203210a68560536532315053a8a3656520531053a8a68560856580a380a180652031203210a08560856582a0523180825081502150))).map Grid.toRows)
private def box36653_11_gram309_run0 : Option (Grid 11) := box36653_11_gram309_run0Rows.map Grid.ofRows
private theorem box36653_11_gram309_run0_eq : (box36653_11_gram308_left.bind (run row36653Orientation.signs 8 0x6541542121604230213061203210548642864365316561a46084653264a154a1405154a653a6a6856385a165618464536532532061203210a68560536532315053a8a3656520531053a8a68560856580a380a180652031203210a08560856582a0523180825081502150)) = box36653_11_gram309_run0 := by decide +kernel

private def box36653_11_gram309_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram309_run0.bind (run row36653Orientation.signs 8 0x6541542121604230213061203210548642864365316561a46084653264a154a1405154a653a6a6856385a165618464536532532061203210a68560536532315053a8a3656520531053a8a68560856580a380a180652031203210))).map Grid.toRows)
private def box36653_11_gram309_run8 : Option (Grid 11) := box36653_11_gram309_run8Rows.map Grid.ofRows
private theorem box36653_11_gram309_run8_eq : (box36653_11_gram309_run0.bind (run row36653Orientation.signs 8 0x6541542121604230213061203210548642864365316561a46084653264a154a1405154a653a6a6856385a165618464536532532061203210a68560536532315053a8a3656520531053a8a68560856580a380a180652031203210)) = box36653_11_gram309_run8 := by decide +kernel

private def box36653_11_gram309_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram309_run8.bind (run row36653Orientation.signs 8 0x6541542121604230213061203210548642864365316561a46084653264a154a1405154a653a6a6856385a165618464536532532061203210a68560536532315053a8a3656520531053a8))).map Grid.toRows)
private def box36653_11_gram309_run16 : Option (Grid 11) := box36653_11_gram309_run16Rows.map Grid.ofRows
private theorem box36653_11_gram309_run16_eq : (box36653_11_gram309_run8.bind (run row36653Orientation.signs 8 0x6541542121604230213061203210548642864365316561a46084653264a154a1405154a653a6a6856385a165618464536532532061203210a68560536532315053a8a3656520531053a8)) = box36653_11_gram309_run16 := by decide +kernel

private def box36653_11_gram309_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram309_run16.bind (run row36653Orientation.signs 8 0x6541542121604230213061203210548642864365316561a46084653264a154a1405154a653a6a6856385a165618464536532532061203210a685))).map Grid.toRows)
private def box36653_11_gram309_run24 : Option (Grid 11) := box36653_11_gram309_run24Rows.map Grid.ofRows
private theorem box36653_11_gram309_run24_eq : (box36653_11_gram309_run16.bind (run row36653Orientation.signs 8 0x6541542121604230213061203210548642864365316561a46084653264a154a1405154a653a6a6856385a165618464536532532061203210a685)) = box36653_11_gram309_run24 := by decide +kernel

private def box36653_11_gram309_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram309_run24.bind (run row36653Orientation.signs 8 0x6541542121604230213061203210548642864365316561a46084653264a154a1405154a653a6a6856385))).map Grid.toRows)
private def box36653_11_gram309_run32 : Option (Grid 11) := box36653_11_gram309_run32Rows.map Grid.ofRows
private theorem box36653_11_gram309_run32_eq : (box36653_11_gram309_run24.bind (run row36653Orientation.signs 8 0x6541542121604230213061203210548642864365316561a46084653264a154a1405154a653a6a6856385)) = box36653_11_gram309_run32 := by decide +kernel

private def box36653_11_gram309_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram309_run32.bind (run row36653Orientation.signs 8 0x6541542121604230213061203210548642864365316561a46084))).map Grid.toRows)
private def box36653_11_gram309_run40 : Option (Grid 11) := box36653_11_gram309_run40Rows.map Grid.ofRows
private theorem box36653_11_gram309_run40_eq : (box36653_11_gram309_run32.bind (run row36653Orientation.signs 8 0x6541542121604230213061203210548642864365316561a46084)) = box36653_11_gram309_run40 := by decide +kernel

private def box36653_11_gram309_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram309_run40.bind (run row36653Orientation.signs 5 0x65415421216042302130))).map Grid.toRows)
private def box36653_11_gram309_run48 : Option (Grid 11) := box36653_11_gram309_run48Rows.map Grid.ofRows
private theorem box36653_11_gram309_run48_eq : (box36653_11_gram309_run40.bind (run row36653Orientation.signs 5 0x65415421216042302130)) = box36653_11_gram309_run48 := by decide +kernel

private theorem box36653_11_gram309_run : box36653_11_gram308_left.bind (run row36653Orientation.signs 53 0x6541542121604230213061203210548642864365316561a46084653264a154a1405154a653a6a6856385a165618464536532532061203210a68560536532315053a8a3656520531053a8a68560856580a380a180652031203210a08560856582a0523180825081502150) = box36653_11_gram309_run48 :=
  run_from_eq row36653Orientation.signs 8 45 0x6541542121604230213061203210548642864365316561a46084653264a154a1405154a653a6a6856385a165618464536532532061203210a68560536532315053a8a3656520531053a8a68560856580a380a180652031203210a08560856582a0523180825081502150 box36653_11_gram309_run0_eq (run_from_eq row36653Orientation.signs 8 37 0x6541542121604230213061203210548642864365316561a46084653264a154a1405154a653a6a6856385a165618464536532532061203210a68560536532315053a8a3656520531053a8a68560856580a380a180652031203210 box36653_11_gram309_run8_eq (run_from_eq row36653Orientation.signs 8 29 0x6541542121604230213061203210548642864365316561a46084653264a154a1405154a653a6a6856385a165618464536532532061203210a68560536532315053a8a3656520531053a8 box36653_11_gram309_run16_eq (run_from_eq row36653Orientation.signs 8 21 0x6541542121604230213061203210548642864365316561a46084653264a154a1405154a653a6a6856385a165618464536532532061203210a685 box36653_11_gram309_run24_eq (run_from_eq row36653Orientation.signs 8 13 0x6541542121604230213061203210548642864365316561a46084653264a154a1405154a653a6a6856385 box36653_11_gram309_run32_eq (run_from_eq row36653Orientation.signs 8 5 0x6541542121604230213061203210548642864365316561a46084 box36653_11_gram309_run40_eq (box36653_11_gram309_run48_eq))))))

def box36653_11_gram309 : Tree 11 := .close 53 0x6541542121604230213061203210548642864365316561a46084653264a154a1405154a653a6a6856385a165618464536532532061203210a68560536532315053a8a3656520531053a8a68560856580a380a180652031203210a08560856582a0523180825081502150
private theorem box36653_11_gram309_checked : box36653_11_gram309.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram308_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram309_run (by decide +kernel)

private def box36653_11_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram308_right.bind (run row36653Orientation.signs 8 0xa68565206085652060856520608553106582a0524051318082508150))).map Grid.toRows)
private def box36653_11_gram310_run0 : Option (Grid 11) := box36653_11_gram310_run0Rows.map Grid.ofRows
private theorem box36653_11_gram310_run0_eq : (box36653_11_gram308_right.bind (run row36653Orientation.signs 8 0xa68565206085652060856520608553106582a0524051318082508150)) = box36653_11_gram310_run0 := by decide +kernel

private def box36653_11_gram310_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram310_run0.bind (run row36653Orientation.signs 6 0xa68565206085652060856520))).map Grid.toRows)
private def box36653_11_gram310_run8 : Option (Grid 11) := box36653_11_gram310_run8Rows.map Grid.ofRows
private theorem box36653_11_gram310_run8_eq : (box36653_11_gram310_run0.bind (run row36653Orientation.signs 6 0xa68565206085652060856520)) = box36653_11_gram310_run8 := by decide +kernel

private theorem box36653_11_gram310_run : box36653_11_gram308_right.bind (run row36653Orientation.signs 14 0xa68565206085652060856520608553106582a0524051318082508150) = box36653_11_gram310_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0xa68565206085652060856520608553106582a0524051318082508150 box36653_11_gram310_run0_eq (box36653_11_gram310_run8_eq)

private def box36653_11_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram310_run8 0 0 0 8 (24707699522148) false).map Grid.toRows)
private def box36653_11_gram310_left : Option (Grid 11) := box36653_11_gram310_leftRows.map Grid.ofRows
private theorem box36653_11_gram310_left_eq : splitChild? row36653Orientation.signs box36653_11_gram310_run8 0 0 0 8 (24707699522148) false = box36653_11_gram310_left := by decide +kernel

private def box36653_11_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram310_run8 0 0 0 8 (24707699522148) true).map Grid.toRows)
private def box36653_11_gram310_right : Option (Grid 11) := box36653_11_gram310_rightRows.map Grid.ofRows
private theorem box36653_11_gram310_right_eq : splitChild? row36653Orientation.signs box36653_11_gram310_run8 0 0 0 8 (24707699522148) true = box36653_11_gram310_right := by decide +kernel

private def box36653_11_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram310_left.bind (run row36653Orientation.signs 8 0x54606540652054205410428640866084405164a0a6805480a085a08340515480))).map Grid.toRows)
private def box36653_11_gram311_run0 : Option (Grid 11) := box36653_11_gram311_run0Rows.map Grid.ofRows
private theorem box36653_11_gram311_run0_eq : (box36653_11_gram310_left.bind (run row36653Orientation.signs 8 0x54606540652054205410428640866084405164a0a6805480a085a08340515480)) = box36653_11_gram311_run0 := by decide +kernel

private def box36653_11_gram311_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram311_run0.bind (run row36653Orientation.signs 8 0x54606540652054205410428640866084))).map Grid.toRows)
private def box36653_11_gram311_run8 : Option (Grid 11) := box36653_11_gram311_run8Rows.map Grid.ofRows
private theorem box36653_11_gram311_run8_eq : (box36653_11_gram311_run0.bind (run row36653Orientation.signs 8 0x54606540652054205410428640866084)) = box36653_11_gram311_run8 := by decide +kernel

private theorem box36653_11_gram311_run : box36653_11_gram310_left.bind (run row36653Orientation.signs 16 0x54606540652054205410428640866084405164a0a6805480a085a08340515480) = box36653_11_gram311_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x54606540652054205410428640866084405164a0a6805480a085a08340515480 box36653_11_gram311_run0_eq (box36653_11_gram311_run8_eq)

def box36653_11_gram311 : Tree 11 := .close 16 0x54606540652054205410428640866084405164a0a6805480a085a08340515480
private theorem box36653_11_gram311_checked : box36653_11_gram311.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram310_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram311_run (by decide +kernel)

private def box36653_11_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram310_right.bind (run row36653Orientation.signs 8 0x54205410408660844263405154a0a48064804380645065203210428660a4a083603254a1405164a0a6805480a1803150321053a8a085a365a08340515480538031808150))).map Grid.toRows)
private def box36653_11_gram312_run0 : Option (Grid 11) := box36653_11_gram312_run0Rows.map Grid.ofRows
private theorem box36653_11_gram312_run0_eq : (box36653_11_gram310_right.bind (run row36653Orientation.signs 8 0x54205410408660844263405154a0a48064804380645065203210428660a4a083603254a1405164a0a6805480a1803150321053a8a085a365a08340515480538031808150)) = box36653_11_gram312_run0 := by decide +kernel

private def box36653_11_gram312_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram312_run0.bind (run row36653Orientation.signs 8 0x54205410408660844263405154a0a48064804380645065203210428660a4a083603254a1405164a0a6805480a1803150321053a8))).map Grid.toRows)
private def box36653_11_gram312_run8 : Option (Grid 11) := box36653_11_gram312_run8Rows.map Grid.ofRows
private theorem box36653_11_gram312_run8_eq : (box36653_11_gram312_run0.bind (run row36653Orientation.signs 8 0x54205410408660844263405154a0a48064804380645065203210428660a4a083603254a1405164a0a6805480a1803150321053a8)) = box36653_11_gram312_run8 := by decide +kernel

private def box36653_11_gram312_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram312_run8.bind (run row36653Orientation.signs 8 0x54205410408660844263405154a0a48064804380645065203210428660a4a083603254a1))).map Grid.toRows)
private def box36653_11_gram312_run16 : Option (Grid 11) := box36653_11_gram312_run16Rows.map Grid.ofRows
private theorem box36653_11_gram312_run16_eq : (box36653_11_gram312_run8.bind (run row36653Orientation.signs 8 0x54205410408660844263405154a0a48064804380645065203210428660a4a083603254a1)) = box36653_11_gram312_run16 := by decide +kernel

private def box36653_11_gram312_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram312_run16.bind (run row36653Orientation.signs 8 0x54205410408660844263405154a0a48064804380))).map Grid.toRows)
private def box36653_11_gram312_run24 : Option (Grid 11) := box36653_11_gram312_run24Rows.map Grid.ofRows
private theorem box36653_11_gram312_run24_eq : (box36653_11_gram312_run16.bind (run row36653Orientation.signs 8 0x54205410408660844263405154a0a48064804380)) = box36653_11_gram312_run24 := by decide +kernel

private def box36653_11_gram312_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram312_run24.bind (run row36653Orientation.signs 2 0x54205410))).map Grid.toRows)
private def box36653_11_gram312_run32 : Option (Grid 11) := box36653_11_gram312_run32Rows.map Grid.ofRows
private theorem box36653_11_gram312_run32_eq : (box36653_11_gram312_run24.bind (run row36653Orientation.signs 2 0x54205410)) = box36653_11_gram312_run32 := by decide +kernel

private theorem box36653_11_gram312_run : box36653_11_gram310_right.bind (run row36653Orientation.signs 34 0x54205410408660844263405154a0a48064804380645065203210428660a4a083603254a1405164a0a6805480a1803150321053a8a085a365a08340515480538031808150) = box36653_11_gram312_run32 :=
  run_from_eq row36653Orientation.signs 8 26 0x54205410408660844263405154a0a48064804380645065203210428660a4a083603254a1405164a0a6805480a1803150321053a8a085a365a08340515480538031808150 box36653_11_gram312_run0_eq (run_from_eq row36653Orientation.signs 8 18 0x54205410408660844263405154a0a48064804380645065203210428660a4a083603254a1405164a0a6805480a1803150321053a8 box36653_11_gram312_run8_eq (run_from_eq row36653Orientation.signs 8 10 0x54205410408660844263405154a0a48064804380645065203210428660a4a083603254a1 box36653_11_gram312_run16_eq (run_from_eq row36653Orientation.signs 8 2 0x54205410408660844263405154a0a48064804380 box36653_11_gram312_run24_eq (box36653_11_gram312_run32_eq))))

def box36653_11_gram312 : Tree 11 := .close 34 0x54205410408660844263405154a0a48064804380645065203210428660a4a083603254a1405164a0a6805480a1803150321053a8a085a365a08340515480538031808150
private theorem box36653_11_gram312_checked : box36653_11_gram312.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram310_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram312_run (by decide +kernel)

def box36653_11_gram310 : Tree 11 := .split 14 0xa68565206085652060856520608553106582a0524051318082508150 0 8 (24707699522148) box36653_11_gram311 box36653_11_gram312
private theorem box36653_11_gram310_checked : box36653_11_gram310.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram308_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram310_run box36653_11_gram310_left_eq box36653_11_gram310_right_eq box36653_11_gram311_checked box36653_11_gram312_checked

def box36653_11_gram308 : Tree 11 := .split 2 0xa2858250 0 5 (124518222493661) box36653_11_gram309 box36653_11_gram310
private theorem box36653_11_gram308_checked : box36653_11_gram308.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram307_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram308_run box36653_11_gram308_left_eq box36653_11_gram308_right_eq box36653_11_gram309_checked box36653_11_gram310_checked

private def box36653_11_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram307_right.bind (run row36653Orientation.signs 8 0x4086806560845062605265406520642042868265608454a1405165805480645065206084a15442514051548064506520608540515480652060856582408182508150))).map Grid.toRows)
private def box36653_11_gram313_run0 : Option (Grid 11) := box36653_11_gram313_run0Rows.map Grid.ofRows
private theorem box36653_11_gram313_run0_eq : (box36653_11_gram307_right.bind (run row36653Orientation.signs 8 0x4086806560845062605265406520642042868265608454a1405165805480645065206084a15442514051548064506520608540515480652060856582408182508150)) = box36653_11_gram313_run0 := by decide +kernel

private def box36653_11_gram313_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram313_run0.bind (run row36653Orientation.signs 8 0x4086806560845062605265406520642042868265608454a1405165805480645065206084a154425140515480645065206085))).map Grid.toRows)
private def box36653_11_gram313_run8 : Option (Grid 11) := box36653_11_gram313_run8Rows.map Grid.ofRows
private theorem box36653_11_gram313_run8_eq : (box36653_11_gram313_run0.bind (run row36653Orientation.signs 8 0x4086806560845062605265406520642042868265608454a1405165805480645065206084a154425140515480645065206085)) = box36653_11_gram313_run8 := by decide +kernel

private def box36653_11_gram313_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram313_run8.bind (run row36653Orientation.signs 8 0x4086806560845062605265406520642042868265608454a140516580548064506520))).map Grid.toRows)
private def box36653_11_gram313_run16 : Option (Grid 11) := box36653_11_gram313_run16Rows.map Grid.ofRows
private theorem box36653_11_gram313_run16_eq : (box36653_11_gram313_run8.bind (run row36653Orientation.signs 8 0x4086806560845062605265406520642042868265608454a140516580548064506520)) = box36653_11_gram313_run16 := by decide +kernel

private def box36653_11_gram313_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram313_run16.bind (run row36653Orientation.signs 8 0x408680656084506260526540652064204286))).map Grid.toRows)
private def box36653_11_gram313_run24 : Option (Grid 11) := box36653_11_gram313_run24Rows.map Grid.ofRows
private theorem box36653_11_gram313_run24_eq : (box36653_11_gram313_run16.bind (run row36653Orientation.signs 8 0x408680656084506260526540652064204286)) = box36653_11_gram313_run24 := by decide +kernel

private def box36653_11_gram313_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram313_run24.bind (run row36653Orientation.signs 1 0x4086))).map Grid.toRows)
private def box36653_11_gram313_run32 : Option (Grid 11) := box36653_11_gram313_run32Rows.map Grid.ofRows
private theorem box36653_11_gram313_run32_eq : (box36653_11_gram313_run24.bind (run row36653Orientation.signs 1 0x4086)) = box36653_11_gram313_run32 := by decide +kernel

private theorem box36653_11_gram313_run : box36653_11_gram307_right.bind (run row36653Orientation.signs 33 0x4086806560845062605265406520642042868265608454a1405165805480645065206084a15442514051548064506520608540515480652060856582408182508150) = box36653_11_gram313_run32 :=
  run_from_eq row36653Orientation.signs 8 25 0x4086806560845062605265406520642042868265608454a1405165805480645065206084a15442514051548064506520608540515480652060856582408182508150 box36653_11_gram313_run0_eq (run_from_eq row36653Orientation.signs 8 17 0x4086806560845062605265406520642042868265608454a1405165805480645065206084a154425140515480645065206085 box36653_11_gram313_run8_eq (run_from_eq row36653Orientation.signs 8 9 0x4086806560845062605265406520642042868265608454a140516580548064506520 box36653_11_gram313_run16_eq (run_from_eq row36653Orientation.signs 8 1 0x408680656084506260526540652064204286 box36653_11_gram313_run24_eq (box36653_11_gram313_run32_eq))))

def box36653_11_gram313 : Tree 11 := .close 33 0x4086806560845062605265406520642042868265608454a1405165805480645065206084a15442514051548064506520608540515480652060856582408182508150
private theorem box36653_11_gram313_checked : box36653_11_gram313.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram307_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram313_run (by decide +kernel)

def box36653_11_gram307 : Tree 11 := .split 0 0x0 5 8 (-49660330265027) box36653_11_gram308 box36653_11_gram313
private theorem box36653_11_gram307_checked : box36653_11_gram307.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram306_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram307_run box36653_11_gram307_left_eq box36653_11_gram307_right_eq box36653_11_gram308_checked box36653_11_gram313_checked

private theorem box36653_11_gram314_run : box36653_11_gram306_right.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram306_right :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram306_right

private def box36653_11_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram306_right 0 0 5 8 (-49660330265027) false).map Grid.toRows)
private def box36653_11_gram314_left : Option (Grid 11) := box36653_11_gram314_leftRows.map Grid.ofRows
private theorem box36653_11_gram314_left_eq : splitChild? row36653Orientation.signs box36653_11_gram306_right 0 0 5 8 (-49660330265027) false = box36653_11_gram314_left := by decide +kernel

private def box36653_11_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram306_right 0 0 5 8 (-49660330265027) true).map Grid.toRows)
private def box36653_11_gram314_right : Option (Grid 11) := box36653_11_gram314_rightRows.map Grid.ofRows
private theorem box36653_11_gram314_right_eq : splitChild? row36653Orientation.signs box36653_11_gram306_right 0 0 5 8 (-49660330265027) true = box36653_11_gram314_right := by decide +kernel

private def box36653_11_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram314_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_11_gram315_run0 : Option (Grid 11) := box36653_11_gram315_run0Rows.map Grid.ofRows
private theorem box36653_11_gram315_run0_eq : (box36653_11_gram314_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_11_gram315_run0 := by decide +kernel

private theorem box36653_11_gram315_run : box36653_11_gram314_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_11_gram315_run0 :=
  box36653_11_gram315_run0_eq

private def box36653_11_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram315_run0 0 0 0 8 (74612961007904) false).map Grid.toRows)
private def box36653_11_gram315_left : Option (Grid 11) := box36653_11_gram315_leftRows.map Grid.ofRows
private theorem box36653_11_gram315_left_eq : splitChild? row36653Orientation.signs box36653_11_gram315_run0 0 0 0 8 (74612961007904) false = box36653_11_gram315_left := by decide +kernel

private def box36653_11_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram315_run0 0 0 0 8 (74612961007904) true).map Grid.toRows)
private def box36653_11_gram315_right : Option (Grid 11) := box36653_11_gram315_rightRows.map Grid.ofRows
private theorem box36653_11_gram315_right_eq : splitChild? row36653Orientation.signs box36653_11_gram315_run0 0 0 0 8 (74612961007904) true = box36653_11_gram315_right := by decide +kernel

private theorem box36653_11_gram316_run : box36653_11_gram315_left.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram315_left :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram315_left

private def box36653_11_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram315_left 0 0 0 5 (124518222493661) false).map Grid.toRows)
private def box36653_11_gram316_left : Option (Grid 11) := box36653_11_gram316_leftRows.map Grid.ofRows
private theorem box36653_11_gram316_left_eq : splitChild? row36653Orientation.signs box36653_11_gram315_left 0 0 0 5 (124518222493661) false = box36653_11_gram316_left := by decide +kernel

private def box36653_11_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram315_left 0 0 0 5 (124518222493661) true).map Grid.toRows)
private def box36653_11_gram316_right : Option (Grid 11) := box36653_11_gram316_rightRows.map Grid.ofRows
private theorem box36653_11_gram316_right_eq : splitChild? row36653Orientation.signs box36653_11_gram315_left 0 0 0 5 (124518222493661) true = box36653_11_gram316_right := by decide +kernel

private def box36653_11_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram316_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a083438040515480a085a05240515480a285408182508150))).map Grid.toRows)
private def box36653_11_gram317_run0 : Option (Grid 11) := box36653_11_gram317_run0Rows.map Grid.ofRows
private theorem box36653_11_gram317_run0_eq : (box36653_11_gram316_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a083438040515480a085a05240515480a285408182508150)) = box36653_11_gram317_run0 := by decide +kernel

private def box36653_11_gram317_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram317_run0.bind (run row36653Orientation.signs 7 0x80a5a083a340a083438040515480))).map Grid.toRows)
private def box36653_11_gram317_run8 : Option (Grid 11) := box36653_11_gram317_run8Rows.map Grid.ofRows
private theorem box36653_11_gram317_run8_eq : (box36653_11_gram317_run0.bind (run row36653Orientation.signs 7 0x80a5a083a340a083438040515480)) = box36653_11_gram317_run8 := by decide +kernel

private theorem box36653_11_gram317_run : box36653_11_gram316_left.bind (run row36653Orientation.signs 15 0x80a5a083a340a083438040515480a085a05240515480a285408182508150) = box36653_11_gram317_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x80a5a083a340a083438040515480a085a05240515480a285408182508150 box36653_11_gram317_run0_eq (box36653_11_gram317_run8_eq)

def box36653_11_gram317 : Tree 11 := .close 15 0x80a5a083a340a083438040515480a085a05240515480a285408182508150
private theorem box36653_11_gram317_checked : box36653_11_gram317.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram316_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram317_run (by decide +kernel)

private def box36653_11_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram316_right.bind (run row36653Orientation.signs 3 0xa052a2858250))).map Grid.toRows)
private def box36653_11_gram318_run0 : Option (Grid 11) := box36653_11_gram318_run0Rows.map Grid.ofRows
private theorem box36653_11_gram318_run0_eq : (box36653_11_gram316_right.bind (run row36653Orientation.signs 3 0xa052a2858250)) = box36653_11_gram318_run0 := by decide +kernel

private theorem box36653_11_gram318_run : box36653_11_gram316_right.bind (run row36653Orientation.signs 3 0xa052a2858250) = box36653_11_gram318_run0 :=
  box36653_11_gram318_run0_eq

private def box36653_11_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram318_run0 0 0 5 8 (-74612961007905) false).map Grid.toRows)
private def box36653_11_gram318_left : Option (Grid 11) := box36653_11_gram318_leftRows.map Grid.ofRows
private theorem box36653_11_gram318_left_eq : splitChild? row36653Orientation.signs box36653_11_gram318_run0 0 0 5 8 (-74612961007905) false = box36653_11_gram318_left := by decide +kernel

private def box36653_11_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram318_run0 0 0 5 8 (-74612961007905) true).map Grid.toRows)
private def box36653_11_gram318_right : Option (Grid 11) := box36653_11_gram318_rightRows.map Grid.ofRows
private theorem box36653_11_gram318_right_eq : splitChild? row36653Orientation.signs box36653_11_gram318_run0 0 0 5 8 (-74612961007905) true = box36653_11_gram318_right := by decide +kernel

private def box36653_11_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram318_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a08340515480a3804380a0834051548040515480a08540818150))).map Grid.toRows)
private def box36653_11_gram319_run0 : Option (Grid 11) := box36653_11_gram319_run0Rows.map Grid.ofRows
private theorem box36653_11_gram319_run0_eq : (box36653_11_gram318_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a08340515480a3804380a0834051548040515480a08540818150)) = box36653_11_gram319_run0 := by decide +kernel

private def box36653_11_gram319_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram319_run0.bind (run row36653Orientation.signs 8 0x80a5a083a340a08340515480a3804380))).map Grid.toRows)
private def box36653_11_gram319_run8 : Option (Grid 11) := box36653_11_gram319_run8Rows.map Grid.ofRows
private theorem box36653_11_gram319_run8_eq : (box36653_11_gram319_run0.bind (run row36653Orientation.signs 8 0x80a5a083a340a08340515480a3804380)) = box36653_11_gram319_run8 := by decide +kernel

private theorem box36653_11_gram319_run : box36653_11_gram318_left.bind (run row36653Orientation.signs 16 0x80a5a083a340a08340515480a3804380a0834051548040515480a08540818150) = box36653_11_gram319_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x80a5a083a340a08340515480a3804380a0834051548040515480a08540818150 box36653_11_gram319_run0_eq (box36653_11_gram319_run8_eq)

def box36653_11_gram319 : Tree 11 := .close 16 0x80a5a083a340a08340515480a3804380a0834051548040515480a08540818150
private theorem box36653_11_gram319_checked : box36653_11_gram319.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram318_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram319_run (by decide +kernel)

private def box36653_11_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram318_right.bind (run row36653Orientation.signs 8 0x80a5a083a340405154804380a08540515480))).map Grid.toRows)
private def box36653_11_gram320_run0 : Option (Grid 11) := box36653_11_gram320_run0Rows.map Grid.ofRows
private theorem box36653_11_gram320_run0_eq : (box36653_11_gram318_right.bind (run row36653Orientation.signs 8 0x80a5a083a340405154804380a08540515480)) = box36653_11_gram320_run0 := by decide +kernel

private def box36653_11_gram320_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram320_run0.bind (run row36653Orientation.signs 1 0x80a5))).map Grid.toRows)
private def box36653_11_gram320_run8 : Option (Grid 11) := box36653_11_gram320_run8Rows.map Grid.ofRows
private theorem box36653_11_gram320_run8_eq : (box36653_11_gram320_run0.bind (run row36653Orientation.signs 1 0x80a5)) = box36653_11_gram320_run8 := by decide +kernel

private theorem box36653_11_gram320_run : box36653_11_gram318_right.bind (run row36653Orientation.signs 9 0x80a5a083a340405154804380a08540515480) = box36653_11_gram320_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x80a5a083a340405154804380a08540515480 box36653_11_gram320_run0_eq (box36653_11_gram320_run8_eq)

def box36653_11_gram320 : Tree 11 := .close 9 0x80a5a083a340405154804380a08540515480
private theorem box36653_11_gram320_checked : box36653_11_gram320.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram318_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram320_run (by decide +kernel)

def box36653_11_gram318 : Tree 11 := .split 3 0xa052a2858250 5 8 (-74612961007905) box36653_11_gram319 box36653_11_gram320
private theorem box36653_11_gram318_checked : box36653_11_gram318.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram316_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram318_run box36653_11_gram318_left_eq box36653_11_gram318_right_eq box36653_11_gram319_checked box36653_11_gram320_checked

def box36653_11_gram316 : Tree 11 := .split 0 0x0 0 5 (124518222493661) box36653_11_gram317 box36653_11_gram318
private theorem box36653_11_gram316_checked : box36653_11_gram316.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram315_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram316_run box36653_11_gram316_left_eq box36653_11_gram316_right_eq box36653_11_gram317_checked box36653_11_gram318_checked

private def box36653_11_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram315_right.bind (run row36653Orientation.signs 2 0x31808150))).map Grid.toRows)
private def box36653_11_gram321_run0 : Option (Grid 11) := box36653_11_gram321_run0Rows.map Grid.ofRows
private theorem box36653_11_gram321_run0_eq : (box36653_11_gram315_right.bind (run row36653Orientation.signs 2 0x31808150)) = box36653_11_gram321_run0 := by decide +kernel

private theorem box36653_11_gram321_run : box36653_11_gram315_right.bind (run row36653Orientation.signs 2 0x31808150) = box36653_11_gram321_run0 :=
  box36653_11_gram321_run0_eq

private def box36653_11_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram321_run0 0 0 0 5 (124518222493661) false).map Grid.toRows)
private def box36653_11_gram321_left : Option (Grid 11) := box36653_11_gram321_leftRows.map Grid.ofRows
private theorem box36653_11_gram321_left_eq : splitChild? row36653Orientation.signs box36653_11_gram321_run0 0 0 0 5 (124518222493661) false = box36653_11_gram321_left := by decide +kernel

private def box36653_11_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram321_run0 0 0 0 5 (124518222493661) true).map Grid.toRows)
private def box36653_11_gram321_right : Option (Grid 11) := box36653_11_gram321_rightRows.map Grid.ofRows
private theorem box36653_11_gram321_right_eq : splitChild? row36653Orientation.signs box36653_11_gram321_run0 0 0 0 5 (124518222493661) true = box36653_11_gram321_right := by decide +kernel

private def box36653_11_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram321_left.bind (run row36653Orientation.signs 1 0x5310))).map Grid.toRows)
private def box36653_11_gram322_run0 : Option (Grid 11) := box36653_11_gram322_run0Rows.map Grid.ofRows
private theorem box36653_11_gram322_run0_eq : (box36653_11_gram321_left.bind (run row36653Orientation.signs 1 0x5310)) = box36653_11_gram322_run0 := by decide +kernel

private theorem box36653_11_gram322_run : box36653_11_gram321_left.bind (run row36653Orientation.signs 1 0x5310) = box36653_11_gram322_run0 :=
  box36653_11_gram322_run0_eq

private def box36653_11_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram322_run0 0 0 5 8 (-74612961007905) false).map Grid.toRows)
private def box36653_11_gram322_left : Option (Grid 11) := box36653_11_gram322_leftRows.map Grid.ofRows
private theorem box36653_11_gram322_left_eq : splitChild? row36653Orientation.signs box36653_11_gram322_run0 0 0 5 8 (-74612961007905) false = box36653_11_gram322_left := by decide +kernel

private def box36653_11_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram322_run0 0 0 5 8 (-74612961007905) true).map Grid.toRows)
private def box36653_11_gram322_right : Option (Grid 11) := box36653_11_gram322_rightRows.map Grid.ofRows
private theorem box36653_11_gram322_right_eq : splitChild? row36653Orientation.signs box36653_11_gram322_run0 0 0 5 8 (-74612961007905) true = box36653_11_gram322_right := by decide +kernel

private def box36653_11_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram322_left.bind (run row36653Orientation.signs 7 0xa083a350a085a052a28553808250))).map Grid.toRows)
private def box36653_11_gram323_run0 : Option (Grid 11) := box36653_11_gram323_run0Rows.map Grid.ofRows
private theorem box36653_11_gram323_run0_eq : (box36653_11_gram322_left.bind (run row36653Orientation.signs 7 0xa083a350a085a052a28553808250)) = box36653_11_gram323_run0 := by decide +kernel

private theorem box36653_11_gram323_run : box36653_11_gram322_left.bind (run row36653Orientation.signs 7 0xa083a350a085a052a28553808250) = box36653_11_gram323_run0 :=
  box36653_11_gram323_run0_eq

def box36653_11_gram323 : Tree 11 := .close 7 0xa083a350a085a052a28553808250
private theorem box36653_11_gram323_checked : box36653_11_gram323.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram322_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram323_run (by decide +kernel)

private def box36653_11_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram322_right.bind (run row36653Orientation.signs 5 0x8053853053a8a3855380))).map Grid.toRows)
private def box36653_11_gram324_run0 : Option (Grid 11) := box36653_11_gram324_run0Rows.map Grid.ofRows
private theorem box36653_11_gram324_run0_eq : (box36653_11_gram322_right.bind (run row36653Orientation.signs 5 0x8053853053a8a3855380)) = box36653_11_gram324_run0 := by decide +kernel

private theorem box36653_11_gram324_run : box36653_11_gram322_right.bind (run row36653Orientation.signs 5 0x8053853053a8a3855380) = box36653_11_gram324_run0 :=
  box36653_11_gram324_run0_eq

def box36653_11_gram324 : Tree 11 := .close 5 0x8053853053a8a3855380
private theorem box36653_11_gram324_checked : box36653_11_gram324.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram322_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram324_run (by decide +kernel)

def box36653_11_gram322 : Tree 11 := .split 1 0x5310 5 8 (-74612961007905) box36653_11_gram323 box36653_11_gram324
private theorem box36653_11_gram322_checked : box36653_11_gram322.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram321_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram322_run box36653_11_gram322_left_eq box36653_11_gram322_right_eq box36653_11_gram323_checked box36653_11_gram324_checked

private def box36653_11_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram321_right.bind (run row36653Orientation.signs 4 0x5310405131808150))).map Grid.toRows)
private def box36653_11_gram325_run0 : Option (Grid 11) := box36653_11_gram325_run0Rows.map Grid.ofRows
private theorem box36653_11_gram325_run0_eq : (box36653_11_gram321_right.bind (run row36653Orientation.signs 4 0x5310405131808150)) = box36653_11_gram325_run0 := by decide +kernel

private theorem box36653_11_gram325_run : box36653_11_gram321_right.bind (run row36653Orientation.signs 4 0x5310405131808150) = box36653_11_gram325_run0 :=
  box36653_11_gram325_run0_eq

private def box36653_11_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram325_run0 0 0 5 8 (-74612961007905) false).map Grid.toRows)
private def box36653_11_gram325_left : Option (Grid 11) := box36653_11_gram325_leftRows.map Grid.ofRows
private theorem box36653_11_gram325_left_eq : splitChild? row36653Orientation.signs box36653_11_gram325_run0 0 0 5 8 (-74612961007905) false = box36653_11_gram325_left := by decide +kernel

private def box36653_11_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram325_run0 0 0 5 8 (-74612961007905) true).map Grid.toRows)
private def box36653_11_gram325_right : Option (Grid 11) := box36653_11_gram325_rightRows.map Grid.ofRows
private theorem box36653_11_gram325_right_eq : splitChild? row36653Orientation.signs box36653_11_gram325_run0 0 0 5 8 (-74612961007905) true = box36653_11_gram325_right := by decide +kernel

private def box36653_11_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram325_left.bind (run row36653Orientation.signs 6 0xa350a085a052a28553808250))).map Grid.toRows)
private def box36653_11_gram326_run0 : Option (Grid 11) := box36653_11_gram326_run0Rows.map Grid.ofRows
private theorem box36653_11_gram326_run0_eq : (box36653_11_gram325_left.bind (run row36653Orientation.signs 6 0xa350a085a052a28553808250)) = box36653_11_gram326_run0 := by decide +kernel

private theorem box36653_11_gram326_run : box36653_11_gram325_left.bind (run row36653Orientation.signs 6 0xa350a085a052a28553808250) = box36653_11_gram326_run0 :=
  box36653_11_gram326_run0_eq

private def box36653_11_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram326_run0 0 0 0 8 (87089276379343) false).map Grid.toRows)
private def box36653_11_gram326_left : Option (Grid 11) := box36653_11_gram326_leftRows.map Grid.ofRows
private theorem box36653_11_gram326_left_eq : splitChild? row36653Orientation.signs box36653_11_gram326_run0 0 0 0 8 (87089276379343) false = box36653_11_gram326_left := by decide +kernel

private def box36653_11_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram326_run0 0 0 0 8 (87089276379343) true).map Grid.toRows)
private def box36653_11_gram326_right : Option (Grid 11) := box36653_11_gram326_rightRows.map Grid.ofRows
private theorem box36653_11_gram326_right_eq : splitChild? row36653Orientation.signs box36653_11_gram326_run0 0 0 0 8 (87089276379343) true = box36653_11_gram326_right := by decide +kernel

private def box36653_11_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram326_left.bind (run row36653Orientation.signs 6 0xa083a340a083408143808150))).map Grid.toRows)
private def box36653_11_gram327_run0 : Option (Grid 11) := box36653_11_gram327_run0Rows.map Grid.ofRows
private theorem box36653_11_gram327_run0_eq : (box36653_11_gram326_left.bind (run row36653Orientation.signs 6 0xa083a340a083408143808150)) = box36653_11_gram327_run0 := by decide +kernel

private theorem box36653_11_gram327_run : box36653_11_gram326_left.bind (run row36653Orientation.signs 6 0xa083a340a083408143808150) = box36653_11_gram327_run0 :=
  box36653_11_gram327_run0_eq

def box36653_11_gram327 : Tree 11 := .close 6 0xa083a340a083408143808150
private theorem box36653_11_gram327_checked : box36653_11_gram327.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram326_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram327_run (by decide +kernel)

private def box36653_11_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram326_right.bind (run row36653Orientation.signs 5 0xa083a340a085a0834380))).map Grid.toRows)
private def box36653_11_gram328_run0 : Option (Grid 11) := box36653_11_gram328_run0Rows.map Grid.ofRows
private theorem box36653_11_gram328_run0_eq : (box36653_11_gram326_right.bind (run row36653Orientation.signs 5 0xa083a340a085a0834380)) = box36653_11_gram328_run0 := by decide +kernel

private theorem box36653_11_gram328_run : box36653_11_gram326_right.bind (run row36653Orientation.signs 5 0xa083a340a085a0834380) = box36653_11_gram328_run0 :=
  box36653_11_gram328_run0_eq

def box36653_11_gram328 : Tree 11 := .close 5 0xa083a340a085a0834380
private theorem box36653_11_gram328_checked : box36653_11_gram328.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram326_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram328_run (by decide +kernel)

def box36653_11_gram326 : Tree 11 := .split 6 0xa350a085a052a28553808250 0 8 (87089276379343) box36653_11_gram327 box36653_11_gram328
private theorem box36653_11_gram326_checked : box36653_11_gram326.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram325_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram326_run box36653_11_gram326_left_eq box36653_11_gram326_right_eq box36653_11_gram327_checked box36653_11_gram328_checked

private def box36653_11_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram325_right.bind (run row36653Orientation.signs 8 0x80a3a083a380a340a085a083a0524380a285405154808250))).map Grid.toRows)
private def box36653_11_gram329_run0 : Option (Grid 11) := box36653_11_gram329_run0Rows.map Grid.ofRows
private theorem box36653_11_gram329_run0_eq : (box36653_11_gram325_right.bind (run row36653Orientation.signs 8 0x80a3a083a380a340a085a083a0524380a285405154808250)) = box36653_11_gram329_run0 := by decide +kernel

private def box36653_11_gram329_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram329_run0.bind (run row36653Orientation.signs 4 0x80a3a083a380a340))).map Grid.toRows)
private def box36653_11_gram329_run8 : Option (Grid 11) := box36653_11_gram329_run8Rows.map Grid.ofRows
private theorem box36653_11_gram329_run8_eq : (box36653_11_gram329_run0.bind (run row36653Orientation.signs 4 0x80a3a083a380a340)) = box36653_11_gram329_run8 := by decide +kernel

private theorem box36653_11_gram329_run : box36653_11_gram325_right.bind (run row36653Orientation.signs 12 0x80a3a083a380a340a085a083a0524380a285405154808250) = box36653_11_gram329_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x80a3a083a380a340a085a083a0524380a285405154808250 box36653_11_gram329_run0_eq (box36653_11_gram329_run8_eq)

def box36653_11_gram329 : Tree 11 := .close 12 0x80a3a083a380a340a085a083a0524380a285405154808250
private theorem box36653_11_gram329_checked : box36653_11_gram329.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram325_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram329_run (by decide +kernel)

def box36653_11_gram325 : Tree 11 := .split 4 0x5310405131808150 5 8 (-74612961007905) box36653_11_gram326 box36653_11_gram329
private theorem box36653_11_gram325_checked : box36653_11_gram325.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram321_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram325_run box36653_11_gram325_left_eq box36653_11_gram325_right_eq box36653_11_gram326_checked box36653_11_gram329_checked

def box36653_11_gram321 : Tree 11 := .split 2 0x31808150 0 5 (124518222493661) box36653_11_gram322 box36653_11_gram325
private theorem box36653_11_gram321_checked : box36653_11_gram321.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram315_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram321_run box36653_11_gram321_left_eq box36653_11_gram321_right_eq box36653_11_gram322_checked box36653_11_gram325_checked

def box36653_11_gram315 : Tree 11 := .split 1 0x53a8 0 8 (74612961007904) box36653_11_gram316 box36653_11_gram321
private theorem box36653_11_gram315_checked : box36653_11_gram315.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram314_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram315_run box36653_11_gram315_left_eq box36653_11_gram315_right_eq box36653_11_gram316_checked box36653_11_gram321_checked

private theorem box36653_11_gram330_run : box36653_11_gram314_right.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram314_right :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram314_right

private def box36653_11_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram314_right 0 0 0 8 (74612961007904) false).map Grid.toRows)
private def box36653_11_gram330_left : Option (Grid 11) := box36653_11_gram330_leftRows.map Grid.ofRows
private theorem box36653_11_gram330_left_eq : splitChild? row36653Orientation.signs box36653_11_gram314_right 0 0 0 8 (74612961007904) false = box36653_11_gram330_left := by decide +kernel

private def box36653_11_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram314_right 0 0 0 8 (74612961007904) true).map Grid.toRows)
private def box36653_11_gram330_right : Option (Grid 11) := box36653_11_gram330_rightRows.map Grid.ofRows
private theorem box36653_11_gram330_right_eq : splitChild? row36653Orientation.signs box36653_11_gram314_right 0 0 0 8 (74612961007904) true = box36653_11_gram330_right := by decide +kernel

private def box36653_11_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram330_left.bind (run row36653Orientation.signs 8 0x42512150542021a5a1544263504254a14051a480a24032405420a1544263a0526432a240324042866483a08343804250a340a052405154804380a28540854251405154808250))).map Grid.toRows)
private def box36653_11_gram331_run0 : Option (Grid 11) := box36653_11_gram331_run0Rows.map Grid.ofRows
private theorem box36653_11_gram331_run0_eq : (box36653_11_gram330_left.bind (run row36653Orientation.signs 8 0x42512150542021a5a1544263504254a14051a480a24032405420a1544263a0526432a240324042866483a08343804250a340a052405154804380a28540854251405154808250)) = box36653_11_gram331_run0 := by decide +kernel

private def box36653_11_gram331_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram331_run0.bind (run row36653Orientation.signs 8 0x42512150542021a5a1544263504254a14051a480a24032405420a1544263a0526432a240324042866483a08343804250a340a0524051))).map Grid.toRows)
private def box36653_11_gram331_run8 : Option (Grid 11) := box36653_11_gram331_run8Rows.map Grid.ofRows
private theorem box36653_11_gram331_run8_eq : (box36653_11_gram331_run0.bind (run row36653Orientation.signs 8 0x42512150542021a5a1544263504254a14051a480a24032405420a1544263a0526432a240324042866483a08343804250a340a0524051)) = box36653_11_gram331_run8 := by decide +kernel

private def box36653_11_gram331_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram331_run8.bind (run row36653Orientation.signs 8 0x42512150542021a5a1544263504254a14051a480a24032405420a1544263a0526432a2403240))).map Grid.toRows)
private def box36653_11_gram331_run16 : Option (Grid 11) := box36653_11_gram331_run16Rows.map Grid.ofRows
private theorem box36653_11_gram331_run16_eq : (box36653_11_gram331_run8.bind (run row36653Orientation.signs 8 0x42512150542021a5a1544263504254a14051a480a24032405420a1544263a0526432a2403240)) = box36653_11_gram331_run16 := by decide +kernel

private def box36653_11_gram331_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram331_run16.bind (run row36653Orientation.signs 8 0x42512150542021a5a1544263504254a14051a480a240))).map Grid.toRows)
private def box36653_11_gram331_run24 : Option (Grid 11) := box36653_11_gram331_run24Rows.map Grid.ofRows
private theorem box36653_11_gram331_run24_eq : (box36653_11_gram331_run16.bind (run row36653Orientation.signs 8 0x42512150542021a5a1544263504254a14051a480a240)) = box36653_11_gram331_run24 := by decide +kernel

private def box36653_11_gram331_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram331_run24.bind (run row36653Orientation.signs 3 0x425121505420))).map Grid.toRows)
private def box36653_11_gram331_run32 : Option (Grid 11) := box36653_11_gram331_run32Rows.map Grid.ofRows
private theorem box36653_11_gram331_run32_eq : (box36653_11_gram331_run24.bind (run row36653Orientation.signs 3 0x425121505420)) = box36653_11_gram331_run32 := by decide +kernel

private theorem box36653_11_gram331_run : box36653_11_gram330_left.bind (run row36653Orientation.signs 35 0x42512150542021a5a1544263504254a14051a480a24032405420a1544263a0526432a240324042866483a08343804250a340a052405154804380a28540854251405154808250) = box36653_11_gram331_run32 :=
  run_from_eq row36653Orientation.signs 8 27 0x42512150542021a5a1544263504254a14051a480a24032405420a1544263a0526432a240324042866483a08343804250a340a052405154804380a28540854251405154808250 box36653_11_gram331_run0_eq (run_from_eq row36653Orientation.signs 8 19 0x42512150542021a5a1544263504254a14051a480a24032405420a1544263a0526432a240324042866483a08343804250a340a0524051 box36653_11_gram331_run8_eq (run_from_eq row36653Orientation.signs 8 11 0x42512150542021a5a1544263504254a14051a480a24032405420a1544263a0526432a2403240 box36653_11_gram331_run16_eq (run_from_eq row36653Orientation.signs 8 3 0x42512150542021a5a1544263504254a14051a480a240 box36653_11_gram331_run24_eq (box36653_11_gram331_run32_eq))))

def box36653_11_gram331 : Tree 11 := .close 35 0x42512150542021a5a1544263504254a14051a480a24032405420a1544263a0526432a240324042866483a08343804250a340a052405154804380a28540854251405154808250
private theorem box36653_11_gram331_checked : box36653_11_gram331.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram330_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram331_run (by decide +kernel)

private def box36653_11_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram330_right.bind (run row36653Orientation.signs 8 0x50424051542042633240426364a0324042864251405164a054a04380405154a0a083a643a340a052405154804380a285a083405154808250))).map Grid.toRows)
private def box36653_11_gram332_run0 : Option (Grid 11) := box36653_11_gram332_run0Rows.map Grid.ofRows
private theorem box36653_11_gram332_run0_eq : (box36653_11_gram330_right.bind (run row36653Orientation.signs 8 0x50424051542042633240426364a0324042864251405164a054a04380405154a0a083a643a340a052405154804380a285a083405154808250)) = box36653_11_gram332_run0 := by decide +kernel

private def box36653_11_gram332_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram332_run0.bind (run row36653Orientation.signs 8 0x50424051542042633240426364a0324042864251405164a054a04380405154a0a083a643a340a052))).map Grid.toRows)
private def box36653_11_gram332_run8 : Option (Grid 11) := box36653_11_gram332_run8Rows.map Grid.ofRows
private theorem box36653_11_gram332_run8_eq : (box36653_11_gram332_run0.bind (run row36653Orientation.signs 8 0x50424051542042633240426364a0324042864251405164a054a04380405154a0a083a643a340a052)) = box36653_11_gram332_run8 := by decide +kernel

private def box36653_11_gram332_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram332_run8.bind (run row36653Orientation.signs 8 0x50424051542042633240426364a0324042864251405164a0))).map Grid.toRows)
private def box36653_11_gram332_run16 : Option (Grid 11) := box36653_11_gram332_run16Rows.map Grid.ofRows
private theorem box36653_11_gram332_run16_eq : (box36653_11_gram332_run8.bind (run row36653Orientation.signs 8 0x50424051542042633240426364a0324042864251405164a0)) = box36653_11_gram332_run16 := by decide +kernel

private def box36653_11_gram332_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram332_run16.bind (run row36653Orientation.signs 4 0x5042405154204263))).map Grid.toRows)
private def box36653_11_gram332_run24 : Option (Grid 11) := box36653_11_gram332_run24Rows.map Grid.ofRows
private theorem box36653_11_gram332_run24_eq : (box36653_11_gram332_run16.bind (run row36653Orientation.signs 4 0x5042405154204263)) = box36653_11_gram332_run24 := by decide +kernel

private theorem box36653_11_gram332_run : box36653_11_gram330_right.bind (run row36653Orientation.signs 28 0x50424051542042633240426364a0324042864251405164a054a04380405154a0a083a643a340a052405154804380a285a083405154808250) = box36653_11_gram332_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x50424051542042633240426364a0324042864251405164a054a04380405154a0a083a643a340a052405154804380a285a083405154808250 box36653_11_gram332_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x50424051542042633240426364a0324042864251405164a054a04380405154a0a083a643a340a052 box36653_11_gram332_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x50424051542042633240426364a0324042864251405164a0 box36653_11_gram332_run16_eq (box36653_11_gram332_run24_eq)))

def box36653_11_gram332 : Tree 11 := .close 28 0x50424051542042633240426364a0324042864251405164a054a04380405154a0a083a643a340a052405154804380a285a083405154808250
private theorem box36653_11_gram332_checked : box36653_11_gram332.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram330_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram332_run (by decide +kernel)

def box36653_11_gram330 : Tree 11 := .split 0 0x0 0 8 (74612961007904) box36653_11_gram331 box36653_11_gram332
private theorem box36653_11_gram330_checked : box36653_11_gram330.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram314_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram330_run box36653_11_gram330_left_eq box36653_11_gram330_right_eq box36653_11_gram331_checked box36653_11_gram332_checked

def box36653_11_gram314 : Tree 11 := .split 0 0x0 5 8 (-49660330265027) box36653_11_gram315 box36653_11_gram330
private theorem box36653_11_gram314_checked : box36653_11_gram314.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram306_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram314_run box36653_11_gram314_left_eq box36653_11_gram314_right_eq box36653_11_gram315_checked box36653_11_gram330_checked

def box36653_11_gram306 : Tree 11 := .split 1 0x2150 0 8 (49660330265026) box36653_11_gram307 box36653_11_gram314
theorem box36653_11_gram306_checked : box36653_11_gram306.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram305_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram306_run box36653_11_gram306_left_eq box36653_11_gram306_right_eq box36653_11_gram307_checked box36653_11_gram314_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
