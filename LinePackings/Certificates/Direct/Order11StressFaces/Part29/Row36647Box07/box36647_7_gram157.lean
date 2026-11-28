module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds

/-! # Gram checks for row 36647 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_7_gram157_run : box36647_7_gram127_right.bind (run row36647Orientation.signs 0 0x0) = box36647_7_gram127_right :=
  run_from_zero row36647Orientation.signs 0 box36647_7_gram127_right

private def box36647_7_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram127_right 0 0 4 6 (-172313925735363) false).map Grid.toRows)
private def box36647_7_gram157_left : Option (Grid 11) := box36647_7_gram157_leftRows.map Grid.ofRows
private theorem box36647_7_gram157_left_eq : splitChild? row36647Orientation.signs box36647_7_gram127_right 0 0 4 6 (-172313925735363) false = box36647_7_gram157_left := by decide +kernel

private def box36647_7_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram127_right 0 0 4 6 (-172313925735363) true).map Grid.toRows)
private def box36647_7_gram157_right : Option (Grid 11) := box36647_7_gram157_rightRows.map Grid.ofRows
private theorem box36647_7_gram157_right_eq : splitChild? row36647Orientation.signs box36647_7_gram127_right 0 0 4 6 (-172313925735363) true = box36647_7_gram157_right := by decide +kernel

private def box36647_7_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram157_left.bind (run row36647Orientation.signs 3 0x9864a4968694))).map Grid.toRows)
private def box36647_7_gram158_run0 : Option (Grid 11) := box36647_7_gram158_run0Rows.map Grid.ofRows
private theorem box36647_7_gram158_run0_eq : (box36647_7_gram157_left.bind (run row36647Orientation.signs 3 0x9864a4968694)) = box36647_7_gram158_run0 := by decide +kernel

private theorem box36647_7_gram158_run : box36647_7_gram157_left.bind (run row36647Orientation.signs 3 0x9864a4968694) = box36647_7_gram158_run0 :=
  box36647_7_gram158_run0_eq

private def box36647_7_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram158_run0 0 0 5 6 (121628468289456) false).map Grid.toRows)
private def box36647_7_gram158_left : Option (Grid 11) := box36647_7_gram158_leftRows.map Grid.ofRows
private theorem box36647_7_gram158_left_eq : splitChild? row36647Orientation.signs box36647_7_gram158_run0 0 0 5 6 (121628468289456) false = box36647_7_gram158_left := by decide +kernel

private def box36647_7_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram158_run0 0 0 5 6 (121628468289456) true).map Grid.toRows)
private def box36647_7_gram158_right : Option (Grid 11) := box36647_7_gram158_rightRows.map Grid.ofRows
private theorem box36647_7_gram158_right_eq : splitChild? row36647Orientation.signs box36647_7_gram158_run0 0 0 5 6 (121628468289456) true = box36647_7_gram158_right := by decide +kernel

private def box36647_7_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram158_left.bind (run row36647Orientation.signs 8 0x2165615221a66194915442a6a465a2659564))).map Grid.toRows)
private def box36647_7_gram159_run0 : Option (Grid 11) := box36647_7_gram159_run0Rows.map Grid.ofRows
private theorem box36647_7_gram159_run0_eq : (box36647_7_gram158_left.bind (run row36647Orientation.signs 8 0x2165615221a66194915442a6a465a2659564)) = box36647_7_gram159_run0 := by decide +kernel

private def box36647_7_gram159_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram159_run0.bind (run row36647Orientation.signs 1 0x2165))).map Grid.toRows)
private def box36647_7_gram159_run8 : Option (Grid 11) := box36647_7_gram159_run8Rows.map Grid.ofRows
private theorem box36647_7_gram159_run8_eq : (box36647_7_gram159_run0.bind (run row36647Orientation.signs 1 0x2165)) = box36647_7_gram159_run8 := by decide +kernel

private theorem box36647_7_gram159_run : box36647_7_gram158_left.bind (run row36647Orientation.signs 9 0x2165615221a66194915442a6a465a2659564) = box36647_7_gram159_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x2165615221a66194915442a6a465a2659564 box36647_7_gram159_run0_eq (box36647_7_gram159_run8_eq)

private def box36647_7_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram159_run8 0 0 4 5 (32928917759122) false).map Grid.toRows)
private def box36647_7_gram159_left : Option (Grid 11) := box36647_7_gram159_leftRows.map Grid.ofRows
private theorem box36647_7_gram159_left_eq : splitChild? row36647Orientation.signs box36647_7_gram159_run8 0 0 4 5 (32928917759122) false = box36647_7_gram159_left := by decide +kernel

private def box36647_7_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram159_run8 0 0 4 5 (32928917759122) true).map Grid.toRows)
private def box36647_7_gram159_right : Option (Grid 11) := box36647_7_gram159_rightRows.map Grid.ofRows
private theorem box36647_7_gram159_right_eq : splitChild? row36647Orientation.signs box36647_7_gram159_run8 0 0 4 5 (32928917759122) true = box36647_7_gram159_right := by decide +kernel

private def box36647_7_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram159_left.bind (run row36647Orientation.signs 8 0x85a6865485a68654321085a68654405150213120321085a686a491542154312043a842a6a46521544251))).map Grid.toRows)
private def box36647_7_gram160_run0 : Option (Grid 11) := box36647_7_gram160_run0Rows.map Grid.ofRows
private theorem box36647_7_gram160_run0_eq : (box36647_7_gram159_left.bind (run row36647Orientation.signs 8 0x85a6865485a68654321085a68654405150213120321085a686a491542154312043a842a6a46521544251)) = box36647_7_gram160_run0 := by decide +kernel

private def box36647_7_gram160_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram160_run0.bind (run row36647Orientation.signs 8 0x85a6865485a68654321085a68654405150213120321085a686a4))).map Grid.toRows)
private def box36647_7_gram160_run8 : Option (Grid 11) := box36647_7_gram160_run8Rows.map Grid.ofRows
private theorem box36647_7_gram160_run8_eq : (box36647_7_gram160_run0.bind (run row36647Orientation.signs 8 0x85a6865485a68654321085a68654405150213120321085a686a4)) = box36647_7_gram160_run8 := by decide +kernel

private def box36647_7_gram160_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram160_run8.bind (run row36647Orientation.signs 5 0x85a6865485a686543210))).map Grid.toRows)
private def box36647_7_gram160_run16 : Option (Grid 11) := box36647_7_gram160_run16Rows.map Grid.ofRows
private theorem box36647_7_gram160_run16_eq : (box36647_7_gram160_run8.bind (run row36647Orientation.signs 5 0x85a6865485a686543210)) = box36647_7_gram160_run16 := by decide +kernel

private theorem box36647_7_gram160_run : box36647_7_gram159_left.bind (run row36647Orientation.signs 21 0x85a6865485a68654321085a68654405150213120321085a686a491542154312043a842a6a46521544251) = box36647_7_gram160_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x85a6865485a68654321085a68654405150213120321085a686a491542154312043a842a6a46521544251 box36647_7_gram160_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x85a6865485a68654321085a68654405150213120321085a686a4 box36647_7_gram160_run8_eq (box36647_7_gram160_run16_eq))

private def box36647_7_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram160_run16 0 0 4 6 (-184985290096839) false).map Grid.toRows)
private def box36647_7_gram160_left : Option (Grid 11) := box36647_7_gram160_leftRows.map Grid.ofRows
private theorem box36647_7_gram160_left_eq : splitChild? row36647Orientation.signs box36647_7_gram160_run16 0 0 4 6 (-184985290096839) false = box36647_7_gram160_left := by decide +kernel

private def box36647_7_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram160_run16 0 0 4 6 (-184985290096839) true).map Grid.toRows)
private def box36647_7_gram160_right : Option (Grid 11) := box36647_7_gram160_rightRows.map Grid.ofRows
private theorem box36647_7_gram160_right_eq : splitChild? row36647Orientation.signs box36647_7_gram160_run16 0 0 4 6 (-184985290096839) true = box36647_7_gram160_right := by decide +kernel

private def box36647_7_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram160_left.bind (run row36647Orientation.signs 8 0x5430539740859354438250424081954180418210539785a682a642a6a4869184865481548054938240515021821085a682a681949864856486549254915421548054804185a642a681a6a4658694956486546154))).map Grid.toRows)
private def box36647_7_gram161_run0 : Option (Grid 11) := box36647_7_gram161_run0Rows.map Grid.ofRows
private theorem box36647_7_gram161_run0_eq : (box36647_7_gram160_left.bind (run row36647Orientation.signs 8 0x5430539740859354438250424081954180418210539785a682a642a6a4869184865481548054938240515021821085a682a681949864856486549254915421548054804185a642a681a6a4658694956486546154)) = box36647_7_gram161_run0 := by decide +kernel

private def box36647_7_gram161_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram161_run0.bind (run row36647Orientation.signs 8 0x5430539740859354438250424081954180418210539785a682a642a6a4869184865481548054938240515021821085a682a6819498648564865492549154215480548041))).map Grid.toRows)
private def box36647_7_gram161_run8 : Option (Grid 11) := box36647_7_gram161_run8Rows.map Grid.ofRows
private theorem box36647_7_gram161_run8_eq : (box36647_7_gram161_run0.bind (run row36647Orientation.signs 8 0x5430539740859354438250424081954180418210539785a682a642a6a4869184865481548054938240515021821085a682a6819498648564865492549154215480548041)) = box36647_7_gram161_run8 := by decide +kernel

private def box36647_7_gram161_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram161_run8.bind (run row36647Orientation.signs 8 0x5430539740859354438250424081954180418210539785a682a642a6a4869184865481548054938240515021821085a682a68194))).map Grid.toRows)
private def box36647_7_gram161_run16 : Option (Grid 11) := box36647_7_gram161_run16Rows.map Grid.ofRows
private theorem box36647_7_gram161_run16_eq : (box36647_7_gram161_run8.bind (run row36647Orientation.signs 8 0x5430539740859354438250424081954180418210539785a682a642a6a4869184865481548054938240515021821085a682a68194)) = box36647_7_gram161_run16 := by decide +kernel

private def box36647_7_gram161_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram161_run16.bind (run row36647Orientation.signs 8 0x5430539740859354438250424081954180418210539785a682a642a6a486918486548154))).map Grid.toRows)
private def box36647_7_gram161_run24 : Option (Grid 11) := box36647_7_gram161_run24Rows.map Grid.ofRows
private theorem box36647_7_gram161_run24_eq : (box36647_7_gram161_run16.bind (run row36647Orientation.signs 8 0x5430539740859354438250424081954180418210539785a682a642a6a486918486548154)) = box36647_7_gram161_run24 := by decide +kernel

private def box36647_7_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram161_run24.bind (run row36647Orientation.signs 8 0x5430539740859354438250424081954180418210))).map Grid.toRows)
private def box36647_7_gram161_run32 : Option (Grid 11) := box36647_7_gram161_run32Rows.map Grid.ofRows
private theorem box36647_7_gram161_run32_eq : (box36647_7_gram161_run24.bind (run row36647Orientation.signs 8 0x5430539740859354438250424081954180418210)) = box36647_7_gram161_run32 := by decide +kernel

private def box36647_7_gram161_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram161_run32.bind (run row36647Orientation.signs 2 0x54305397))).map Grid.toRows)
private def box36647_7_gram161_run40 : Option (Grid 11) := box36647_7_gram161_run40Rows.map Grid.ofRows
private theorem box36647_7_gram161_run40_eq : (box36647_7_gram161_run32.bind (run row36647Orientation.signs 2 0x54305397)) = box36647_7_gram161_run40 := by decide +kernel

private theorem box36647_7_gram161_run : box36647_7_gram160_left.bind (run row36647Orientation.signs 42 0x5430539740859354438250424081954180418210539785a682a642a6a4869184865481548054938240515021821085a682a681949864856486549254915421548054804185a642a681a6a4658694956486546154) = box36647_7_gram161_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x5430539740859354438250424081954180418210539785a682a642a6a4869184865481548054938240515021821085a682a681949864856486549254915421548054804185a642a681a6a4658694956486546154 box36647_7_gram161_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x5430539740859354438250424081954180418210539785a682a642a6a4869184865481548054938240515021821085a682a6819498648564865492549154215480548041 box36647_7_gram161_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x5430539740859354438250424081954180418210539785a682a642a6a4869184865481548054938240515021821085a682a68194 box36647_7_gram161_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x5430539740859354438250424081954180418210539785a682a642a6a486918486548154 box36647_7_gram161_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x5430539740859354438250424081954180418210 box36647_7_gram161_run32_eq (box36647_7_gram161_run40_eq)))))

def box36647_7_gram161 : Tree 11 := .close 42 0x5430539740859354438250424081954180418210539785a682a642a6a4869184865481548054938240515021821085a682a681949864856486549254915421548054804185a642a681a6a4658694956486546154
private theorem box36647_7_gram161_checked : box36647_7_gram161.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram160_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram161_run (by decide +kernel)

private def box36647_7_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram160_right.bind (run row36647Orientation.signs 8 0x321031843274725481547492438243728542821092547254804185a682a642a681a67495a16581949564916486546154))).map Grid.toRows)
private def box36647_7_gram162_run0 : Option (Grid 11) := box36647_7_gram162_run0Rows.map Grid.ofRows
private theorem box36647_7_gram162_run0_eq : (box36647_7_gram160_right.bind (run row36647Orientation.signs 8 0x321031843274725481547492438243728542821092547254804185a682a642a681a67495a16581949564916486546154)) = box36647_7_gram162_run0 := by decide +kernel

private def box36647_7_gram162_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram162_run0.bind (run row36647Orientation.signs 8 0x321031843274725481547492438243728542821092547254804185a682a642a6))).map Grid.toRows)
private def box36647_7_gram162_run8 : Option (Grid 11) := box36647_7_gram162_run8Rows.map Grid.ofRows
private theorem box36647_7_gram162_run8_eq : (box36647_7_gram162_run0.bind (run row36647Orientation.signs 8 0x321031843274725481547492438243728542821092547254804185a682a642a6)) = box36647_7_gram162_run8 := by decide +kernel

private def box36647_7_gram162_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram162_run8.bind (run row36647Orientation.signs 8 0x32103184327472548154749243824372))).map Grid.toRows)
private def box36647_7_gram162_run16 : Option (Grid 11) := box36647_7_gram162_run16Rows.map Grid.ofRows
private theorem box36647_7_gram162_run16_eq : (box36647_7_gram162_run8.bind (run row36647Orientation.signs 8 0x32103184327472548154749243824372)) = box36647_7_gram162_run16 := by decide +kernel

private theorem box36647_7_gram162_run : box36647_7_gram160_right.bind (run row36647Orientation.signs 24 0x321031843274725481547492438243728542821092547254804185a682a642a681a67495a16581949564916486546154) = box36647_7_gram162_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x321031843274725481547492438243728542821092547254804185a682a642a681a67495a16581949564916486546154 box36647_7_gram162_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x321031843274725481547492438243728542821092547254804185a682a642a6 box36647_7_gram162_run8_eq (box36647_7_gram162_run16_eq))

def box36647_7_gram162 : Tree 11 := .close 24 0x321031843274725481547492438243728542821092547254804185a682a642a681a67495a16581949564916486546154
private theorem box36647_7_gram162_checked : box36647_7_gram162.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram160_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram162_run (by decide +kernel)

def box36647_7_gram160 : Tree 11 := .split 21 0x85a6865485a68654321085a68654405150213120321085a686a491542154312043a842a6a46521544251 4 6 (-184985290096839) box36647_7_gram161 box36647_7_gram162
private theorem box36647_7_gram160_checked : box36647_7_gram160.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram159_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram160_run box36647_7_gram160_left_eq box36647_7_gram160_right_eq box36647_7_gram161_checked box36647_7_gram162_checked

private def box36647_7_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram159_right.bind (run row36647Orientation.signs 8 0x3210312032103120a051502121544251))).map Grid.toRows)
private def box36647_7_gram163_run0 : Option (Grid 11) := box36647_7_gram163_run0Rows.map Grid.ofRows
private theorem box36647_7_gram163_run0_eq : (box36647_7_gram159_right.bind (run row36647Orientation.signs 8 0x3210312032103120a051502121544251)) = box36647_7_gram163_run0 := by decide +kernel

private theorem box36647_7_gram163_run : box36647_7_gram159_right.bind (run row36647Orientation.signs 8 0x3210312032103120a051502121544251) = box36647_7_gram163_run0 :=
  box36647_7_gram163_run0_eq

private def box36647_7_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram163_run0 0 0 4 6 (-184985290096839) false).map Grid.toRows)
private def box36647_7_gram163_left : Option (Grid 11) := box36647_7_gram163_leftRows.map Grid.ofRows
private theorem box36647_7_gram163_left_eq : splitChild? row36647Orientation.signs box36647_7_gram163_run0 0 0 4 6 (-184985290096839) false = box36647_7_gram163_left := by decide +kernel

private def box36647_7_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram163_run0 0 0 4 6 (-184985290096839) true).map Grid.toRows)
private def box36647_7_gram163_right : Option (Grid 11) := box36647_7_gram163_rightRows.map Grid.ofRows
private theorem box36647_7_gram163_right_eq : splitChild? row36647Orientation.signs box36647_7_gram163_run0 0 0 4 6 (-184985290096839) true = box36647_7_gram163_right := by decide +kernel

private def box36647_7_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram163_left.bind (run row36647Orientation.signs 8 0x539785a69382405150218210865492548154215480414051502185a682a642a69864865481542154a49885a642a68654a961a49885a69184986486548154a96185a691848654815485a6865485a6865485a6865485a681a6a465a1658694a96495646154))).map Grid.toRows)
private def box36647_7_gram164_run0 : Option (Grid 11) := box36647_7_gram164_run0Rows.map Grid.ofRows
private theorem box36647_7_gram164_run0_eq : (box36647_7_gram163_left.bind (run row36647Orientation.signs 8 0x539785a69382405150218210865492548154215480414051502185a682a642a69864865481542154a49885a642a68654a961a49885a69184986486548154a96185a691848654815485a6865485a6865485a6865485a681a6a465a1658694a96495646154)) = box36647_7_gram164_run0 := by decide +kernel

private def box36647_7_gram164_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram164_run0.bind (run row36647Orientation.signs 8 0x539785a69382405150218210865492548154215480414051502185a682a642a69864865481542154a49885a642a68654a961a49885a69184986486548154a96185a691848654815485a6865485a6865485a68654))).map Grid.toRows)
private def box36647_7_gram164_run8 : Option (Grid 11) := box36647_7_gram164_run8Rows.map Grid.ofRows
private theorem box36647_7_gram164_run8_eq : (box36647_7_gram164_run0.bind (run row36647Orientation.signs 8 0x539785a69382405150218210865492548154215480414051502185a682a642a69864865481542154a49885a642a68654a961a49885a69184986486548154a96185a691848654815485a6865485a6865485a68654)) = box36647_7_gram164_run8 := by decide +kernel

private def box36647_7_gram164_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram164_run8.bind (run row36647Orientation.signs 8 0x539785a69382405150218210865492548154215480414051502185a682a642a69864865481542154a49885a642a68654a961a49885a69184986486548154a96185a69184))).map Grid.toRows)
private def box36647_7_gram164_run16 : Option (Grid 11) := box36647_7_gram164_run16Rows.map Grid.ofRows
private theorem box36647_7_gram164_run16_eq : (box36647_7_gram164_run8.bind (run row36647Orientation.signs 8 0x539785a69382405150218210865492548154215480414051502185a682a642a69864865481542154a49885a642a68654a961a49885a69184986486548154a96185a69184)) = box36647_7_gram164_run16 := by decide +kernel

private def box36647_7_gram164_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram164_run16.bind (run row36647Orientation.signs 8 0x539785a69382405150218210865492548154215480414051502185a682a642a69864865481542154a49885a642a68654a961a498))).map Grid.toRows)
private def box36647_7_gram164_run24 : Option (Grid 11) := box36647_7_gram164_run24Rows.map Grid.ofRows
private theorem box36647_7_gram164_run24_eq : (box36647_7_gram164_run16.bind (run row36647Orientation.signs 8 0x539785a69382405150218210865492548154215480414051502185a682a642a69864865481542154a49885a642a68654a961a498)) = box36647_7_gram164_run24 := by decide +kernel

private def box36647_7_gram164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram164_run24.bind (run row36647Orientation.signs 8 0x539785a69382405150218210865492548154215480414051502185a682a642a698648654))).map Grid.toRows)
private def box36647_7_gram164_run32 : Option (Grid 11) := box36647_7_gram164_run32Rows.map Grid.ofRows
private theorem box36647_7_gram164_run32_eq : (box36647_7_gram164_run24.bind (run row36647Orientation.signs 8 0x539785a69382405150218210865492548154215480414051502185a682a642a698648654)) = box36647_7_gram164_run32 := by decide +kernel

private def box36647_7_gram164_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram164_run32.bind (run row36647Orientation.signs 8 0x539785a693824051502182108654925481542154))).map Grid.toRows)
private def box36647_7_gram164_run40 : Option (Grid 11) := box36647_7_gram164_run40Rows.map Grid.ofRows
private theorem box36647_7_gram164_run40_eq : (box36647_7_gram164_run32.bind (run row36647Orientation.signs 8 0x539785a693824051502182108654925481542154)) = box36647_7_gram164_run40 := by decide +kernel

private def box36647_7_gram164_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram164_run40.bind (run row36647Orientation.signs 2 0x539785a6))).map Grid.toRows)
private def box36647_7_gram164_run48 : Option (Grid 11) := box36647_7_gram164_run48Rows.map Grid.ofRows
private theorem box36647_7_gram164_run48_eq : (box36647_7_gram164_run40.bind (run row36647Orientation.signs 2 0x539785a6)) = box36647_7_gram164_run48 := by decide +kernel

private theorem box36647_7_gram164_run : box36647_7_gram163_left.bind (run row36647Orientation.signs 50 0x539785a69382405150218210865492548154215480414051502185a682a642a69864865481542154a49885a642a68654a961a49885a69184986486548154a96185a691848654815485a6865485a6865485a6865485a681a6a465a1658694a96495646154) = box36647_7_gram164_run48 :=
  run_from_eq row36647Orientation.signs 8 42 0x539785a69382405150218210865492548154215480414051502185a682a642a69864865481542154a49885a642a68654a961a49885a69184986486548154a96185a691848654815485a6865485a6865485a6865485a681a6a465a1658694a96495646154 box36647_7_gram164_run0_eq (run_from_eq row36647Orientation.signs 8 34 0x539785a69382405150218210865492548154215480414051502185a682a642a69864865481542154a49885a642a68654a961a49885a69184986486548154a96185a691848654815485a6865485a6865485a68654 box36647_7_gram164_run8_eq (run_from_eq row36647Orientation.signs 8 26 0x539785a69382405150218210865492548154215480414051502185a682a642a69864865481542154a49885a642a68654a961a49885a69184986486548154a96185a69184 box36647_7_gram164_run16_eq (run_from_eq row36647Orientation.signs 8 18 0x539785a69382405150218210865492548154215480414051502185a682a642a69864865481542154a49885a642a68654a961a498 box36647_7_gram164_run24_eq (run_from_eq row36647Orientation.signs 8 10 0x539785a69382405150218210865492548154215480414051502185a682a642a698648654 box36647_7_gram164_run32_eq (run_from_eq row36647Orientation.signs 8 2 0x539785a693824051502182108654925481542154 box36647_7_gram164_run40_eq (box36647_7_gram164_run48_eq))))))

private def box36647_7_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram164_run48 0 0 5 6 (108957103927980) false).map Grid.toRows)
private def box36647_7_gram164_left : Option (Grid 11) := box36647_7_gram164_leftRows.map Grid.ofRows
private theorem box36647_7_gram164_left_eq : splitChild? row36647Orientation.signs box36647_7_gram164_run48 0 0 5 6 (108957103927980) false = box36647_7_gram164_left := by decide +kernel

private def box36647_7_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram164_run48 0 0 5 6 (108957103927980) true).map Grid.toRows)
private def box36647_7_gram164_right : Option (Grid 11) := box36647_7_gram164_rightRows.map Grid.ofRows
private theorem box36647_7_gram164_right_eq : splitChild? row36647Orientation.signs box36647_7_gram164_run48 0 0 5 6 (108957103927980) true = box36647_7_gram164_right := by decide +kernel

private def box36647_7_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram164_left.bind (run row36647Orientation.signs 8 0x40a8a498a098408540758065a084986486549054805470835083a452605287424081a961506140519041a02150218120539785a682a642a674959385a465a265a16521659864956485648654615461526052))).map Grid.toRows)
private def box36647_7_gram165_run0 : Option (Grid 11) := box36647_7_gram165_run0Rows.map Grid.ofRows
private theorem box36647_7_gram165_run0_eq : (box36647_7_gram164_left.bind (run row36647Orientation.signs 8 0x40a8a498a098408540758065a084986486549054805470835083a452605287424081a961506140519041a02150218120539785a682a642a674959385a465a265a16521659864956485648654615461526052)) = box36647_7_gram165_run0 := by decide +kernel

private def box36647_7_gram165_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram165_run0.bind (run row36647Orientation.signs 8 0x40a8a498a098408540758065a084986486549054805470835083a452605287424081a961506140519041a02150218120539785a682a642a674959385a465a265a165))).map Grid.toRows)
private def box36647_7_gram165_run8 : Option (Grid 11) := box36647_7_gram165_run8Rows.map Grid.ofRows
private theorem box36647_7_gram165_run8_eq : (box36647_7_gram165_run0.bind (run row36647Orientation.signs 8 0x40a8a498a098408540758065a084986486549054805470835083a452605287424081a961506140519041a02150218120539785a682a642a674959385a465a265a165)) = box36647_7_gram165_run8 := by decide +kernel

private def box36647_7_gram165_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram165_run8.bind (run row36647Orientation.signs 8 0x40a8a498a098408540758065a084986486549054805470835083a452605287424081a961506140519041a021502181205397))).map Grid.toRows)
private def box36647_7_gram165_run16 : Option (Grid 11) := box36647_7_gram165_run16Rows.map Grid.ofRows
private theorem box36647_7_gram165_run16_eq : (box36647_7_gram165_run8.bind (run row36647Orientation.signs 8 0x40a8a498a098408540758065a084986486549054805470835083a452605287424081a961506140519041a021502181205397)) = box36647_7_gram165_run16 := by decide +kernel

private def box36647_7_gram165_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram165_run16.bind (run row36647Orientation.signs 8 0x40a8a498a098408540758065a084986486549054805470835083a452605287424081))).map Grid.toRows)
private def box36647_7_gram165_run24 : Option (Grid 11) := box36647_7_gram165_run24Rows.map Grid.ofRows
private theorem box36647_7_gram165_run24_eq : (box36647_7_gram165_run16.bind (run row36647Orientation.signs 8 0x40a8a498a098408540758065a084986486549054805470835083a452605287424081)) = box36647_7_gram165_run24 := by decide +kernel

private def box36647_7_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram165_run24.bind (run row36647Orientation.signs 8 0x40a8a498a098408540758065a08498648654))).map Grid.toRows)
private def box36647_7_gram165_run32 : Option (Grid 11) := box36647_7_gram165_run32Rows.map Grid.ofRows
private theorem box36647_7_gram165_run32_eq : (box36647_7_gram165_run24.bind (run row36647Orientation.signs 8 0x40a8a498a098408540758065a08498648654)) = box36647_7_gram165_run32 := by decide +kernel

private def box36647_7_gram165_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram165_run32.bind (run row36647Orientation.signs 1 0x40a8))).map Grid.toRows)
private def box36647_7_gram165_run40 : Option (Grid 11) := box36647_7_gram165_run40Rows.map Grid.ofRows
private theorem box36647_7_gram165_run40_eq : (box36647_7_gram165_run32.bind (run row36647Orientation.signs 1 0x40a8)) = box36647_7_gram165_run40 := by decide +kernel

private theorem box36647_7_gram165_run : box36647_7_gram164_left.bind (run row36647Orientation.signs 41 0x40a8a498a098408540758065a084986486549054805470835083a452605287424081a961506140519041a02150218120539785a682a642a674959385a465a265a16521659864956485648654615461526052) = box36647_7_gram165_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x40a8a498a098408540758065a084986486549054805470835083a452605287424081a961506140519041a02150218120539785a682a642a674959385a465a265a16521659864956485648654615461526052 box36647_7_gram165_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x40a8a498a098408540758065a084986486549054805470835083a452605287424081a961506140519041a02150218120539785a682a642a674959385a465a265a165 box36647_7_gram165_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x40a8a498a098408540758065a084986486549054805470835083a452605287424081a961506140519041a021502181205397 box36647_7_gram165_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x40a8a498a098408540758065a084986486549054805470835083a452605287424081 box36647_7_gram165_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x40a8a498a098408540758065a08498648654 box36647_7_gram165_run32_eq (box36647_7_gram165_run40_eq)))))

def box36647_7_gram165 : Tree 11 := .close 41 0x40a8a498a098408540758065a084986486549054805470835083a452605287424081a961506140519041a02150218120539785a682a642a674959385a465a265a16521659864956485648654615461526052
private theorem box36647_7_gram165_checked : box36647_7_gram165.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram164_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram165_run (by decide +kernel)

private def box36647_7_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram164_right.bind (run row36647Orientation.signs 8 0x80323251328082303120539782a6806550848654935432548054438260524081506140515021821043a8539785a682a681a69385a2654265a16521659864956486546154615260528041))).map Grid.toRows)
private def box36647_7_gram166_run0 : Option (Grid 11) := box36647_7_gram166_run0Rows.map Grid.ofRows
private theorem box36647_7_gram166_run0_eq : (box36647_7_gram164_right.bind (run row36647Orientation.signs 8 0x80323251328082303120539782a6806550848654935432548054438260524081506140515021821043a8539785a682a681a69385a2654265a16521659864956486546154615260528041)) = box36647_7_gram166_run0 := by decide +kernel

private def box36647_7_gram166_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram166_run0.bind (run row36647Orientation.signs 8 0x80323251328082303120539782a6806550848654935432548054438260524081506140515021821043a8539785a682a681a69385a2654265a165))).map Grid.toRows)
private def box36647_7_gram166_run8 : Option (Grid 11) := box36647_7_gram166_run8Rows.map Grid.ofRows
private theorem box36647_7_gram166_run8_eq : (box36647_7_gram166_run0.bind (run row36647Orientation.signs 8 0x80323251328082303120539782a6806550848654935432548054438260524081506140515021821043a8539785a682a681a69385a2654265a165)) = box36647_7_gram166_run8 := by decide +kernel

private def box36647_7_gram166_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram166_run8.bind (run row36647Orientation.signs 8 0x80323251328082303120539782a6806550848654935432548054438260524081506140515021821043a8))).map Grid.toRows)
private def box36647_7_gram166_run16 : Option (Grid 11) := box36647_7_gram166_run16Rows.map Grid.ofRows
private theorem box36647_7_gram166_run16_eq : (box36647_7_gram166_run8.bind (run row36647Orientation.signs 8 0x80323251328082303120539782a6806550848654935432548054438260524081506140515021821043a8)) = box36647_7_gram166_run16 := by decide +kernel

private def box36647_7_gram166_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram166_run16.bind (run row36647Orientation.signs 8 0x80323251328082303120539782a6806550848654935432548054))).map Grid.toRows)
private def box36647_7_gram166_run24 : Option (Grid 11) := box36647_7_gram166_run24Rows.map Grid.ofRows
private theorem box36647_7_gram166_run24_eq : (box36647_7_gram166_run16.bind (run row36647Orientation.signs 8 0x80323251328082303120539782a6806550848654935432548054)) = box36647_7_gram166_run24 := by decide +kernel

private def box36647_7_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram166_run24.bind (run row36647Orientation.signs 5 0x80323251328082303120))).map Grid.toRows)
private def box36647_7_gram166_run32 : Option (Grid 11) := box36647_7_gram166_run32Rows.map Grid.ofRows
private theorem box36647_7_gram166_run32_eq : (box36647_7_gram166_run24.bind (run row36647Orientation.signs 5 0x80323251328082303120)) = box36647_7_gram166_run32 := by decide +kernel

private theorem box36647_7_gram166_run : box36647_7_gram164_right.bind (run row36647Orientation.signs 37 0x80323251328082303120539782a6806550848654935432548054438260524081506140515021821043a8539785a682a681a69385a2654265a16521659864956486546154615260528041) = box36647_7_gram166_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x80323251328082303120539782a6806550848654935432548054438260524081506140515021821043a8539785a682a681a69385a2654265a16521659864956486546154615260528041 box36647_7_gram166_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x80323251328082303120539782a6806550848654935432548054438260524081506140515021821043a8539785a682a681a69385a2654265a165 box36647_7_gram166_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x80323251328082303120539782a6806550848654935432548054438260524081506140515021821043a8 box36647_7_gram166_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x80323251328082303120539782a6806550848654935432548054 box36647_7_gram166_run24_eq (box36647_7_gram166_run32_eq))))

def box36647_7_gram166 : Tree 11 := .close 37 0x80323251328082303120539782a6806550848654935432548054438260524081506140515021821043a8539785a682a681a69385a2654265a16521659864956486546154615260528041
private theorem box36647_7_gram166_checked : box36647_7_gram166.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram164_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram166_run (by decide +kernel)

def box36647_7_gram164 : Tree 11 := .split 50 0x539785a69382405150218210865492548154215480414051502185a682a642a69864865481542154a49885a642a68654a961a49885a69184986486548154a96185a691848654815485a6865485a6865485a6865485a681a6a465a1658694a96495646154 5 6 (108957103927980) box36647_7_gram165 box36647_7_gram166
private theorem box36647_7_gram164_checked : box36647_7_gram164.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram163_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram164_run box36647_7_gram164_left_eq box36647_7_gram164_right_eq box36647_7_gram165_checked box36647_7_gram166_checked

private def box36647_7_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram163_right.bind (run row36647Orientation.signs 2 0x654242a6))).map Grid.toRows)
private def box36647_7_gram167_run0 : Option (Grid 11) := box36647_7_gram167_run0Rows.map Grid.ofRows
private theorem box36647_7_gram167_run0_eq : (box36647_7_gram163_right.bind (run row36647Orientation.signs 2 0x654242a6)) = box36647_7_gram167_run0 := by decide +kernel

private theorem box36647_7_gram167_run : box36647_7_gram163_right.bind (run row36647Orientation.signs 2 0x654242a6) = box36647_7_gram167_run0 :=
  box36647_7_gram167_run0_eq

def box36647_7_gram167 : Tree 11 := .close 2 0x654242a6
private theorem box36647_7_gram167_checked : box36647_7_gram167.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram163_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram167_run (by decide +kernel)

def box36647_7_gram163 : Tree 11 := .split 8 0x3210312032103120a051502121544251 4 6 (-184985290096839) box36647_7_gram164 box36647_7_gram167
private theorem box36647_7_gram163_checked : box36647_7_gram163.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram159_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram163_run box36647_7_gram163_left_eq box36647_7_gram163_right_eq box36647_7_gram164_checked box36647_7_gram167_checked

def box36647_7_gram159 : Tree 11 := .split 9 0x2165615221a66194915442a6a465a2659564 4 5 (32928917759122) box36647_7_gram160 box36647_7_gram163
private theorem box36647_7_gram159_checked : box36647_7_gram159.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram158_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram159_run box36647_7_gram159_left_eq box36647_7_gram159_right_eq box36647_7_gram160_checked box36647_7_gram163_checked

private def box36647_7_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram158_right.bind (run row36647Orientation.signs 2 0x42a6a265))).map Grid.toRows)
private def box36647_7_gram168_run0 : Option (Grid 11) := box36647_7_gram168_run0Rows.map Grid.ofRows
private theorem box36647_7_gram168_run0_eq : (box36647_7_gram158_right.bind (run row36647Orientation.signs 2 0x42a6a265)) = box36647_7_gram168_run0 := by decide +kernel

private theorem box36647_7_gram168_run : box36647_7_gram158_right.bind (run row36647Orientation.signs 2 0x42a6a265) = box36647_7_gram168_run0 :=
  box36647_7_gram168_run0_eq

private def box36647_7_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram168_run0 0 0 4 5 (32928917759122) false).map Grid.toRows)
private def box36647_7_gram168_left : Option (Grid 11) := box36647_7_gram168_leftRows.map Grid.ofRows
private theorem box36647_7_gram168_left_eq : splitChild? row36647Orientation.signs box36647_7_gram168_run0 0 0 4 5 (32928917759122) false = box36647_7_gram168_left := by decide +kernel

private def box36647_7_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram168_run0 0 0 4 5 (32928917759122) true).map Grid.toRows)
private def box36647_7_gram168_right : Option (Grid 11) := box36647_7_gram168_rightRows.map Grid.ofRows
private theorem box36647_7_gram168_right_eq : splitChild? row36647Orientation.signs box36647_7_gram168_run0 0 0 4 5 (32928917759122) true = box36647_7_gram168_right := by decide +kernel

private def box36647_7_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram168_left.bind (run row36647Orientation.signs 4 0x21a6619491549564))).map Grid.toRows)
private def box36647_7_gram169_run0 : Option (Grid 11) := box36647_7_gram169_run0Rows.map Grid.ofRows
private theorem box36647_7_gram169_run0_eq : (box36647_7_gram168_left.bind (run row36647Orientation.signs 4 0x21a6619491549564)) = box36647_7_gram169_run0 := by decide +kernel

private theorem box36647_7_gram169_run : box36647_7_gram168_left.bind (run row36647Orientation.signs 4 0x21a6619491549564) = box36647_7_gram169_run0 :=
  box36647_7_gram169_run0_eq

private def box36647_7_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram169_run0 0 0 5 6 (134299832650932) false).map Grid.toRows)
private def box36647_7_gram169_left : Option (Grid 11) := box36647_7_gram169_leftRows.map Grid.ofRows
private theorem box36647_7_gram169_left_eq : splitChild? row36647Orientation.signs box36647_7_gram169_run0 0 0 5 6 (134299832650932) false = box36647_7_gram169_left := by decide +kernel

private def box36647_7_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram169_run0 0 0 5 6 (134299832650932) true).map Grid.toRows)
private def box36647_7_gram169_right : Option (Grid 11) := box36647_7_gram169_rightRows.map Grid.ofRows
private theorem box36647_7_gram169_right_eq : splitChild? row36647Orientation.signs box36647_7_gram169_run0 0 0 5 6 (134299832650932) true = box36647_7_gram169_right := by decide +kernel

private def box36647_7_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram169_left.bind (run row36647Orientation.signs 8 0x8140812040a8a0844081a0618041812082a6806586546052506185a681a6a16586546154615260524051502185a686a4869421546452a05250614251a465a265426521656152))).map Grid.toRows)
private def box36647_7_gram170_run0 : Option (Grid 11) := box36647_7_gram170_run0Rows.map Grid.ofRows
private theorem box36647_7_gram170_run0_eq : (box36647_7_gram169_left.bind (run row36647Orientation.signs 8 0x8140812040a8a0844081a0618041812082a6806586546052506185a681a6a16586546154615260524051502185a686a4869421546452a05250614251a465a265426521656152)) = box36647_7_gram170_run0 := by decide +kernel

private def box36647_7_gram170_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram170_run0.bind (run row36647Orientation.signs 8 0x8140812040a8a0844081a0618041812082a6806586546052506185a681a6a16586546154615260524051502185a686a4869421546452))).map Grid.toRows)
private def box36647_7_gram170_run8 : Option (Grid 11) := box36647_7_gram170_run8Rows.map Grid.ofRows
private theorem box36647_7_gram170_run8_eq : (box36647_7_gram170_run0.bind (run row36647Orientation.signs 8 0x8140812040a8a0844081a0618041812082a6806586546052506185a681a6a16586546154615260524051502185a686a4869421546452)) = box36647_7_gram170_run8 := by decide +kernel

private def box36647_7_gram170_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram170_run8.bind (run row36647Orientation.signs 8 0x8140812040a8a0844081a0618041812082a6806586546052506185a681a6a165865461546152))).map Grid.toRows)
private def box36647_7_gram170_run16 : Option (Grid 11) := box36647_7_gram170_run16Rows.map Grid.ofRows
private theorem box36647_7_gram170_run16_eq : (box36647_7_gram170_run8.bind (run row36647Orientation.signs 8 0x8140812040a8a0844081a0618041812082a6806586546052506185a681a6a165865461546152)) = box36647_7_gram170_run16 := by decide +kernel

private def box36647_7_gram170_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram170_run16.bind (run row36647Orientation.signs 8 0x8140812040a8a0844081a0618041812082a680658654))).map Grid.toRows)
private def box36647_7_gram170_run24 : Option (Grid 11) := box36647_7_gram170_run24Rows.map Grid.ofRows
private theorem box36647_7_gram170_run24_eq : (box36647_7_gram170_run16.bind (run row36647Orientation.signs 8 0x8140812040a8a0844081a0618041812082a680658654)) = box36647_7_gram170_run24 := by decide +kernel

private def box36647_7_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram170_run24.bind (run row36647Orientation.signs 3 0x8140812040a8))).map Grid.toRows)
private def box36647_7_gram170_run32 : Option (Grid 11) := box36647_7_gram170_run32Rows.map Grid.ofRows
private theorem box36647_7_gram170_run32_eq : (box36647_7_gram170_run24.bind (run row36647Orientation.signs 3 0x8140812040a8)) = box36647_7_gram170_run32 := by decide +kernel

private theorem box36647_7_gram170_run : box36647_7_gram169_left.bind (run row36647Orientation.signs 35 0x8140812040a8a0844081a0618041812082a6806586546052506185a681a6a16586546154615260524051502185a686a4869421546452a05250614251a465a265426521656152) = box36647_7_gram170_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x8140812040a8a0844081a0618041812082a6806586546052506185a681a6a16586546154615260524051502185a686a4869421546452a05250614251a465a265426521656152 box36647_7_gram170_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x8140812040a8a0844081a0618041812082a6806586546052506185a681a6a16586546154615260524051502185a686a4869421546452 box36647_7_gram170_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x8140812040a8a0844081a0618041812082a6806586546052506185a681a6a165865461546152 box36647_7_gram170_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x8140812040a8a0844081a0618041812082a680658654 box36647_7_gram170_run24_eq (box36647_7_gram170_run32_eq))))

def box36647_7_gram170 : Tree 11 := .close 35 0x8140812040a8a0844081a0618041812082a6806586546052506185a681a6a16586546154615260524051502185a686a4869421546452a05250614251a465a265426521656152
private theorem box36647_7_gram170_checked : box36647_7_gram170.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram169_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram170_run (by decide +kernel)

private def box36647_7_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram169_right.bind (run row36647Orientation.signs 8 0x605250616152405150212154a0525061425185a6216586a461949154615221a6a465a26542659564))).map Grid.toRows)
private def box36647_7_gram171_run0 : Option (Grid 11) := box36647_7_gram171_run0Rows.map Grid.ofRows
private theorem box36647_7_gram171_run0_eq : (box36647_7_gram169_right.bind (run row36647Orientation.signs 8 0x605250616152405150212154a0525061425185a6216586a461949154615221a6a465a26542659564)) = box36647_7_gram171_run0 := by decide +kernel

private def box36647_7_gram171_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram171_run0.bind (run row36647Orientation.signs 8 0x605250616152405150212154a0525061425185a6216586a4))).map Grid.toRows)
private def box36647_7_gram171_run8 : Option (Grid 11) := box36647_7_gram171_run8Rows.map Grid.ofRows
private theorem box36647_7_gram171_run8_eq : (box36647_7_gram171_run0.bind (run row36647Orientation.signs 8 0x605250616152405150212154a0525061425185a6216586a4)) = box36647_7_gram171_run8 := by decide +kernel

private def box36647_7_gram171_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram171_run8.bind (run row36647Orientation.signs 4 0x6052506161524051))).map Grid.toRows)
private def box36647_7_gram171_run16 : Option (Grid 11) := box36647_7_gram171_run16Rows.map Grid.ofRows
private theorem box36647_7_gram171_run16_eq : (box36647_7_gram171_run8.bind (run row36647Orientation.signs 4 0x6052506161524051)) = box36647_7_gram171_run16 := by decide +kernel

private theorem box36647_7_gram171_run : box36647_7_gram169_right.bind (run row36647Orientation.signs 20 0x605250616152405150212154a0525061425185a6216586a461949154615221a6a465a26542659564) = box36647_7_gram171_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x605250616152405150212154a0525061425185a6216586a461949154615221a6a465a26542659564 box36647_7_gram171_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x605250616152405150212154a0525061425185a6216586a4 box36647_7_gram171_run8_eq (box36647_7_gram171_run16_eq))

private def box36647_7_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram171_run16 0 0 4 6 (-184985290096839) false).map Grid.toRows)
private def box36647_7_gram171_left : Option (Grid 11) := box36647_7_gram171_leftRows.map Grid.ofRows
private theorem box36647_7_gram171_left_eq : splitChild? row36647Orientation.signs box36647_7_gram171_run16 0 0 4 6 (-184985290096839) false = box36647_7_gram171_left := by decide +kernel

private def box36647_7_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram171_run16 0 0 4 6 (-184985290096839) true).map Grid.toRows)
private def box36647_7_gram171_right : Option (Grid 11) := box36647_7_gram171_rightRows.map Grid.ofRows
private theorem box36647_7_gram171_right_eq : splitChild? row36647Orientation.signs box36647_7_gram171_run16 0 0 4 6 (-184985290096839) true = box36647_7_gram171_right := by decide +kernel

private def box36647_7_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram171_left.bind (run row36647Orientation.signs 8 0x40a840858065a0845084865480544081812085a682a686546052a0615061804185a681a6a465a165869486546154))).map Grid.toRows)
private def box36647_7_gram172_run0 : Option (Grid 11) := box36647_7_gram172_run0Rows.map Grid.ofRows
private theorem box36647_7_gram172_run0_eq : (box36647_7_gram171_left.bind (run row36647Orientation.signs 8 0x40a840858065a0845084865480544081812085a682a686546052a0615061804185a681a6a465a165869486546154)) = box36647_7_gram172_run0 := by decide +kernel

private def box36647_7_gram172_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram172_run0.bind (run row36647Orientation.signs 8 0x40a840858065a0845084865480544081812085a682a686546052a0615061))).map Grid.toRows)
private def box36647_7_gram172_run8 : Option (Grid 11) := box36647_7_gram172_run8Rows.map Grid.ofRows
private theorem box36647_7_gram172_run8_eq : (box36647_7_gram172_run0.bind (run row36647Orientation.signs 8 0x40a840858065a0845084865480544081812085a682a686546052a0615061)) = box36647_7_gram172_run8 := by decide +kernel

private def box36647_7_gram172_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram172_run8.bind (run row36647Orientation.signs 7 0x40a840858065a084508486548054))).map Grid.toRows)
private def box36647_7_gram172_run16 : Option (Grid 11) := box36647_7_gram172_run16Rows.map Grid.ofRows
private theorem box36647_7_gram172_run16_eq : (box36647_7_gram172_run8.bind (run row36647Orientation.signs 7 0x40a840858065a084508486548054)) = box36647_7_gram172_run16 := by decide +kernel

private theorem box36647_7_gram172_run : box36647_7_gram171_left.bind (run row36647Orientation.signs 23 0x40a840858065a0845084865480544081812085a682a686546052a0615061804185a681a6a465a165869486546154) = box36647_7_gram172_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x40a840858065a0845084865480544081812085a682a686546052a0615061804185a681a6a465a165869486546154 box36647_7_gram172_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x40a840858065a0845084865480544081812085a682a686546052a0615061 box36647_7_gram172_run8_eq (box36647_7_gram172_run16_eq))

def box36647_7_gram172 : Tree 11 := .close 23 0x40a840858065a0845084865480544081812085a682a686546052a0615061804185a681a6a465a165869486546154
private theorem box36647_7_gram172_checked : box36647_7_gram172.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram171_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram172_run (by decide +kernel)

private def box36647_7_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram171_right.bind (run row36647Orientation.signs 8 0x941090a840a88065a96491649854865491549054a4526452a0615061904185a64265a165956486546154))).map Grid.toRows)
private def box36647_7_gram173_run0 : Option (Grid 11) := box36647_7_gram173_run0Rows.map Grid.ofRows
private theorem box36647_7_gram173_run0_eq : (box36647_7_gram171_right.bind (run row36647Orientation.signs 8 0x941090a840a88065a96491649854865491549054a4526452a0615061904185a64265a165956486546154)) = box36647_7_gram173_run0 := by decide +kernel

private def box36647_7_gram173_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram173_run0.bind (run row36647Orientation.signs 8 0x941090a840a88065a96491649854865491549054a4526452a061))).map Grid.toRows)
private def box36647_7_gram173_run8 : Option (Grid 11) := box36647_7_gram173_run8Rows.map Grid.ofRows
private theorem box36647_7_gram173_run8_eq : (box36647_7_gram173_run0.bind (run row36647Orientation.signs 8 0x941090a840a88065a96491649854865491549054a4526452a061)) = box36647_7_gram173_run8 := by decide +kernel

private def box36647_7_gram173_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram173_run8.bind (run row36647Orientation.signs 5 0x941090a840a88065a964))).map Grid.toRows)
private def box36647_7_gram173_run16 : Option (Grid 11) := box36647_7_gram173_run16Rows.map Grid.ofRows
private theorem box36647_7_gram173_run16_eq : (box36647_7_gram173_run8.bind (run row36647Orientation.signs 5 0x941090a840a88065a964)) = box36647_7_gram173_run16 := by decide +kernel

private theorem box36647_7_gram173_run : box36647_7_gram171_right.bind (run row36647Orientation.signs 21 0x941090a840a88065a96491649854865491549054a4526452a0615061904185a64265a165956486546154) = box36647_7_gram173_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x941090a840a88065a96491649854865491549054a4526452a0615061904185a64265a165956486546154 box36647_7_gram173_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x941090a840a88065a96491649854865491549054a4526452a061 box36647_7_gram173_run8_eq (box36647_7_gram173_run16_eq))

def box36647_7_gram173 : Tree 11 := .close 21 0x941090a840a88065a96491649854865491549054a4526452a0615061904185a64265a165956486546154
private theorem box36647_7_gram173_checked : box36647_7_gram173.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram171_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram173_run (by decide +kernel)

def box36647_7_gram171 : Tree 11 := .split 20 0x605250616152405150212154a0525061425185a6216586a461949154615221a6a465a26542659564 4 6 (-184985290096839) box36647_7_gram172 box36647_7_gram173
private theorem box36647_7_gram171_checked : box36647_7_gram171.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram169_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram171_run box36647_7_gram171_left_eq box36647_7_gram171_right_eq box36647_7_gram172_checked box36647_7_gram173_checked

def box36647_7_gram169 : Tree 11 := .split 4 0x21a6619491549564 5 6 (134299832650932) box36647_7_gram170 box36647_7_gram171
private theorem box36647_7_gram169_checked : box36647_7_gram169.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram168_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram169_run box36647_7_gram169_left_eq box36647_7_gram169_right_eq box36647_7_gram170_checked box36647_7_gram171_checked

private def box36647_7_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram168_right.bind (run row36647Orientation.signs 3 0x619491549564))).map Grid.toRows)
private def box36647_7_gram174_run0 : Option (Grid 11) := box36647_7_gram174_run0Rows.map Grid.ofRows
private theorem box36647_7_gram174_run0_eq : (box36647_7_gram168_right.bind (run row36647Orientation.signs 3 0x619491549564)) = box36647_7_gram174_run0 := by decide +kernel

private theorem box36647_7_gram174_run : box36647_7_gram168_right.bind (run row36647Orientation.signs 3 0x619491549564) = box36647_7_gram174_run0 :=
  box36647_7_gram174_run0_eq

private def box36647_7_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram174_run0 0 0 5 6 (134299832650932) false).map Grid.toRows)
private def box36647_7_gram174_left : Option (Grid 11) := box36647_7_gram174_leftRows.map Grid.ofRows
private theorem box36647_7_gram174_left_eq : splitChild? row36647Orientation.signs box36647_7_gram174_run0 0 0 5 6 (134299832650932) false = box36647_7_gram174_left := by decide +kernel

private def box36647_7_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram174_run0 0 0 5 6 (134299832650932) true).map Grid.toRows)
private def box36647_7_gram174_right : Option (Grid 11) := box36647_7_gram174_rightRows.map Grid.ofRows
private theorem box36647_7_gram174_right_eq : splitChild? row36647Orientation.signs box36647_7_gram174_run0 0 0 5 6 (134299832650932) true = box36647_7_gram174_right := by decide +kernel

private def box36647_7_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram174_left.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342a061438260528210321082a99854815480413120321085a68654815485a68654a961506140513120321085a6865443a885a682a681a6a465a1658694a96495648654915461546452615242515021312085a686a4869495642154a062a45264526052425121a69276a465a26542657652))).map Grid.toRows)
private def box36647_7_gram175_run0 : Option (Grid 11) := box36647_7_gram175_run0Rows.map Grid.ofRows
private theorem box36647_7_gram175_run0_eq : (box36647_7_gram174_left.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342a061438260528210321082a99854815480413120321085a68654815485a68654a961506140513120321085a6865443a885a682a681a6a465a1658694a96495648654915461546452615242515021312085a686a4869495642154a062a45264526052425121a69276a465a26542657652)) = box36647_7_gram175_run0 := by decide +kernel

private def box36647_7_gram175_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram175_run0.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342a061438260528210321082a99854815480413120321085a68654815485a68654a961506140513120321085a6865443a885a682a681a6a465a1658694a96495648654915461546452615242515021312085a686a4869495642154a062a4526452))).map Grid.toRows)
private def box36647_7_gram175_run8 : Option (Grid 11) := box36647_7_gram175_run8Rows.map Grid.ofRows
private theorem box36647_7_gram175_run8_eq : (box36647_7_gram175_run0.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342a061438260528210321082a99854815480413120321085a68654815485a68654a961506140513120321085a6865443a885a682a681a6a465a1658694a96495648654915461546452615242515021312085a686a4869495642154a062a4526452)) = box36647_7_gram175_run8 := by decide +kernel

private def box36647_7_gram175_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram175_run8.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342a061438260528210321082a99854815480413120321085a68654815485a68654a961506140513120321085a6865443a885a682a681a6a465a1658694a964956486549154615464526152425150213120))).map Grid.toRows)
private def box36647_7_gram175_run16 : Option (Grid 11) := box36647_7_gram175_run16Rows.map Grid.ofRows
private theorem box36647_7_gram175_run16_eq : (box36647_7_gram175_run8.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342a061438260528210321082a99854815480413120321085a68654815485a68654a961506140513120321085a6865443a885a682a681a6a465a1658694a964956486549154615464526152425150213120)) = box36647_7_gram175_run16 := by decide +kernel

private def box36647_7_gram175_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram175_run16.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342a061438260528210321082a99854815480413120321085a68654815485a68654a961506140513120321085a6865443a885a682a681a6a465a1658694a9649564))).map Grid.toRows)
private def box36647_7_gram175_run24 : Option (Grid 11) := box36647_7_gram175_run24Rows.map Grid.ofRows
private theorem box36647_7_gram175_run24_eq : (box36647_7_gram175_run16.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342a061438260528210321082a99854815480413120321085a68654815485a68654a961506140513120321085a6865443a885a682a681a6a465a1658694a9649564)) = box36647_7_gram175_run24 := by decide +kernel

private def box36647_7_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram175_run24.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342a061438260528210321082a99854815480413120321085a68654815485a68654a961506140513120321085a6865443a8))).map Grid.toRows)
private def box36647_7_gram175_run32 : Option (Grid 11) := box36647_7_gram175_run32Rows.map Grid.ofRows
private theorem box36647_7_gram175_run32_eq : (box36647_7_gram175_run24.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342a061438260528210321082a99854815480413120321085a68654815485a68654a961506140513120321085a6865443a8)) = box36647_7_gram175_run32 := by decide +kernel

private def box36647_7_gram175_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram175_run32.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342a061438260528210321082a99854815480413120321085a68654815485a68654))).map Grid.toRows)
private def box36647_7_gram175_run40 : Option (Grid 11) := box36647_7_gram175_run40Rows.map Grid.ofRows
private theorem box36647_7_gram175_run40_eq : (box36647_7_gram175_run32.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342a061438260528210321082a99854815480413120321085a68654815485a68654)) = box36647_7_gram175_run40 := by decide +kernel

private def box36647_7_gram175_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram175_run40.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342a061438260528210321082a998548154))).map Grid.toRows)
private def box36647_7_gram175_run48 : Option (Grid 11) := box36647_7_gram175_run48Rows.map Grid.ofRows
private theorem box36647_7_gram175_run48_eq : (box36647_7_gram175_run40.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342a061438260528210321082a998548154)) = box36647_7_gram175_run48 := by decide +kernel

private def box36647_7_gram175_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram175_run48.bind (run row36647Orientation.signs 5 0x21a0a120a210a083a342))).map Grid.toRows)
private def box36647_7_gram175_run56 : Option (Grid 11) := box36647_7_gram175_run56Rows.map Grid.ofRows
private theorem box36647_7_gram175_run56_eq : (box36647_7_gram175_run48.bind (run row36647Orientation.signs 5 0x21a0a120a210a083a342)) = box36647_7_gram175_run56 := by decide +kernel

private theorem box36647_7_gram175_run : box36647_7_gram174_left.bind (run row36647Orientation.signs 61 0x21a0a120a210a083a342a061438260528210321082a99854815480413120321085a68654815485a68654a961506140513120321085a6865443a885a682a681a6a465a1658694a96495648654915461546452615242515021312085a686a4869495642154a062a45264526052425121a69276a465a26542657652) = box36647_7_gram175_run56 :=
  run_from_eq row36647Orientation.signs 8 53 0x21a0a120a210a083a342a061438260528210321082a99854815480413120321085a68654815485a68654a961506140513120321085a6865443a885a682a681a6a465a1658694a96495648654915461546452615242515021312085a686a4869495642154a062a45264526052425121a69276a465a26542657652 box36647_7_gram175_run0_eq (run_from_eq row36647Orientation.signs 8 45 0x21a0a120a210a083a342a061438260528210321082a99854815480413120321085a68654815485a68654a961506140513120321085a6865443a885a682a681a6a465a1658694a96495648654915461546452615242515021312085a686a4869495642154a062a4526452 box36647_7_gram175_run8_eq (run_from_eq row36647Orientation.signs 8 37 0x21a0a120a210a083a342a061438260528210321082a99854815480413120321085a68654815485a68654a961506140513120321085a6865443a885a682a681a6a465a1658694a964956486549154615464526152425150213120 box36647_7_gram175_run16_eq (run_from_eq row36647Orientation.signs 8 29 0x21a0a120a210a083a342a061438260528210321082a99854815480413120321085a68654815485a68654a961506140513120321085a6865443a885a682a681a6a465a1658694a9649564 box36647_7_gram175_run24_eq (run_from_eq row36647Orientation.signs 8 21 0x21a0a120a210a083a342a061438260528210321082a99854815480413120321085a68654815485a68654a961506140513120321085a6865443a8 box36647_7_gram175_run32_eq (run_from_eq row36647Orientation.signs 8 13 0x21a0a120a210a083a342a061438260528210321082a99854815480413120321085a68654815485a68654 box36647_7_gram175_run40_eq (run_from_eq row36647Orientation.signs 8 5 0x21a0a120a210a083a342a061438260528210321082a998548154 box36647_7_gram175_run48_eq (box36647_7_gram175_run56_eq)))))))

def box36647_7_gram175 : Tree 11 := .close 61 0x21a0a120a210a083a342a061438260528210321082a99854815480413120321085a68654815485a68654a961506140513120321085a6865443a885a682a681a6a465a1658694a96495648654915461546452615242515021312085a686a4869495642154a062a45264526052425121a69276a465a26542657652
private theorem box36647_7_gram175_checked : box36647_7_gram175.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram174_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram175_run (by decide +kernel)

private def box36647_7_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram174_right.bind (run row36647Orientation.signs 8 0x615240515021312021544251216521a66194a96491546152a05282a621a69276a2654265956450627652))).map Grid.toRows)
private def box36647_7_gram176_run0 : Option (Grid 11) := box36647_7_gram176_run0Rows.map Grid.ofRows
private theorem box36647_7_gram176_run0_eq : (box36647_7_gram174_right.bind (run row36647Orientation.signs 8 0x615240515021312021544251216521a66194a96491546152a05282a621a69276a2654265956450627652)) = box36647_7_gram176_run0 := by decide +kernel

private def box36647_7_gram176_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram176_run0.bind (run row36647Orientation.signs 8 0x615240515021312021544251216521a66194a96491546152a052))).map Grid.toRows)
private def box36647_7_gram176_run8 : Option (Grid 11) := box36647_7_gram176_run8Rows.map Grid.ofRows
private theorem box36647_7_gram176_run8_eq : (box36647_7_gram176_run0.bind (run row36647Orientation.signs 8 0x615240515021312021544251216521a66194a96491546152a052)) = box36647_7_gram176_run8 := by decide +kernel

private def box36647_7_gram176_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram176_run8.bind (run row36647Orientation.signs 5 0x61524051502131202154))).map Grid.toRows)
private def box36647_7_gram176_run16 : Option (Grid 11) := box36647_7_gram176_run16Rows.map Grid.ofRows
private theorem box36647_7_gram176_run16_eq : (box36647_7_gram176_run8.bind (run row36647Orientation.signs 5 0x61524051502131202154)) = box36647_7_gram176_run16 := by decide +kernel

private theorem box36647_7_gram176_run : box36647_7_gram174_right.bind (run row36647Orientation.signs 21 0x615240515021312021544251216521a66194a96491546152a05282a621a69276a2654265956450627652) = box36647_7_gram176_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x615240515021312021544251216521a66194a96491546152a05282a621a69276a2654265956450627652 box36647_7_gram176_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x615240515021312021544251216521a66194a96491546152a052 box36647_7_gram176_run8_eq (box36647_7_gram176_run16_eq))

private def box36647_7_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram176_run16 0 0 4 6 (-184985290096839) false).map Grid.toRows)
private def box36647_7_gram176_left : Option (Grid 11) := box36647_7_gram176_leftRows.map Grid.ofRows
private theorem box36647_7_gram176_left_eq : splitChild? row36647Orientation.signs box36647_7_gram176_run16 0 0 4 6 (-184985290096839) false = box36647_7_gram176_left := by decide +kernel

private def box36647_7_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram176_run16 0 0 4 6 (-184985290096839) true).map Grid.toRows)
private def box36647_7_gram176_right : Option (Grid 11) := box36647_7_gram176_rightRows.map Grid.ofRows
private theorem box36647_7_gram176_right_eq : splitChild? row36647Orientation.signs box36647_7_gram176_run16 0 0 4 6 (-184985290096839) true = box36647_7_gram176_right := by decide +kernel

private def box36647_7_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram176_left.bind (run row36647Orientation.signs 8 0xa120a210a083a342a06143a8a498a39293826052a9615061821082a981a9985492549154a9618041321085a681a6a465a16586949564615431203210))).map Grid.toRows)
private def box36647_7_gram177_run0 : Option (Grid 11) := box36647_7_gram177_run0Rows.map Grid.ofRows
private theorem box36647_7_gram177_run0_eq : (box36647_7_gram176_left.bind (run row36647Orientation.signs 8 0xa120a210a083a342a06143a8a498a39293826052a9615061821082a981a9985492549154a9618041321085a681a6a465a16586949564615431203210)) = box36647_7_gram177_run0 := by decide +kernel

private def box36647_7_gram177_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram177_run0.bind (run row36647Orientation.signs 8 0xa120a210a083a342a06143a8a498a39293826052a9615061821082a981a9985492549154a9618041321085a6))).map Grid.toRows)
private def box36647_7_gram177_run8 : Option (Grid 11) := box36647_7_gram177_run8Rows.map Grid.ofRows
private theorem box36647_7_gram177_run8_eq : (box36647_7_gram177_run0.bind (run row36647Orientation.signs 8 0xa120a210a083a342a06143a8a498a39293826052a9615061821082a981a9985492549154a9618041321085a6)) = box36647_7_gram177_run8 := by decide +kernel

private def box36647_7_gram177_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram177_run8.bind (run row36647Orientation.signs 8 0xa120a210a083a342a06143a8a498a39293826052a9615061821082a9))).map Grid.toRows)
private def box36647_7_gram177_run16 : Option (Grid 11) := box36647_7_gram177_run16Rows.map Grid.ofRows
private theorem box36647_7_gram177_run16_eq : (box36647_7_gram177_run8.bind (run row36647Orientation.signs 8 0xa120a210a083a342a06143a8a498a39293826052a9615061821082a9)) = box36647_7_gram177_run16 := by decide +kernel

private def box36647_7_gram177_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram177_run16.bind (run row36647Orientation.signs 6 0xa120a210a083a342a06143a8))).map Grid.toRows)
private def box36647_7_gram177_run24 : Option (Grid 11) := box36647_7_gram177_run24Rows.map Grid.ofRows
private theorem box36647_7_gram177_run24_eq : (box36647_7_gram177_run16.bind (run row36647Orientation.signs 6 0xa120a210a083a342a06143a8)) = box36647_7_gram177_run24 := by decide +kernel

private theorem box36647_7_gram177_run : box36647_7_gram176_left.bind (run row36647Orientation.signs 30 0xa120a210a083a342a06143a8a498a39293826052a9615061821082a981a9985492549154a9618041321085a681a6a465a16586949564615431203210) = box36647_7_gram177_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0xa120a210a083a342a06143a8a498a39293826052a9615061821082a981a9985492549154a9618041321085a681a6a465a16586949564615431203210 box36647_7_gram177_run0_eq (run_from_eq row36647Orientation.signs 8 14 0xa120a210a083a342a06143a8a498a39293826052a9615061821082a981a9985492549154a9618041321085a6 box36647_7_gram177_run8_eq (run_from_eq row36647Orientation.signs 8 6 0xa120a210a083a342a06143a8a498a39293826052a9615061821082a9 box36647_7_gram177_run16_eq (box36647_7_gram177_run24_eq)))

def box36647_7_gram177 : Tree 11 := .close 30 0xa120a210a083a342a06143a8a498a39293826052a9615061821082a981a9985492549154a9618041321085a681a6a465a16586949564615431203210
private theorem box36647_7_gram177_checked : box36647_7_gram177.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram176_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram177_run (by decide +kernel)

private def box36647_7_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram176_right.bind (run row36647Orientation.signs 5 0x52645461654142656154))).map Grid.toRows)
private def box36647_7_gram178_run0 : Option (Grid 11) := box36647_7_gram178_run0Rows.map Grid.ofRows
private theorem box36647_7_gram178_run0_eq : (box36647_7_gram176_right.bind (run row36647Orientation.signs 5 0x52645461654142656154)) = box36647_7_gram178_run0 := by decide +kernel

private theorem box36647_7_gram178_run : box36647_7_gram176_right.bind (run row36647Orientation.signs 5 0x52645461654142656154) = box36647_7_gram178_run0 :=
  box36647_7_gram178_run0_eq

def box36647_7_gram178 : Tree 11 := .close 5 0x52645461654142656154
private theorem box36647_7_gram178_checked : box36647_7_gram178.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram176_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram178_run (by decide +kernel)

def box36647_7_gram176 : Tree 11 := .split 21 0x615240515021312021544251216521a66194a96491546152a05282a621a69276a2654265956450627652 4 6 (-184985290096839) box36647_7_gram177 box36647_7_gram178
private theorem box36647_7_gram176_checked : box36647_7_gram176.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram174_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram176_run box36647_7_gram176_left_eq box36647_7_gram176_right_eq box36647_7_gram177_checked box36647_7_gram178_checked

def box36647_7_gram174 : Tree 11 := .split 3 0x619491549564 5 6 (134299832650932) box36647_7_gram175 box36647_7_gram176
private theorem box36647_7_gram174_checked : box36647_7_gram174.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram168_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram174_run box36647_7_gram174_left_eq box36647_7_gram174_right_eq box36647_7_gram175_checked box36647_7_gram176_checked

def box36647_7_gram168 : Tree 11 := .split 2 0x42a6a265 4 5 (32928917759122) box36647_7_gram169 box36647_7_gram174
private theorem box36647_7_gram168_checked : box36647_7_gram168.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram158_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram168_run box36647_7_gram168_left_eq box36647_7_gram168_right_eq box36647_7_gram169_checked box36647_7_gram174_checked

def box36647_7_gram158 : Tree 11 := .split 3 0x9864a4968694 5 6 (121628468289456) box36647_7_gram159 box36647_7_gram168
private theorem box36647_7_gram158_checked : box36647_7_gram158.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram157_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram158_run box36647_7_gram158_left_eq box36647_7_gram158_right_eq box36647_7_gram159_checked box36647_7_gram168_checked

private def box36647_7_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram157_right.bind (run row36647Orientation.signs 6 0x6194915442a621a661949564))).map Grid.toRows)
private def box36647_7_gram179_run0 : Option (Grid 11) := box36647_7_gram179_run0Rows.map Grid.ofRows
private theorem box36647_7_gram179_run0_eq : (box36647_7_gram157_right.bind (run row36647Orientation.signs 6 0x6194915442a621a661949564)) = box36647_7_gram179_run0 := by decide +kernel

private theorem box36647_7_gram179_run : box36647_7_gram157_right.bind (run row36647Orientation.signs 6 0x6194915442a621a661949564) = box36647_7_gram179_run0 :=
  box36647_7_gram179_run0_eq

private def box36647_7_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram179_run0 0 0 5 6 (121628468289456) false).map Grid.toRows)
private def box36647_7_gram179_left : Option (Grid 11) := box36647_7_gram179_leftRows.map Grid.ofRows
private theorem box36647_7_gram179_left_eq : splitChild? row36647Orientation.signs box36647_7_gram179_run0 0 0 5 6 (121628468289456) false = box36647_7_gram179_left := by decide +kernel

private def box36647_7_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram179_run0 0 0 5 6 (121628468289456) true).map Grid.toRows)
private def box36647_7_gram179_right : Option (Grid 11) := box36647_7_gram179_rightRows.map Grid.ofRows
private theorem box36647_7_gram179_right_eq : splitChild? row36647Orientation.signs box36647_7_gram179_run0 0 0 5 6 (121628468289456) true = box36647_7_gram179_right := by decide +kernel

private def box36647_7_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram179_left.bind (run row36647Orientation.signs 8 0x65415462645261526542425142a621a6a465a265))).map Grid.toRows)
private def box36647_7_gram180_run0 : Option (Grid 11) := box36647_7_gram180_run0Rows.map Grid.ofRows
private theorem box36647_7_gram180_run0_eq : (box36647_7_gram179_left.bind (run row36647Orientation.signs 8 0x65415462645261526542425142a621a6a465a265)) = box36647_7_gram180_run0 := by decide +kernel

private def box36647_7_gram180_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram180_run0.bind (run row36647Orientation.signs 2 0x65415462))).map Grid.toRows)
private def box36647_7_gram180_run8 : Option (Grid 11) := box36647_7_gram180_run8Rows.map Grid.ofRows
private theorem box36647_7_gram180_run8_eq : (box36647_7_gram180_run0.bind (run row36647Orientation.signs 2 0x65415462)) = box36647_7_gram180_run8 := by decide +kernel

private theorem box36647_7_gram180_run : box36647_7_gram179_left.bind (run row36647Orientation.signs 10 0x65415462645261526542425142a621a6a465a265) = box36647_7_gram180_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x65415462645261526542425142a621a6a465a265 box36647_7_gram180_run0_eq (box36647_7_gram180_run8_eq)

def box36647_7_gram180 : Tree 11 := .close 10 0x65415462645261526542425142a621a6a465a265
private theorem box36647_7_gram180_checked : box36647_7_gram180.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram179_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram180_run (by decide +kernel)

private def box36647_7_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram179_right.bind (run row36647Orientation.signs 8 0x615454626152654242514265216561949154645261526542425121a6a265426595646152))).map Grid.toRows)
private def box36647_7_gram181_run0 : Option (Grid 11) := box36647_7_gram181_run0Rows.map Grid.ofRows
private theorem box36647_7_gram181_run0_eq : (box36647_7_gram179_right.bind (run row36647Orientation.signs 8 0x615454626152654242514265216561949154645261526542425121a6a265426595646152)) = box36647_7_gram181_run0 := by decide +kernel

private def box36647_7_gram181_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram181_run0.bind (run row36647Orientation.signs 8 0x6154546261526542425142652165619491546452))).map Grid.toRows)
private def box36647_7_gram181_run8 : Option (Grid 11) := box36647_7_gram181_run8Rows.map Grid.ofRows
private theorem box36647_7_gram181_run8_eq : (box36647_7_gram181_run0.bind (run row36647Orientation.signs 8 0x6154546261526542425142652165619491546452)) = box36647_7_gram181_run8 := by decide +kernel

private def box36647_7_gram181_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram181_run8.bind (run row36647Orientation.signs 2 0x61545462))).map Grid.toRows)
private def box36647_7_gram181_run16 : Option (Grid 11) := box36647_7_gram181_run16Rows.map Grid.ofRows
private theorem box36647_7_gram181_run16_eq : (box36647_7_gram181_run8.bind (run row36647Orientation.signs 2 0x61545462)) = box36647_7_gram181_run16 := by decide +kernel

private theorem box36647_7_gram181_run : box36647_7_gram179_right.bind (run row36647Orientation.signs 18 0x615454626152654242514265216561949154645261526542425121a6a265426595646152) = box36647_7_gram181_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x615454626152654242514265216561949154645261526542425121a6a265426595646152 box36647_7_gram181_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x6154546261526542425142652165619491546452 box36647_7_gram181_run8_eq (box36647_7_gram181_run16_eq))

def box36647_7_gram181 : Tree 11 := .close 18 0x615454626152654242514265216561949154645261526542425121a6a265426595646152
private theorem box36647_7_gram181_checked : box36647_7_gram181.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram179_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram181_run (by decide +kernel)

def box36647_7_gram179 : Tree 11 := .split 6 0x6194915442a621a661949564 5 6 (121628468289456) box36647_7_gram180 box36647_7_gram181
private theorem box36647_7_gram179_checked : box36647_7_gram179.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram157_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram179_run box36647_7_gram179_left_eq box36647_7_gram179_right_eq box36647_7_gram180_checked box36647_7_gram181_checked

def box36647_7_gram157 : Tree 11 := .split 0 0x0 4 6 (-172313925735363) box36647_7_gram158 box36647_7_gram179
theorem box36647_7_gram157_checked : box36647_7_gram157.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram127_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram157_run box36647_7_gram157_left_eq box36647_7_gram157_right_eq box36647_7_gram158_checked box36647_7_gram179_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
