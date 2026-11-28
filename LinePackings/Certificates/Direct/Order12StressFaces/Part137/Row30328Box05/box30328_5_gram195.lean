module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box05.Bounds

/-! # Gram checks for row 30328 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_5_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram77_right.bind (run row30328Orientation.signs 3 0x605265b765a7))).map Grid.toRows)
private def box30328_5_gram195_run0 : Option (Grid 12) := box30328_5_gram195_run0Rows.map Grid.ofRows
private theorem box30328_5_gram195_run0_eq : (box30328_5_gram77_right.bind (run row30328Orientation.signs 3 0x605265b765a7)) = box30328_5_gram195_run0 := by decide +kernel

private theorem box30328_5_gram195_run : box30328_5_gram77_right.bind (run row30328Orientation.signs 3 0x605265b765a7) = box30328_5_gram195_run0 :=
  box30328_5_gram195_run0_eq

private def box30328_5_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram195_run0 0 0 0 5 (157744806918971) false).map Grid.toRows)
private def box30328_5_gram195_left : Option (Grid 12) := box30328_5_gram195_leftRows.map Grid.ofRows
private theorem box30328_5_gram195_left_eq : splitChild? row30328Orientation.signs box30328_5_gram195_run0 0 0 0 5 (157744806918971) false = box30328_5_gram195_left := by decide +kernel

private def box30328_5_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram195_run0 0 0 0 5 (157744806918971) true).map Grid.toRows)
private def box30328_5_gram195_right : Option (Grid 12) := box30328_5_gram195_rightRows.map Grid.ofRows
private theorem box30328_5_gram195_right_eq : splitChild? row30328Orientation.signs box30328_5_gram195_run0 0 0 0 5 (157744806918971) true = box30328_5_gram195_right := by decide +kernel

private def box30328_5_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram195_left.bind (run row30328Orientation.signs 21 0xba50b0a7a076a6b5b0a5ba756052a05165707560a120a0765076a6b5ba75a062b0526052a05165702150))).map Grid.toRows)
private def box30328_5_gram196_run0 : Option (Grid 12) := box30328_5_gram196_run0Rows.map Grid.ofRows
private theorem box30328_5_gram196_run0_eq : (box30328_5_gram195_left.bind (run row30328Orientation.signs 21 0xba50b0a7a076a6b5b0a5ba756052a05165707560a120a0765076a6b5ba75a062b0526052a05165702150)) = box30328_5_gram196_run0 := by decide +kernel

private theorem box30328_5_gram196_run : box30328_5_gram195_left.bind (run row30328Orientation.signs 21 0xba50b0a7a076a6b5b0a5ba756052a05165707560a120a0765076a6b5ba75a062b0526052a05165702150) = box30328_5_gram196_run0 :=
  box30328_5_gram196_run0_eq

def box30328_5_gram196 : Tree 12 := .close 21 0xba50b0a7a076a6b5b0a5ba756052a05165707560a120a0765076a6b5ba75a062b0526052a05165702150
private theorem box30328_5_gram196_checked : box30328_5_gram196.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram195_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram196_run (by decide +kernel)

private def box30328_5_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram195_right.bind (run row30328Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30328_5_gram197_run0 : Option (Grid 12) := box30328_5_gram197_run0Rows.map Grid.ofRows
private theorem box30328_5_gram197_run0_eq : (box30328_5_gram195_right.bind (run row30328Orientation.signs 1 0x6052)) = box30328_5_gram197_run0 := by decide +kernel

private theorem box30328_5_gram197_run : box30328_5_gram195_right.bind (run row30328Orientation.signs 1 0x6052) = box30328_5_gram197_run0 :=
  box30328_5_gram197_run0_eq

private def box30328_5_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram197_run0 0 0 0 7 (63442039038289) false).map Grid.toRows)
private def box30328_5_gram197_left : Option (Grid 12) := box30328_5_gram197_leftRows.map Grid.ofRows
private theorem box30328_5_gram197_left_eq : splitChild? row30328Orientation.signs box30328_5_gram197_run0 0 0 0 7 (63442039038289) false = box30328_5_gram197_left := by decide +kernel

private def box30328_5_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram197_run0 0 0 0 7 (63442039038289) true).map Grid.toRows)
private def box30328_5_gram197_right : Option (Grid 12) := box30328_5_gram197_rightRows.map Grid.ofRows
private theorem box30328_5_gram197_right_eq : splitChild? row30328Orientation.signs box30328_5_gram197_run0 0 0 0 7 (63442039038289) true = box30328_5_gram197_right := by decide +kernel

private def box30328_5_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram197_left.bind (run row30328Orientation.signs 10 0x7650652060755062657075606520506260526570))).map Grid.toRows)
private def box30328_5_gram198_run0 : Option (Grid 12) := box30328_5_gram198_run0Rows.map Grid.ofRows
private theorem box30328_5_gram198_run0_eq : (box30328_5_gram197_left.bind (run row30328Orientation.signs 10 0x7650652060755062657075606520506260526570)) = box30328_5_gram198_run0 := by decide +kernel

private theorem box30328_5_gram198_run : box30328_5_gram197_left.bind (run row30328Orientation.signs 10 0x7650652060755062657075606520506260526570) = box30328_5_gram198_run0 :=
  box30328_5_gram198_run0_eq

def box30328_5_gram198 : Tree 12 := .close 10 0x7650652060755062657075606520506260526570
private theorem box30328_5_gram198_checked : box30328_5_gram198.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram197_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram198_run (by decide +kernel)

private def box30328_5_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram197_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_5_gram199_run0 : Option (Grid 12) := box30328_5_gram199_run0Rows.map Grid.ofRows
private theorem box30328_5_gram199_run0_eq : (box30328_5_gram197_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_5_gram199_run0 := by decide +kernel

private theorem box30328_5_gram199_run : box30328_5_gram197_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_5_gram199_run0 :=
  box30328_5_gram199_run0_eq

private def box30328_5_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram199_run0 0 0 5 7 (-72219699625389) false).map Grid.toRows)
private def box30328_5_gram199_left : Option (Grid 12) := box30328_5_gram199_leftRows.map Grid.ofRows
private theorem box30328_5_gram199_left_eq : splitChild? row30328Orientation.signs box30328_5_gram199_run0 0 0 5 7 (-72219699625389) false = box30328_5_gram199_left := by decide +kernel

private def box30328_5_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram199_run0 0 0 5 7 (-72219699625389) true).map Grid.toRows)
private def box30328_5_gram199_right : Option (Grid 12) := box30328_5_gram199_rightRows.map Grid.ofRows
private theorem box30328_5_gram199_right_eq : splitChild? row30328Orientation.signs box30328_5_gram199_run0 0 0 5 7 (-72219699625389) true = box30328_5_gram199_right := by decide +kernel

private def box30328_5_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram199_left.bind (run row30328Orientation.signs 4 0x807365b787b5ba75))).map Grid.toRows)
private def box30328_5_gram200_run0 : Option (Grid 12) := box30328_5_gram200_run0Rows.map Grid.ofRows
private theorem box30328_5_gram200_run0_eq : (box30328_5_gram199_left.bind (run row30328Orientation.signs 4 0x807365b787b5ba75)) = box30328_5_gram200_run0 := by decide +kernel

private theorem box30328_5_gram200_run : box30328_5_gram199_left.bind (run row30328Orientation.signs 4 0x807365b787b5ba75) = box30328_5_gram200_run0 :=
  box30328_5_gram200_run0_eq

private def box30328_5_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram200_run0 0 0 0 5 (181320498889141) false).map Grid.toRows)
private def box30328_5_gram200_left : Option (Grid 12) := box30328_5_gram200_leftRows.map Grid.ofRows
private theorem box30328_5_gram200_left_eq : splitChild? row30328Orientation.signs box30328_5_gram200_run0 0 0 0 5 (181320498889141) false = box30328_5_gram200_left := by decide +kernel

private def box30328_5_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram200_run0 0 0 0 5 (181320498889141) true).map Grid.toRows)
private def box30328_5_gram200_right : Option (Grid 12) := box30328_5_gram200_rightRows.map Grid.ofRows
private theorem box30328_5_gram200_right_eq : splitChild? row30328Orientation.signs box30328_5_gram200_run0 0 0 0 5 (181320498889141) true = box30328_5_gram200_right := by decide +kernel

private def box30328_5_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram200_left.bind (run row30328Orientation.signs 32 0x807570838073805282a08760865065208210a8b780736052a05165708760a12082b6b2a6a076a6b58675876580656052a05165706520867560526570652060522150))).map Grid.toRows)
private def box30328_5_gram201_run0 : Option (Grid 12) := box30328_5_gram201_run0Rows.map Grid.ofRows
private theorem box30328_5_gram201_run0_eq : (box30328_5_gram200_left.bind (run row30328Orientation.signs 32 0x807570838073805282a08760865065208210a8b780736052a05165708760a12082b6b2a6a076a6b58675876580656052a05165706520867560526570652060522150)) = box30328_5_gram201_run0 := by decide +kernel

private def box30328_5_gram201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram201_run0.bind (run row30328Orientation.signs 1 0x8075))).map Grid.toRows)
private def box30328_5_gram201_run32 : Option (Grid 12) := box30328_5_gram201_run32Rows.map Grid.ofRows
private theorem box30328_5_gram201_run32_eq : (box30328_5_gram201_run0.bind (run row30328Orientation.signs 1 0x8075)) = box30328_5_gram201_run32 := by decide +kernel

private theorem box30328_5_gram201_run : box30328_5_gram200_left.bind (run row30328Orientation.signs 33 0x807570838073805282a08760865065208210a8b780736052a05165708760a12082b6b2a6a076a6b58675876580656052a05165706520867560526570652060522150) = box30328_5_gram201_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x807570838073805282a08760865065208210a8b780736052a05165708760a12082b6b2a6a076a6b58675876580656052a05165706520867560526570652060522150 box30328_5_gram201_run0_eq (box30328_5_gram201_run32_eq)

def box30328_5_gram201 : Tree 12 := .close 33 0x807570838073805282a08760865065208210a8b780736052a05165708760a12082b6b2a6a076a6b58675876580656052a05165706520867560526570652060522150
private theorem box30328_5_gram201_checked : box30328_5_gram201.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram200_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram201_run (by decide +kernel)

private def box30328_5_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram200_right.bind (run row30328Orientation.signs 10 0x876565206052652072b5a0526052b25121506520))).map Grid.toRows)
private def box30328_5_gram202_run0 : Option (Grid 12) := box30328_5_gram202_run0Rows.map Grid.ofRows
private theorem box30328_5_gram202_run0_eq : (box30328_5_gram200_right.bind (run row30328Orientation.signs 10 0x876565206052652072b5a0526052b25121506520)) = box30328_5_gram202_run0 := by decide +kernel

private theorem box30328_5_gram202_run : box30328_5_gram200_right.bind (run row30328Orientation.signs 10 0x876565206052652072b5a0526052b25121506520) = box30328_5_gram202_run0 :=
  box30328_5_gram202_run0_eq

private def box30328_5_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram202_run0 0 0 0 7 (87017731008459) false).map Grid.toRows)
private def box30328_5_gram202_left : Option (Grid 12) := box30328_5_gram202_leftRows.map Grid.ofRows
private theorem box30328_5_gram202_left_eq : splitChild? row30328Orientation.signs box30328_5_gram202_run0 0 0 0 7 (87017731008459) false = box30328_5_gram202_left := by decide +kernel

private def box30328_5_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram202_run0 0 0 0 7 (87017731008459) true).map Grid.toRows)
private def box30328_5_gram202_right : Option (Grid 12) := box30328_5_gram202_rightRows.map Grid.ofRows
private theorem box30328_5_gram202_right_eq : splitChild? row30328Orientation.signs box30328_5_gram202_run0 0 0 0 7 (87017731008459) true = box30328_5_gram202_right := by decide +kernel

private def box30328_5_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram202_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
private def box30328_5_gram203_run0 : Option (Grid 12) := box30328_5_gram203_run0Rows.map Grid.ofRows
private theorem box30328_5_gram203_run0_eq : (box30328_5_gram202_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_5_gram203_run0 := by decide +kernel

private theorem box30328_5_gram203_run : box30328_5_gram202_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_5_gram203_run0 :=
  box30328_5_gram203_run0_eq

private def box30328_5_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram203_run0 0 0 5 7 (-93063421740124) false).map Grid.toRows)
private def box30328_5_gram203_left : Option (Grid 12) := box30328_5_gram203_leftRows.map Grid.ofRows
private theorem box30328_5_gram203_left_eq : splitChild? row30328Orientation.signs box30328_5_gram203_run0 0 0 5 7 (-93063421740124) false = box30328_5_gram203_left := by decide +kernel

private def box30328_5_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram203_run0 0 0 5 7 (-93063421740124) true).map Grid.toRows)
private def box30328_5_gram203_right : Option (Grid 12) := box30328_5_gram203_rightRows.map Grid.ofRows
private theorem box30328_5_gram203_right_eq : splitChild? row30328Orientation.signs box30328_5_gram203_run0 0 0 5 7 (-93063421740124) true = box30328_5_gram203_right := by decide +kernel

private def box30328_5_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram203_left.bind (run row30328Orientation.signs 20 0x71a58765a152605272a0713065203120a076a2b572b5605232706520b2a6605272a0a6b765b7ba75))).map Grid.toRows)
private def box30328_5_gram204_run0 : Option (Grid 12) := box30328_5_gram204_run0Rows.map Grid.ofRows
private theorem box30328_5_gram204_run0_eq : (box30328_5_gram203_left.bind (run row30328Orientation.signs 20 0x71a58765a152605272a0713065203120a076a2b572b5605232706520b2a6605272a0a6b765b7ba75)) = box30328_5_gram204_run0 := by decide +kernel

private theorem box30328_5_gram204_run : box30328_5_gram203_left.bind (run row30328Orientation.signs 20 0x71a58765a152605272a0713065203120a076a2b572b5605232706520b2a6605272a0a6b765b7ba75) = box30328_5_gram204_run0 :=
  box30328_5_gram204_run0_eq

private def box30328_5_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram204_run0 0 0 0 5 (193108344874226) false).map Grid.toRows)
private def box30328_5_gram204_left : Option (Grid 12) := box30328_5_gram204_leftRows.map Grid.ofRows
private theorem box30328_5_gram204_left_eq : splitChild? row30328Orientation.signs box30328_5_gram204_run0 0 0 0 5 (193108344874226) false = box30328_5_gram204_left := by decide +kernel

private def box30328_5_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram204_run0 0 0 0 5 (193108344874226) true).map Grid.toRows)
private def box30328_5_gram204_right : Option (Grid 12) := box30328_5_gram204_rightRows.map Grid.ofRows
private theorem box30328_5_gram204_right_eq : splitChild? row30328Orientation.signs box30328_5_gram204_run0 0 0 0 5 (193108344874226) true = box30328_5_gram204_right := by decide +kernel

private def box30328_5_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram204_left.bind (run row30328Orientation.signs 17 0x60b880b6b0a5b075b0658073a072b0526052a0515021867065702170725021506520))).map Grid.toRows)
private def box30328_5_gram205_run0 : Option (Grid 12) := box30328_5_gram205_run0Rows.map Grid.ofRows
private theorem box30328_5_gram205_run0_eq : (box30328_5_gram204_left.bind (run row30328Orientation.signs 17 0x60b880b6b0a5b075b0658073a072b0526052a0515021867065702170725021506520)) = box30328_5_gram205_run0 := by decide +kernel

private theorem box30328_5_gram205_run : box30328_5_gram204_left.bind (run row30328Orientation.signs 17 0x60b880b6b0a5b075b0658073a072b0526052a0515021867065702170725021506520) = box30328_5_gram205_run0 :=
  box30328_5_gram205_run0_eq

def box30328_5_gram205 : Tree 12 := .close 17 0x60b880b6b0a5b075b0658073a072b0526052a0515021867065702170725021506520
private theorem box30328_5_gram205_checked : box30328_5_gram205.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram204_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram205_run (by decide +kernel)

private def box30328_5_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram204_right.bind (run row30328Orientation.signs 29 0x807380a2a072a832a051827032707210a8b782b6a2b572b571a58675b275a1758765827380736572a37232707120721072b571a5a152b2512150))).map Grid.toRows)
private def box30328_5_gram206_run0 : Option (Grid 12) := box30328_5_gram206_run0Rows.map Grid.ofRows
private theorem box30328_5_gram206_run0_eq : (box30328_5_gram204_right.bind (run row30328Orientation.signs 29 0x807380a2a072a832a051827032707210a8b782b6a2b572b571a58675b275a1758765827380736572a37232707120721072b571a5a152b2512150)) = box30328_5_gram206_run0 := by decide +kernel

private theorem box30328_5_gram206_run : box30328_5_gram204_right.bind (run row30328Orientation.signs 29 0x807380a2a072a832a051827032707210a8b782b6a2b572b571a58675b275a1758765827380736572a37232707120721072b571a5a152b2512150) = box30328_5_gram206_run0 :=
  box30328_5_gram206_run0_eq

def box30328_5_gram206 : Tree 12 := .close 29 0x807380a2a072a832a051827032707210a8b782b6a2b572b571a58675b275a1758765827380736572a37232707120721072b571a5a152b2512150
private theorem box30328_5_gram206_checked : box30328_5_gram206.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram204_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram206_run (by decide +kernel)

def box30328_5_gram204 : Tree 12 := .split 20 0x71a58765a152605272a0713065203120a076a2b572b5605232706520b2a6605272a0a6b765b7ba75 0 5 (193108344874226) box30328_5_gram205 box30328_5_gram206
private theorem box30328_5_gram204_checked : box30328_5_gram204.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram203_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram204_run box30328_5_gram204_left_eq box30328_5_gram204_right_eq box30328_5_gram205_checked box30328_5_gram206_checked

private def box30328_5_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram203_right.bind (run row30328Orientation.signs 13 0x60b8b0a780b6a076a6b5ba758675b0756075b065b06250626570))).map Grid.toRows)
private def box30328_5_gram207_run0 : Option (Grid 12) := box30328_5_gram207_run0Rows.map Grid.ofRows
private theorem box30328_5_gram207_run0_eq : (box30328_5_gram203_right.bind (run row30328Orientation.signs 13 0x60b8b0a780b6a076a6b5ba758675b0756075b065b06250626570)) = box30328_5_gram207_run0 := by decide +kernel

private theorem box30328_5_gram207_run : box30328_5_gram203_right.bind (run row30328Orientation.signs 13 0x60b8b0a780b6a076a6b5ba758675b0756075b065b06250626570) = box30328_5_gram207_run0 :=
  box30328_5_gram207_run0_eq

def box30328_5_gram207 : Tree 12 := .close 13 0x60b8b0a780b6a076a6b5ba758675b0756075b065b06250626570
private theorem box30328_5_gram207_checked : box30328_5_gram207.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram203_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram207_run (by decide +kernel)

def box30328_5_gram203 : Tree 12 := .split 1 0x8073 5 7 (-93063421740124) box30328_5_gram204 box30328_5_gram207
private theorem box30328_5_gram203_checked : box30328_5_gram203.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram202_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram203_run box30328_5_gram203_left_eq box30328_5_gram203_right_eq box30328_5_gram204_checked box30328_5_gram207_checked

private def box30328_5_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram202_right.bind (run row30328Orientation.signs 15 0x8073805282a087608230a8b782b68073867087608675a073807360523270))).map Grid.toRows)
private def box30328_5_gram208_run0 : Option (Grid 12) := box30328_5_gram208_run0Rows.map Grid.ofRows
private theorem box30328_5_gram208_run0_eq : (box30328_5_gram202_right.bind (run row30328Orientation.signs 15 0x8073805282a087608230a8b782b68073867087608675a073807360523270)) = box30328_5_gram208_run0 := by decide +kernel

private theorem box30328_5_gram208_run : box30328_5_gram202_right.bind (run row30328Orientation.signs 15 0x8073805282a087608230a8b782b68073867087608675a073807360523270) = box30328_5_gram208_run0 :=
  box30328_5_gram208_run0_eq

def box30328_5_gram208 : Tree 12 := .close 15 0x8073805282a087608230a8b782b68073867087608675a073807360523270
private theorem box30328_5_gram208_checked : box30328_5_gram208.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram202_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram208_run (by decide +kernel)

def box30328_5_gram202 : Tree 12 := .split 10 0x876565206052652072b5a0526052b25121506520 0 7 (87017731008459) box30328_5_gram203 box30328_5_gram208
private theorem box30328_5_gram202_checked : box30328_5_gram202.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram200_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram202_run box30328_5_gram202_left_eq box30328_5_gram202_right_eq box30328_5_gram203_checked box30328_5_gram208_checked

def box30328_5_gram200 : Tree 12 := .split 4 0x807365b787b5ba75 0 5 (181320498889141) box30328_5_gram201 box30328_5_gram202
private theorem box30328_5_gram200_checked : box30328_5_gram200.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram199_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram200_run box30328_5_gram200_left_eq box30328_5_gram200_right_eq box30328_5_gram201_checked box30328_5_gram202_checked

private def box30328_5_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram199_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_5_gram209_run0 : Option (Grid 12) := box30328_5_gram209_run0Rows.map Grid.ofRows
private theorem box30328_5_gram209_run0_eq : (box30328_5_gram199_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_5_gram209_run0 := by decide +kernel

private theorem box30328_5_gram209_run : box30328_5_gram199_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_5_gram209_run0 :=
  box30328_5_gram209_run0_eq

def box30328_5_gram209 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_5_gram209_checked : box30328_5_gram209.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram199_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram209_run (by decide +kernel)

def box30328_5_gram199 : Tree 12 := .split 1 0xa073 5 7 (-72219699625389) box30328_5_gram200 box30328_5_gram209
private theorem box30328_5_gram199_checked : box30328_5_gram199.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram197_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram199_run box30328_5_gram199_left_eq box30328_5_gram199_right_eq box30328_5_gram200_checked box30328_5_gram209_checked

def box30328_5_gram197 : Tree 12 := .split 1 0x6052 0 7 (63442039038289) box30328_5_gram198 box30328_5_gram199
private theorem box30328_5_gram197_checked : box30328_5_gram197.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram195_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram197_run box30328_5_gram197_left_eq box30328_5_gram197_right_eq box30328_5_gram198_checked box30328_5_gram199_checked

def box30328_5_gram195 : Tree 12 := .split 3 0x605265b765a7 0 5 (157744806918971) box30328_5_gram196 box30328_5_gram197
theorem box30328_5_gram195_checked : box30328_5_gram195.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram77_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram195_run box30328_5_gram195_left_eq box30328_5_gram195_right_eq box30328_5_gram196_checked box30328_5_gram197_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
