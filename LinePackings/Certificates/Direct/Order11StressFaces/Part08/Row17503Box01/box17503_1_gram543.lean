module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

/-! # Gram checks for row 17503 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_1_gram543_run : box17503_1_gram542_left.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram542_left :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram542_left

private def box17503_1_gram543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram542_left 0 0 8 10 (-117323378788146) false).map Grid.toRows)
private def box17503_1_gram543_left : Option (Grid 11) := box17503_1_gram543_leftRows.map Grid.ofRows
private theorem box17503_1_gram543_left_eq : splitChild? row17503Orientation.signs box17503_1_gram542_left 0 0 8 10 (-117323378788146) false = box17503_1_gram543_left := by decide +kernel

private def box17503_1_gram543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram542_left 0 0 8 10 (-117323378788146) true).map Grid.toRows)
private def box17503_1_gram543_right : Option (Grid 11) := box17503_1_gram543_rightRows.map Grid.ofRows
private theorem box17503_1_gram543_right_eq : splitChild? row17503Orientation.signs box17503_1_gram542_left 0 0 8 10 (-117323378788146) true = box17503_1_gram543_right := by decide +kernel

private def box17503_1_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram543_left.bind (run row17503Orientation.signs 4 0x91a882a5a28591a4))).map Grid.toRows)
private def box17503_1_gram544_run0 : Option (Grid 11) := box17503_1_gram544_run0Rows.map Grid.ofRows
private theorem box17503_1_gram544_run0_eq : (box17503_1_gram543_left.bind (run row17503Orientation.signs 4 0x91a882a5a28591a4)) = box17503_1_gram544_run0 := by decide +kernel

private theorem box17503_1_gram544_run : box17503_1_gram543_left.bind (run row17503Orientation.signs 4 0x91a882a5a28591a4) = box17503_1_gram544_run0 :=
  box17503_1_gram544_run0_eq

private def box17503_1_gram544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram544_run0 0 0 1 8 (119903842321146) false).map Grid.toRows)
private def box17503_1_gram544_left : Option (Grid 11) := box17503_1_gram544_leftRows.map Grid.ofRows
private theorem box17503_1_gram544_left_eq : splitChild? row17503Orientation.signs box17503_1_gram544_run0 0 0 1 8 (119903842321146) false = box17503_1_gram544_left := by decide +kernel

private def box17503_1_gram544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram544_run0 0 0 1 8 (119903842321146) true).map Grid.toRows)
private def box17503_1_gram544_right : Option (Grid 11) := box17503_1_gram544_rightRows.map Grid.ofRows
private theorem box17503_1_gram544_right_eq : splitChild? row17503Orientation.signs box17503_1_gram544_run0 0 0 1 8 (119903842321146) true = box17503_1_gram544_right := by decide +kernel

private def box17503_1_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram544_left.bind (run row17503Orientation.signs 6 0x4081903191a4a98193818031))).map Grid.toRows)
private def box17503_1_gram545_run0 : Option (Grid 11) := box17503_1_gram545_run0Rows.map Grid.ofRows
private theorem box17503_1_gram545_run0_eq : (box17503_1_gram544_left.bind (run row17503Orientation.signs 6 0x4081903191a4a98193818031)) = box17503_1_gram545_run0 := by decide +kernel

private theorem box17503_1_gram545_run : box17503_1_gram544_left.bind (run row17503Orientation.signs 6 0x4081903191a4a98193818031) = box17503_1_gram545_run0 :=
  box17503_1_gram545_run0_eq

private def box17503_1_gram545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram545_run0 0 0 1 10 (156200421425244) false).map Grid.toRows)
private def box17503_1_gram545_left : Option (Grid 11) := box17503_1_gram545_leftRows.map Grid.ofRows
private theorem box17503_1_gram545_left_eq : splitChild? row17503Orientation.signs box17503_1_gram545_run0 0 0 1 10 (156200421425244) false = box17503_1_gram545_left := by decide +kernel

private def box17503_1_gram545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram545_run0 0 0 1 10 (156200421425244) true).map Grid.toRows)
private def box17503_1_gram545_right : Option (Grid 11) := box17503_1_gram545_rightRows.map Grid.ofRows
private theorem box17503_1_gram545_right_eq : splitChild? row17503Orientation.signs box17503_1_gram545_run0 0 0 1 10 (156200421425244) true = box17503_1_gram545_right := by decide +kernel

private def box17503_1_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram545_left.bind (run row17503Orientation.signs 8 0x91a4504354a1a981438153a851a891a451a484a1a981a371))).map Grid.toRows)
private def box17503_1_gram546_run0 : Option (Grid 11) := box17503_1_gram546_run0Rows.map Grid.ofRows
private theorem box17503_1_gram546_run0_eq : (box17503_1_gram545_left.bind (run row17503Orientation.signs 8 0x91a4504354a1a981438153a851a891a451a484a1a981a371)) = box17503_1_gram546_run0 := by decide +kernel

private def box17503_1_gram546_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram546_run0.bind (run row17503Orientation.signs 4 0x91a4504354a1a981))).map Grid.toRows)
private def box17503_1_gram546_run8 : Option (Grid 11) := box17503_1_gram546_run8Rows.map Grid.ofRows
private theorem box17503_1_gram546_run8_eq : (box17503_1_gram546_run0.bind (run row17503Orientation.signs 4 0x91a4504354a1a981)) = box17503_1_gram546_run8 := by decide +kernel

private theorem box17503_1_gram546_run : box17503_1_gram545_left.bind (run row17503Orientation.signs 12 0x91a4504354a1a981438153a851a891a451a484a1a981a371) = box17503_1_gram546_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x91a4504354a1a981438153a851a891a451a484a1a981a371 box17503_1_gram546_run0_eq (box17503_1_gram546_run8_eq)

private def box17503_1_gram546_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram546_run8 0 0 8 10 (-130282393000512) false).map Grid.toRows)
private def box17503_1_gram546_left : Option (Grid 11) := box17503_1_gram546_leftRows.map Grid.ofRows
private theorem box17503_1_gram546_left_eq : splitChild? row17503Orientation.signs box17503_1_gram546_run8 0 0 8 10 (-130282393000512) false = box17503_1_gram546_left := by decide +kernel

private def box17503_1_gram546_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram546_run8 0 0 8 10 (-130282393000512) true).map Grid.toRows)
private def box17503_1_gram546_right : Option (Grid 11) := box17503_1_gram546_rightRows.map Grid.ofRows
private theorem box17503_1_gram546_right_eq : splitChild? row17503Orientation.signs box17503_1_gram546_run8 0 0 8 10 (-130282393000512) true = box17503_1_gram546_right := by decide +kernel

private def box17503_1_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram546_left.bind (run row17503Orientation.signs 8 0x82919281823191802130321032a921a9a2859052a981938192818231a321321091a4954392a1a98193813281218053a891a850a882a5a285))).map Grid.toRows)
private def box17503_1_gram547_run0 : Option (Grid 11) := box17503_1_gram547_run0Rows.map Grid.ofRows
private theorem box17503_1_gram547_run0_eq : (box17503_1_gram546_left.bind (run row17503Orientation.signs 8 0x82919281823191802130321032a921a9a2859052a981938192818231a321321091a4954392a1a98193813281218053a891a850a882a5a285)) = box17503_1_gram547_run0 := by decide +kernel

private def box17503_1_gram547_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram547_run0.bind (run row17503Orientation.signs 8 0x82919281823191802130321032a921a9a2859052a981938192818231a321321091a4954392a1a981))).map Grid.toRows)
private def box17503_1_gram547_run8 : Option (Grid 11) := box17503_1_gram547_run8Rows.map Grid.ofRows
private theorem box17503_1_gram547_run8_eq : (box17503_1_gram547_run0.bind (run row17503Orientation.signs 8 0x82919281823191802130321032a921a9a2859052a981938192818231a321321091a4954392a1a981)) = box17503_1_gram547_run8 := by decide +kernel

private def box17503_1_gram547_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram547_run8.bind (run row17503Orientation.signs 8 0x82919281823191802130321032a921a9a2859052a9819381))).map Grid.toRows)
private def box17503_1_gram547_run16 : Option (Grid 11) := box17503_1_gram547_run16Rows.map Grid.ofRows
private theorem box17503_1_gram547_run16_eq : (box17503_1_gram547_run8.bind (run row17503Orientation.signs 8 0x82919281823191802130321032a921a9a2859052a9819381)) = box17503_1_gram547_run16 := by decide +kernel

private def box17503_1_gram547_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram547_run16.bind (run row17503Orientation.signs 4 0x8291928182319180))).map Grid.toRows)
private def box17503_1_gram547_run24 : Option (Grid 11) := box17503_1_gram547_run24Rows.map Grid.ofRows
private theorem box17503_1_gram547_run24_eq : (box17503_1_gram547_run16.bind (run row17503Orientation.signs 4 0x8291928182319180)) = box17503_1_gram547_run24 := by decide +kernel

private theorem box17503_1_gram547_run : box17503_1_gram546_left.bind (run row17503Orientation.signs 28 0x82919281823191802130321032a921a9a2859052a981938192818231a321321091a4954392a1a98193813281218053a891a850a882a5a285) = box17503_1_gram547_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x82919281823191802130321032a921a9a2859052a981938192818231a321321091a4954392a1a98193813281218053a891a850a882a5a285 box17503_1_gram547_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x82919281823191802130321032a921a9a2859052a981938192818231a321321091a4954392a1a981 box17503_1_gram547_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x82919281823191802130321032a921a9a2859052a9819381 box17503_1_gram547_run16_eq (box17503_1_gram547_run24_eq)))

def box17503_1_gram547 : Tree 11 := .close 28 0x82919281823191802130321032a921a9a2859052a981938192818231a321321091a4954392a1a98193813281218053a891a850a882a5a285
private theorem box17503_1_gram547_checked : box17503_1_gram547.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram546_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram547_run (by decide +kernel)

private def box17503_1_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram546_right.bind (run row17503Orientation.signs 8 0x905292a19081a9419180a98591a49543905292a1a98193819081a2512180215091a850a8a98591a495439381a081a04191a8a985954354a193814381408153a891a851a884a1a381))).map Grid.toRows)
private def box17503_1_gram548_run0 : Option (Grid 11) := box17503_1_gram548_run0Rows.map Grid.ofRows
private theorem box17503_1_gram548_run0_eq : (box17503_1_gram546_right.bind (run row17503Orientation.signs 8 0x905292a19081a9419180a98591a49543905292a1a98193819081a2512180215091a850a8a98591a495439381a081a04191a8a985954354a193814381408153a891a851a884a1a381)) = box17503_1_gram548_run0 := by decide +kernel

private def box17503_1_gram548_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram548_run0.bind (run row17503Orientation.signs 8 0x905292a19081a9419180a98591a49543905292a1a98193819081a2512180215091a850a8a98591a495439381a081a04191a8a985954354a1))).map Grid.toRows)
private def box17503_1_gram548_run8 : Option (Grid 11) := box17503_1_gram548_run8Rows.map Grid.ofRows
private theorem box17503_1_gram548_run8_eq : (box17503_1_gram548_run0.bind (run row17503Orientation.signs 8 0x905292a19081a9419180a98591a49543905292a1a98193819081a2512180215091a850a8a98591a495439381a081a04191a8a985954354a1)) = box17503_1_gram548_run8 := by decide +kernel

private def box17503_1_gram548_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram548_run8.bind (run row17503Orientation.signs 8 0x905292a19081a9419180a98591a49543905292a1a98193819081a2512180215091a850a8a98591a4))).map Grid.toRows)
private def box17503_1_gram548_run16 : Option (Grid 11) := box17503_1_gram548_run16Rows.map Grid.ofRows
private theorem box17503_1_gram548_run16_eq : (box17503_1_gram548_run8.bind (run row17503Orientation.signs 8 0x905292a19081a9419180a98591a49543905292a1a98193819081a2512180215091a850a8a98591a4)) = box17503_1_gram548_run16 := by decide +kernel

private def box17503_1_gram548_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram548_run16.bind (run row17503Orientation.signs 8 0x905292a19081a9419180a98591a49543905292a1a9819381))).map Grid.toRows)
private def box17503_1_gram548_run24 : Option (Grid 11) := box17503_1_gram548_run24Rows.map Grid.ofRows
private theorem box17503_1_gram548_run24_eq : (box17503_1_gram548_run16.bind (run row17503Orientation.signs 8 0x905292a19081a9419180a98591a49543905292a1a9819381)) = box17503_1_gram548_run24 := by decide +kernel

private def box17503_1_gram548_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram548_run24.bind (run row17503Orientation.signs 4 0x905292a19081a941))).map Grid.toRows)
private def box17503_1_gram548_run32 : Option (Grid 11) := box17503_1_gram548_run32Rows.map Grid.ofRows
private theorem box17503_1_gram548_run32_eq : (box17503_1_gram548_run24.bind (run row17503Orientation.signs 4 0x905292a19081a941)) = box17503_1_gram548_run32 := by decide +kernel

private theorem box17503_1_gram548_run : box17503_1_gram546_right.bind (run row17503Orientation.signs 36 0x905292a19081a9419180a98591a49543905292a1a98193819081a2512180215091a850a8a98591a495439381a081a04191a8a985954354a193814381408153a891a851a884a1a381) = box17503_1_gram548_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x905292a19081a9419180a98591a49543905292a1a98193819081a2512180215091a850a8a98591a495439381a081a04191a8a985954354a193814381408153a891a851a884a1a381 box17503_1_gram548_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x905292a19081a9419180a98591a49543905292a1a98193819081a2512180215091a850a8a98591a495439381a081a04191a8a985954354a1 box17503_1_gram548_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x905292a19081a9419180a98591a49543905292a1a98193819081a2512180215091a850a8a98591a4 box17503_1_gram548_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x905292a19081a9419180a98591a49543905292a1a9819381 box17503_1_gram548_run24_eq (box17503_1_gram548_run32_eq))))

def box17503_1_gram548 : Tree 11 := .close 36 0x905292a19081a9419180a98591a49543905292a1a98193819081a2512180215091a850a8a98591a495439381a081a04191a8a985954354a193814381408153a891a851a884a1a381
private theorem box17503_1_gram548_checked : box17503_1_gram548.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram546_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram548_run (by decide +kernel)

def box17503_1_gram546 : Tree 11 := .split 12 0x91a4504354a1a981438153a851a891a451a484a1a981a371 8 10 (-130282393000512) box17503_1_gram547 box17503_1_gram548
private theorem box17503_1_gram546_checked : box17503_1_gram546.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram545_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram546_run box17503_1_gram546_left_eq box17503_1_gram546_right_eq box17503_1_gram547_checked box17503_1_gram548_checked

private def box17503_1_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram545_right.bind (run row17503Orientation.signs 8 0x91a4a98191a4a98191a4a98191a4504354a1a981438153a891a451a484a1a981a381))).map Grid.toRows)
private def box17503_1_gram549_run0 : Option (Grid 11) := box17503_1_gram549_run0Rows.map Grid.ofRows
private theorem box17503_1_gram549_run0_eq : (box17503_1_gram545_right.bind (run row17503Orientation.signs 8 0x91a4a98191a4a98191a4a98191a4504354a1a981438153a891a451a484a1a981a381)) = box17503_1_gram549_run0 := by decide +kernel

private def box17503_1_gram549_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram549_run0.bind (run row17503Orientation.signs 8 0x91a4a98191a4a98191a4a98191a4504354a1))).map Grid.toRows)
private def box17503_1_gram549_run8 : Option (Grid 11) := box17503_1_gram549_run8Rows.map Grid.ofRows
private theorem box17503_1_gram549_run8_eq : (box17503_1_gram549_run0.bind (run row17503Orientation.signs 8 0x91a4a98191a4a98191a4a98191a4504354a1)) = box17503_1_gram549_run8 := by decide +kernel

private def box17503_1_gram549_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram549_run8.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_1_gram549_run16 : Option (Grid 11) := box17503_1_gram549_run16Rows.map Grid.ofRows
private theorem box17503_1_gram549_run16_eq : (box17503_1_gram549_run8.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_1_gram549_run16 := by decide +kernel

private theorem box17503_1_gram549_run : box17503_1_gram545_right.bind (run row17503Orientation.signs 17 0x91a4a98191a4a98191a4a98191a4504354a1a981438153a891a451a484a1a981a381) = box17503_1_gram549_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x91a4a98191a4a98191a4a98191a4504354a1a981438153a891a451a484a1a981a381 box17503_1_gram549_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x91a4a98191a4a98191a4a98191a4504354a1 box17503_1_gram549_run8_eq (box17503_1_gram549_run16_eq))

private def box17503_1_gram549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram549_run16 0 0 8 10 (-130282393000512) false).map Grid.toRows)
private def box17503_1_gram549_left : Option (Grid 11) := box17503_1_gram549_leftRows.map Grid.ofRows
private theorem box17503_1_gram549_left_eq : splitChild? row17503Orientation.signs box17503_1_gram549_run16 0 0 8 10 (-130282393000512) false = box17503_1_gram549_left := by decide +kernel

private def box17503_1_gram549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram549_run16 0 0 8 10 (-130282393000512) true).map Grid.toRows)
private def box17503_1_gram549_right : Option (Grid 11) := box17503_1_gram549_rightRows.map Grid.ofRows
private theorem box17503_1_gram549_right_eq : splitChild? row17503Orientation.signs box17503_1_gram549_run16 0 0 8 10 (-130282393000512) true = box17503_1_gram549_right := by decide +kernel

private def box17503_1_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram549_left.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a49381a94182313210218091a882a5))).map Grid.toRows)
private def box17503_1_gram550_run0 : Option (Grid 11) := box17503_1_gram550_run0Rows.map Grid.ofRows
private theorem box17503_1_gram550_run0_eq : (box17503_1_gram549_left.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a49381a94182313210218091a882a5)) = box17503_1_gram550_run0 := by decide +kernel

private def box17503_1_gram550_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram550_run0.bind (run row17503Orientation.signs 4 0x321032a921a9a285))).map Grid.toRows)
private def box17503_1_gram550_run8 : Option (Grid 11) := box17503_1_gram550_run8Rows.map Grid.ofRows
private theorem box17503_1_gram550_run8_eq : (box17503_1_gram550_run0.bind (run row17503Orientation.signs 4 0x321032a921a9a285)) = box17503_1_gram550_run8 := by decide +kernel

private theorem box17503_1_gram550_run : box17503_1_gram549_left.bind (run row17503Orientation.signs 12 0x321032a921a9a28591a49381a94182313210218091a882a5) = box17503_1_gram550_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x321032a921a9a28591a49381a94182313210218091a882a5 box17503_1_gram550_run0_eq (box17503_1_gram550_run8_eq)

def box17503_1_gram550 : Tree 11 := .close 12 0x321032a921a9a28591a49381a94182313210218091a882a5
private theorem box17503_1_gram550_checked : box17503_1_gram550.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram549_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram550_run (by decide +kernel)

private def box17503_1_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram549_right.bind (run row17503Orientation.signs 8 0x91a4905292a1a981908195a891a850a85198a98591a4954354a1a98193815198a98591a4954354a1a981938191a85198a98591a4954354a1938191a85198a985954354a1938191a85198a985954354a15198954354a15198954354a15198954354a15198954354a15198954354a1938153a891a851a851a454a3a381))).map Grid.toRows)
private def box17503_1_gram551_run0 : Option (Grid 11) := box17503_1_gram551_run0Rows.map Grid.ofRows
private theorem box17503_1_gram551_run0_eq : (box17503_1_gram549_right.bind (run row17503Orientation.signs 8 0x91a4905292a1a981908195a891a850a85198a98591a4954354a1a98193815198a98591a4954354a1a981938191a85198a98591a4954354a1938191a85198a985954354a1938191a85198a985954354a15198954354a15198954354a15198954354a15198954354a15198954354a1938153a891a851a851a454a3a381)) = box17503_1_gram551_run0 := by decide +kernel

private def box17503_1_gram551_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram551_run0.bind (run row17503Orientation.signs 8 0x91a4905292a1a981908195a891a850a85198a98591a4954354a1a98193815198a98591a4954354a1a981938191a85198a98591a4954354a1938191a85198a985954354a1938191a85198a985954354a15198954354a15198954354a15198954354a15198954354a151989543))).map Grid.toRows)
private def box17503_1_gram551_run8 : Option (Grid 11) := box17503_1_gram551_run8Rows.map Grid.ofRows
private theorem box17503_1_gram551_run8_eq : (box17503_1_gram551_run0.bind (run row17503Orientation.signs 8 0x91a4905292a1a981908195a891a850a85198a98591a4954354a1a98193815198a98591a4954354a1a981938191a85198a98591a4954354a1938191a85198a985954354a1938191a85198a985954354a15198954354a15198954354a15198954354a15198954354a151989543)) = box17503_1_gram551_run8 := by decide +kernel

private def box17503_1_gram551_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram551_run8.bind (run row17503Orientation.signs 8 0x91a4905292a1a981908195a891a850a85198a98591a4954354a1a98193815198a98591a4954354a1a981938191a85198a98591a4954354a1938191a85198a985954354a1938191a85198a985954354a15198954354a15198954354a1))).map Grid.toRows)
private def box17503_1_gram551_run16 : Option (Grid 11) := box17503_1_gram551_run16Rows.map Grid.ofRows
private theorem box17503_1_gram551_run16_eq : (box17503_1_gram551_run8.bind (run row17503Orientation.signs 8 0x91a4905292a1a981908195a891a850a85198a98591a4954354a1a98193815198a98591a4954354a1a981938191a85198a98591a4954354a1938191a85198a985954354a1938191a85198a985954354a15198954354a15198954354a1)) = box17503_1_gram551_run16 := by decide +kernel

private def box17503_1_gram551_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram551_run16.bind (run row17503Orientation.signs 8 0x91a4905292a1a981908195a891a850a85198a98591a4954354a1a98193815198a98591a4954354a1a981938191a85198a98591a4954354a1938191a85198a985954354a1938191a85198a985))).map Grid.toRows)
private def box17503_1_gram551_run24 : Option (Grid 11) := box17503_1_gram551_run24Rows.map Grid.ofRows
private theorem box17503_1_gram551_run24_eq : (box17503_1_gram551_run16.bind (run row17503Orientation.signs 8 0x91a4905292a1a981908195a891a850a85198a98591a4954354a1a98193815198a98591a4954354a1a981938191a85198a98591a4954354a1938191a85198a985954354a1938191a85198a985)) = box17503_1_gram551_run24 := by decide +kernel

private def box17503_1_gram551_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram551_run24.bind (run row17503Orientation.signs 8 0x91a4905292a1a981908195a891a850a85198a98591a4954354a1a98193815198a98591a4954354a1a981938191a85198a98591a4954354a1938191a8))).map Grid.toRows)
private def box17503_1_gram551_run32 : Option (Grid 11) := box17503_1_gram551_run32Rows.map Grid.ofRows
private theorem box17503_1_gram551_run32_eq : (box17503_1_gram551_run24.bind (run row17503Orientation.signs 8 0x91a4905292a1a981908195a891a850a85198a98591a4954354a1a98193815198a98591a4954354a1a981938191a85198a98591a4954354a1938191a8)) = box17503_1_gram551_run32 := by decide +kernel

private def box17503_1_gram551_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram551_run32.bind (run row17503Orientation.signs 8 0x91a4905292a1a981908195a891a850a85198a98591a4954354a1a98193815198a98591a4954354a1a9819381))).map Grid.toRows)
private def box17503_1_gram551_run40 : Option (Grid 11) := box17503_1_gram551_run40Rows.map Grid.ofRows
private theorem box17503_1_gram551_run40_eq : (box17503_1_gram551_run32.bind (run row17503Orientation.signs 8 0x91a4905292a1a981908195a891a850a85198a98591a4954354a1a98193815198a98591a4954354a1a9819381)) = box17503_1_gram551_run40 := by decide +kernel

private def box17503_1_gram551_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram551_run40.bind (run row17503Orientation.signs 8 0x91a4905292a1a981908195a891a850a85198a98591a4954354a1a981))).map Grid.toRows)
private def box17503_1_gram551_run48 : Option (Grid 11) := box17503_1_gram551_run48Rows.map Grid.ofRows
private theorem box17503_1_gram551_run48_eq : (box17503_1_gram551_run40.bind (run row17503Orientation.signs 8 0x91a4905292a1a981908195a891a850a85198a98591a4954354a1a981)) = box17503_1_gram551_run48 := by decide +kernel

private def box17503_1_gram551_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram551_run48.bind (run row17503Orientation.signs 6 0x91a4905292a1a981908195a8))).map Grid.toRows)
private def box17503_1_gram551_run56 : Option (Grid 11) := box17503_1_gram551_run56Rows.map Grid.ofRows
private theorem box17503_1_gram551_run56_eq : (box17503_1_gram551_run48.bind (run row17503Orientation.signs 6 0x91a4905292a1a981908195a8)) = box17503_1_gram551_run56 := by decide +kernel

private theorem box17503_1_gram551_run : box17503_1_gram549_right.bind (run row17503Orientation.signs 62 0x91a4905292a1a981908195a891a850a85198a98591a4954354a1a98193815198a98591a4954354a1a981938191a85198a98591a4954354a1938191a85198a985954354a1938191a85198a985954354a15198954354a15198954354a15198954354a15198954354a15198954354a1938153a891a851a851a454a3a381) = box17503_1_gram551_run56 :=
  run_from_eq row17503Orientation.signs 8 54 0x91a4905292a1a981908195a891a850a85198a98591a4954354a1a98193815198a98591a4954354a1a981938191a85198a98591a4954354a1938191a85198a985954354a1938191a85198a985954354a15198954354a15198954354a15198954354a15198954354a15198954354a1938153a891a851a851a454a3a381 box17503_1_gram551_run0_eq (run_from_eq row17503Orientation.signs 8 46 0x91a4905292a1a981908195a891a850a85198a98591a4954354a1a98193815198a98591a4954354a1a981938191a85198a98591a4954354a1938191a85198a985954354a1938191a85198a985954354a15198954354a15198954354a15198954354a15198954354a151989543 box17503_1_gram551_run8_eq (run_from_eq row17503Orientation.signs 8 38 0x91a4905292a1a981908195a891a850a85198a98591a4954354a1a98193815198a98591a4954354a1a981938191a85198a98591a4954354a1938191a85198a985954354a1938191a85198a985954354a15198954354a15198954354a1 box17503_1_gram551_run16_eq (run_from_eq row17503Orientation.signs 8 30 0x91a4905292a1a981908195a891a850a85198a98591a4954354a1a98193815198a98591a4954354a1a981938191a85198a98591a4954354a1938191a85198a985954354a1938191a85198a985 box17503_1_gram551_run24_eq (run_from_eq row17503Orientation.signs 8 22 0x91a4905292a1a981908195a891a850a85198a98591a4954354a1a98193815198a98591a4954354a1a981938191a85198a98591a4954354a1938191a8 box17503_1_gram551_run32_eq (run_from_eq row17503Orientation.signs 8 14 0x91a4905292a1a981908195a891a850a85198a98591a4954354a1a98193815198a98591a4954354a1a9819381 box17503_1_gram551_run40_eq (run_from_eq row17503Orientation.signs 8 6 0x91a4905292a1a981908195a891a850a85198a98591a4954354a1a981 box17503_1_gram551_run48_eq (box17503_1_gram551_run56_eq)))))))

private def box17503_1_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram551_run56 0 0 1 8 (107374905364280) false).map Grid.toRows)
private def box17503_1_gram551_left : Option (Grid 11) := box17503_1_gram551_leftRows.map Grid.ofRows
private theorem box17503_1_gram551_left_eq : splitChild? row17503Orientation.signs box17503_1_gram551_run56 0 0 1 8 (107374905364280) false = box17503_1_gram551_left := by decide +kernel

private def box17503_1_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram551_run56 0 0 1 8 (107374905364280) true).map Grid.toRows)
private def box17503_1_gram551_right : Option (Grid 11) := box17503_1_gram551_rightRows.map Grid.ofRows
private theorem box17503_1_gram551_right_eq : splitChild? row17503Orientation.signs box17503_1_gram551_run56 0 0 1 8 (107374905364280) true = box17503_1_gram551_right := by decide +kernel

private def box17503_1_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram551_left.bind (run row17503Orientation.signs 8 0x903292a132a1a391a29132919381a251a941923191802180))).map Grid.toRows)
private def box17503_1_gram552_run0 : Option (Grid 11) := box17503_1_gram552_run0Rows.map Grid.ofRows
private theorem box17503_1_gram552_run0_eq : (box17503_1_gram551_left.bind (run row17503Orientation.signs 8 0x903292a132a1a391a29132919381a251a941923191802180)) = box17503_1_gram552_run0 := by decide +kernel

private def box17503_1_gram552_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram552_run0.bind (run row17503Orientation.signs 4 0x903292a132a1a391))).map Grid.toRows)
private def box17503_1_gram552_run8 : Option (Grid 11) := box17503_1_gram552_run8Rows.map Grid.ofRows
private theorem box17503_1_gram552_run8_eq : (box17503_1_gram552_run0.bind (run row17503Orientation.signs 4 0x903292a132a1a391)) = box17503_1_gram552_run8 := by decide +kernel

private theorem box17503_1_gram552_run : box17503_1_gram551_left.bind (run row17503Orientation.signs 12 0x903292a132a1a391a29132919381a251a941923191802180) = box17503_1_gram552_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x903292a132a1a391a29132919381a251a941923191802180 box17503_1_gram552_run0_eq (box17503_1_gram552_run8_eq)

def box17503_1_gram552 : Tree 11 := .close 12 0x903292a132a1a391a29132919381a251a941923191802180
private theorem box17503_1_gram552_checked : box17503_1_gram552.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram551_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram552_run (by decide +kernel)

private def box17503_1_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram551_right.bind (run row17503Orientation.signs 4 0x9081803181909180))).map Grid.toRows)
private def box17503_1_gram553_run0 : Option (Grid 11) := box17503_1_gram553_run0Rows.map Grid.ofRows
private theorem box17503_1_gram553_run0_eq : (box17503_1_gram551_right.bind (run row17503Orientation.signs 4 0x9081803181909180)) = box17503_1_gram553_run0 := by decide +kernel

private theorem box17503_1_gram553_run : box17503_1_gram551_right.bind (run row17503Orientation.signs 4 0x9081803181909180) = box17503_1_gram553_run0 :=
  box17503_1_gram553_run0_eq

def box17503_1_gram553 : Tree 11 := .close 4 0x9081803181909180
private theorem box17503_1_gram553_checked : box17503_1_gram553.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram551_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram553_run (by decide +kernel)

def box17503_1_gram551 : Tree 11 := .split 62 0x91a4905292a1a981908195a891a850a85198a98591a4954354a1a98193815198a98591a4954354a1a981938191a85198a98591a4954354a1938191a85198a985954354a1938191a85198a985954354a15198954354a15198954354a15198954354a15198954354a15198954354a1938153a891a851a851a454a3a381 1 8 (107374905364280) box17503_1_gram552 box17503_1_gram553
private theorem box17503_1_gram551_checked : box17503_1_gram551.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram549_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram551_run box17503_1_gram551_left_eq box17503_1_gram551_right_eq box17503_1_gram552_checked box17503_1_gram553_checked

def box17503_1_gram549 : Tree 11 := .split 17 0x91a4a98191a4a98191a4a98191a4504354a1a981438153a891a451a484a1a981a381 8 10 (-130282393000512) box17503_1_gram550 box17503_1_gram551
private theorem box17503_1_gram549_checked : box17503_1_gram549.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram545_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram549_run box17503_1_gram549_left_eq box17503_1_gram549_right_eq box17503_1_gram550_checked box17503_1_gram551_checked

def box17503_1_gram545 : Tree 11 := .split 6 0x4081903191a4a98193818031 1 10 (156200421425244) box17503_1_gram546 box17503_1_gram549
private theorem box17503_1_gram545_checked : box17503_1_gram545.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram544_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram545_run box17503_1_gram545_left_eq box17503_1_gram545_right_eq box17503_1_gram546_checked box17503_1_gram549_checked

private def box17503_1_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram544_right.bind (run row17503Orientation.signs 8 0x61206052745150a8519895a354a3504354a153a8519891a451a493814381a371a941903175a891a891a4718387a184a140a1a9819381a0818031))).map Grid.toRows)
private def box17503_1_gram554_run0 : Option (Grid 11) := box17503_1_gram554_run0Rows.map Grid.ofRows
private theorem box17503_1_gram554_run0_eq : (box17503_1_gram544_right.bind (run row17503Orientation.signs 8 0x61206052745150a8519895a354a3504354a153a8519891a451a493814381a371a941903175a891a891a4718387a184a140a1a9819381a0818031)) = box17503_1_gram554_run0 := by decide +kernel

private def box17503_1_gram554_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram554_run0.bind (run row17503Orientation.signs 8 0x61206052745150a8519895a354a3504354a153a8519891a451a493814381a371a941903175a891a891a4))).map Grid.toRows)
private def box17503_1_gram554_run8 : Option (Grid 11) := box17503_1_gram554_run8Rows.map Grid.ofRows
private theorem box17503_1_gram554_run8_eq : (box17503_1_gram554_run0.bind (run row17503Orientation.signs 8 0x61206052745150a8519895a354a3504354a153a8519891a451a493814381a371a941903175a891a891a4)) = box17503_1_gram554_run8 := by decide +kernel

private def box17503_1_gram554_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram554_run8.bind (run row17503Orientation.signs 8 0x61206052745150a8519895a354a3504354a153a8519891a451a4))).map Grid.toRows)
private def box17503_1_gram554_run16 : Option (Grid 11) := box17503_1_gram554_run16Rows.map Grid.ofRows
private theorem box17503_1_gram554_run16_eq : (box17503_1_gram554_run8.bind (run row17503Orientation.signs 8 0x61206052745150a8519895a354a3504354a153a8519891a451a4)) = box17503_1_gram554_run16 := by decide +kernel

private def box17503_1_gram554_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram554_run16.bind (run row17503Orientation.signs 5 0x61206052745150a85198))).map Grid.toRows)
private def box17503_1_gram554_run24 : Option (Grid 11) := box17503_1_gram554_run24Rows.map Grid.ofRows
private theorem box17503_1_gram554_run24_eq : (box17503_1_gram554_run16.bind (run row17503Orientation.signs 5 0x61206052745150a85198)) = box17503_1_gram554_run24 := by decide +kernel

private theorem box17503_1_gram554_run : box17503_1_gram544_right.bind (run row17503Orientation.signs 29 0x61206052745150a8519895a354a3504354a153a8519891a451a493814381a371a941903175a891a891a4718387a184a140a1a9819381a0818031) = box17503_1_gram554_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x61206052745150a8519895a354a3504354a153a8519891a451a493814381a371a941903175a891a891a4718387a184a140a1a9819381a0818031 box17503_1_gram554_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x61206052745150a8519895a354a3504354a153a8519891a451a493814381a371a941903175a891a891a4 box17503_1_gram554_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x61206052745150a8519895a354a3504354a153a8519891a451a4 box17503_1_gram554_run16_eq (box17503_1_gram554_run24_eq)))

private def box17503_1_gram554_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram554_run24 0 0 1 10 (156200421425244) false).map Grid.toRows)
private def box17503_1_gram554_left : Option (Grid 11) := box17503_1_gram554_leftRows.map Grid.ofRows
private theorem box17503_1_gram554_left_eq : splitChild? row17503Orientation.signs box17503_1_gram554_run24 0 0 1 10 (156200421425244) false = box17503_1_gram554_left := by decide +kernel

private def box17503_1_gram554_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram554_run24 0 0 1 10 (156200421425244) true).map Grid.toRows)
private def box17503_1_gram554_right : Option (Grid 11) := box17503_1_gram554_rightRows.map Grid.ofRows
private theorem box17503_1_gram554_right_eq : splitChild? row17503Orientation.signs box17503_1_gram554_run24 0 0 1 10 (156200421425244) true = box17503_1_gram554_right := by decide +kernel

private def box17503_1_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram554_left.bind (run row17503Orientation.signs 8 0x42104096217690766194615260526571725142516480918061205198509890766194954360528671657164806120605297a175a154a197818671657161205198605275a16571612091a85198a98591a461949543605275a154a193816571a94191a85198a98591a46194954375a154a19381a94191a85198a985954354a1938153a891a8519864a7a98591a4954374a154a193814381a371a941703153a8519891a495a3718387a184a140a1a371a941))).map Grid.toRows)
private def box17503_1_gram555_run0 : Option (Grid 11) := box17503_1_gram555_run0Rows.map Grid.ofRows
private theorem box17503_1_gram555_run0_eq : (box17503_1_gram554_left.bind (run row17503Orientation.signs 8 0x42104096217690766194615260526571725142516480918061205198509890766194954360528671657164806120605297a175a154a197818671657161205198605275a16571612091a85198a98591a461949543605275a154a193816571a94191a85198a98591a46194954375a154a19381a94191a85198a985954354a1938153a891a8519864a7a98591a4954374a154a193814381a371a941703153a8519891a495a3718387a184a140a1a371a941)) = box17503_1_gram555_run0 := by decide +kernel

private def box17503_1_gram555_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram555_run0.bind (run row17503Orientation.signs 8 0x42104096217690766194615260526571725142516480918061205198509890766194954360528671657164806120605297a175a154a197818671657161205198605275a16571612091a85198a98591a461949543605275a154a193816571a94191a85198a98591a46194954375a154a19381a94191a85198a985954354a1938153a891a8519864a7a98591a4954374a154a193814381a371a941703153a85198))).map Grid.toRows)
private def box17503_1_gram555_run8 : Option (Grid 11) := box17503_1_gram555_run8Rows.map Grid.ofRows
private theorem box17503_1_gram555_run8_eq : (box17503_1_gram555_run0.bind (run row17503Orientation.signs 8 0x42104096217690766194615260526571725142516480918061205198509890766194954360528671657164806120605297a175a154a197818671657161205198605275a16571612091a85198a98591a461949543605275a154a193816571a94191a85198a98591a46194954375a154a19381a94191a85198a985954354a1938153a891a8519864a7a98591a4954374a154a193814381a371a941703153a85198)) = box17503_1_gram555_run8 := by decide +kernel

private def box17503_1_gram555_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram555_run8.bind (run row17503Orientation.signs 8 0x42104096217690766194615260526571725142516480918061205198509890766194954360528671657164806120605297a175a154a197818671657161205198605275a16571612091a85198a98591a461949543605275a154a193816571a94191a85198a98591a46194954375a154a19381a94191a85198a985954354a1938153a891a8519864a7a98591a4954374a1))).map Grid.toRows)
private def box17503_1_gram555_run16 : Option (Grid 11) := box17503_1_gram555_run16Rows.map Grid.ofRows
private theorem box17503_1_gram555_run16_eq : (box17503_1_gram555_run8.bind (run row17503Orientation.signs 8 0x42104096217690766194615260526571725142516480918061205198509890766194954360528671657164806120605297a175a154a197818671657161205198605275a16571612091a85198a98591a461949543605275a154a193816571a94191a85198a98591a46194954375a154a19381a94191a85198a985954354a1938153a891a8519864a7a98591a4954374a1)) = box17503_1_gram555_run16 := by decide +kernel

private def box17503_1_gram555_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram555_run16.bind (run row17503Orientation.signs 8 0x42104096217690766194615260526571725142516480918061205198509890766194954360528671657164806120605297a175a154a197818671657161205198605275a16571612091a85198a98591a461949543605275a154a193816571a94191a85198a98591a46194954375a154a19381a94191a85198a985954354a19381))).map Grid.toRows)
private def box17503_1_gram555_run24 : Option (Grid 11) := box17503_1_gram555_run24Rows.map Grid.ofRows
private theorem box17503_1_gram555_run24_eq : (box17503_1_gram555_run16.bind (run row17503Orientation.signs 8 0x42104096217690766194615260526571725142516480918061205198509890766194954360528671657164806120605297a175a154a197818671657161205198605275a16571612091a85198a98591a461949543605275a154a193816571a94191a85198a98591a46194954375a154a19381a94191a85198a985954354a19381)) = box17503_1_gram555_run24 := by decide +kernel

private def box17503_1_gram555_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram555_run24.bind (run row17503Orientation.signs 8 0x42104096217690766194615260526571725142516480918061205198509890766194954360528671657164806120605297a175a154a197818671657161205198605275a16571612091a85198a98591a461949543605275a154a193816571a94191a85198a98591a46194954375a154a1))).map Grid.toRows)
private def box17503_1_gram555_run32 : Option (Grid 11) := box17503_1_gram555_run32Rows.map Grid.ofRows
private theorem box17503_1_gram555_run32_eq : (box17503_1_gram555_run24.bind (run row17503Orientation.signs 8 0x42104096217690766194615260526571725142516480918061205198509890766194954360528671657164806120605297a175a154a197818671657161205198605275a16571612091a85198a98591a461949543605275a154a193816571a94191a85198a98591a46194954375a154a1)) = box17503_1_gram555_run32 := by decide +kernel

private def box17503_1_gram555_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram555_run32.bind (run row17503Orientation.signs 8 0x42104096217690766194615260526571725142516480918061205198509890766194954360528671657164806120605297a175a154a197818671657161205198605275a16571612091a85198a98591a461949543605275a154a193816571a941))).map Grid.toRows)
private def box17503_1_gram555_run40 : Option (Grid 11) := box17503_1_gram555_run40Rows.map Grid.ofRows
private theorem box17503_1_gram555_run40_eq : (box17503_1_gram555_run32.bind (run row17503Orientation.signs 8 0x42104096217690766194615260526571725142516480918061205198509890766194954360528671657164806120605297a175a154a197818671657161205198605275a16571612091a85198a98591a461949543605275a154a193816571a941)) = box17503_1_gram555_run40 := by decide +kernel

private def box17503_1_gram555_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram555_run40.bind (run row17503Orientation.signs 8 0x42104096217690766194615260526571725142516480918061205198509890766194954360528671657164806120605297a175a154a197818671657161205198605275a16571612091a85198a98591a4))).map Grid.toRows)
private def box17503_1_gram555_run48 : Option (Grid 11) := box17503_1_gram555_run48Rows.map Grid.ofRows
private theorem box17503_1_gram555_run48_eq : (box17503_1_gram555_run40.bind (run row17503Orientation.signs 8 0x42104096217690766194615260526571725142516480918061205198509890766194954360528671657164806120605297a175a154a197818671657161205198605275a16571612091a85198a98591a4)) = box17503_1_gram555_run48 := by decide +kernel

private def box17503_1_gram555_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram555_run48.bind (run row17503Orientation.signs 8 0x42104096217690766194615260526571725142516480918061205198509890766194954360528671657164806120605297a175a154a197818671657161205198))).map Grid.toRows)
private def box17503_1_gram555_run56 : Option (Grid 11) := box17503_1_gram555_run56Rows.map Grid.ofRows
private theorem box17503_1_gram555_run56_eq : (box17503_1_gram555_run48.bind (run row17503Orientation.signs 8 0x42104096217690766194615260526571725142516480918061205198509890766194954360528671657164806120605297a175a154a197818671657161205198)) = box17503_1_gram555_run56 := by decide +kernel

private def box17503_1_gram555_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram555_run56.bind (run row17503Orientation.signs 8 0x421040962176907661946152605265717251425164809180612051985098907661949543605286716571648061206052))).map Grid.toRows)
private def box17503_1_gram555_run64 : Option (Grid 11) := box17503_1_gram555_run64Rows.map Grid.ofRows
private theorem box17503_1_gram555_run64_eq : (box17503_1_gram555_run56.bind (run row17503Orientation.signs 8 0x421040962176907661946152605265717251425164809180612051985098907661949543605286716571648061206052)) = box17503_1_gram555_run64 := by decide +kernel

private def box17503_1_gram555_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram555_run64.bind (run row17503Orientation.signs 8 0x4210409621769076619461526052657172514251648091806120519850989076))).map Grid.toRows)
private def box17503_1_gram555_run72 : Option (Grid 11) := box17503_1_gram555_run72Rows.map Grid.ofRows
private theorem box17503_1_gram555_run72_eq : (box17503_1_gram555_run64.bind (run row17503Orientation.signs 8 0x4210409621769076619461526052657172514251648091806120519850989076)) = box17503_1_gram555_run72 := by decide +kernel

private def box17503_1_gram555_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram555_run72.bind (run row17503Orientation.signs 8 0x42104096217690766194615260526571))).map Grid.toRows)
private def box17503_1_gram555_run80 : Option (Grid 11) := box17503_1_gram555_run80Rows.map Grid.ofRows
private theorem box17503_1_gram555_run80_eq : (box17503_1_gram555_run72.bind (run row17503Orientation.signs 8 0x42104096217690766194615260526571)) = box17503_1_gram555_run80 := by decide +kernel

private theorem box17503_1_gram555_run : box17503_1_gram554_left.bind (run row17503Orientation.signs 88 0x42104096217690766194615260526571725142516480918061205198509890766194954360528671657164806120605297a175a154a197818671657161205198605275a16571612091a85198a98591a461949543605275a154a193816571a94191a85198a98591a46194954375a154a19381a94191a85198a985954354a1938153a891a8519864a7a98591a4954374a154a193814381a371a941703153a8519891a495a3718387a184a140a1a371a941) = box17503_1_gram555_run80 :=
  run_from_eq row17503Orientation.signs 8 80 0x42104096217690766194615260526571725142516480918061205198509890766194954360528671657164806120605297a175a154a197818671657161205198605275a16571612091a85198a98591a461949543605275a154a193816571a94191a85198a98591a46194954375a154a19381a94191a85198a985954354a1938153a891a8519864a7a98591a4954374a154a193814381a371a941703153a8519891a495a3718387a184a140a1a371a941 box17503_1_gram555_run0_eq (run_from_eq row17503Orientation.signs 8 72 0x42104096217690766194615260526571725142516480918061205198509890766194954360528671657164806120605297a175a154a197818671657161205198605275a16571612091a85198a98591a461949543605275a154a193816571a94191a85198a98591a46194954375a154a19381a94191a85198a985954354a1938153a891a8519864a7a98591a4954374a154a193814381a371a941703153a85198 box17503_1_gram555_run8_eq (run_from_eq row17503Orientation.signs 8 64 0x42104096217690766194615260526571725142516480918061205198509890766194954360528671657164806120605297a175a154a197818671657161205198605275a16571612091a85198a98591a461949543605275a154a193816571a94191a85198a98591a46194954375a154a19381a94191a85198a985954354a1938153a891a8519864a7a98591a4954374a1 box17503_1_gram555_run16_eq (run_from_eq row17503Orientation.signs 8 56 0x42104096217690766194615260526571725142516480918061205198509890766194954360528671657164806120605297a175a154a197818671657161205198605275a16571612091a85198a98591a461949543605275a154a193816571a94191a85198a98591a46194954375a154a19381a94191a85198a985954354a19381 box17503_1_gram555_run24_eq (run_from_eq row17503Orientation.signs 8 48 0x42104096217690766194615260526571725142516480918061205198509890766194954360528671657164806120605297a175a154a197818671657161205198605275a16571612091a85198a98591a461949543605275a154a193816571a94191a85198a98591a46194954375a154a1 box17503_1_gram555_run32_eq (run_from_eq row17503Orientation.signs 8 40 0x42104096217690766194615260526571725142516480918061205198509890766194954360528671657164806120605297a175a154a197818671657161205198605275a16571612091a85198a98591a461949543605275a154a193816571a941 box17503_1_gram555_run40_eq (run_from_eq row17503Orientation.signs 8 32 0x42104096217690766194615260526571725142516480918061205198509890766194954360528671657164806120605297a175a154a197818671657161205198605275a16571612091a85198a98591a4 box17503_1_gram555_run48_eq (run_from_eq row17503Orientation.signs 8 24 0x42104096217690766194615260526571725142516480918061205198509890766194954360528671657164806120605297a175a154a197818671657161205198 box17503_1_gram555_run56_eq (run_from_eq row17503Orientation.signs 8 16 0x421040962176907661946152605265717251425164809180612051985098907661949543605286716571648061206052 box17503_1_gram555_run64_eq (run_from_eq row17503Orientation.signs 8 8 0x4210409621769076619461526052657172514251648091806120519850989076 box17503_1_gram555_run72_eq (box17503_1_gram555_run80_eq))))))))))

def box17503_1_gram555 : Tree 11 := .close 88 0x42104096217690766194615260526571725142516480918061205198509890766194954360528671657164806120605297a175a154a197818671657161205198605275a16571612091a85198a98591a461949543605275a154a193816571a94191a85198a98591a46194954375a154a19381a94191a85198a985954354a1938153a891a8519864a7a98591a4954374a154a193814381a371a941703153a8519891a495a3718387a184a140a1a371a941
private theorem box17503_1_gram555_checked : box17503_1_gram555.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram554_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram555_run (by decide +kernel)

private def box17503_1_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram554_right.bind (run row17503Orientation.signs 8 0x219882a721a772969276829597a491a495a392a3a253a2517251a9412180213053a891a851983295a98591a495a392a375a174a19381a371a94153a891a85198a98591a495a3718387a1a981a371))).map Grid.toRows)
private def box17503_1_gram556_run0 : Option (Grid 11) := box17503_1_gram556_run0Rows.map Grid.ofRows
private theorem box17503_1_gram556_run0_eq : (box17503_1_gram554_right.bind (run row17503Orientation.signs 8 0x219882a721a772969276829597a491a495a392a3a253a2517251a9412180213053a891a851983295a98591a495a392a375a174a19381a371a94153a891a85198a98591a495a3718387a1a981a371)) = box17503_1_gram556_run0 := by decide +kernel

private def box17503_1_gram556_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram556_run0.bind (run row17503Orientation.signs 8 0x219882a721a772969276829597a491a495a392a3a253a2517251a9412180213053a891a851983295a98591a495a392a375a174a19381a371a94153a891a8))).map Grid.toRows)
private def box17503_1_gram556_run8 : Option (Grid 11) := box17503_1_gram556_run8Rows.map Grid.ofRows
private theorem box17503_1_gram556_run8_eq : (box17503_1_gram556_run0.bind (run row17503Orientation.signs 8 0x219882a721a772969276829597a491a495a392a3a253a2517251a9412180213053a891a851983295a98591a495a392a375a174a19381a371a94153a891a8)) = box17503_1_gram556_run8 := by decide +kernel

private def box17503_1_gram556_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram556_run8.bind (run row17503Orientation.signs 8 0x219882a721a772969276829597a491a495a392a3a253a2517251a9412180213053a891a851983295a98591a495a3))).map Grid.toRows)
private def box17503_1_gram556_run16 : Option (Grid 11) := box17503_1_gram556_run16Rows.map Grid.ofRows
private theorem box17503_1_gram556_run16_eq : (box17503_1_gram556_run8.bind (run row17503Orientation.signs 8 0x219882a721a772969276829597a491a495a392a3a253a2517251a9412180213053a891a851983295a98591a495a3)) = box17503_1_gram556_run16 := by decide +kernel

private def box17503_1_gram556_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram556_run16.bind (run row17503Orientation.signs 8 0x219882a721a772969276829597a491a495a392a3a253a2517251a9412180))).map Grid.toRows)
private def box17503_1_gram556_run24 : Option (Grid 11) := box17503_1_gram556_run24Rows.map Grid.ofRows
private theorem box17503_1_gram556_run24_eq : (box17503_1_gram556_run16.bind (run row17503Orientation.signs 8 0x219882a721a772969276829597a491a495a392a3a253a2517251a9412180)) = box17503_1_gram556_run24 := by decide +kernel

private def box17503_1_gram556_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram556_run24.bind (run row17503Orientation.signs 7 0x219882a721a772969276829597a4))).map Grid.toRows)
private def box17503_1_gram556_run32 : Option (Grid 11) := box17503_1_gram556_run32Rows.map Grid.ofRows
private theorem box17503_1_gram556_run32_eq : (box17503_1_gram556_run24.bind (run row17503Orientation.signs 7 0x219882a721a772969276829597a4)) = box17503_1_gram556_run32 := by decide +kernel

private theorem box17503_1_gram556_run : box17503_1_gram554_right.bind (run row17503Orientation.signs 39 0x219882a721a772969276829597a491a495a392a3a253a2517251a9412180213053a891a851983295a98591a495a392a375a174a19381a371a94153a891a85198a98591a495a3718387a1a981a371) = box17503_1_gram556_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x219882a721a772969276829597a491a495a392a3a253a2517251a9412180213053a891a851983295a98591a495a392a375a174a19381a371a94153a891a85198a98591a495a3718387a1a981a371 box17503_1_gram556_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x219882a721a772969276829597a491a495a392a3a253a2517251a9412180213053a891a851983295a98591a495a392a375a174a19381a371a94153a891a8 box17503_1_gram556_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x219882a721a772969276829597a491a495a392a3a253a2517251a9412180213053a891a851983295a98591a495a3 box17503_1_gram556_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x219882a721a772969276829597a491a495a392a3a253a2517251a9412180 box17503_1_gram556_run24_eq (box17503_1_gram556_run32_eq))))

def box17503_1_gram556 : Tree 11 := .close 39 0x219882a721a772969276829597a491a495a392a3a253a2517251a9412180213053a891a851983295a98591a495a392a375a174a19381a371a94153a891a85198a98591a495a3718387a1a981a371
private theorem box17503_1_gram556_checked : box17503_1_gram556.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram554_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram556_run (by decide +kernel)

def box17503_1_gram554 : Tree 11 := .split 29 0x61206052745150a8519895a354a3504354a153a8519891a451a493814381a371a941903175a891a891a4718387a184a140a1a9819381a0818031 1 10 (156200421425244) box17503_1_gram555 box17503_1_gram556
private theorem box17503_1_gram554_checked : box17503_1_gram554.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram544_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram554_run box17503_1_gram554_left_eq box17503_1_gram554_right_eq box17503_1_gram555_checked box17503_1_gram556_checked

def box17503_1_gram544 : Tree 11 := .split 4 0x91a882a5a28591a4 1 8 (119903842321146) box17503_1_gram545 box17503_1_gram554
private theorem box17503_1_gram544_checked : box17503_1_gram544.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram543_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram544_run box17503_1_gram544_left_eq box17503_1_gram544_right_eq box17503_1_gram545_checked box17503_1_gram554_checked

private theorem box17503_1_gram557_run : box17503_1_gram543_right.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram543_right :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram543_right

private def box17503_1_gram557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram543_right 0 0 1 8 (119903842321146) false).map Grid.toRows)
private def box17503_1_gram557_left : Option (Grid 11) := box17503_1_gram557_leftRows.map Grid.ofRows
private theorem box17503_1_gram557_left_eq : splitChild? row17503Orientation.signs box17503_1_gram543_right 0 0 1 8 (119903842321146) false = box17503_1_gram557_left := by decide +kernel

private def box17503_1_gram557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram543_right 0 0 1 8 (119903842321146) true).map Grid.toRows)
private def box17503_1_gram557_right : Option (Grid 11) := box17503_1_gram557_rightRows.map Grid.ofRows
private theorem box17503_1_gram557_right_eq : splitChild? row17503Orientation.signs box17503_1_gram543_right 0 0 1 8 (119903842321146) true = box17503_1_gram557_right := by decide +kernel

private def box17503_1_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram557_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_1_gram558_run0 : Option (Grid 11) := box17503_1_gram558_run0Rows.map Grid.ofRows
private theorem box17503_1_gram558_run0_eq : (box17503_1_gram557_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_1_gram558_run0 := by decide +kernel

private theorem box17503_1_gram558_run : box17503_1_gram557_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_1_gram558_run0 :=
  box17503_1_gram558_run0_eq

private def box17503_1_gram558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram558_run0 0 0 1 10 (156200421425244) false).map Grid.toRows)
private def box17503_1_gram558_left : Option (Grid 11) := box17503_1_gram558_leftRows.map Grid.ofRows
private theorem box17503_1_gram558_left_eq : splitChild? row17503Orientation.signs box17503_1_gram558_run0 0 0 1 10 (156200421425244) false = box17503_1_gram558_left := by decide +kernel

private def box17503_1_gram558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram558_run0 0 0 1 10 (156200421425244) true).map Grid.toRows)
private def box17503_1_gram558_right : Option (Grid 11) := box17503_1_gram558_rightRows.map Grid.ofRows
private theorem box17503_1_gram558_right_eq : splitChild? row17503Orientation.signs box17503_1_gram558_run0 0 0 1 10 (156200421425244) true = box17503_1_gram558_right := by decide +kernel

private def box17503_1_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram558_left.bind (run row17503Orientation.signs 7 0x903191a4a981938191a451a4a081))).map Grid.toRows)
private def box17503_1_gram559_run0 : Option (Grid 11) := box17503_1_gram559_run0Rows.map Grid.ofRows
private theorem box17503_1_gram559_run0_eq : (box17503_1_gram558_left.bind (run row17503Orientation.signs 7 0x903191a4a981938191a451a4a081)) = box17503_1_gram559_run0 := by decide +kernel

private theorem box17503_1_gram559_run : box17503_1_gram558_left.bind (run row17503Orientation.signs 7 0x903191a4a981938191a451a4a081) = box17503_1_gram559_run0 :=
  box17503_1_gram559_run0_eq

private def box17503_1_gram559_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram559_run0 0 0 8 10 (-104364364575780) false).map Grid.toRows)
private def box17503_1_gram559_left : Option (Grid 11) := box17503_1_gram559_leftRows.map Grid.ofRows
private theorem box17503_1_gram559_left_eq : splitChild? row17503Orientation.signs box17503_1_gram559_run0 0 0 8 10 (-104364364575780) false = box17503_1_gram559_left := by decide +kernel

private def box17503_1_gram559_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram559_run0 0 0 8 10 (-104364364575780) true).map Grid.toRows)
private def box17503_1_gram559_right : Option (Grid 11) := box17503_1_gram559_rightRows.map Grid.ofRows
private theorem box17503_1_gram559_right_eq : splitChild? row17503Orientation.signs box17503_1_gram559_run0 0 0 8 10 (-104364364575780) true = box17503_1_gram559_right := by decide +kernel

private def box17503_1_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram559_left.bind (run row17503Orientation.signs 8 0x605254a1215053a851a850a882a584a1a381))).map Grid.toRows)
private def box17503_1_gram560_run0 : Option (Grid 11) := box17503_1_gram560_run0Rows.map Grid.ofRows
private theorem box17503_1_gram560_run0_eq : (box17503_1_gram559_left.bind (run row17503Orientation.signs 8 0x605254a1215053a851a850a882a584a1a381)) = box17503_1_gram560_run0 := by decide +kernel

private def box17503_1_gram560_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram560_run0.bind (run row17503Orientation.signs 1 0x6052))).map Grid.toRows)
private def box17503_1_gram560_run8 : Option (Grid 11) := box17503_1_gram560_run8Rows.map Grid.ofRows
private theorem box17503_1_gram560_run8_eq : (box17503_1_gram560_run0.bind (run row17503Orientation.signs 1 0x6052)) = box17503_1_gram560_run8 := by decide +kernel

private theorem box17503_1_gram560_run : box17503_1_gram559_left.bind (run row17503Orientation.signs 9 0x605254a1215053a851a850a882a584a1a381) = box17503_1_gram560_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x605254a1215053a851a850a882a584a1a381 box17503_1_gram560_run0_eq (box17503_1_gram560_run8_eq)

private def box17503_1_gram560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram560_run8 0 0 1 8 (107374905364280) false).map Grid.toRows)
private def box17503_1_gram560_left : Option (Grid 11) := box17503_1_gram560_leftRows.map Grid.ofRows
private theorem box17503_1_gram560_left_eq : splitChild? row17503Orientation.signs box17503_1_gram560_run8 0 0 1 8 (107374905364280) false = box17503_1_gram560_left := by decide +kernel

private def box17503_1_gram560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram560_run8 0 0 1 8 (107374905364280) true).map Grid.toRows)
private def box17503_1_gram560_right : Option (Grid 11) := box17503_1_gram560_rightRows.map Grid.ofRows
private theorem box17503_1_gram560_right_eq : splitChild? row17503Orientation.signs box17503_1_gram560_run8 0 0 1 8 (107374905364280) true = box17503_1_gram560_right := by decide +kernel

private def box17503_1_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram560_left.bind (run row17503Orientation.signs 8 0x905292819081923182a091802180a250321050a8918490849543906284a193814381a081408180312180))).map Grid.toRows)
private def box17503_1_gram561_run0 : Option (Grid 11) := box17503_1_gram561_run0Rows.map Grid.ofRows
private theorem box17503_1_gram561_run0_eq : (box17503_1_gram560_left.bind (run row17503Orientation.signs 8 0x905292819081923182a091802180a250321050a8918490849543906284a193814381a081408180312180)) = box17503_1_gram561_run0 := by decide +kernel

private def box17503_1_gram561_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram561_run0.bind (run row17503Orientation.signs 8 0x905292819081923182a091802180a250321050a8918490849543))).map Grid.toRows)
private def box17503_1_gram561_run8 : Option (Grid 11) := box17503_1_gram561_run8Rows.map Grid.ofRows
private theorem box17503_1_gram561_run8_eq : (box17503_1_gram561_run0.bind (run row17503Orientation.signs 8 0x905292819081923182a091802180a250321050a8918490849543)) = box17503_1_gram561_run8 := by decide +kernel

private def box17503_1_gram561_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram561_run8.bind (run row17503Orientation.signs 5 0x905292819081923182a0))).map Grid.toRows)
private def box17503_1_gram561_run16 : Option (Grid 11) := box17503_1_gram561_run16Rows.map Grid.ofRows
private theorem box17503_1_gram561_run16_eq : (box17503_1_gram561_run8.bind (run row17503Orientation.signs 5 0x905292819081923182a0)) = box17503_1_gram561_run16 := by decide +kernel

private theorem box17503_1_gram561_run : box17503_1_gram560_left.bind (run row17503Orientation.signs 21 0x905292819081923182a091802180a250321050a8918490849543906284a193814381a081408180312180) = box17503_1_gram561_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x905292819081923182a091802180a250321050a8918490849543906284a193814381a081408180312180 box17503_1_gram561_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x905292819081923182a091802180a250321050a8918490849543 box17503_1_gram561_run8_eq (box17503_1_gram561_run16_eq))

def box17503_1_gram561 : Tree 11 := .close 21 0x905292819081923182a091802180a250321050a8918490849543906284a193814381a081408180312180
private theorem box17503_1_gram561_checked : box17503_1_gram561.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram560_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram561_run (by decide +kernel)

private def box17503_1_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram560_right.bind (run row17503Orientation.signs 8 0x21a77296927672a5a285928597a474a1748182a02180a25075a850a8a98587a39543a38193814381a0818031))).map Grid.toRows)
private def box17503_1_gram562_run0 : Option (Grid 11) := box17503_1_gram562_run0Rows.map Grid.ofRows
private theorem box17503_1_gram562_run0_eq : (box17503_1_gram560_right.bind (run row17503Orientation.signs 8 0x21a77296927672a5a285928597a474a1748182a02180a25075a850a8a98587a39543a38193814381a0818031)) = box17503_1_gram562_run0 := by decide +kernel

private def box17503_1_gram562_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram562_run0.bind (run row17503Orientation.signs 8 0x21a77296927672a5a285928597a474a1748182a02180a25075a850a8))).map Grid.toRows)
private def box17503_1_gram562_run8 : Option (Grid 11) := box17503_1_gram562_run8Rows.map Grid.ofRows
private theorem box17503_1_gram562_run8_eq : (box17503_1_gram562_run0.bind (run row17503Orientation.signs 8 0x21a77296927672a5a285928597a474a1748182a02180a25075a850a8)) = box17503_1_gram562_run8 := by decide +kernel

private def box17503_1_gram562_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram562_run8.bind (run row17503Orientation.signs 6 0x21a77296927672a5a2859285))).map Grid.toRows)
private def box17503_1_gram562_run16 : Option (Grid 11) := box17503_1_gram562_run16Rows.map Grid.ofRows
private theorem box17503_1_gram562_run16_eq : (box17503_1_gram562_run8.bind (run row17503Orientation.signs 6 0x21a77296927672a5a2859285)) = box17503_1_gram562_run16 := by decide +kernel

private theorem box17503_1_gram562_run : box17503_1_gram560_right.bind (run row17503Orientation.signs 22 0x21a77296927672a5a285928597a474a1748182a02180a25075a850a8a98587a39543a38193814381a0818031) = box17503_1_gram562_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x21a77296927672a5a285928597a474a1748182a02180a25075a850a8a98587a39543a38193814381a0818031 box17503_1_gram562_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x21a77296927672a5a285928597a474a1748182a02180a25075a850a8 box17503_1_gram562_run8_eq (box17503_1_gram562_run16_eq))

def box17503_1_gram562 : Tree 11 := .close 22 0x21a77296927672a5a285928597a474a1748182a02180a25075a850a8a98587a39543a38193814381a0818031
private theorem box17503_1_gram562_checked : box17503_1_gram562.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram560_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram562_run (by decide +kernel)

def box17503_1_gram560 : Tree 11 := .split 9 0x605254a1215053a851a850a882a584a1a381 1 8 (107374905364280) box17503_1_gram561 box17503_1_gram562
private theorem box17503_1_gram560_checked : box17503_1_gram560.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram559_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram560_run box17503_1_gram560_left_eq box17503_1_gram560_right_eq box17503_1_gram561_checked box17503_1_gram562_checked

private def box17503_1_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram559_right.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a981908121a0a28591a482a0a980a9859084954354a193814381a25184a053a851a850a8918484a140a1a381a081))).map Grid.toRows)
private def box17503_1_gram563_run0 : Option (Grid 11) := box17503_1_gram563_run0Rows.map Grid.ofRows
private theorem box17503_1_gram563_run0_eq : (box17503_1_gram559_right.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a981908121a0a28591a482a0a980a9859084954354a193814381a25184a053a851a850a8918484a140a1a381a081)) = box17503_1_gram563_run0 := by decide +kernel

private def box17503_1_gram563_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram563_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a981908121a0a28591a482a0a980a9859084954354a193814381a25184a0))).map Grid.toRows)
private def box17503_1_gram563_run8 : Option (Grid 11) := box17503_1_gram563_run8Rows.map Grid.ofRows
private theorem box17503_1_gram563_run8_eq : (box17503_1_gram563_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a981908121a0a28591a482a0a980a9859084954354a193814381a25184a0)) = box17503_1_gram563_run8 := by decide +kernel

private def box17503_1_gram563_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram563_run8.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a981908121a0a28591a482a0a980))).map Grid.toRows)
private def box17503_1_gram563_run16 : Option (Grid 11) := box17503_1_gram563_run16Rows.map Grid.ofRows
private theorem box17503_1_gram563_run16_eq : (box17503_1_gram563_run8.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a981908121a0a28591a482a0a980)) = box17503_1_gram563_run16 := by decide +kernel

private def box17503_1_gram563_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram563_run16.bind (run row17503Orientation.signs 3 0x90a2a0929052))).map Grid.toRows)
private def box17503_1_gram563_run24 : Option (Grid 11) := box17503_1_gram563_run24Rows.map Grid.ofRows
private theorem box17503_1_gram563_run24_eq : (box17503_1_gram563_run16.bind (run row17503Orientation.signs 3 0x90a2a0929052)) = box17503_1_gram563_run24 := by decide +kernel

private theorem box17503_1_gram563_run : box17503_1_gram559_right.bind (run row17503Orientation.signs 27 0x90a2a092905292a1a981908121a0a28591a482a0a980a9859084954354a193814381a25184a053a851a850a8918484a140a1a381a081) = box17503_1_gram563_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x90a2a092905292a1a981908121a0a28591a482a0a980a9859084954354a193814381a25184a053a851a850a8918484a140a1a381a081 box17503_1_gram563_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x90a2a092905292a1a981908121a0a28591a482a0a980a9859084954354a193814381a25184a0 box17503_1_gram563_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x90a2a092905292a1a981908121a0a28591a482a0a980 box17503_1_gram563_run16_eq (box17503_1_gram563_run24_eq)))

def box17503_1_gram563 : Tree 11 := .close 27 0x90a2a092905292a1a981908121a0a28591a482a0a980a9859084954354a193814381a25184a053a851a850a8918484a140a1a381a081
private theorem box17503_1_gram563_checked : box17503_1_gram563.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram559_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram563_run (by decide +kernel)

def box17503_1_gram559 : Tree 11 := .split 7 0x903191a4a981938191a451a4a081 8 10 (-104364364575780) box17503_1_gram560 box17503_1_gram563
private theorem box17503_1_gram559_checked : box17503_1_gram559.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram558_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram559_run box17503_1_gram559_left_eq box17503_1_gram559_right_eq box17503_1_gram560_checked box17503_1_gram563_checked

private def box17503_1_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram558_right.bind (run row17503Orientation.signs 8 0x938191a45043a98191a451a454a1a98191a451a4a9814381408153a851a891a484a1a371a041))).map Grid.toRows)
private def box17503_1_gram564_run0 : Option (Grid 11) := box17503_1_gram564_run0Rows.map Grid.ofRows
private theorem box17503_1_gram564_run0_eq : (box17503_1_gram558_right.bind (run row17503Orientation.signs 8 0x938191a45043a98191a451a454a1a98191a451a4a9814381408153a851a891a484a1a371a041)) = box17503_1_gram564_run0 := by decide +kernel

private def box17503_1_gram564_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram564_run0.bind (run row17503Orientation.signs 8 0x938191a45043a98191a451a454a1a98191a451a4a981))).map Grid.toRows)
private def box17503_1_gram564_run8 : Option (Grid 11) := box17503_1_gram564_run8Rows.map Grid.ofRows
private theorem box17503_1_gram564_run8_eq : (box17503_1_gram564_run0.bind (run row17503Orientation.signs 8 0x938191a45043a98191a451a454a1a98191a451a4a981)) = box17503_1_gram564_run8 := by decide +kernel

private def box17503_1_gram564_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram564_run8.bind (run row17503Orientation.signs 3 0x938191a45043))).map Grid.toRows)
private def box17503_1_gram564_run16 : Option (Grid 11) := box17503_1_gram564_run16Rows.map Grid.ofRows
private theorem box17503_1_gram564_run16_eq : (box17503_1_gram564_run8.bind (run row17503Orientation.signs 3 0x938191a45043)) = box17503_1_gram564_run16 := by decide +kernel

private theorem box17503_1_gram564_run : box17503_1_gram558_right.bind (run row17503Orientation.signs 19 0x938191a45043a98191a451a454a1a98191a451a4a9814381408153a851a891a484a1a371a041) = box17503_1_gram564_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x938191a45043a98191a451a454a1a98191a451a4a9814381408153a851a891a484a1a371a041 box17503_1_gram564_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x938191a45043a98191a451a454a1a98191a451a4a981 box17503_1_gram564_run8_eq (box17503_1_gram564_run16_eq))

private def box17503_1_gram564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram564_run16 0 0 8 10 (-104364364575780) false).map Grid.toRows)
private def box17503_1_gram564_left : Option (Grid 11) := box17503_1_gram564_leftRows.map Grid.ofRows
private theorem box17503_1_gram564_left_eq : splitChild? row17503Orientation.signs box17503_1_gram564_run16 0 0 8 10 (-104364364575780) false = box17503_1_gram564_left := by decide +kernel

private def box17503_1_gram564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram564_run16 0 0 8 10 (-104364364575780) true).map Grid.toRows)
private def box17503_1_gram564_right : Option (Grid 11) := box17503_1_gram564_rightRows.map Grid.ofRows
private theorem box17503_1_gram564_right_eq : splitChild? row17503Orientation.signs box17503_1_gram564_run16 0 0 8 10 (-104364364575780) true = box17503_1_gram564_right := by decide +kernel

private def box17503_1_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram564_left.bind (run row17503Orientation.signs 8 0x9052923190319180931095a891a4905292a1a981938195a891a891a4a981a98591a49543a9819381908191a850a8a98591a49543938191a8a98591a4954354a1a98193814381903153a891a851a8a28591a484a1a981a381))).map Grid.toRows)
private def box17503_1_gram565_run0 : Option (Grid 11) := box17503_1_gram565_run0Rows.map Grid.ofRows
private theorem box17503_1_gram565_run0_eq : (box17503_1_gram564_left.bind (run row17503Orientation.signs 8 0x9052923190319180931095a891a4905292a1a981938195a891a891a4a981a98591a49543a9819381908191a850a8a98591a49543938191a8a98591a4954354a1a98193814381903153a891a851a8a28591a484a1a981a381)) = box17503_1_gram565_run0 := by decide +kernel

private def box17503_1_gram565_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram565_run0.bind (run row17503Orientation.signs 8 0x9052923190319180931095a891a4905292a1a981938195a891a891a4a981a98591a49543a9819381908191a850a8a98591a49543938191a8a98591a4954354a1a981938143819031))).map Grid.toRows)
private def box17503_1_gram565_run8 : Option (Grid 11) := box17503_1_gram565_run8Rows.map Grid.ofRows
private theorem box17503_1_gram565_run8_eq : (box17503_1_gram565_run0.bind (run row17503Orientation.signs 8 0x9052923190319180931095a891a4905292a1a981938195a891a891a4a981a98591a49543a9819381908191a850a8a98591a49543938191a8a98591a4954354a1a981938143819031)) = box17503_1_gram565_run8 := by decide +kernel

private def box17503_1_gram565_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram565_run8.bind (run row17503Orientation.signs 8 0x9052923190319180931095a891a4905292a1a981938195a891a891a4a981a98591a49543a9819381908191a850a8a98591a49543938191a8))).map Grid.toRows)
private def box17503_1_gram565_run16 : Option (Grid 11) := box17503_1_gram565_run16Rows.map Grid.ofRows
private theorem box17503_1_gram565_run16_eq : (box17503_1_gram565_run8.bind (run row17503Orientation.signs 8 0x9052923190319180931095a891a4905292a1a981938195a891a891a4a981a98591a49543a9819381908191a850a8a98591a49543938191a8)) = box17503_1_gram565_run16 := by decide +kernel

private def box17503_1_gram565_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram565_run16.bind (run row17503Orientation.signs 8 0x9052923190319180931095a891a4905292a1a981938195a891a891a4a981a98591a49543a9819381))).map Grid.toRows)
private def box17503_1_gram565_run24 : Option (Grid 11) := box17503_1_gram565_run24Rows.map Grid.ofRows
private theorem box17503_1_gram565_run24_eq : (box17503_1_gram565_run16.bind (run row17503Orientation.signs 8 0x9052923190319180931095a891a4905292a1a981938195a891a891a4a981a98591a49543a9819381)) = box17503_1_gram565_run24 := by decide +kernel

private def box17503_1_gram565_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram565_run24.bind (run row17503Orientation.signs 8 0x9052923190319180931095a891a4905292a1a981938195a8))).map Grid.toRows)
private def box17503_1_gram565_run32 : Option (Grid 11) := box17503_1_gram565_run32Rows.map Grid.ofRows
private theorem box17503_1_gram565_run32_eq : (box17503_1_gram565_run24.bind (run row17503Orientation.signs 8 0x9052923190319180931095a891a4905292a1a981938195a8)) = box17503_1_gram565_run32 := by decide +kernel

private def box17503_1_gram565_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram565_run32.bind (run row17503Orientation.signs 4 0x9052923190319180))).map Grid.toRows)
private def box17503_1_gram565_run40 : Option (Grid 11) := box17503_1_gram565_run40Rows.map Grid.ofRows
private theorem box17503_1_gram565_run40_eq : (box17503_1_gram565_run32.bind (run row17503Orientation.signs 4 0x9052923190319180)) = box17503_1_gram565_run40 := by decide +kernel

private theorem box17503_1_gram565_run : box17503_1_gram564_left.bind (run row17503Orientation.signs 44 0x9052923190319180931095a891a4905292a1a981938195a891a891a4a981a98591a49543a9819381908191a850a8a98591a49543938191a8a98591a4954354a1a98193814381903153a891a851a8a28591a484a1a981a381) = box17503_1_gram565_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x9052923190319180931095a891a4905292a1a981938195a891a891a4a981a98591a49543a9819381908191a850a8a98591a49543938191a8a98591a4954354a1a98193814381903153a891a851a8a28591a484a1a981a381 box17503_1_gram565_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x9052923190319180931095a891a4905292a1a981938195a891a891a4a981a98591a49543a9819381908191a850a8a98591a49543938191a8a98591a4954354a1a981938143819031 box17503_1_gram565_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x9052923190319180931095a891a4905292a1a981938195a891a891a4a981a98591a49543a9819381908191a850a8a98591a49543938191a8 box17503_1_gram565_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x9052923190319180931095a891a4905292a1a981938195a891a891a4a981a98591a49543a9819381 box17503_1_gram565_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x9052923190319180931095a891a4905292a1a981938195a8 box17503_1_gram565_run32_eq (box17503_1_gram565_run40_eq)))))

def box17503_1_gram565 : Tree 11 := .close 44 0x9052923190319180931095a891a4905292a1a981938195a891a891a4a981a98591a49543a9819381908191a850a8a98591a49543938191a8a98591a4954354a1a98193814381903153a891a851a8a28591a484a1a981a381
private theorem box17503_1_gram565_checked : box17503_1_gram565.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram564_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram565_run (by decide +kernel)

private def box17503_1_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram564_right.bind (run row17503Orientation.signs 8 0x90a290529081a941903191a292a1a98121a0a28591a482a0a985a285954354a1438182a0a25053a851a850a884a1a381a081))).map Grid.toRows)
private def box17503_1_gram566_run0 : Option (Grid 11) := box17503_1_gram566_run0Rows.map Grid.ofRows
private theorem box17503_1_gram566_run0_eq : (box17503_1_gram564_right.bind (run row17503Orientation.signs 8 0x90a290529081a941903191a292a1a98121a0a28591a482a0a985a285954354a1438182a0a25053a851a850a884a1a381a081)) = box17503_1_gram566_run0 := by decide +kernel

private def box17503_1_gram566_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram566_run0.bind (run row17503Orientation.signs 8 0x90a290529081a941903191a292a1a98121a0a28591a482a0a985a285954354a14381))).map Grid.toRows)
private def box17503_1_gram566_run8 : Option (Grid 11) := box17503_1_gram566_run8Rows.map Grid.ofRows
private theorem box17503_1_gram566_run8_eq : (box17503_1_gram566_run0.bind (run row17503Orientation.signs 8 0x90a290529081a941903191a292a1a98121a0a28591a482a0a985a285954354a14381)) = box17503_1_gram566_run8 := by decide +kernel

private def box17503_1_gram566_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram566_run8.bind (run row17503Orientation.signs 8 0x90a290529081a941903191a292a1a98121a0))).map Grid.toRows)
private def box17503_1_gram566_run16 : Option (Grid 11) := box17503_1_gram566_run16Rows.map Grid.ofRows
private theorem box17503_1_gram566_run16_eq : (box17503_1_gram566_run8.bind (run row17503Orientation.signs 8 0x90a290529081a941903191a292a1a98121a0)) = box17503_1_gram566_run16 := by decide +kernel

private def box17503_1_gram566_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram566_run16.bind (run row17503Orientation.signs 1 0x90a2))).map Grid.toRows)
private def box17503_1_gram566_run24 : Option (Grid 11) := box17503_1_gram566_run24Rows.map Grid.ofRows
private theorem box17503_1_gram566_run24_eq : (box17503_1_gram566_run16.bind (run row17503Orientation.signs 1 0x90a2)) = box17503_1_gram566_run24 := by decide +kernel

private theorem box17503_1_gram566_run : box17503_1_gram564_right.bind (run row17503Orientation.signs 25 0x90a290529081a941903191a292a1a98121a0a28591a482a0a985a285954354a1438182a0a25053a851a850a884a1a381a081) = box17503_1_gram566_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x90a290529081a941903191a292a1a98121a0a28591a482a0a985a285954354a1438182a0a25053a851a850a884a1a381a081 box17503_1_gram566_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x90a290529081a941903191a292a1a98121a0a28591a482a0a985a285954354a14381 box17503_1_gram566_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x90a290529081a941903191a292a1a98121a0 box17503_1_gram566_run16_eq (box17503_1_gram566_run24_eq)))

def box17503_1_gram566 : Tree 11 := .close 25 0x90a290529081a941903191a292a1a98121a0a28591a482a0a985a285954354a1438182a0a25053a851a850a884a1a381a081
private theorem box17503_1_gram566_checked : box17503_1_gram566.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram564_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram566_run (by decide +kernel)

def box17503_1_gram564 : Tree 11 := .split 19 0x938191a45043a98191a451a454a1a98191a451a4a9814381408153a851a891a484a1a371a041 8 10 (-104364364575780) box17503_1_gram565 box17503_1_gram566
private theorem box17503_1_gram564_checked : box17503_1_gram564.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram558_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram564_run box17503_1_gram564_left_eq box17503_1_gram564_right_eq box17503_1_gram565_checked box17503_1_gram566_checked

def box17503_1_gram558 : Tree 11 := .split 1 0x8031 1 10 (156200421425244) box17503_1_gram559 box17503_1_gram564
private theorem box17503_1_gram558_checked : box17503_1_gram558.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram557_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram558_run box17503_1_gram558_left_eq box17503_1_gram558_right_eq box17503_1_gram559_checked box17503_1_gram564_checked

private def box17503_1_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram557_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_1_gram567_run0 : Option (Grid 11) := box17503_1_gram567_run0Rows.map Grid.ofRows
private theorem box17503_1_gram567_run0_eq : (box17503_1_gram557_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_1_gram567_run0 := by decide +kernel

private theorem box17503_1_gram567_run : box17503_1_gram557_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_1_gram567_run0 :=
  box17503_1_gram567_run0_eq

private def box17503_1_gram567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram567_run0 0 0 1 10 (156200421425244) false).map Grid.toRows)
private def box17503_1_gram567_left : Option (Grid 11) := box17503_1_gram567_leftRows.map Grid.ofRows
private theorem box17503_1_gram567_left_eq : splitChild? row17503Orientation.signs box17503_1_gram567_run0 0 0 1 10 (156200421425244) false = box17503_1_gram567_left := by decide +kernel

private def box17503_1_gram567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram567_run0 0 0 1 10 (156200421425244) true).map Grid.toRows)
private def box17503_1_gram567_right : Option (Grid 11) := box17503_1_gram567_rightRows.map Grid.ofRows
private theorem box17503_1_gram567_right_eq : splitChild? row17503Orientation.signs box17503_1_gram567_run0 0 0 1 10 (156200421425244) true = box17503_1_gram567_right := by decide +kernel

private def box17503_1_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram567_left.bind (run row17503Orientation.signs 8 0x91a451a4504354a1a981438153a851a891a451a484a140a1a371))).map Grid.toRows)
private def box17503_1_gram568_run0 : Option (Grid 11) := box17503_1_gram568_run0Rows.map Grid.ofRows
private theorem box17503_1_gram568_run0_eq : (box17503_1_gram567_left.bind (run row17503Orientation.signs 8 0x91a451a4504354a1a981438153a851a891a451a484a140a1a371)) = box17503_1_gram568_run0 := by decide +kernel

private def box17503_1_gram568_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram568_run0.bind (run row17503Orientation.signs 5 0x91a451a4504354a1a981))).map Grid.toRows)
private def box17503_1_gram568_run8 : Option (Grid 11) := box17503_1_gram568_run8Rows.map Grid.ofRows
private theorem box17503_1_gram568_run8_eq : (box17503_1_gram568_run0.bind (run row17503Orientation.signs 5 0x91a451a4504354a1a981)) = box17503_1_gram568_run8 := by decide +kernel

private theorem box17503_1_gram568_run : box17503_1_gram567_left.bind (run row17503Orientation.signs 13 0x91a451a4504354a1a981438153a851a891a451a484a140a1a371) = box17503_1_gram568_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x91a451a4504354a1a981438153a851a891a451a484a140a1a371 box17503_1_gram568_run0_eq (box17503_1_gram568_run8_eq)

private def box17503_1_gram568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram568_run8 0 0 8 10 (-104364364575780) false).map Grid.toRows)
private def box17503_1_gram568_left : Option (Grid 11) := box17503_1_gram568_leftRows.map Grid.ofRows
private theorem box17503_1_gram568_left_eq : splitChild? row17503Orientation.signs box17503_1_gram568_run8 0 0 8 10 (-104364364575780) false = box17503_1_gram568_left := by decide +kernel

private def box17503_1_gram568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram568_run8 0 0 8 10 (-104364364575780) true).map Grid.toRows)
private def box17503_1_gram568_right : Option (Grid 11) := box17503_1_gram568_rightRows.map Grid.ofRows
private theorem box17503_1_gram568_right_eq : splitChild? row17503Orientation.signs box17503_1_gram568_run8 0 0 8 10 (-104364364575780) true = box17503_1_gram568_right := by decide +kernel

private def box17503_1_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram568_left.bind (run row17503Orientation.signs 8 0x8091918091a4905292a1a981903195a891a8a98591a49543a9819381438191a8a98591a49543849193814381a94191a8a98591a495438491a981938191a8a98591a4954354a1938191a8a98551a4954354a1938191a8a98591a451a4954354a1a9819381438153a891a851a850a8a28591a484a1a981a381))).map Grid.toRows)
private def box17503_1_gram569_run0 : Option (Grid 11) := box17503_1_gram569_run0Rows.map Grid.ofRows
private theorem box17503_1_gram569_run0_eq : (box17503_1_gram568_left.bind (run row17503Orientation.signs 8 0x8091918091a4905292a1a981903195a891a8a98591a49543a9819381438191a8a98591a49543849193814381a94191a8a98591a495438491a981938191a8a98591a4954354a1938191a8a98551a4954354a1938191a8a98591a451a4954354a1a9819381438153a891a851a850a8a28591a484a1a981a381)) = box17503_1_gram569_run0 := by decide +kernel

private def box17503_1_gram569_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram569_run0.bind (run row17503Orientation.signs 8 0x8091918091a4905292a1a981903195a891a8a98591a49543a9819381438191a8a98591a49543849193814381a94191a8a98591a495438491a981938191a8a98591a4954354a1938191a8a98551a4954354a1938191a8a98591a451a4954354a1a9819381438153a8))).map Grid.toRows)
private def box17503_1_gram569_run8 : Option (Grid 11) := box17503_1_gram569_run8Rows.map Grid.ofRows
private theorem box17503_1_gram569_run8_eq : (box17503_1_gram569_run0.bind (run row17503Orientation.signs 8 0x8091918091a4905292a1a981903195a891a8a98591a49543a9819381438191a8a98591a49543849193814381a94191a8a98591a495438491a981938191a8a98591a4954354a1938191a8a98551a4954354a1938191a8a98591a451a4954354a1a9819381438153a8)) = box17503_1_gram569_run8 := by decide +kernel

private def box17503_1_gram569_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram569_run8.bind (run row17503Orientation.signs 8 0x8091918091a4905292a1a981903195a891a8a98591a49543a9819381438191a8a98591a49543849193814381a94191a8a98591a495438491a981938191a8a98591a4954354a1938191a8a98551a4954354a1938191a8a985))).map Grid.toRows)
private def box17503_1_gram569_run16 : Option (Grid 11) := box17503_1_gram569_run16Rows.map Grid.ofRows
private theorem box17503_1_gram569_run16_eq : (box17503_1_gram569_run8.bind (run row17503Orientation.signs 8 0x8091918091a4905292a1a981903195a891a8a98591a49543a9819381438191a8a98591a49543849193814381a94191a8a98591a495438491a981938191a8a98591a4954354a1938191a8a98551a4954354a1938191a8a985)) = box17503_1_gram569_run16 := by decide +kernel

private def box17503_1_gram569_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram569_run16.bind (run row17503Orientation.signs 8 0x8091918091a4905292a1a981903195a891a8a98591a49543a9819381438191a8a98591a49543849193814381a94191a8a98591a495438491a981938191a8a98591a4954354a19381))).map Grid.toRows)
private def box17503_1_gram569_run24 : Option (Grid 11) := box17503_1_gram569_run24Rows.map Grid.ofRows
private theorem box17503_1_gram569_run24_eq : (box17503_1_gram569_run16.bind (run row17503Orientation.signs 8 0x8091918091a4905292a1a981903195a891a8a98591a49543a9819381438191a8a98591a49543849193814381a94191a8a98591a495438491a981938191a8a98591a4954354a19381)) = box17503_1_gram569_run24 := by decide +kernel

private def box17503_1_gram569_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram569_run24.bind (run row17503Orientation.signs 8 0x8091918091a4905292a1a981903195a891a8a98591a49543a9819381438191a8a98591a49543849193814381a94191a8a98591a495438491))).map Grid.toRows)
private def box17503_1_gram569_run32 : Option (Grid 11) := box17503_1_gram569_run32Rows.map Grid.ofRows
private theorem box17503_1_gram569_run32_eq : (box17503_1_gram569_run24.bind (run row17503Orientation.signs 8 0x8091918091a4905292a1a981903195a891a8a98591a49543a9819381438191a8a98591a49543849193814381a94191a8a98591a495438491)) = box17503_1_gram569_run32 := by decide +kernel

private def box17503_1_gram569_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram569_run32.bind (run row17503Orientation.signs 8 0x8091918091a4905292a1a981903195a891a8a98591a49543a9819381438191a8a98591a495438491))).map Grid.toRows)
private def box17503_1_gram569_run40 : Option (Grid 11) := box17503_1_gram569_run40Rows.map Grid.ofRows
private theorem box17503_1_gram569_run40_eq : (box17503_1_gram569_run32.bind (run row17503Orientation.signs 8 0x8091918091a4905292a1a981903195a891a8a98591a49543a9819381438191a8a98591a495438491)) = box17503_1_gram569_run40 := by decide +kernel

private def box17503_1_gram569_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram569_run40.bind (run row17503Orientation.signs 8 0x8091918091a4905292a1a981903195a891a8a98591a49543))).map Grid.toRows)
private def box17503_1_gram569_run48 : Option (Grid 11) := box17503_1_gram569_run48Rows.map Grid.ofRows
private theorem box17503_1_gram569_run48_eq : (box17503_1_gram569_run40.bind (run row17503Orientation.signs 8 0x8091918091a4905292a1a981903195a891a8a98591a49543)) = box17503_1_gram569_run48 := by decide +kernel

private def box17503_1_gram569_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram569_run48.bind (run row17503Orientation.signs 4 0x8091918091a49052))).map Grid.toRows)
private def box17503_1_gram569_run56 : Option (Grid 11) := box17503_1_gram569_run56Rows.map Grid.ofRows
private theorem box17503_1_gram569_run56_eq : (box17503_1_gram569_run48.bind (run row17503Orientation.signs 4 0x8091918091a49052)) = box17503_1_gram569_run56 := by decide +kernel

private theorem box17503_1_gram569_run : box17503_1_gram568_left.bind (run row17503Orientation.signs 60 0x8091918091a4905292a1a981903195a891a8a98591a49543a9819381438191a8a98591a49543849193814381a94191a8a98591a495438491a981938191a8a98591a4954354a1938191a8a98551a4954354a1938191a8a98591a451a4954354a1a9819381438153a891a851a850a8a28591a484a1a981a381) = box17503_1_gram569_run56 :=
  run_from_eq row17503Orientation.signs 8 52 0x8091918091a4905292a1a981903195a891a8a98591a49543a9819381438191a8a98591a49543849193814381a94191a8a98591a495438491a981938191a8a98591a4954354a1938191a8a98551a4954354a1938191a8a98591a451a4954354a1a9819381438153a891a851a850a8a28591a484a1a981a381 box17503_1_gram569_run0_eq (run_from_eq row17503Orientation.signs 8 44 0x8091918091a4905292a1a981903195a891a8a98591a49543a9819381438191a8a98591a49543849193814381a94191a8a98591a495438491a981938191a8a98591a4954354a1938191a8a98551a4954354a1938191a8a98591a451a4954354a1a9819381438153a8 box17503_1_gram569_run8_eq (run_from_eq row17503Orientation.signs 8 36 0x8091918091a4905292a1a981903195a891a8a98591a49543a9819381438191a8a98591a49543849193814381a94191a8a98591a495438491a981938191a8a98591a4954354a1938191a8a98551a4954354a1938191a8a985 box17503_1_gram569_run16_eq (run_from_eq row17503Orientation.signs 8 28 0x8091918091a4905292a1a981903195a891a8a98591a49543a9819381438191a8a98591a49543849193814381a94191a8a98591a495438491a981938191a8a98591a4954354a19381 box17503_1_gram569_run24_eq (run_from_eq row17503Orientation.signs 8 20 0x8091918091a4905292a1a981903195a891a8a98591a49543a9819381438191a8a98591a49543849193814381a94191a8a98591a495438491 box17503_1_gram569_run32_eq (run_from_eq row17503Orientation.signs 8 12 0x8091918091a4905292a1a981903195a891a8a98591a49543a9819381438191a8a98591a495438491 box17503_1_gram569_run40_eq (run_from_eq row17503Orientation.signs 8 4 0x8091918091a4905292a1a981903195a891a8a98591a49543 box17503_1_gram569_run48_eq (box17503_1_gram569_run56_eq)))))))

def box17503_1_gram569 : Tree 11 := .close 60 0x8091918091a4905292a1a981903195a891a8a98591a49543a9819381438191a8a98591a49543849193814381a94191a8a98591a495438491a981938191a8a98591a4954354a1938191a8a98551a4954354a1938191a8a98591a451a4954354a1a9819381438153a891a851a850a8a28591a484a1a981a381
private theorem box17503_1_gram569_checked : box17503_1_gram569.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram568_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram569_run (by decide +kernel)

private def box17503_1_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram568_right.bind (run row17503Orientation.signs 8 0x931091a49052938192719231903195a891a850a87296a98591a4954397a192a1a9819381a98591a495439381a94191a8a985954354a19381438153a891a851a884a1a381))).map Grid.toRows)
private def box17503_1_gram570_run0 : Option (Grid 11) := box17503_1_gram570_run0Rows.map Grid.ofRows
private theorem box17503_1_gram570_run0_eq : (box17503_1_gram568_right.bind (run row17503Orientation.signs 8 0x931091a49052938192719231903195a891a850a87296a98591a4954397a192a1a9819381a98591a495439381a94191a8a985954354a19381438153a891a851a884a1a381)) = box17503_1_gram570_run0 := by decide +kernel

private def box17503_1_gram570_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram570_run0.bind (run row17503Orientation.signs 8 0x931091a49052938192719231903195a891a850a87296a98591a4954397a192a1a9819381a98591a495439381a94191a8a9859543))).map Grid.toRows)
private def box17503_1_gram570_run8 : Option (Grid 11) := box17503_1_gram570_run8Rows.map Grid.ofRows
private theorem box17503_1_gram570_run8_eq : (box17503_1_gram570_run0.bind (run row17503Orientation.signs 8 0x931091a49052938192719231903195a891a850a87296a98591a4954397a192a1a9819381a98591a495439381a94191a8a9859543)) = box17503_1_gram570_run8 := by decide +kernel

private def box17503_1_gram570_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram570_run8.bind (run row17503Orientation.signs 8 0x931091a49052938192719231903195a891a850a87296a98591a4954397a192a1a9819381))).map Grid.toRows)
private def box17503_1_gram570_run16 : Option (Grid 11) := box17503_1_gram570_run16Rows.map Grid.ofRows
private theorem box17503_1_gram570_run16_eq : (box17503_1_gram570_run8.bind (run row17503Orientation.signs 8 0x931091a49052938192719231903195a891a850a87296a98591a4954397a192a1a9819381)) = box17503_1_gram570_run16 := by decide +kernel

private def box17503_1_gram570_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram570_run16.bind (run row17503Orientation.signs 8 0x931091a49052938192719231903195a891a850a8))).map Grid.toRows)
private def box17503_1_gram570_run24 : Option (Grid 11) := box17503_1_gram570_run24Rows.map Grid.ofRows
private theorem box17503_1_gram570_run24_eq : (box17503_1_gram570_run16.bind (run row17503Orientation.signs 8 0x931091a49052938192719231903195a891a850a8)) = box17503_1_gram570_run24 := by decide +kernel

private def box17503_1_gram570_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram570_run24.bind (run row17503Orientation.signs 2 0x931091a4))).map Grid.toRows)
private def box17503_1_gram570_run32 : Option (Grid 11) := box17503_1_gram570_run32Rows.map Grid.ofRows
private theorem box17503_1_gram570_run32_eq : (box17503_1_gram570_run24.bind (run row17503Orientation.signs 2 0x931091a4)) = box17503_1_gram570_run32 := by decide +kernel

private theorem box17503_1_gram570_run : box17503_1_gram568_right.bind (run row17503Orientation.signs 34 0x931091a49052938192719231903195a891a850a87296a98591a4954397a192a1a9819381a98591a495439381a94191a8a985954354a19381438153a891a851a884a1a381) = box17503_1_gram570_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x931091a49052938192719231903195a891a850a87296a98591a4954397a192a1a9819381a98591a495439381a94191a8a985954354a19381438153a891a851a884a1a381 box17503_1_gram570_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x931091a49052938192719231903195a891a850a87296a98591a4954397a192a1a9819381a98591a495439381a94191a8a9859543 box17503_1_gram570_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x931091a49052938192719231903195a891a850a87296a98591a4954397a192a1a9819381 box17503_1_gram570_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x931091a49052938192719231903195a891a850a8 box17503_1_gram570_run24_eq (box17503_1_gram570_run32_eq))))

def box17503_1_gram570 : Tree 11 := .close 34 0x931091a49052938192719231903195a891a850a87296a98591a4954397a192a1a9819381a98591a495439381a94191a8a985954354a19381438153a891a851a884a1a381
private theorem box17503_1_gram570_checked : box17503_1_gram570.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram568_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram570_run (by decide +kernel)

def box17503_1_gram568 : Tree 11 := .split 13 0x91a451a4504354a1a981438153a851a891a451a484a140a1a371 8 10 (-104364364575780) box17503_1_gram569 box17503_1_gram570
private theorem box17503_1_gram568_checked : box17503_1_gram568.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram567_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram568_run box17503_1_gram568_left_eq box17503_1_gram568_right_eq box17503_1_gram569_checked box17503_1_gram570_checked

private def box17503_1_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram567_right.bind (run row17503Orientation.signs 8 0x91a4a98191a451a454a1a98191a451a4504354a1a9814381a37153a851a891a451a4718387a184a140a1a371))).map Grid.toRows)
private def box17503_1_gram571_run0 : Option (Grid 11) := box17503_1_gram571_run0Rows.map Grid.ofRows
private theorem box17503_1_gram571_run0_eq : (box17503_1_gram567_right.bind (run row17503Orientation.signs 8 0x91a4a98191a451a454a1a98191a451a4504354a1a9814381a37153a851a891a451a4718387a184a140a1a371)) = box17503_1_gram571_run0 := by decide +kernel

private def box17503_1_gram571_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram571_run0.bind (run row17503Orientation.signs 8 0x91a4a98191a451a454a1a98191a451a4504354a1a9814381a37153a8))).map Grid.toRows)
private def box17503_1_gram571_run8 : Option (Grid 11) := box17503_1_gram571_run8Rows.map Grid.ofRows
private theorem box17503_1_gram571_run8_eq : (box17503_1_gram571_run0.bind (run row17503Orientation.signs 8 0x91a4a98191a451a454a1a98191a451a4504354a1a9814381a37153a8)) = box17503_1_gram571_run8 := by decide +kernel

private def box17503_1_gram571_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram571_run8.bind (run row17503Orientation.signs 6 0x91a4a98191a451a454a1a981))).map Grid.toRows)
private def box17503_1_gram571_run16 : Option (Grid 11) := box17503_1_gram571_run16Rows.map Grid.ofRows
private theorem box17503_1_gram571_run16_eq : (box17503_1_gram571_run8.bind (run row17503Orientation.signs 6 0x91a4a98191a451a454a1a981)) = box17503_1_gram571_run16 := by decide +kernel

private theorem box17503_1_gram571_run : box17503_1_gram567_right.bind (run row17503Orientation.signs 22 0x91a4a98191a451a454a1a98191a451a4504354a1a9814381a37153a851a891a451a4718387a184a140a1a371) = box17503_1_gram571_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x91a4a98191a451a454a1a98191a451a4504354a1a9814381a37153a851a891a451a4718387a184a140a1a371 box17503_1_gram571_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x91a4a98191a451a454a1a98191a451a4504354a1a9814381a37153a8 box17503_1_gram571_run8_eq (box17503_1_gram571_run16_eq))

private def box17503_1_gram571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram571_run16 0 0 8 10 (-104364364575780) false).map Grid.toRows)
private def box17503_1_gram571_left : Option (Grid 11) := box17503_1_gram571_leftRows.map Grid.ofRows
private theorem box17503_1_gram571_left_eq : splitChild? row17503Orientation.signs box17503_1_gram571_run16 0 0 8 10 (-104364364575780) false = box17503_1_gram571_left := by decide +kernel

private def box17503_1_gram571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram571_run16 0 0 8 10 (-104364364575780) true).map Grid.toRows)
private def box17503_1_gram571_right : Option (Grid 11) := box17503_1_gram571_rightRows.map Grid.ofRows
private theorem box17503_1_gram571_right_eq : splitChild? row17503Orientation.signs box17503_1_gram571_run16 0 0 8 10 (-104364364575780) true = box17503_1_gram571_right := by decide +kernel

private def box17503_1_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram571_left.bind (run row17503Orientation.signs 8 0x932121303210219772969276329597a491a492a1978193817251a941215095a853a891a85198a98595a374a19381a3717451a94175a853a891a851a850a8a285718387a1a081))).map Grid.toRows)
private def box17503_1_gram572_run0 : Option (Grid 11) := box17503_1_gram572_run0Rows.map Grid.ofRows
private theorem box17503_1_gram572_run0_eq : (box17503_1_gram571_left.bind (run row17503Orientation.signs 8 0x932121303210219772969276329597a491a492a1978193817251a941215095a853a891a85198a98595a374a19381a3717451a94175a853a891a851a850a8a285718387a1a081)) = box17503_1_gram572_run0 := by decide +kernel

private def box17503_1_gram572_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram572_run0.bind (run row17503Orientation.signs 8 0x932121303210219772969276329597a491a492a1978193817251a941215095a853a891a85198a98595a374a19381a3717451a94175a8))).map Grid.toRows)
private def box17503_1_gram572_run8 : Option (Grid 11) := box17503_1_gram572_run8Rows.map Grid.ofRows
private theorem box17503_1_gram572_run8_eq : (box17503_1_gram572_run0.bind (run row17503Orientation.signs 8 0x932121303210219772969276329597a491a492a1978193817251a941215095a853a891a85198a98595a374a19381a3717451a94175a8)) = box17503_1_gram572_run8 := by decide +kernel

private def box17503_1_gram572_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram572_run8.bind (run row17503Orientation.signs 8 0x932121303210219772969276329597a491a492a1978193817251a941215095a853a891a85198))).map Grid.toRows)
private def box17503_1_gram572_run16 : Option (Grid 11) := box17503_1_gram572_run16Rows.map Grid.ofRows
private theorem box17503_1_gram572_run16_eq : (box17503_1_gram572_run8.bind (run row17503Orientation.signs 8 0x932121303210219772969276329597a491a492a1978193817251a941215095a853a891a85198)) = box17503_1_gram572_run16 := by decide +kernel

private def box17503_1_gram572_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram572_run16.bind (run row17503Orientation.signs 8 0x932121303210219772969276329597a491a492a19781))).map Grid.toRows)
private def box17503_1_gram572_run24 : Option (Grid 11) := box17503_1_gram572_run24Rows.map Grid.ofRows
private theorem box17503_1_gram572_run24_eq : (box17503_1_gram572_run16.bind (run row17503Orientation.signs 8 0x932121303210219772969276329597a491a492a19781)) = box17503_1_gram572_run24 := by decide +kernel

private def box17503_1_gram572_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram572_run24.bind (run row17503Orientation.signs 3 0x932121303210))).map Grid.toRows)
private def box17503_1_gram572_run32 : Option (Grid 11) := box17503_1_gram572_run32Rows.map Grid.ofRows
private theorem box17503_1_gram572_run32_eq : (box17503_1_gram572_run24.bind (run row17503Orientation.signs 3 0x932121303210)) = box17503_1_gram572_run32 := by decide +kernel

private theorem box17503_1_gram572_run : box17503_1_gram571_left.bind (run row17503Orientation.signs 35 0x932121303210219772969276329597a491a492a1978193817251a941215095a853a891a85198a98595a374a19381a3717451a94175a853a891a851a850a8a285718387a1a081) = box17503_1_gram572_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x932121303210219772969276329597a491a492a1978193817251a941215095a853a891a85198a98595a374a19381a3717451a94175a853a891a851a850a8a285718387a1a081 box17503_1_gram572_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x932121303210219772969276329597a491a492a1978193817251a941215095a853a891a85198a98595a374a19381a3717451a94175a8 box17503_1_gram572_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x932121303210219772969276329597a491a492a1978193817251a941215095a853a891a85198 box17503_1_gram572_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x932121303210219772969276329597a491a492a19781 box17503_1_gram572_run24_eq (box17503_1_gram572_run32_eq))))

def box17503_1_gram572 : Tree 11 := .close 35 0x932121303210219772969276329597a491a492a1978193817251a941215095a853a891a85198a98595a374a19381a3717451a94175a853a891a851a850a8a285718387a1a081
private theorem box17503_1_gram572_checked : box17503_1_gram572.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram571_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram572_run (by decide +kernel)

private def box17503_1_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram571_right.bind (run row17503Orientation.signs 8 0x931091a490529381a9419231903195a891a8a98591a495a3a391a981938191a8a98591a4954354a19381a94191a8a98551a4954354a1938153a891a851a850a8))).map Grid.toRows)
private def box17503_1_gram573_run0 : Option (Grid 11) := box17503_1_gram573_run0Rows.map Grid.ofRows
private theorem box17503_1_gram573_run0_eq : (box17503_1_gram571_right.bind (run row17503Orientation.signs 8 0x931091a490529381a9419231903195a891a8a98591a495a3a391a981938191a8a98591a4954354a19381a94191a8a98551a4954354a1938153a891a851a850a8)) = box17503_1_gram573_run0 := by decide +kernel

private def box17503_1_gram573_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram573_run0.bind (run row17503Orientation.signs 8 0x931091a490529381a9419231903195a891a8a98591a495a3a391a981938191a8a98591a4954354a19381a94191a8a985))).map Grid.toRows)
private def box17503_1_gram573_run8 : Option (Grid 11) := box17503_1_gram573_run8Rows.map Grid.ofRows
private theorem box17503_1_gram573_run8_eq : (box17503_1_gram573_run0.bind (run row17503Orientation.signs 8 0x931091a490529381a9419231903195a891a8a98591a495a3a391a981938191a8a98591a4954354a19381a94191a8a985)) = box17503_1_gram573_run8 := by decide +kernel

private def box17503_1_gram573_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram573_run8.bind (run row17503Orientation.signs 8 0x931091a490529381a9419231903195a891a8a98591a495a3a391a981938191a8))).map Grid.toRows)
private def box17503_1_gram573_run16 : Option (Grid 11) := box17503_1_gram573_run16Rows.map Grid.ofRows
private theorem box17503_1_gram573_run16_eq : (box17503_1_gram573_run8.bind (run row17503Orientation.signs 8 0x931091a490529381a9419231903195a891a8a98591a495a3a391a981938191a8)) = box17503_1_gram573_run16 := by decide +kernel

private def box17503_1_gram573_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram573_run16.bind (run row17503Orientation.signs 8 0x931091a490529381a9419231903195a8))).map Grid.toRows)
private def box17503_1_gram573_run24 : Option (Grid 11) := box17503_1_gram573_run24Rows.map Grid.ofRows
private theorem box17503_1_gram573_run24_eq : (box17503_1_gram573_run16.bind (run row17503Orientation.signs 8 0x931091a490529381a9419231903195a8)) = box17503_1_gram573_run24 := by decide +kernel

private theorem box17503_1_gram573_run : box17503_1_gram571_right.bind (run row17503Orientation.signs 32 0x931091a490529381a9419231903195a891a8a98591a495a3a391a981938191a8a98591a4954354a19381a94191a8a98551a4954354a1938153a891a851a850a8) = box17503_1_gram573_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x931091a490529381a9419231903195a891a8a98591a495a3a391a981938191a8a98591a4954354a19381a94191a8a98551a4954354a1938153a891a851a850a8 box17503_1_gram573_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x931091a490529381a9419231903195a891a8a98591a495a3a391a981938191a8a98591a4954354a19381a94191a8a985 box17503_1_gram573_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x931091a490529381a9419231903195a891a8a98591a495a3a391a981938191a8 box17503_1_gram573_run16_eq (box17503_1_gram573_run24_eq)))

def box17503_1_gram573 : Tree 11 := .close 32 0x931091a490529381a9419231903195a891a8a98591a495a3a391a981938191a8a98591a4954354a19381a94191a8a98551a4954354a1938153a891a851a850a8
private theorem box17503_1_gram573_checked : box17503_1_gram573.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram571_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram573_run (by decide +kernel)

def box17503_1_gram571 : Tree 11 := .split 22 0x91a4a98191a451a454a1a98191a451a4504354a1a9814381a37153a851a891a451a4718387a184a140a1a371 8 10 (-104364364575780) box17503_1_gram572 box17503_1_gram573
private theorem box17503_1_gram571_checked : box17503_1_gram571.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram567_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram571_run box17503_1_gram571_left_eq box17503_1_gram571_right_eq box17503_1_gram572_checked box17503_1_gram573_checked

def box17503_1_gram567 : Tree 11 := .split 1 0x8031 1 10 (156200421425244) box17503_1_gram568 box17503_1_gram571
private theorem box17503_1_gram567_checked : box17503_1_gram567.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram557_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram567_run box17503_1_gram567_left_eq box17503_1_gram567_right_eq box17503_1_gram568_checked box17503_1_gram571_checked

def box17503_1_gram557 : Tree 11 := .split 0 0x0 1 8 (119903842321146) box17503_1_gram558 box17503_1_gram567
private theorem box17503_1_gram557_checked : box17503_1_gram557.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram543_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram557_run box17503_1_gram557_left_eq box17503_1_gram557_right_eq box17503_1_gram558_checked box17503_1_gram567_checked

def box17503_1_gram543 : Tree 11 := .split 0 0x0 8 10 (-117323378788146) box17503_1_gram544 box17503_1_gram557
theorem box17503_1_gram543_checked : box17503_1_gram543.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram542_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram543_run box17503_1_gram543_left_eq box17503_1_gram543_right_eq box17503_1_gram544_checked box17503_1_gram557_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
