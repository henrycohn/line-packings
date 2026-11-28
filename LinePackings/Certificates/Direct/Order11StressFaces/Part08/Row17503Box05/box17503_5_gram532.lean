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
private def box17503_5_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram531_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
private def box17503_5_gram532_run0 : Option (Grid 11) := box17503_5_gram532_run0Rows.map Grid.ofRows
private theorem box17503_5_gram532_run0_eq : (box17503_5_gram531_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_5_gram532_run0 := by decide +kernel

private theorem box17503_5_gram532_run : box17503_5_gram531_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_5_gram532_run0 :=
  box17503_5_gram532_run0_eq

private def box17503_5_gram532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram532_run0 0 0 1 8 (122614586246532) false).map Grid.toRows)
private def box17503_5_gram532_left : Option (Grid 11) := box17503_5_gram532_leftRows.map Grid.ofRows
private theorem box17503_5_gram532_left_eq : splitChild? row17503Orientation.signs box17503_5_gram532_run0 0 0 1 8 (122614586246532) false = box17503_5_gram532_left := by decide +kernel

private def box17503_5_gram532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram532_run0 0 0 1 8 (122614586246532) true).map Grid.toRows)
private def box17503_5_gram532_right : Option (Grid 11) := box17503_5_gram532_rightRows.map Grid.ofRows
private theorem box17503_5_gram532_right_eq : splitChild? row17503Orientation.signs box17503_5_gram532_run0 0 0 1 8 (122614586246532) true = box17503_5_gram532_right := by decide +kernel

private def box17503_5_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram532_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_5_gram533_run0 : Option (Grid 11) := box17503_5_gram533_run0Rows.map Grid.ofRows
private theorem box17503_5_gram533_run0_eq : (box17503_5_gram532_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_5_gram533_run0 := by decide +kernel

private theorem box17503_5_gram533_run : box17503_5_gram532_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_5_gram533_run0 :=
  box17503_5_gram533_run0_eq

private def box17503_5_gram533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram533_run0 0 0 1 10 (132957403678015) false).map Grid.toRows)
private def box17503_5_gram533_left : Option (Grid 11) := box17503_5_gram533_leftRows.map Grid.ofRows
private theorem box17503_5_gram533_left_eq : splitChild? row17503Orientation.signs box17503_5_gram533_run0 0 0 1 10 (132957403678015) false = box17503_5_gram533_left := by decide +kernel

private def box17503_5_gram533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram533_run0 0 0 1 10 (132957403678015) true).map Grid.toRows)
private def box17503_5_gram533_right : Option (Grid 11) := box17503_5_gram533_rightRows.map Grid.ofRows
private theorem box17503_5_gram533_right_eq : splitChild? row17503Orientation.signs box17503_5_gram533_run0 0 0 1 10 (132957403678015) true = box17503_5_gram533_right := by decide +kernel

private def box17503_5_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram533_left.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_5_gram534_run0 : Option (Grid 11) := box17503_5_gram534_run0Rows.map Grid.ofRows
private theorem box17503_5_gram534_run0_eq : (box17503_5_gram533_left.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_5_gram534_run0 := by decide +kernel

private theorem box17503_5_gram534_run : box17503_5_gram533_left.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_5_gram534_run0 :=
  box17503_5_gram534_run0_eq

private def box17503_5_gram534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram534_run0 0 0 8 10 (-132957403678016) false).map Grid.toRows)
private def box17503_5_gram534_left : Option (Grid 11) := box17503_5_gram534_leftRows.map Grid.ofRows
private theorem box17503_5_gram534_left_eq : splitChild? row17503Orientation.signs box17503_5_gram534_run0 0 0 8 10 (-132957403678016) false = box17503_5_gram534_left := by decide +kernel

private def box17503_5_gram534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram534_run0 0 0 8 10 (-132957403678016) true).map Grid.toRows)
private def box17503_5_gram534_right : Option (Grid 11) := box17503_5_gram534_rightRows.map Grid.ofRows
private theorem box17503_5_gram534_right_eq : splitChild? row17503Orientation.signs box17503_5_gram534_run0 0 0 8 10 (-132957403678016) true = box17503_5_gram534_right := by decide +kernel

private def box17503_5_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram534_left.bind (run row17503Orientation.signs 8 0x2176619491a272a164806420a28582a042806120605242a1a25142a0218051a850a882a5a28584a1a981a081))).map Grid.toRows)
private def box17503_5_gram535_run0 : Option (Grid 11) := box17503_5_gram535_run0Rows.map Grid.ofRows
private theorem box17503_5_gram535_run0_eq : (box17503_5_gram534_left.bind (run row17503Orientation.signs 8 0x2176619491a272a164806420a28582a042806120605242a1a25142a0218051a850a882a5a28584a1a981a081)) = box17503_5_gram535_run0 := by decide +kernel

private def box17503_5_gram535_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram535_run0.bind (run row17503Orientation.signs 8 0x2176619491a272a164806420a28582a042806120605242a1a25142a0))).map Grid.toRows)
private def box17503_5_gram535_run8 : Option (Grid 11) := box17503_5_gram535_run8Rows.map Grid.ofRows
private theorem box17503_5_gram535_run8_eq : (box17503_5_gram535_run0.bind (run row17503Orientation.signs 8 0x2176619491a272a164806420a28582a042806120605242a1a25142a0)) = box17503_5_gram535_run8 := by decide +kernel

private def box17503_5_gram535_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram535_run8.bind (run row17503Orientation.signs 6 0x2176619491a272a164806420))).map Grid.toRows)
private def box17503_5_gram535_run16 : Option (Grid 11) := box17503_5_gram535_run16Rows.map Grid.ofRows
private theorem box17503_5_gram535_run16_eq : (box17503_5_gram535_run8.bind (run row17503Orientation.signs 6 0x2176619491a272a164806420)) = box17503_5_gram535_run16 := by decide +kernel

private theorem box17503_5_gram535_run : box17503_5_gram534_left.bind (run row17503Orientation.signs 22 0x2176619491a272a164806420a28582a042806120605242a1a25142a0218051a850a882a5a28584a1a981a081) = box17503_5_gram535_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x2176619491a272a164806420a28582a042806120605242a1a25142a0218051a850a882a5a28584a1a981a081 box17503_5_gram535_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x2176619491a272a164806420a28582a042806120605242a1a25142a0 box17503_5_gram535_run8_eq (box17503_5_gram535_run16_eq))

def box17503_5_gram535 : Tree 11 := .close 22 0x2176619491a272a164806420a28582a042806120605242a1a25142a0218051a850a882a5a28584a1a981a081
private theorem box17503_5_gram535_checked : box17503_5_gram535.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram534_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram535_run (by decide +kernel)

private def box17503_5_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram534_right.bind (run row17503Orientation.signs 8 0xa980904187a575a171a474a17453605275a154a1215075a853a851a850a8a3814381a081))).map Grid.toRows)
private def box17503_5_gram536_run0 : Option (Grid 11) := box17503_5_gram536_run0Rows.map Grid.ofRows
private theorem box17503_5_gram536_run0_eq : (box17503_5_gram534_right.bind (run row17503Orientation.signs 8 0xa980904187a575a171a474a17453605275a154a1215075a853a851a850a8a3814381a081)) = box17503_5_gram536_run0 := by decide +kernel

private def box17503_5_gram536_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram536_run0.bind (run row17503Orientation.signs 8 0xa980904187a575a171a474a17453605275a154a1))).map Grid.toRows)
private def box17503_5_gram536_run8 : Option (Grid 11) := box17503_5_gram536_run8Rows.map Grid.ofRows
private theorem box17503_5_gram536_run8_eq : (box17503_5_gram536_run0.bind (run row17503Orientation.signs 8 0xa980904187a575a171a474a17453605275a154a1)) = box17503_5_gram536_run8 := by decide +kernel

private def box17503_5_gram536_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram536_run8.bind (run row17503Orientation.signs 2 0xa9809041))).map Grid.toRows)
private def box17503_5_gram536_run16 : Option (Grid 11) := box17503_5_gram536_run16Rows.map Grid.ofRows
private theorem box17503_5_gram536_run16_eq : (box17503_5_gram536_run8.bind (run row17503Orientation.signs 2 0xa9809041)) = box17503_5_gram536_run16 := by decide +kernel

private theorem box17503_5_gram536_run : box17503_5_gram534_right.bind (run row17503Orientation.signs 18 0xa980904187a575a171a474a17453605275a154a1215075a853a851a850a8a3814381a081) = box17503_5_gram536_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa980904187a575a171a474a17453605275a154a1215075a853a851a850a8a3814381a081 box17503_5_gram536_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa980904187a575a171a474a17453605275a154a1 box17503_5_gram536_run8_eq (box17503_5_gram536_run16_eq))

private def box17503_5_gram536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram536_run16 0 0 1 8 (110250863233233) false).map Grid.toRows)
private def box17503_5_gram536_left : Option (Grid 11) := box17503_5_gram536_leftRows.map Grid.ofRows
private theorem box17503_5_gram536_left_eq : splitChild? row17503Orientation.signs box17503_5_gram536_run16 0 0 1 8 (110250863233233) false = box17503_5_gram536_left := by decide +kernel

private def box17503_5_gram536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram536_run16 0 0 1 8 (110250863233233) true).map Grid.toRows)
private def box17503_5_gram536_right : Option (Grid 11) := box17503_5_gram536_rightRows.map Grid.ofRows
private theorem box17503_5_gram536_right_eq : splitChild? row17503Orientation.signs box17503_5_gram536_run16 0 0 1 8 (110250863233233) true = box17503_5_gram536_right := by decide +kernel

private def box17503_5_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram536_left.bind (run row17503Orientation.signs 8 0xa921a980a28091802130321021a932a8a28591849084a082906284a192a182a1a0814081a25180312180))).map Grid.toRows)
private def box17503_5_gram537_run0 : Option (Grid 11) := box17503_5_gram537_run0Rows.map Grid.ofRows
private theorem box17503_5_gram537_run0_eq : (box17503_5_gram536_left.bind (run row17503Orientation.signs 8 0xa921a980a28091802130321021a932a8a28591849084a082906284a192a182a1a0814081a25180312180)) = box17503_5_gram537_run0 := by decide +kernel

private def box17503_5_gram537_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram537_run0.bind (run row17503Orientation.signs 8 0xa921a980a28091802130321021a932a8a28591849084a0829062))).map Grid.toRows)
private def box17503_5_gram537_run8 : Option (Grid 11) := box17503_5_gram537_run8Rows.map Grid.ofRows
private theorem box17503_5_gram537_run8_eq : (box17503_5_gram537_run0.bind (run row17503Orientation.signs 8 0xa921a980a28091802130321021a932a8a28591849084a0829062)) = box17503_5_gram537_run8 := by decide +kernel

private def box17503_5_gram537_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram537_run8.bind (run row17503Orientation.signs 5 0xa921a980a28091802130))).map Grid.toRows)
private def box17503_5_gram537_run16 : Option (Grid 11) := box17503_5_gram537_run16Rows.map Grid.ofRows
private theorem box17503_5_gram537_run16_eq : (box17503_5_gram537_run8.bind (run row17503Orientation.signs 5 0xa921a980a28091802130)) = box17503_5_gram537_run16 := by decide +kernel

private theorem box17503_5_gram537_run : box17503_5_gram536_left.bind (run row17503Orientation.signs 21 0xa921a980a28091802130321021a932a8a28591849084a082906284a192a182a1a0814081a25180312180) = box17503_5_gram537_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa921a980a28091802130321021a932a8a28591849084a082906284a192a182a1a0814081a25180312180 box17503_5_gram537_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa921a980a28091802130321021a932a8a28591849084a0829062 box17503_5_gram537_run8_eq (box17503_5_gram537_run16_eq))

def box17503_5_gram537 : Tree 11 := .close 21 0xa921a980a28091802130321021a932a8a28591849084a082906284a192a182a1a0814081a25180312180
private theorem box17503_5_gram537_checked : box17503_5_gram537.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram536_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram537_run (by decide +kernel)

private def box17503_5_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram536_right.bind (run row17503Orientation.signs 8 0x42a772964296927672a5a28597a192a19781a251425182a0a9806480218051a89184908487a184a190a1a08140818031))).map Grid.toRows)
private def box17503_5_gram538_run0 : Option (Grid 11) := box17503_5_gram538_run0Rows.map Grid.ofRows
private theorem box17503_5_gram538_run0_eq : (box17503_5_gram536_right.bind (run row17503Orientation.signs 8 0x42a772964296927672a5a28597a192a19781a251425182a0a9806480218051a89184908487a184a190a1a08140818031)) = box17503_5_gram538_run0 := by decide +kernel

private def box17503_5_gram538_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram538_run0.bind (run row17503Orientation.signs 8 0x42a772964296927672a5a28597a192a19781a251425182a0a9806480218051a8))).map Grid.toRows)
private def box17503_5_gram538_run8 : Option (Grid 11) := box17503_5_gram538_run8Rows.map Grid.ofRows
private theorem box17503_5_gram538_run8_eq : (box17503_5_gram538_run0.bind (run row17503Orientation.signs 8 0x42a772964296927672a5a28597a192a19781a251425182a0a9806480218051a8)) = box17503_5_gram538_run8 := by decide +kernel

private def box17503_5_gram538_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram538_run8.bind (run row17503Orientation.signs 8 0x42a772964296927672a5a28597a192a1))).map Grid.toRows)
private def box17503_5_gram538_run16 : Option (Grid 11) := box17503_5_gram538_run16Rows.map Grid.ofRows
private theorem box17503_5_gram538_run16_eq : (box17503_5_gram538_run8.bind (run row17503Orientation.signs 8 0x42a772964296927672a5a28597a192a1)) = box17503_5_gram538_run16 := by decide +kernel

private theorem box17503_5_gram538_run : box17503_5_gram536_right.bind (run row17503Orientation.signs 24 0x42a772964296927672a5a28597a192a19781a251425182a0a9806480218051a89184908487a184a190a1a08140818031) = box17503_5_gram538_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x42a772964296927672a5a28597a192a19781a251425182a0a9806480218051a89184908487a184a190a1a08140818031 box17503_5_gram538_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x42a772964296927672a5a28597a192a19781a251425182a0a9806480218051a8 box17503_5_gram538_run8_eq (box17503_5_gram538_run16_eq))

def box17503_5_gram538 : Tree 11 := .close 24 0x42a772964296927672a5a28597a192a19781a251425182a0a9806480218051a89184908487a184a190a1a08140818031
private theorem box17503_5_gram538_checked : box17503_5_gram538.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram536_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram538_run (by decide +kernel)

def box17503_5_gram536 : Tree 11 := .split 18 0xa980904187a575a171a474a17453605275a154a1215075a853a851a850a8a3814381a081 1 8 (110250863233233) box17503_5_gram537 box17503_5_gram538
private theorem box17503_5_gram536_checked : box17503_5_gram536.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram534_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram536_run box17503_5_gram536_left_eq box17503_5_gram536_right_eq box17503_5_gram537_checked box17503_5_gram538_checked

def box17503_5_gram534 : Tree 11 := .split 3 0xa041408184a1 8 10 (-132957403678016) box17503_5_gram535 box17503_5_gram536
private theorem box17503_5_gram534_checked : box17503_5_gram534.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram533_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram534_run box17503_5_gram534_left_eq box17503_5_gram534_right_eq box17503_5_gram535_checked box17503_5_gram536_checked

private def box17503_5_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram533_right.bind (run row17503Orientation.signs 8 0xa04190319381408191a891a451a484a1))).map Grid.toRows)
private def box17503_5_gram539_run0 : Option (Grid 11) := box17503_5_gram539_run0Rows.map Grid.ofRows
private theorem box17503_5_gram539_run0_eq : (box17503_5_gram533_right.bind (run row17503Orientation.signs 8 0xa04190319381408191a891a451a484a1)) = box17503_5_gram539_run0 := by decide +kernel

private theorem box17503_5_gram539_run : box17503_5_gram533_right.bind (run row17503Orientation.signs 8 0xa04190319381408191a891a451a484a1) = box17503_5_gram539_run0 :=
  box17503_5_gram539_run0_eq

private def box17503_5_gram539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram539_run0 0 0 8 10 (-132957403678016) false).map Grid.toRows)
private def box17503_5_gram539_left : Option (Grid 11) := box17503_5_gram539_leftRows.map Grid.ofRows
private theorem box17503_5_gram539_left_eq : splitChild? row17503Orientation.signs box17503_5_gram539_run0 0 0 8 10 (-132957403678016) false = box17503_5_gram539_left := by decide +kernel

private def box17503_5_gram539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram539_run0 0 0 8 10 (-132957403678016) true).map Grid.toRows)
private def box17503_5_gram539_right : Option (Grid 11) := box17503_5_gram539_rightRows.map Grid.ofRows
private theorem box17503_5_gram539_right_eq : splitChild? row17503Orientation.signs box17503_5_gram539_run0 0 0 8 10 (-132957403678016) true = box17503_5_gram539_right := by decide +kernel

private def box17503_5_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram539_left.bind (run row17503Orientation.signs 8 0x2176619491a2615272a1a9806480a28586926592a08292a18231a9802180a28582313210954354a1938143819081218053a891a851a882a5))).map Grid.toRows)
private def box17503_5_gram540_run0 : Option (Grid 11) := box17503_5_gram540_run0Rows.map Grid.ofRows
private theorem box17503_5_gram540_run0_eq : (box17503_5_gram539_left.bind (run row17503Orientation.signs 8 0x2176619491a2615272a1a9806480a28586926592a08292a18231a9802180a28582313210954354a1938143819081218053a891a851a882a5)) = box17503_5_gram540_run0 := by decide +kernel

private def box17503_5_gram540_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram540_run0.bind (run row17503Orientation.signs 8 0x2176619491a2615272a1a9806480a28586926592a08292a18231a9802180a28582313210954354a1))).map Grid.toRows)
private def box17503_5_gram540_run8 : Option (Grid 11) := box17503_5_gram540_run8Rows.map Grid.ofRows
private theorem box17503_5_gram540_run8_eq : (box17503_5_gram540_run0.bind (run row17503Orientation.signs 8 0x2176619491a2615272a1a9806480a28586926592a08292a18231a9802180a28582313210954354a1)) = box17503_5_gram540_run8 := by decide +kernel

private def box17503_5_gram540_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram540_run8.bind (run row17503Orientation.signs 8 0x2176619491a2615272a1a9806480a28586926592a08292a1))).map Grid.toRows)
private def box17503_5_gram540_run16 : Option (Grid 11) := box17503_5_gram540_run16Rows.map Grid.ofRows
private theorem box17503_5_gram540_run16_eq : (box17503_5_gram540_run8.bind (run row17503Orientation.signs 8 0x2176619491a2615272a1a9806480a28586926592a08292a1)) = box17503_5_gram540_run16 := by decide +kernel

private def box17503_5_gram540_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram540_run16.bind (run row17503Orientation.signs 4 0x2176619491a26152))).map Grid.toRows)
private def box17503_5_gram540_run24 : Option (Grid 11) := box17503_5_gram540_run24Rows.map Grid.ofRows
private theorem box17503_5_gram540_run24_eq : (box17503_5_gram540_run16.bind (run row17503Orientation.signs 4 0x2176619491a26152)) = box17503_5_gram540_run24 := by decide +kernel

private theorem box17503_5_gram540_run : box17503_5_gram539_left.bind (run row17503Orientation.signs 28 0x2176619491a2615272a1a9806480a28586926592a08292a18231a9802180a28582313210954354a1938143819081218053a891a851a882a5) = box17503_5_gram540_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x2176619491a2615272a1a9806480a28586926592a08292a18231a9802180a28582313210954354a1938143819081218053a891a851a882a5 box17503_5_gram540_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x2176619491a2615272a1a9806480a28586926592a08292a18231a9802180a28582313210954354a1 box17503_5_gram540_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x2176619491a2615272a1a9806480a28586926592a08292a1 box17503_5_gram540_run16_eq (box17503_5_gram540_run24_eq)))

def box17503_5_gram540 : Tree 11 := .close 28 0x2176619491a2615272a1a9806480a28586926592a08292a18231a9802180a28582313210954354a1938143819081218053a891a851a882a5
private theorem box17503_5_gram540_checked : box17503_5_gram540.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram539_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram540_run (by decide +kernel)

private def box17503_5_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram539_right.bind (run row17503Orientation.signs 8 0xa980605254a1215053a851a850a884a1a081))).map Grid.toRows)
private def box17503_5_gram541_run0 : Option (Grid 11) := box17503_5_gram541_run0Rows.map Grid.ofRows
private theorem box17503_5_gram541_run0_eq : (box17503_5_gram539_right.bind (run row17503Orientation.signs 8 0xa980605254a1215053a851a850a884a1a081)) = box17503_5_gram541_run0 := by decide +kernel

private def box17503_5_gram541_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram541_run0.bind (run row17503Orientation.signs 1 0xa980))).map Grid.toRows)
private def box17503_5_gram541_run8 : Option (Grid 11) := box17503_5_gram541_run8Rows.map Grid.ofRows
private theorem box17503_5_gram541_run8_eq : (box17503_5_gram541_run0.bind (run row17503Orientation.signs 1 0xa980)) = box17503_5_gram541_run8 := by decide +kernel

private theorem box17503_5_gram541_run : box17503_5_gram539_right.bind (run row17503Orientation.signs 9 0xa980605254a1215053a851a850a884a1a081) = box17503_5_gram541_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa980605254a1215053a851a850a884a1a081 box17503_5_gram541_run0_eq (box17503_5_gram541_run8_eq)

private def box17503_5_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram541_run8 0 0 1 8 (110250863233233) false).map Grid.toRows)
private def box17503_5_gram541_left : Option (Grid 11) := box17503_5_gram541_leftRows.map Grid.ofRows
private theorem box17503_5_gram541_left_eq : splitChild? row17503Orientation.signs box17503_5_gram541_run8 0 0 1 8 (110250863233233) false = box17503_5_gram541_left := by decide +kernel

private def box17503_5_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram541_run8 0 0 1 8 (110250863233233) true).map Grid.toRows)
private def box17503_5_gram541_right : Option (Grid 11) := box17503_5_gram541_rightRows.map Grid.ofRows
private theorem box17503_5_gram541_right_eq : splitChild? row17503Orientation.signs box17503_5_gram541_run8 0 0 1 8 (110250863233233) true = box17503_5_gram541_right := by decide +kernel

private def box17503_5_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram541_left.bind (run row17503Orientation.signs 8 0x809490529281408184a082a091802180918482549543906284a192a1938143814281a08190814081a251425180312180))).map Grid.toRows)
private def box17503_5_gram542_run0 : Option (Grid 11) := box17503_5_gram542_run0Rows.map Grid.ofRows
private theorem box17503_5_gram542_run0_eq : (box17503_5_gram541_left.bind (run row17503Orientation.signs 8 0x809490529281408184a082a091802180918482549543906284a192a1938143814281a08190814081a251425180312180)) = box17503_5_gram542_run0 := by decide +kernel

private def box17503_5_gram542_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram542_run0.bind (run row17503Orientation.signs 8 0x809490529281408184a082a091802180918482549543906284a192a193814381))).map Grid.toRows)
private def box17503_5_gram542_run8 : Option (Grid 11) := box17503_5_gram542_run8Rows.map Grid.ofRows
private theorem box17503_5_gram542_run8_eq : (box17503_5_gram542_run0.bind (run row17503Orientation.signs 8 0x809490529281408184a082a091802180918482549543906284a192a193814381)) = box17503_5_gram542_run8 := by decide +kernel

private def box17503_5_gram542_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram542_run8.bind (run row17503Orientation.signs 8 0x809490529281408184a082a091802180))).map Grid.toRows)
private def box17503_5_gram542_run16 : Option (Grid 11) := box17503_5_gram542_run16Rows.map Grid.ofRows
private theorem box17503_5_gram542_run16_eq : (box17503_5_gram542_run8.bind (run row17503Orientation.signs 8 0x809490529281408184a082a091802180)) = box17503_5_gram542_run16 := by decide +kernel

private theorem box17503_5_gram542_run : box17503_5_gram541_left.bind (run row17503Orientation.signs 24 0x809490529281408184a082a091802180918482549543906284a192a1938143814281a08190814081a251425180312180) = box17503_5_gram542_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x809490529281408184a082a091802180918482549543906284a192a1938143814281a08190814081a251425180312180 box17503_5_gram542_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x809490529281408184a082a091802180918482549543906284a192a193814381 box17503_5_gram542_run8_eq (box17503_5_gram542_run16_eq))

def box17503_5_gram542 : Tree 11 := .close 24 0x809490529281408184a082a091802180918482549543906284a192a1938143814281a08190814081a251425180312180
private theorem box17503_5_gram542_checked : box17503_5_gram542.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram541_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram542_run (by decide +kernel)

private def box17503_5_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram541_right.bind (run row17503Orientation.signs 8 0x8420429692a142a1a251425182a06480218084a1a08140818031))).map Grid.toRows)
private def box17503_5_gram543_run0 : Option (Grid 11) := box17503_5_gram543_run0Rows.map Grid.ofRows
private theorem box17503_5_gram543_run0_eq : (box17503_5_gram541_right.bind (run row17503Orientation.signs 8 0x8420429692a142a1a251425182a06480218084a1a08140818031)) = box17503_5_gram543_run0 := by decide +kernel

private def box17503_5_gram543_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram543_run0.bind (run row17503Orientation.signs 5 0x8420429692a142a1a251))).map Grid.toRows)
private def box17503_5_gram543_run8 : Option (Grid 11) := box17503_5_gram543_run8Rows.map Grid.ofRows
private theorem box17503_5_gram543_run8_eq : (box17503_5_gram543_run0.bind (run row17503Orientation.signs 5 0x8420429692a142a1a251)) = box17503_5_gram543_run8 := by decide +kernel

private theorem box17503_5_gram543_run : box17503_5_gram541_right.bind (run row17503Orientation.signs 13 0x8420429692a142a1a251425182a06480218084a1a08140818031) = box17503_5_gram543_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x8420429692a142a1a251425182a06480218084a1a08140818031 box17503_5_gram543_run0_eq (box17503_5_gram543_run8_eq)

def box17503_5_gram543 : Tree 11 := .close 13 0x8420429692a142a1a251425182a06480218084a1a08140818031
private theorem box17503_5_gram543_checked : box17503_5_gram543.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram541_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram543_run (by decide +kernel)

def box17503_5_gram541 : Tree 11 := .split 9 0xa980605254a1215053a851a850a884a1a081 1 8 (110250863233233) box17503_5_gram542 box17503_5_gram543
private theorem box17503_5_gram541_checked : box17503_5_gram541.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram539_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram541_run box17503_5_gram541_left_eq box17503_5_gram541_right_eq box17503_5_gram542_checked box17503_5_gram543_checked

def box17503_5_gram539 : Tree 11 := .split 8 0xa04190319381408191a891a451a484a1 8 10 (-132957403678016) box17503_5_gram540 box17503_5_gram541
private theorem box17503_5_gram539_checked : box17503_5_gram539.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram533_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram539_run box17503_5_gram539_left_eq box17503_5_gram539_right_eq box17503_5_gram540_checked box17503_5_gram541_checked

def box17503_5_gram533 : Tree 11 := .split 1 0x8031 1 10 (132957403678015) box17503_5_gram534 box17503_5_gram539
private theorem box17503_5_gram533_checked : box17503_5_gram533.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram532_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram533_run box17503_5_gram533_left_eq box17503_5_gram533_right_eq box17503_5_gram534_checked box17503_5_gram539_checked

private def box17503_5_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram532_right.bind (run row17503Orientation.signs 2 0x93818031))).map Grid.toRows)
private def box17503_5_gram544_run0 : Option (Grid 11) := box17503_5_gram544_run0Rows.map Grid.ofRows
private theorem box17503_5_gram544_run0_eq : (box17503_5_gram532_right.bind (run row17503Orientation.signs 2 0x93818031)) = box17503_5_gram544_run0 := by decide +kernel

private theorem box17503_5_gram544_run : box17503_5_gram532_right.bind (run row17503Orientation.signs 2 0x93818031) = box17503_5_gram544_run0 :=
  box17503_5_gram544_run0_eq

private def box17503_5_gram544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram544_run0 0 0 1 10 (132957403678015) false).map Grid.toRows)
private def box17503_5_gram544_left : Option (Grid 11) := box17503_5_gram544_leftRows.map Grid.ofRows
private theorem box17503_5_gram544_left_eq : splitChild? row17503Orientation.signs box17503_5_gram544_run0 0 0 1 10 (132957403678015) false = box17503_5_gram544_left := by decide +kernel

private def box17503_5_gram544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram544_run0 0 0 1 10 (132957403678015) true).map Grid.toRows)
private def box17503_5_gram544_right : Option (Grid 11) := box17503_5_gram544_rightRows.map Grid.ofRows
private theorem box17503_5_gram544_right_eq : splitChild? row17503Orientation.signs box17503_5_gram544_run0 0 0 1 10 (132957403678015) true = box17503_5_gram544_right := by decide +kernel

private def box17503_5_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram544_left.bind (run row17503Orientation.signs 1 0x40a1))).map Grid.toRows)
private def box17503_5_gram545_run0 : Option (Grid 11) := box17503_5_gram545_run0Rows.map Grid.ofRows
private theorem box17503_5_gram545_run0_eq : (box17503_5_gram544_left.bind (run row17503Orientation.signs 1 0x40a1)) = box17503_5_gram545_run0 := by decide +kernel

private theorem box17503_5_gram545_run : box17503_5_gram544_left.bind (run row17503Orientation.signs 1 0x40a1) = box17503_5_gram545_run0 :=
  box17503_5_gram545_run0_eq

private def box17503_5_gram545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram545_run0 0 0 8 10 (-132957403678016) false).map Grid.toRows)
private def box17503_5_gram545_left : Option (Grid 11) := box17503_5_gram545_leftRows.map Grid.ofRows
private theorem box17503_5_gram545_left_eq : splitChild? row17503Orientation.signs box17503_5_gram545_run0 0 0 8 10 (-132957403678016) false = box17503_5_gram545_left := by decide +kernel

private def box17503_5_gram545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram545_run0 0 0 8 10 (-132957403678016) true).map Grid.toRows)
private def box17503_5_gram545_right : Option (Grid 11) := box17503_5_gram545_rightRows.map Grid.ofRows
private theorem box17503_5_gram545_right_eq : splitChild? row17503Orientation.signs box17503_5_gram545_run0 0 0 8 10 (-132957403678016) true = box17503_5_gram545_right := by decide +kernel

private def box17503_5_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram545_left.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a1519871a4954374a154a153a8519874839543504354a193814381a371a941903175a853a891a851a8a285718387a184a1a381))).map Grid.toRows)
private def box17503_5_gram546_run0 : Option (Grid 11) := box17503_5_gram546_run0Rows.map Grid.ofRows
private theorem box17503_5_gram546_run0_eq : (box17503_5_gram545_left.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a1519871a4954374a154a153a8519874839543504354a193814381a371a941903175a853a891a851a8a285718387a184a1a381)) = box17503_5_gram546_run0 := by decide +kernel

private def box17503_5_gram546_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram546_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a1519871a4954374a154a153a8519874839543504354a193814381a371a941903175a8))).map Grid.toRows)
private def box17503_5_gram546_run8 : Option (Grid 11) := box17503_5_gram546_run8Rows.map Grid.ofRows
private theorem box17503_5_gram546_run8_eq : (box17503_5_gram546_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a1519871a4954374a154a153a8519874839543504354a193814381a371a941903175a8)) = box17503_5_gram546_run8 := by decide +kernel

private def box17503_5_gram546_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram546_run8.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a1519871a4954374a154a153a8519874839543))).map Grid.toRows)
private def box17503_5_gram546_run16 : Option (Grid 11) := box17503_5_gram546_run16Rows.map Grid.ofRows
private theorem box17503_5_gram546_run16_eq : (box17503_5_gram546_run8.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a1519871a4954374a154a153a8519874839543)) = box17503_5_gram546_run16 := by decide +kernel

private def box17503_5_gram546_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram546_run16.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198))).map Grid.toRows)
private def box17503_5_gram546_run24 : Option (Grid 11) := box17503_5_gram546_run24Rows.map Grid.ofRows
private theorem box17503_5_gram546_run24_eq : (box17503_5_gram546_run16.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198)) = box17503_5_gram546_run24 := by decide +kernel

private def box17503_5_gram546_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram546_run24.bind (run row17503Orientation.signs 2 0x51989543))).map Grid.toRows)
private def box17503_5_gram546_run32 : Option (Grid 11) := box17503_5_gram546_run32Rows.map Grid.ofRows
private theorem box17503_5_gram546_run32_eq : (box17503_5_gram546_run24.bind (run row17503Orientation.signs 2 0x51989543)) = box17503_5_gram546_run32 := by decide +kernel

private theorem box17503_5_gram546_run : box17503_5_gram545_left.bind (run row17503Orientation.signs 34 0x5198954354a15198954354a15198954354a1519871a4954374a154a153a8519874839543504354a193814381a371a941903175a853a891a851a8a285718387a184a1a381) = box17503_5_gram546_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x5198954354a15198954354a15198954354a1519871a4954374a154a153a8519874839543504354a193814381a371a941903175a853a891a851a8a285718387a184a1a381 box17503_5_gram546_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x5198954354a15198954354a15198954354a1519871a4954374a154a153a8519874839543504354a193814381a371a941903175a8 box17503_5_gram546_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x5198954354a15198954354a15198954354a1519871a4954374a154a153a8519874839543 box17503_5_gram546_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x5198954354a15198954354a15198954354a15198 box17503_5_gram546_run24_eq (box17503_5_gram546_run32_eq))))

private def box17503_5_gram546_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram546_run32 0 0 1 8 (134978309259830) false).map Grid.toRows)
private def box17503_5_gram546_left : Option (Grid 11) := box17503_5_gram546_leftRows.map Grid.ofRows
private theorem box17503_5_gram546_left_eq : splitChild? row17503Orientation.signs box17503_5_gram546_run32 0 0 1 8 (134978309259830) false = box17503_5_gram546_left := by decide +kernel

private def box17503_5_gram546_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram546_run32 0 0 1 8 (134978309259830) true).map Grid.toRows)
private def box17503_5_gram546_right : Option (Grid 11) := box17503_5_gram546_rightRows.map Grid.ofRows
private theorem box17503_5_gram546_right_eq : splitChild? row17503Orientation.signs box17503_5_gram546_run32 0 0 1 8 (134978309259830) true = box17503_5_gram546_right := by decide +kernel

private def box17503_5_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram546_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a251725182a02180215050a85198954397a175a154a1a081a03153a851a8a3818031))).map Grid.toRows)
private def box17503_5_gram547_run0 : Option (Grid 11) := box17503_5_gram547_run0Rows.map Grid.ofRows
private theorem box17503_5_gram547_run0_eq : (box17503_5_gram546_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a251725182a02180215050a85198954397a175a154a1a081a03153a851a8a3818031)) = box17503_5_gram547_run0 := by decide +kernel

private def box17503_5_gram547_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram547_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a251725182a02180215050a85198954397a1))).map Grid.toRows)
private def box17503_5_gram547_run8 : Option (Grid 11) := box17503_5_gram547_run8Rows.map Grid.ofRows
private theorem box17503_5_gram547_run8_eq : (box17503_5_gram547_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a251725182a02180215050a85198954397a1)) = box17503_5_gram547_run8 := by decide +kernel

private def box17503_5_gram547_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram547_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a251))).map Grid.toRows)
private def box17503_5_gram547_run16 : Option (Grid 11) := box17503_5_gram547_run16Rows.map Grid.ofRows
private theorem box17503_5_gram547_run16_eq : (box17503_5_gram547_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a251)) = box17503_5_gram547_run16 := by decide +kernel

private theorem box17503_5_gram547_run : box17503_5_gram546_left.bind (run row17503Orientation.signs 24 0x21a7219772969276a285976292a1a251725182a02180215050a85198954397a175a154a1a081a03153a851a8a3818031) = box17503_5_gram547_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x21a7219772969276a285976292a1a251725182a02180215050a85198954397a175a154a1a081a03153a851a8a3818031 box17503_5_gram547_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x21a7219772969276a285976292a1a251725182a02180215050a85198954397a1 box17503_5_gram547_run8_eq (box17503_5_gram547_run16_eq))

def box17503_5_gram547 : Tree 11 := .close 24 0x21a7219772969276a285976292a1a251725182a02180215050a85198954397a175a154a1a081a03153a851a8a3818031
private theorem box17503_5_gram547_checked : box17503_5_gram547.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram546_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram547_run (by decide +kernel)

private def box17503_5_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram546_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a371a2517251a941215091a851a850a85198a0987183954387a175a154a193814381a08190818031))).map Grid.toRows)
private def box17503_5_gram548_run0 : Option (Grid 11) := box17503_5_gram548_run0Rows.map Grid.ofRows
private theorem box17503_5_gram548_run0_eq : (box17503_5_gram546_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a371a2517251a941215091a851a850a85198a0987183954387a175a154a193814381a08190818031)) = box17503_5_gram548_run0 := by decide +kernel

private def box17503_5_gram548_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram548_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a371a2517251a941215091a851a850a85198a09871839543))).map Grid.toRows)
private def box17503_5_gram548_run8 : Option (Grid 11) := box17503_5_gram548_run8Rows.map Grid.ofRows
private theorem box17503_5_gram548_run8_eq : (box17503_5_gram548_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a371a2517251a941215091a851a850a85198a09871839543)) = box17503_5_gram548_run8 := by decide +kernel

private def box17503_5_gram548_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram548_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a371a2517251a941))).map Grid.toRows)
private def box17503_5_gram548_run16 : Option (Grid 11) := box17503_5_gram548_run16Rows.map Grid.ofRows
private theorem box17503_5_gram548_run16_eq : (box17503_5_gram548_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a371a2517251a941)) = box17503_5_gram548_run16 := by decide +kernel

private def box17503_5_gram548_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram548_run16.bind (run row17503Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box17503_5_gram548_run24 : Option (Grid 11) := box17503_5_gram548_run24Rows.map Grid.ofRows
private theorem box17503_5_gram548_run24_eq : (box17503_5_gram548_run16.bind (run row17503Orientation.signs 2 0x321032a9)) = box17503_5_gram548_run24 := by decide +kernel

private theorem box17503_5_gram548_run : box17503_5_gram546_right.bind (run row17503Orientation.signs 26 0x321032a921a9927697a19381a371a2517251a941215091a851a850a85198a0987183954387a175a154a193814381a08190818031) = box17503_5_gram548_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x321032a921a9927697a19381a371a2517251a941215091a851a850a85198a0987183954387a175a154a193814381a08190818031 box17503_5_gram548_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x321032a921a9927697a19381a371a2517251a941215091a851a850a85198a09871839543 box17503_5_gram548_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a921a9927697a19381a371a2517251a941 box17503_5_gram548_run16_eq (box17503_5_gram548_run24_eq)))

def box17503_5_gram548 : Tree 11 := .close 26 0x321032a921a9927697a19381a371a2517251a941215091a851a850a85198a0987183954387a175a154a193814381a08190818031
private theorem box17503_5_gram548_checked : box17503_5_gram548.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram546_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram548_run (by decide +kernel)

def box17503_5_gram546 : Tree 11 := .split 34 0x5198954354a15198954354a15198954354a1519871a4954374a154a153a8519874839543504354a193814381a371a941903175a853a891a851a8a285718387a184a1a381 1 8 (134978309259830) box17503_5_gram547 box17503_5_gram548
private theorem box17503_5_gram546_checked : box17503_5_gram546.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram545_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram546_run box17503_5_gram546_left_eq box17503_5_gram546_right_eq box17503_5_gram547_checked box17503_5_gram548_checked

private def box17503_5_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram545_right.bind (run row17503Orientation.signs 7 0x54a1903153a891a851a884a1a381))).map Grid.toRows)
private def box17503_5_gram549_run0 : Option (Grid 11) := box17503_5_gram549_run0Rows.map Grid.ofRows
private theorem box17503_5_gram549_run0_eq : (box17503_5_gram545_right.bind (run row17503Orientation.signs 7 0x54a1903153a891a851a884a1a381)) = box17503_5_gram549_run0 := by decide +kernel

private theorem box17503_5_gram549_run : box17503_5_gram545_right.bind (run row17503Orientation.signs 7 0x54a1903153a891a851a884a1a381) = box17503_5_gram549_run0 :=
  box17503_5_gram549_run0_eq

private def box17503_5_gram549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram549_run0 0 0 1 8 (134978309259830) false).map Grid.toRows)
private def box17503_5_gram549_left : Option (Grid 11) := box17503_5_gram549_leftRows.map Grid.ofRows
private theorem box17503_5_gram549_left_eq : splitChild? row17503Orientation.signs box17503_5_gram549_run0 0 0 1 8 (134978309259830) false = box17503_5_gram549_left := by decide +kernel

private def box17503_5_gram549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram549_run0 0 0 1 8 (134978309259830) true).map Grid.toRows)
private def box17503_5_gram549_right : Option (Grid 11) := box17503_5_gram549_rightRows.map Grid.ofRows
private theorem box17503_5_gram549_right_eq : splitChild? row17503Orientation.signs box17503_5_gram549_run0 0 0 1 8 (134978309259830) true = box17503_5_gram549_right := by decide +kernel

private def box17503_5_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram549_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1213032a8a285408182a0a9809543504384a140a1a3814381a08190818031))).map Grid.toRows)
private def box17503_5_gram550_run0 : Option (Grid 11) := box17503_5_gram550_run0Rows.map Grid.ofRows
private theorem box17503_5_gram550_run0_eq : (box17503_5_gram549_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1213032a8a285408182a0a9809543504384a140a1a3814381a08190818031)) = box17503_5_gram550_run0 := by decide +kernel

private def box17503_5_gram550_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram550_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1213032a8a285408182a0a9809543))).map Grid.toRows)
private def box17503_5_gram550_run8 : Option (Grid 11) := box17503_5_gram550_run8Rows.map Grid.ofRows
private theorem box17503_5_gram550_run8_eq : (box17503_5_gram550_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1213032a8a285408182a0a9809543)) = box17503_5_gram550_run8 := by decide +kernel

private def box17503_5_gram550_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram550_run8.bind (run row17503Orientation.signs 3 0x809490a29052))).map Grid.toRows)
private def box17503_5_gram550_run16 : Option (Grid 11) := box17503_5_gram550_run16Rows.map Grid.ofRows
private theorem box17503_5_gram550_run16_eq : (box17503_5_gram550_run8.bind (run row17503Orientation.signs 3 0x809490a29052)) = box17503_5_gram550_run16 := by decide +kernel

private theorem box17503_5_gram550_run : box17503_5_gram549_left.bind (run row17503Orientation.signs 19 0x809490a2905292a1213032a8a285408182a0a9809543504384a140a1a3814381a08190818031) = box17503_5_gram550_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x809490a2905292a1213032a8a285408182a0a9809543504384a140a1a3814381a08190818031 box17503_5_gram550_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x809490a2905292a1213032a8a285408182a0a9809543 box17503_5_gram550_run8_eq (box17503_5_gram550_run16_eq))

def box17503_5_gram550 : Tree 11 := .close 19 0x809490a2905292a1213032a8a285408182a0a9809543504384a140a1a3814381a08190818031
private theorem box17503_5_gram550_checked : box17503_5_gram550.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram549_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram550_run (by decide +kernel)

private def box17503_5_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram549_right.bind (run row17503Orientation.signs 8 0x321032a921a99276a285725182a0215050a85198a943954397a175a154a193814381a081a251a941a03191a851a8519891847183954387a184a1a381938143818031))).map Grid.toRows)
private def box17503_5_gram551_run0 : Option (Grid 11) := box17503_5_gram551_run0Rows.map Grid.ofRows
private theorem box17503_5_gram551_run0_eq : (box17503_5_gram549_right.bind (run row17503Orientation.signs 8 0x321032a921a99276a285725182a0215050a85198a943954397a175a154a193814381a081a251a941a03191a851a8519891847183954387a184a1a381938143818031)) = box17503_5_gram551_run0 := by decide +kernel

private def box17503_5_gram551_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram551_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a285725182a0215050a85198a943954397a175a154a193814381a081a251a941a03191a851a851989184))).map Grid.toRows)
private def box17503_5_gram551_run8 : Option (Grid 11) := box17503_5_gram551_run8Rows.map Grid.ofRows
private theorem box17503_5_gram551_run8_eq : (box17503_5_gram551_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a285725182a0215050a85198a943954397a175a154a193814381a081a251a941a03191a851a851989184)) = box17503_5_gram551_run8 := by decide +kernel

private def box17503_5_gram551_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram551_run8.bind (run row17503Orientation.signs 8 0x321032a921a99276a285725182a0215050a85198a943954397a175a154a193814381))).map Grid.toRows)
private def box17503_5_gram551_run16 : Option (Grid 11) := box17503_5_gram551_run16Rows.map Grid.ofRows
private theorem box17503_5_gram551_run16_eq : (box17503_5_gram551_run8.bind (run row17503Orientation.signs 8 0x321032a921a99276a285725182a0215050a85198a943954397a175a154a193814381)) = box17503_5_gram551_run16 := by decide +kernel

private def box17503_5_gram551_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram551_run16.bind (run row17503Orientation.signs 8 0x321032a921a99276a285725182a0215050a8))).map Grid.toRows)
private def box17503_5_gram551_run24 : Option (Grid 11) := box17503_5_gram551_run24Rows.map Grid.ofRows
private theorem box17503_5_gram551_run24_eq : (box17503_5_gram551_run16.bind (run row17503Orientation.signs 8 0x321032a921a99276a285725182a0215050a8)) = box17503_5_gram551_run24 := by decide +kernel

private def box17503_5_gram551_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram551_run24.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_5_gram551_run32 : Option (Grid 11) := box17503_5_gram551_run32Rows.map Grid.ofRows
private theorem box17503_5_gram551_run32_eq : (box17503_5_gram551_run24.bind (run row17503Orientation.signs 1 0x3210)) = box17503_5_gram551_run32 := by decide +kernel

private theorem box17503_5_gram551_run : box17503_5_gram549_right.bind (run row17503Orientation.signs 33 0x321032a921a99276a285725182a0215050a85198a943954397a175a154a193814381a081a251a941a03191a851a8519891847183954387a184a1a381938143818031) = box17503_5_gram551_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x321032a921a99276a285725182a0215050a85198a943954397a175a154a193814381a081a251a941a03191a851a8519891847183954387a184a1a381938143818031 box17503_5_gram551_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x321032a921a99276a285725182a0215050a85198a943954397a175a154a193814381a081a251a941a03191a851a851989184 box17503_5_gram551_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a921a99276a285725182a0215050a85198a943954397a175a154a193814381 box17503_5_gram551_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a921a99276a285725182a0215050a8 box17503_5_gram551_run24_eq (box17503_5_gram551_run32_eq))))

def box17503_5_gram551 : Tree 11 := .close 33 0x321032a921a99276a285725182a0215050a85198a943954397a175a154a193814381a081a251a941a03191a851a8519891847183954387a184a1a381938143818031
private theorem box17503_5_gram551_checked : box17503_5_gram551.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram549_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram551_run (by decide +kernel)

def box17503_5_gram549 : Tree 11 := .split 7 0x54a1903153a891a851a884a1a381 1 8 (134978309259830) box17503_5_gram550 box17503_5_gram551
private theorem box17503_5_gram549_checked : box17503_5_gram549.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram545_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram549_run box17503_5_gram549_left_eq box17503_5_gram549_right_eq box17503_5_gram550_checked box17503_5_gram551_checked

def box17503_5_gram545 : Tree 11 := .split 1 0x40a1 8 10 (-132957403678016) box17503_5_gram546 box17503_5_gram549
private theorem box17503_5_gram545_checked : box17503_5_gram545.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram544_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram545_run box17503_5_gram545_left_eq box17503_5_gram545_right_eq box17503_5_gram546_checked box17503_5_gram549_checked

private def box17503_5_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram544_right.bind (run row17503Orientation.signs 8 0x504354a14381a371903175a853a851a891a451a4718387a184a140a1a381a081))).map Grid.toRows)
private def box17503_5_gram552_run0 : Option (Grid 11) := box17503_5_gram552_run0Rows.map Grid.ofRows
private theorem box17503_5_gram552_run0_eq : (box17503_5_gram544_right.bind (run row17503Orientation.signs 8 0x504354a14381a371903175a853a851a891a451a4718387a184a140a1a381a081)) = box17503_5_gram552_run0 := by decide +kernel

private def box17503_5_gram552_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram552_run0.bind (run row17503Orientation.signs 8 0x504354a14381a371903175a853a851a8))).map Grid.toRows)
private def box17503_5_gram552_run8 : Option (Grid 11) := box17503_5_gram552_run8Rows.map Grid.ofRows
private theorem box17503_5_gram552_run8_eq : (box17503_5_gram552_run0.bind (run row17503Orientation.signs 8 0x504354a14381a371903175a853a851a8)) = box17503_5_gram552_run8 := by decide +kernel

private theorem box17503_5_gram552_run : box17503_5_gram544_right.bind (run row17503Orientation.signs 16 0x504354a14381a371903175a853a851a891a451a4718387a184a140a1a381a081) = box17503_5_gram552_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x504354a14381a371903175a853a851a891a451a4718387a184a140a1a381a081 box17503_5_gram552_run0_eq (box17503_5_gram552_run8_eq)

private def box17503_5_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram552_run8 0 0 8 10 (-132957403678016) false).map Grid.toRows)
private def box17503_5_gram552_left : Option (Grid 11) := box17503_5_gram552_leftRows.map Grid.ofRows
private theorem box17503_5_gram552_left_eq : splitChild? row17503Orientation.signs box17503_5_gram552_run8 0 0 8 10 (-132957403678016) false = box17503_5_gram552_left := by decide +kernel

private def box17503_5_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram552_run8 0 0 8 10 (-132957403678016) true).map Grid.toRows)
private def box17503_5_gram552_right : Option (Grid 11) := box17503_5_gram552_rightRows.map Grid.ofRows
private theorem box17503_5_gram552_right_eq : splitChild? row17503Orientation.signs box17503_5_gram552_run8 0 0 8 10 (-132957403678016) true = box17503_5_gram552_right := by decide +kernel

private def box17503_5_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram552_left.bind (run row17503Orientation.signs 8 0x1098907660526571519850986194905275a192717251612064a995a85198729695a3605297a175a192a1978193819081a371a941703191a850a8a285718387a1a081))).map Grid.toRows)
private def box17503_5_gram553_run0 : Option (Grid 11) := box17503_5_gram553_run0Rows.map Grid.ofRows
private theorem box17503_5_gram553_run0_eq : (box17503_5_gram552_left.bind (run row17503Orientation.signs 8 0x1098907660526571519850986194905275a192717251612064a995a85198729695a3605297a175a192a1978193819081a371a941703191a850a8a285718387a1a081)) = box17503_5_gram553_run0 := by decide +kernel

private def box17503_5_gram553_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram553_run0.bind (run row17503Orientation.signs 8 0x1098907660526571519850986194905275a192717251612064a995a85198729695a3605297a175a192a1978193819081a371))).map Grid.toRows)
private def box17503_5_gram553_run8 : Option (Grid 11) := box17503_5_gram553_run8Rows.map Grid.ofRows
private theorem box17503_5_gram553_run8_eq : (box17503_5_gram553_run0.bind (run row17503Orientation.signs 8 0x1098907660526571519850986194905275a192717251612064a995a85198729695a3605297a175a192a1978193819081a371)) = box17503_5_gram553_run8 := by decide +kernel

private def box17503_5_gram553_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram553_run8.bind (run row17503Orientation.signs 8 0x1098907660526571519850986194905275a192717251612064a995a85198729695a3))).map Grid.toRows)
private def box17503_5_gram553_run16 : Option (Grid 11) := box17503_5_gram553_run16Rows.map Grid.ofRows
private theorem box17503_5_gram553_run16_eq : (box17503_5_gram553_run8.bind (run row17503Orientation.signs 8 0x1098907660526571519850986194905275a192717251612064a995a85198729695a3)) = box17503_5_gram553_run16 := by decide +kernel

private def box17503_5_gram553_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram553_run16.bind (run row17503Orientation.signs 8 0x1098907660526571519850986194905275a1))).map Grid.toRows)
private def box17503_5_gram553_run24 : Option (Grid 11) := box17503_5_gram553_run24Rows.map Grid.ofRows
private theorem box17503_5_gram553_run24_eq : (box17503_5_gram553_run16.bind (run row17503Orientation.signs 8 0x1098907660526571519850986194905275a1)) = box17503_5_gram553_run24 := by decide +kernel

private def box17503_5_gram553_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram553_run24.bind (run row17503Orientation.signs 1 0x1098))).map Grid.toRows)
private def box17503_5_gram553_run32 : Option (Grid 11) := box17503_5_gram553_run32Rows.map Grid.ofRows
private theorem box17503_5_gram553_run32_eq : (box17503_5_gram553_run24.bind (run row17503Orientation.signs 1 0x1098)) = box17503_5_gram553_run32 := by decide +kernel

private theorem box17503_5_gram553_run : box17503_5_gram552_left.bind (run row17503Orientation.signs 33 0x1098907660526571519850986194905275a192717251612064a995a85198729695a3605297a175a192a1978193819081a371a941703191a850a8a285718387a1a081) = box17503_5_gram553_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x1098907660526571519850986194905275a192717251612064a995a85198729695a3605297a175a192a1978193819081a371a941703191a850a8a285718387a1a081 box17503_5_gram553_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x1098907660526571519850986194905275a192717251612064a995a85198729695a3605297a175a192a1978193819081a371 box17503_5_gram553_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x1098907660526571519850986194905275a192717251612064a995a85198729695a3 box17503_5_gram553_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x1098907660526571519850986194905275a1 box17503_5_gram553_run24_eq (box17503_5_gram553_run32_eq))))

def box17503_5_gram553 : Tree 11 := .close 33 0x1098907660526571519850986194905275a192717251612064a995a85198729695a3605297a175a192a1978193819081a371a941703191a850a8a285718387a1a081
private theorem box17503_5_gram553_checked : box17503_5_gram553.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram552_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram553_run (by decide +kernel)

private def box17503_5_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram552_right.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a1938153a891a851a8))).map Grid.toRows)
private def box17503_5_gram554_run0 : Option (Grid 11) := box17503_5_gram554_run0Rows.map Grid.ofRows
private theorem box17503_5_gram554_run0_eq : (box17503_5_gram552_right.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a1938153a891a851a8)) = box17503_5_gram554_run0 := by decide +kernel

private def box17503_5_gram554_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram554_run0.bind (run row17503Orientation.signs 5 0x5198954354a151989543))).map Grid.toRows)
private def box17503_5_gram554_run8 : Option (Grid 11) := box17503_5_gram554_run8Rows.map Grid.ofRows
private theorem box17503_5_gram554_run8_eq : (box17503_5_gram554_run0.bind (run row17503Orientation.signs 5 0x5198954354a151989543)) = box17503_5_gram554_run8 := by decide +kernel

private theorem box17503_5_gram554_run : box17503_5_gram552_right.bind (run row17503Orientation.signs 13 0x5198954354a15198954354a15198954354a1938153a891a851a8) = box17503_5_gram554_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x5198954354a15198954354a15198954354a1938153a891a851a8 box17503_5_gram554_run0_eq (box17503_5_gram554_run8_eq)

private def box17503_5_gram554_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram554_run8 0 0 1 8 (134978309259830) false).map Grid.toRows)
private def box17503_5_gram554_left : Option (Grid 11) := box17503_5_gram554_leftRows.map Grid.ofRows
private theorem box17503_5_gram554_left_eq : splitChild? row17503Orientation.signs box17503_5_gram554_run8 0 0 1 8 (134978309259830) false = box17503_5_gram554_left := by decide +kernel

private def box17503_5_gram554_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram554_run8 0 0 1 8 (134978309259830) true).map Grid.toRows)
private def box17503_5_gram554_right : Option (Grid 11) := box17503_5_gram554_rightRows.map Grid.ofRows
private theorem box17503_5_gram554_right_eq : splitChild? row17503Orientation.signs box17503_5_gram554_run8 0 0 1 8 (134978309259830) true = box17503_5_gram554_right := by decide +kernel

private def box17503_5_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram554_left.bind (run row17503Orientation.signs 8 0x8021829082302130321032a921a99276905297a192a19081a2517251218021505198a9439543504375a154a14381408153a891a85198a9857183954387a184a154a1a381938143818031))).map Grid.toRows)
private def box17503_5_gram555_run0 : Option (Grid 11) := box17503_5_gram555_run0Rows.map Grid.ofRows
private theorem box17503_5_gram555_run0_eq : (box17503_5_gram554_left.bind (run row17503Orientation.signs 8 0x8021829082302130321032a921a99276905297a192a19081a2517251218021505198a9439543504375a154a14381408153a891a85198a9857183954387a184a154a1a381938143818031)) = box17503_5_gram555_run0 := by decide +kernel

private def box17503_5_gram555_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram555_run0.bind (run row17503Orientation.signs 8 0x8021829082302130321032a921a99276905297a192a19081a2517251218021505198a9439543504375a154a14381408153a891a85198a9857183))).map Grid.toRows)
private def box17503_5_gram555_run8 : Option (Grid 11) := box17503_5_gram555_run8Rows.map Grid.ofRows
private theorem box17503_5_gram555_run8_eq : (box17503_5_gram555_run0.bind (run row17503Orientation.signs 8 0x8021829082302130321032a921a99276905297a192a19081a2517251218021505198a9439543504375a154a14381408153a891a85198a9857183)) = box17503_5_gram555_run8 := by decide +kernel

private def box17503_5_gram555_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram555_run8.bind (run row17503Orientation.signs 8 0x8021829082302130321032a921a99276905297a192a19081a2517251218021505198a9439543504375a1))).map Grid.toRows)
private def box17503_5_gram555_run16 : Option (Grid 11) := box17503_5_gram555_run16Rows.map Grid.ofRows
private theorem box17503_5_gram555_run16_eq : (box17503_5_gram555_run8.bind (run row17503Orientation.signs 8 0x8021829082302130321032a921a99276905297a192a19081a2517251218021505198a9439543504375a1)) = box17503_5_gram555_run16 := by decide +kernel

private def box17503_5_gram555_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram555_run16.bind (run row17503Orientation.signs 8 0x8021829082302130321032a921a99276905297a192a19081a251))).map Grid.toRows)
private def box17503_5_gram555_run24 : Option (Grid 11) := box17503_5_gram555_run24Rows.map Grid.ofRows
private theorem box17503_5_gram555_run24_eq : (box17503_5_gram555_run16.bind (run row17503Orientation.signs 8 0x8021829082302130321032a921a99276905297a192a19081a251)) = box17503_5_gram555_run24 := by decide +kernel

private def box17503_5_gram555_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram555_run24.bind (run row17503Orientation.signs 5 0x80218290823021303210))).map Grid.toRows)
private def box17503_5_gram555_run32 : Option (Grid 11) := box17503_5_gram555_run32Rows.map Grid.ofRows
private theorem box17503_5_gram555_run32_eq : (box17503_5_gram555_run24.bind (run row17503Orientation.signs 5 0x80218290823021303210)) = box17503_5_gram555_run32 := by decide +kernel

private theorem box17503_5_gram555_run : box17503_5_gram554_left.bind (run row17503Orientation.signs 37 0x8021829082302130321032a921a99276905297a192a19081a2517251218021505198a9439543504375a154a14381408153a891a85198a9857183954387a184a154a1a381938143818031) = box17503_5_gram555_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x8021829082302130321032a921a99276905297a192a19081a2517251218021505198a9439543504375a154a14381408153a891a85198a9857183954387a184a154a1a381938143818031 box17503_5_gram555_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x8021829082302130321032a921a99276905297a192a19081a2517251218021505198a9439543504375a154a14381408153a891a85198a9857183 box17503_5_gram555_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x8021829082302130321032a921a99276905297a192a19081a2517251218021505198a9439543504375a1 box17503_5_gram555_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x8021829082302130321032a921a99276905297a192a19081a251 box17503_5_gram555_run24_eq (box17503_5_gram555_run32_eq))))

def box17503_5_gram555 : Tree 11 := .close 37 0x8021829082302130321032a921a99276905297a192a19081a2517251218021505198a9439543504375a154a14381408153a891a85198a9857183954387a184a154a1a381938143818031
private theorem box17503_5_gram555_checked : box17503_5_gram555.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram554_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram555_run (by decide +kernel)

private def box17503_5_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram554_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a1a371a2517251a941215091a851a850a851987183954387a175a193814381a0818031))).map Grid.toRows)
private def box17503_5_gram556_run0 : Option (Grid 11) := box17503_5_gram556_run0Rows.map Grid.ofRows
private theorem box17503_5_gram556_run0_eq : (box17503_5_gram554_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a1a371a2517251a941215091a851a850a851987183954387a175a193814381a0818031)) = box17503_5_gram556_run0 := by decide +kernel

private def box17503_5_gram556_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram556_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a1a371a2517251a941215091a851a850a85198))).map Grid.toRows)
private def box17503_5_gram556_run8 : Option (Grid 11) := box17503_5_gram556_run8Rows.map Grid.ofRows
private theorem box17503_5_gram556_run8_eq : (box17503_5_gram556_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a1a371a2517251a941215091a851a850a85198)) = box17503_5_gram556_run8 := by decide +kernel

private def box17503_5_gram556_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram556_run8.bind (run row17503Orientation.signs 6 0x321032a921a9927697a1a371))).map Grid.toRows)
private def box17503_5_gram556_run16 : Option (Grid 11) := box17503_5_gram556_run16Rows.map Grid.ofRows
private theorem box17503_5_gram556_run16_eq : (box17503_5_gram556_run8.bind (run row17503Orientation.signs 6 0x321032a921a9927697a1a371)) = box17503_5_gram556_run16 := by decide +kernel

private theorem box17503_5_gram556_run : box17503_5_gram554_right.bind (run row17503Orientation.signs 22 0x321032a921a9927697a1a371a2517251a941215091a851a850a851987183954387a175a193814381a0818031) = box17503_5_gram556_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x321032a921a9927697a1a371a2517251a941215091a851a850a851987183954387a175a193814381a0818031 box17503_5_gram556_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a921a9927697a1a371a2517251a941215091a851a850a85198 box17503_5_gram556_run8_eq (box17503_5_gram556_run16_eq))

def box17503_5_gram556 : Tree 11 := .close 22 0x321032a921a9927697a1a371a2517251a941215091a851a850a851987183954387a175a193814381a0818031
private theorem box17503_5_gram556_checked : box17503_5_gram556.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram554_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram556_run (by decide +kernel)

def box17503_5_gram554 : Tree 11 := .split 13 0x5198954354a15198954354a15198954354a1938153a891a851a8 1 8 (134978309259830) box17503_5_gram555 box17503_5_gram556
private theorem box17503_5_gram554_checked : box17503_5_gram554.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram552_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram554_run box17503_5_gram554_left_eq box17503_5_gram554_right_eq box17503_5_gram555_checked box17503_5_gram556_checked

def box17503_5_gram552 : Tree 11 := .split 16 0x504354a14381a371903175a853a851a891a451a4718387a184a140a1a381a081 8 10 (-132957403678016) box17503_5_gram553 box17503_5_gram554
private theorem box17503_5_gram552_checked : box17503_5_gram552.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram544_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram552_run box17503_5_gram552_left_eq box17503_5_gram552_right_eq box17503_5_gram553_checked box17503_5_gram554_checked

def box17503_5_gram544 : Tree 11 := .split 2 0x93818031 1 10 (132957403678015) box17503_5_gram545 box17503_5_gram552
private theorem box17503_5_gram544_checked : box17503_5_gram544.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram532_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram544_run box17503_5_gram544_left_eq box17503_5_gram544_right_eq box17503_5_gram545_checked box17503_5_gram552_checked

def box17503_5_gram532 : Tree 11 := .split 2 0x82a5a285 1 8 (122614586246532) box17503_5_gram533 box17503_5_gram544
theorem box17503_5_gram532_checked : box17503_5_gram532.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram531_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram532_run box17503_5_gram532_left_eq box17503_5_gram532_right_eq box17503_5_gram533_checked box17503_5_gram544_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
