module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box11.Bounds

/-! # Gram checks for row 5674 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5674_11_gram89_run : box5674_11_gram67_right.bind (run row5674Orientation.signs 0 0x0) = box5674_11_gram67_right :=
  run_from_zero row5674Orientation.signs 0 box5674_11_gram67_right

private def box5674_11_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram67_right 0 0 3 9 (-157742902318141) false).map Grid.toRows)
private def box5674_11_gram89_left : Option (Grid 12) := box5674_11_gram89_leftRows.map Grid.ofRows
private theorem box5674_11_gram89_left_eq : splitChild? row5674Orientation.signs box5674_11_gram67_right 0 0 3 9 (-157742902318141) false = box5674_11_gram89_left := by decide +kernel

private def box5674_11_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram67_right 0 0 3 9 (-157742902318141) true).map Grid.toRows)
private def box5674_11_gram89_right : Option (Grid 12) := box5674_11_gram89_rightRows.map Grid.ofRows
private theorem box5674_11_gram89_right_eq : splitChild? row5674Orientation.signs box5674_11_gram67_right 0 0 3 9 (-157742902318141) true = box5674_11_gram89_right := by decide +kernel

private def box5674_11_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram89_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_11_gram90_run0 : Option (Grid 12) := box5674_11_gram90_run0Rows.map Grid.ofRows
private theorem box5674_11_gram90_run0_eq : (box5674_11_gram89_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_11_gram90_run0 := by decide +kernel

private theorem box5674_11_gram90_run : box5674_11_gram89_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_11_gram90_run0 :=
  box5674_11_gram90_run0_eq

def box5674_11_gram90 : Tree 12 := .close 1 0x9031
private theorem box5674_11_gram90_checked : box5674_11_gram90.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram89_left = true :=
  Tree.checkToFrom_close_eq box5674_11_gram90_run (by decide +kernel)

private def box5674_11_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram89_right.bind (run row5674Orientation.signs 8 0xb93242907163b0624091903132967693b29391739063))).map Grid.toRows)
private def box5674_11_gram91_run0 : Option (Grid 12) := box5674_11_gram91_run0Rows.map Grid.ofRows
private theorem box5674_11_gram91_run0_eq : (box5674_11_gram89_right.bind (run row5674Orientation.signs 8 0xb93242907163b0624091903132967693b29391739063)) = box5674_11_gram91_run0 := by decide +kernel

private def box5674_11_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram91_run0.bind (run row5674Orientation.signs 3 0xb93242907163))).map Grid.toRows)
private def box5674_11_gram91_run8 : Option (Grid 12) := box5674_11_gram91_run8Rows.map Grid.ofRows
private theorem box5674_11_gram91_run8_eq : (box5674_11_gram91_run0.bind (run row5674Orientation.signs 3 0xb93242907163)) = box5674_11_gram91_run8 := by decide +kernel

private theorem box5674_11_gram91_run : box5674_11_gram89_right.bind (run row5674Orientation.signs 11 0xb93242907163b0624091903132967693b29391739063) = box5674_11_gram91_run8 :=
  run_from_eq row5674Orientation.signs 8 3 0xb93242907163b0624091903132967693b29391739063 box5674_11_gram91_run0_eq (box5674_11_gram91_run8_eq)

private def box5674_11_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram91_run8 0 0 7 9 (-94017899261327) false).map Grid.toRows)
private def box5674_11_gram91_left : Option (Grid 12) := box5674_11_gram91_leftRows.map Grid.ofRows
private theorem box5674_11_gram91_left_eq : splitChild? row5674Orientation.signs box5674_11_gram91_run8 0 0 7 9 (-94017899261327) false = box5674_11_gram91_left := by decide +kernel

private def box5674_11_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram91_run8 0 0 7 9 (-94017899261327) true).map Grid.toRows)
private def box5674_11_gram91_right : Option (Grid 12) := box5674_11_gram91_rightRows.map Grid.ofRows
private theorem box5674_11_gram91_right_eq : splitChild? row5674Orientation.signs box5674_11_gram91_run8 0 0 7 9 (-94017899261327) true = box5674_11_gram91_right := by decide +kernel

private def box5674_11_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram91_left.bind (run row5674Orientation.signs 6 0x716343914091903176939173))).map Grid.toRows)
private def box5674_11_gram92_run0 : Option (Grid 12) := box5674_11_gram92_run0Rows.map Grid.ofRows
private theorem box5674_11_gram92_run0_eq : (box5674_11_gram91_left.bind (run row5674Orientation.signs 6 0x716343914091903176939173)) = box5674_11_gram92_run0 := by decide +kernel

private theorem box5674_11_gram92_run : box5674_11_gram91_left.bind (run row5674Orientation.signs 6 0x716343914091903176939173) = box5674_11_gram92_run0 :=
  box5674_11_gram92_run0_eq

private def box5674_11_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram92_run0 0 0 3 9 (-143490266389640) false).map Grid.toRows)
private def box5674_11_gram92_left : Option (Grid 12) := box5674_11_gram92_leftRows.map Grid.ofRows
private theorem box5674_11_gram92_left_eq : splitChild? row5674Orientation.signs box5674_11_gram92_run0 0 0 3 9 (-143490266389640) false = box5674_11_gram92_left := by decide +kernel

private def box5674_11_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram92_run0 0 0 3 9 (-143490266389640) true).map Grid.toRows)
private def box5674_11_gram92_right : Option (Grid 12) := box5674_11_gram92_rightRows.map Grid.ofRows
private theorem box5674_11_gram92_right_eq : splitChild? row5674Orientation.signs box5674_11_gram92_run0 0 0 3 9 (-143490266389640) true = box5674_11_gram92_right := by decide +kernel

private def box5674_11_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram92_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_11_gram93_run0 : Option (Grid 12) := box5674_11_gram93_run0Rows.map Grid.ofRows
private theorem box5674_11_gram93_run0_eq : (box5674_11_gram92_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_11_gram93_run0 := by decide +kernel

private theorem box5674_11_gram93_run : box5674_11_gram92_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_11_gram93_run0 :=
  box5674_11_gram93_run0_eq

def box5674_11_gram93 : Tree 12 := .close 1 0x9031
private theorem box5674_11_gram93_checked : box5674_11_gram93.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram92_left = true :=
  Tree.checkToFrom_close_eq box5674_11_gram93_run (by decide +kernel)

private def box5674_11_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram92_right.bind (run row5674Orientation.signs 8 0x219442b3b261b43021303210329742b6b39672a5a295b1848174a2b3ba937293b243b162b062b932429175907490b4302130321074b842b6b396b0946493b24395a26492b062b9324391a291429140919031b43021303210b796b396a295a19391737163b243b0625062b932b4324391429140919031b4302130a39795b6b39632967693b293609391739063b932))).map Grid.toRows)
private def box5674_11_gram94_run0 : Option (Grid 12) := box5674_11_gram94_run0Rows.map Grid.ofRows
private theorem box5674_11_gram94_run0_eq : (box5674_11_gram92_right.bind (run row5674Orientation.signs 8 0x219442b3b261b43021303210329742b6b39672a5a295b1848174a2b3ba937293b243b162b062b932429175907490b4302130321074b842b6b396b0946493b24395a26492b062b9324391a291429140919031b43021303210b796b396a295a19391737163b243b0625062b932b4324391429140919031b4302130a39795b6b39632967693b293609391739063b932)) = box5674_11_gram94_run0 := by decide +kernel

private def box5674_11_gram94_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram94_run0.bind (run row5674Orientation.signs 8 0x219442b3b261b43021303210329742b6b39672a5a295b1848174a2b3ba937293b243b162b062b932429175907490b4302130321074b842b6b396b0946493b24395a26492b062b9324391a291429140919031b43021303210b796b396a295a19391737163b243b0625062b932b4324391429140919031b4302130a39795b6))).map Grid.toRows)
private def box5674_11_gram94_run8 : Option (Grid 12) := box5674_11_gram94_run8Rows.map Grid.ofRows
private theorem box5674_11_gram94_run8_eq : (box5674_11_gram94_run0.bind (run row5674Orientation.signs 8 0x219442b3b261b43021303210329742b6b39672a5a295b1848174a2b3ba937293b243b162b062b932429175907490b4302130321074b842b6b396b0946493b24395a26492b062b9324391a291429140919031b43021303210b796b396a295a19391737163b243b0625062b932b4324391429140919031b4302130a39795b6)) = box5674_11_gram94_run8 := by decide +kernel

private def box5674_11_gram94_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram94_run8.bind (run row5674Orientation.signs 8 0x219442b3b261b43021303210329742b6b39672a5a295b1848174a2b3ba937293b243b162b062b932429175907490b4302130321074b842b6b396b0946493b24395a26492b062b9324391a291429140919031b43021303210b796b396a295a19391737163b243b0625062b932b432))).map Grid.toRows)
private def box5674_11_gram94_run16 : Option (Grid 12) := box5674_11_gram94_run16Rows.map Grid.ofRows
private theorem box5674_11_gram94_run16_eq : (box5674_11_gram94_run8.bind (run row5674Orientation.signs 8 0x219442b3b261b43021303210329742b6b39672a5a295b1848174a2b3ba937293b243b162b062b932429175907490b4302130321074b842b6b396b0946493b24395a26492b062b9324391a291429140919031b43021303210b796b396a295a19391737163b243b0625062b932b432)) = box5674_11_gram94_run16 := by decide +kernel

private def box5674_11_gram94_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram94_run16.bind (run row5674Orientation.signs 8 0x219442b3b261b43021303210329742b6b39672a5a295b1848174a2b3ba937293b243b162b062b932429175907490b4302130321074b842b6b396b0946493b24395a26492b062b9324391a291429140919031b43021303210b796b396a295))).map Grid.toRows)
private def box5674_11_gram94_run24 : Option (Grid 12) := box5674_11_gram94_run24Rows.map Grid.ofRows
private theorem box5674_11_gram94_run24_eq : (box5674_11_gram94_run16.bind (run row5674Orientation.signs 8 0x219442b3b261b43021303210329742b6b39672a5a295b1848174a2b3ba937293b243b162b062b932429175907490b4302130321074b842b6b396b0946493b24395a26492b062b9324391a291429140919031b43021303210b796b396a295)) = box5674_11_gram94_run24 := by decide +kernel

private def box5674_11_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram94_run24.bind (run row5674Orientation.signs 8 0x219442b3b261b43021303210329742b6b39672a5a295b1848174a2b3ba937293b243b162b062b932429175907490b4302130321074b842b6b396b0946493b24395a26492b062b9324391a2914291))).map Grid.toRows)
private def box5674_11_gram94_run32 : Option (Grid 12) := box5674_11_gram94_run32Rows.map Grid.ofRows
private theorem box5674_11_gram94_run32_eq : (box5674_11_gram94_run24.bind (run row5674Orientation.signs 8 0x219442b3b261b43021303210329742b6b39672a5a295b1848174a2b3ba937293b243b162b062b932429175907490b4302130321074b842b6b396b0946493b24395a26492b062b9324391a2914291)) = box5674_11_gram94_run32 := by decide +kernel

private def box5674_11_gram94_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram94_run32.bind (run row5674Orientation.signs 8 0x219442b3b261b43021303210329742b6b39672a5a295b1848174a2b3ba937293b243b162b062b932429175907490b4302130321074b842b6b396b0946493))).map Grid.toRows)
private def box5674_11_gram94_run40 : Option (Grid 12) := box5674_11_gram94_run40Rows.map Grid.ofRows
private theorem box5674_11_gram94_run40_eq : (box5674_11_gram94_run32.bind (run row5674Orientation.signs 8 0x219442b3b261b43021303210329742b6b39672a5a295b1848174a2b3ba937293b243b162b062b932429175907490b4302130321074b842b6b396b0946493)) = box5674_11_gram94_run40 := by decide +kernel

private def box5674_11_gram94_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram94_run40.bind (run row5674Orientation.signs 8 0x219442b3b261b43021303210329742b6b39672a5a295b1848174a2b3ba937293b243b162b062b932429175907490))).map Grid.toRows)
private def box5674_11_gram94_run48 : Option (Grid 12) := box5674_11_gram94_run48Rows.map Grid.ofRows
private theorem box5674_11_gram94_run48_eq : (box5674_11_gram94_run40.bind (run row5674Orientation.signs 8 0x219442b3b261b43021303210329742b6b39672a5a295b1848174a2b3ba937293b243b162b062b932429175907490)) = box5674_11_gram94_run48 := by decide +kernel

private def box5674_11_gram94_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram94_run48.bind (run row5674Orientation.signs 8 0x219442b3b261b43021303210329742b6b39672a5a295b1848174a2b3ba93))).map Grid.toRows)
private def box5674_11_gram94_run56 : Option (Grid 12) := box5674_11_gram94_run56Rows.map Grid.ofRows
private theorem box5674_11_gram94_run56_eq : (box5674_11_gram94_run48.bind (run row5674Orientation.signs 8 0x219442b3b261b43021303210329742b6b39672a5a295b1848174a2b3ba93)) = box5674_11_gram94_run56 := by decide +kernel

private def box5674_11_gram94_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram94_run56.bind (run row5674Orientation.signs 7 0x219442b3b261b430213032103297))).map Grid.toRows)
private def box5674_11_gram94_run64 : Option (Grid 12) := box5674_11_gram94_run64Rows.map Grid.ofRows
private theorem box5674_11_gram94_run64_eq : (box5674_11_gram94_run56.bind (run row5674Orientation.signs 7 0x219442b3b261b430213032103297)) = box5674_11_gram94_run64 := by decide +kernel

private theorem box5674_11_gram94_run : box5674_11_gram92_right.bind (run row5674Orientation.signs 71 0x219442b3b261b43021303210329742b6b39672a5a295b1848174a2b3ba937293b243b162b062b932429175907490b4302130321074b842b6b396b0946493b24395a26492b062b9324391a291429140919031b43021303210b796b396a295a19391737163b243b0625062b932b4324391429140919031b4302130a39795b6b39632967693b293609391739063b932) = box5674_11_gram94_run64 :=
  run_from_eq row5674Orientation.signs 8 63 0x219442b3b261b43021303210329742b6b39672a5a295b1848174a2b3ba937293b243b162b062b932429175907490b4302130321074b842b6b396b0946493b24395a26492b062b9324391a291429140919031b43021303210b796b396a295a19391737163b243b0625062b932b4324391429140919031b4302130a39795b6b39632967693b293609391739063b932 box5674_11_gram94_run0_eq (run_from_eq row5674Orientation.signs 8 55 0x219442b3b261b43021303210329742b6b39672a5a295b1848174a2b3ba937293b243b162b062b932429175907490b4302130321074b842b6b396b0946493b24395a26492b062b9324391a291429140919031b43021303210b796b396a295a19391737163b243b0625062b932b4324391429140919031b4302130a39795b6 box5674_11_gram94_run8_eq (run_from_eq row5674Orientation.signs 8 47 0x219442b3b261b43021303210329742b6b39672a5a295b1848174a2b3ba937293b243b162b062b932429175907490b4302130321074b842b6b396b0946493b24395a26492b062b9324391a291429140919031b43021303210b796b396a295a19391737163b243b0625062b932b432 box5674_11_gram94_run16_eq (run_from_eq row5674Orientation.signs 8 39 0x219442b3b261b43021303210329742b6b39672a5a295b1848174a2b3ba937293b243b162b062b932429175907490b4302130321074b842b6b396b0946493b24395a26492b062b9324391a291429140919031b43021303210b796b396a295 box5674_11_gram94_run24_eq (run_from_eq row5674Orientation.signs 8 31 0x219442b3b261b43021303210329742b6b39672a5a295b1848174a2b3ba937293b243b162b062b932429175907490b4302130321074b842b6b396b0946493b24395a26492b062b9324391a2914291 box5674_11_gram94_run32_eq (run_from_eq row5674Orientation.signs 8 23 0x219442b3b261b43021303210329742b6b39672a5a295b1848174a2b3ba937293b243b162b062b932429175907490b4302130321074b842b6b396b0946493 box5674_11_gram94_run40_eq (run_from_eq row5674Orientation.signs 8 15 0x219442b3b261b43021303210329742b6b39672a5a295b1848174a2b3ba937293b243b162b062b932429175907490 box5674_11_gram94_run48_eq (run_from_eq row5674Orientation.signs 8 7 0x219442b3b261b43021303210329742b6b39672a5a295b1848174a2b3ba93 box5674_11_gram94_run56_eq (box5674_11_gram94_run64_eq))))))))

def box5674_11_gram94 : Tree 12 := .close 71 0x219442b3b261b43021303210329742b6b39672a5a295b1848174a2b3ba937293b243b162b062b932429175907490b4302130321074b842b6b396b0946493b24395a26492b062b9324391a291429140919031b43021303210b796b396a295a19391737163b243b0625062b932b4324391429140919031b4302130a39795b6b39632967693b293609391739063b932
private theorem box5674_11_gram94_checked : box5674_11_gram94.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram92_right = true :=
  Tree.checkToFrom_close_eq box5674_11_gram94_run (by decide +kernel)

def box5674_11_gram92 : Tree 12 := .split 6 0x716343914091903176939173 3 9 (-143490266389640) box5674_11_gram93 box5674_11_gram94
private theorem box5674_11_gram92_checked : box5674_11_gram92.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram91_left = true :=
  Tree.checkToFrom_split_eq box5674_11_gram92_run box5674_11_gram92_left_eq box5674_11_gram92_right_eq box5674_11_gram93_checked box5674_11_gram94_checked

private def box5674_11_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram91_right.bind (run row5674Orientation.signs 7 0xb07343914091b796769391739073))).map Grid.toRows)
private def box5674_11_gram95_run0 : Option (Grid 12) := box5674_11_gram95_run0Rows.map Grid.ofRows
private theorem box5674_11_gram95_run0_eq : (box5674_11_gram91_right.bind (run row5674Orientation.signs 7 0xb07343914091b796769391739073)) = box5674_11_gram95_run0 := by decide +kernel

private theorem box5674_11_gram95_run : box5674_11_gram91_right.bind (run row5674Orientation.signs 7 0xb07343914091b796769391739073) = box5674_11_gram95_run0 :=
  box5674_11_gram95_run0_eq

private def box5674_11_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram95_run0 0 0 3 9 (-143490266389640) false).map Grid.toRows)
private def box5674_11_gram95_left : Option (Grid 12) := box5674_11_gram95_leftRows.map Grid.ofRows
private theorem box5674_11_gram95_left_eq : splitChild? row5674Orientation.signs box5674_11_gram95_run0 0 0 3 9 (-143490266389640) false = box5674_11_gram95_left := by decide +kernel

private def box5674_11_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram95_run0 0 0 3 9 (-143490266389640) true).map Grid.toRows)
private def box5674_11_gram95_right : Option (Grid 12) := box5674_11_gram95_rightRows.map Grid.ofRows
private theorem box5674_11_gram95_right_eq : splitChild? row5674Orientation.signs box5674_11_gram95_run0 0 0 3 9 (-143490266389640) true = box5674_11_gram95_right := by decide +kernel

private def box5674_11_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram95_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_11_gram96_run0 : Option (Grid 12) := box5674_11_gram96_run0Rows.map Grid.ofRows
private theorem box5674_11_gram96_run0_eq : (box5674_11_gram95_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_11_gram96_run0 := by decide +kernel

private theorem box5674_11_gram96_run : box5674_11_gram95_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_11_gram96_run0 :=
  box5674_11_gram96_run0_eq

def box5674_11_gram96 : Tree 12 := .close 1 0x9031
private theorem box5674_11_gram96_checked : box5674_11_gram96.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram95_left = true :=
  Tree.checkToFrom_close_eq box5674_11_gram96_run (by decide +kernel)

private def box5674_11_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram95_right.bind (run row5674Orientation.signs 8 0x321021b6b18481747490b4302130321074b8b796b396b0737163b062b932439140919031b4302130b796b39632967693b29391739063b932))).map Grid.toRows)
private def box5674_11_gram97_run0 : Option (Grid 12) := box5674_11_gram97_run0Rows.map Grid.ofRows
private theorem box5674_11_gram97_run0_eq : (box5674_11_gram95_right.bind (run row5674Orientation.signs 8 0x321021b6b18481747490b4302130321074b8b796b396b0737163b062b932439140919031b4302130b796b39632967693b29391739063b932)) = box5674_11_gram97_run0 := by decide +kernel

private def box5674_11_gram97_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram97_run0.bind (run row5674Orientation.signs 8 0x321021b6b18481747490b4302130321074b8b796b396b0737163b062b932439140919031b4302130))).map Grid.toRows)
private def box5674_11_gram97_run8 : Option (Grid 12) := box5674_11_gram97_run8Rows.map Grid.ofRows
private theorem box5674_11_gram97_run8_eq : (box5674_11_gram97_run0.bind (run row5674Orientation.signs 8 0x321021b6b18481747490b4302130321074b8b796b396b0737163b062b932439140919031b4302130)) = box5674_11_gram97_run8 := by decide +kernel

private def box5674_11_gram97_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram97_run8.bind (run row5674Orientation.signs 8 0x321021b6b18481747490b4302130321074b8b796b396b073))).map Grid.toRows)
private def box5674_11_gram97_run16 : Option (Grid 12) := box5674_11_gram97_run16Rows.map Grid.ofRows
private theorem box5674_11_gram97_run16_eq : (box5674_11_gram97_run8.bind (run row5674Orientation.signs 8 0x321021b6b18481747490b4302130321074b8b796b396b073)) = box5674_11_gram97_run16 := by decide +kernel

private def box5674_11_gram97_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram97_run16.bind (run row5674Orientation.signs 4 0x321021b6b1848174))).map Grid.toRows)
private def box5674_11_gram97_run24 : Option (Grid 12) := box5674_11_gram97_run24Rows.map Grid.ofRows
private theorem box5674_11_gram97_run24_eq : (box5674_11_gram97_run16.bind (run row5674Orientation.signs 4 0x321021b6b1848174)) = box5674_11_gram97_run24 := by decide +kernel

private theorem box5674_11_gram97_run : box5674_11_gram95_right.bind (run row5674Orientation.signs 28 0x321021b6b18481747490b4302130321074b8b796b396b0737163b062b932439140919031b4302130b796b39632967693b29391739063b932) = box5674_11_gram97_run24 :=
  run_from_eq row5674Orientation.signs 8 20 0x321021b6b18481747490b4302130321074b8b796b396b0737163b062b932439140919031b4302130b796b39632967693b29391739063b932 box5674_11_gram97_run0_eq (run_from_eq row5674Orientation.signs 8 12 0x321021b6b18481747490b4302130321074b8b796b396b0737163b062b932439140919031b4302130 box5674_11_gram97_run8_eq (run_from_eq row5674Orientation.signs 8 4 0x321021b6b18481747490b4302130321074b8b796b396b073 box5674_11_gram97_run16_eq (box5674_11_gram97_run24_eq)))

def box5674_11_gram97 : Tree 12 := .close 28 0x321021b6b18481747490b4302130321074b8b796b396b0737163b062b932439140919031b4302130b796b39632967693b29391739063b932
private theorem box5674_11_gram97_checked : box5674_11_gram97.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram95_right = true :=
  Tree.checkToFrom_close_eq box5674_11_gram97_run (by decide +kernel)

def box5674_11_gram95 : Tree 12 := .split 7 0xb07343914091b796769391739073 3 9 (-143490266389640) box5674_11_gram96 box5674_11_gram97
private theorem box5674_11_gram95_checked : box5674_11_gram95.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram91_right = true :=
  Tree.checkToFrom_split_eq box5674_11_gram95_run box5674_11_gram95_left_eq box5674_11_gram95_right_eq box5674_11_gram96_checked box5674_11_gram97_checked

def box5674_11_gram91 : Tree 12 := .split 11 0xb93242907163b0624091903132967693b29391739063 7 9 (-94017899261327) box5674_11_gram92 box5674_11_gram95
private theorem box5674_11_gram91_checked : box5674_11_gram91.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram89_right = true :=
  Tree.checkToFrom_split_eq box5674_11_gram91_run box5674_11_gram91_left_eq box5674_11_gram91_right_eq box5674_11_gram92_checked box5674_11_gram95_checked

def box5674_11_gram89 : Tree 12 := .split 0 0x0 3 9 (-157742902318141) box5674_11_gram90 box5674_11_gram91
theorem box5674_11_gram89_checked : box5674_11_gram89.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram67_right = true :=
  Tree.checkToFrom_split_eq box5674_11_gram89_run box5674_11_gram89_left_eq box5674_11_gram89_right_eq box5674_11_gram90_checked box5674_11_gram91_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
