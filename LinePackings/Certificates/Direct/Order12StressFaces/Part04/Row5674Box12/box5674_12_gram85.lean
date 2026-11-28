module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box12.Bounds

/-! # Gram checks for row 5674 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5674_12_gram85_run : box5674_12_gram61_right.bind (run row5674Orientation.signs 0 0x0) = box5674_12_gram61_right :=
  run_from_zero row5674Orientation.signs 0 box5674_12_gram61_right

private def box5674_12_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram61_right 0 0 3 9 (-157737539748479) false).map Grid.toRows)
private def box5674_12_gram85_left : Option (Grid 12) := box5674_12_gram85_leftRows.map Grid.ofRows
private theorem box5674_12_gram85_left_eq : splitChild? row5674Orientation.signs box5674_12_gram61_right 0 0 3 9 (-157737539748479) false = box5674_12_gram85_left := by decide +kernel

private def box5674_12_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram61_right 0 0 3 9 (-157737539748479) true).map Grid.toRows)
private def box5674_12_gram85_right : Option (Grid 12) := box5674_12_gram85_rightRows.map Grid.ofRows
private theorem box5674_12_gram85_right_eq : splitChild? row5674Orientation.signs box5674_12_gram61_right 0 0 3 9 (-157737539748479) true = box5674_12_gram85_right := by decide +kernel

private def box5674_12_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram85_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_12_gram86_run0 : Option (Grid 12) := box5674_12_gram86_run0Rows.map Grid.ofRows
private theorem box5674_12_gram86_run0_eq : (box5674_12_gram85_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_12_gram86_run0 := by decide +kernel

private theorem box5674_12_gram86_run : box5674_12_gram85_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_12_gram86_run0 :=
  box5674_12_gram86_run0_eq

def box5674_12_gram86 : Tree 12 := .close 1 0x9031
private theorem box5674_12_gram86_checked : box5674_12_gram86.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram85_left = true :=
  Tree.checkToFrom_close_eq box5674_12_gram86_run (by decide +kernel)

private def box5674_12_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram85_right.bind (run row5674Orientation.signs 8 0x32104290213032107163b062b93240919031213032967693b29391739063))).map Grid.toRows)
private def box5674_12_gram87_run0 : Option (Grid 12) := box5674_12_gram87_run0Rows.map Grid.ofRows
private theorem box5674_12_gram87_run0_eq : (box5674_12_gram85_right.bind (run row5674Orientation.signs 8 0x32104290213032107163b062b93240919031213032967693b29391739063)) = box5674_12_gram87_run0 := by decide +kernel

private def box5674_12_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram87_run0.bind (run row5674Orientation.signs 7 0x32104290213032107163b062b932))).map Grid.toRows)
private def box5674_12_gram87_run8 : Option (Grid 12) := box5674_12_gram87_run8Rows.map Grid.ofRows
private theorem box5674_12_gram87_run8_eq : (box5674_12_gram87_run0.bind (run row5674Orientation.signs 7 0x32104290213032107163b062b932)) = box5674_12_gram87_run8 := by decide +kernel

private theorem box5674_12_gram87_run : box5674_12_gram85_right.bind (run row5674Orientation.signs 15 0x32104290213032107163b062b93240919031213032967693b29391739063) = box5674_12_gram87_run8 :=
  run_from_eq row5674Orientation.signs 8 7 0x32104290213032107163b062b93240919031213032967693b29391739063 box5674_12_gram87_run0_eq (box5674_12_gram87_run8_eq)

private def box5674_12_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram87_run8 0 0 7 9 (-94839057151027) false).map Grid.toRows)
private def box5674_12_gram87_left : Option (Grid 12) := box5674_12_gram87_leftRows.map Grid.ofRows
private theorem box5674_12_gram87_left_eq : splitChild? row5674Orientation.signs box5674_12_gram87_run8 0 0 7 9 (-94839057151027) false = box5674_12_gram87_left := by decide +kernel

private def box5674_12_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram87_run8 0 0 7 9 (-94839057151027) true).map Grid.toRows)
private def box5674_12_gram87_right : Option (Grid 12) := box5674_12_gram87_rightRows.map Grid.ofRows
private theorem box5674_12_gram87_right_eq : splitChild? row5674Orientation.signs box5674_12_gram87_run8 0 0 7 9 (-94839057151027) true = box5674_12_gram87_right := by decide +kernel

private def box5674_12_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram87_left.bind (run row5674Orientation.signs 8 0xa0977163a063439140919031a697a39776939173))).map Grid.toRows)
private def box5674_12_gram88_run0 : Option (Grid 12) := box5674_12_gram88_run0Rows.map Grid.ofRows
private theorem box5674_12_gram88_run0_eq : (box5674_12_gram87_left.bind (run row5674Orientation.signs 8 0xa0977163a063439140919031a697a39776939173)) = box5674_12_gram88_run0 := by decide +kernel

private def box5674_12_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram88_run0.bind (run row5674Orientation.signs 2 0xa0977163))).map Grid.toRows)
private def box5674_12_gram88_run8 : Option (Grid 12) := box5674_12_gram88_run8Rows.map Grid.ofRows
private theorem box5674_12_gram88_run8_eq : (box5674_12_gram88_run0.bind (run row5674Orientation.signs 2 0xa0977163)) = box5674_12_gram88_run8 := by decide +kernel

private theorem box5674_12_gram88_run : box5674_12_gram87_left.bind (run row5674Orientation.signs 10 0xa0977163a063439140919031a697a39776939173) = box5674_12_gram88_run8 :=
  run_from_eq row5674Orientation.signs 8 2 0xa0977163a063439140919031a697a39776939173 box5674_12_gram88_run0_eq (box5674_12_gram88_run8_eq)

private def box5674_12_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram88_run8 0 0 3 9 (-143638821059269) false).map Grid.toRows)
private def box5674_12_gram88_left : Option (Grid 12) := box5674_12_gram88_leftRows.map Grid.ofRows
private theorem box5674_12_gram88_left_eq : splitChild? row5674Orientation.signs box5674_12_gram88_run8 0 0 3 9 (-143638821059269) false = box5674_12_gram88_left := by decide +kernel

private def box5674_12_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram88_run8 0 0 3 9 (-143638821059269) true).map Grid.toRows)
private def box5674_12_gram88_right : Option (Grid 12) := box5674_12_gram88_rightRows.map Grid.ofRows
private theorem box5674_12_gram88_right_eq : splitChild? row5674Orientation.signs box5674_12_gram88_run8 0 0 3 9 (-143638821059269) true = box5674_12_gram88_right := by decide +kernel

private def box5674_12_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram88_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_12_gram89_run0 : Option (Grid 12) := box5674_12_gram89_run0Rows.map Grid.ofRows
private theorem box5674_12_gram89_run0_eq : (box5674_12_gram88_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_12_gram89_run0 := by decide +kernel

private theorem box5674_12_gram89_run : box5674_12_gram88_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_12_gram89_run0 :=
  box5674_12_gram89_run0_eq

def box5674_12_gram89 : Tree 12 := .close 1 0x9031
private theorem box5674_12_gram89_checked : box5674_12_gram89.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram88_left = true :=
  Tree.checkToFrom_close_eq box5674_12_gram89_run (by decide +kernel)

private def box5674_12_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram88_right.bind (run row5674Orientation.signs 8 0x3210219442b3b2434291b4302130321042b6b396b09464936492b062b9324391429140919031b4302130321042b6b396649391737163b2436492b062b9324391429140919031b4302130b0a6b3963296a6937693b293609391739063b932))).map Grid.toRows)
private def box5674_12_gram90_run0 : Option (Grid 12) := box5674_12_gram90_run0Rows.map Grid.ofRows
private theorem box5674_12_gram90_run0_eq : (box5674_12_gram88_right.bind (run row5674Orientation.signs 8 0x3210219442b3b2434291b4302130321042b6b396b09464936492b062b9324391429140919031b4302130321042b6b396649391737163b2436492b062b9324391429140919031b4302130b0a6b3963296a6937693b293609391739063b932)) = box5674_12_gram90_run0 := by decide +kernel

private def box5674_12_gram90_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram90_run0.bind (run row5674Orientation.signs 8 0x3210219442b3b2434291b4302130321042b6b396b09464936492b062b9324391429140919031b4302130321042b6b396649391737163b2436492b062b9324391429140919031b4302130b0a6b396))).map Grid.toRows)
private def box5674_12_gram90_run8 : Option (Grid 12) := box5674_12_gram90_run8Rows.map Grid.ofRows
private theorem box5674_12_gram90_run8_eq : (box5674_12_gram90_run0.bind (run row5674Orientation.signs 8 0x3210219442b3b2434291b4302130321042b6b396b09464936492b062b9324391429140919031b4302130321042b6b396649391737163b2436492b062b9324391429140919031b4302130b0a6b396)) = box5674_12_gram90_run8 := by decide +kernel

private def box5674_12_gram90_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram90_run8.bind (run row5674Orientation.signs 8 0x3210219442b3b2434291b4302130321042b6b396b09464936492b062b9324391429140919031b4302130321042b6b396649391737163b2436492b062b932))).map Grid.toRows)
private def box5674_12_gram90_run16 : Option (Grid 12) := box5674_12_gram90_run16Rows.map Grid.ofRows
private theorem box5674_12_gram90_run16_eq : (box5674_12_gram90_run8.bind (run row5674Orientation.signs 8 0x3210219442b3b2434291b4302130321042b6b396b09464936492b062b9324391429140919031b4302130321042b6b396649391737163b2436492b062b932)) = box5674_12_gram90_run16 := by decide +kernel

private def box5674_12_gram90_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram90_run16.bind (run row5674Orientation.signs 8 0x3210219442b3b2434291b4302130321042b6b396b09464936492b062b9324391429140919031b4302130321042b6))).map Grid.toRows)
private def box5674_12_gram90_run24 : Option (Grid 12) := box5674_12_gram90_run24Rows.map Grid.ofRows
private theorem box5674_12_gram90_run24_eq : (box5674_12_gram90_run16.bind (run row5674Orientation.signs 8 0x3210219442b3b2434291b4302130321042b6b396b09464936492b062b9324391429140919031b4302130321042b6)) = box5674_12_gram90_run24 := by decide +kernel

private def box5674_12_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram90_run24.bind (run row5674Orientation.signs 8 0x3210219442b3b2434291b4302130321042b6b396b09464936492b062b932))).map Grid.toRows)
private def box5674_12_gram90_run32 : Option (Grid 12) := box5674_12_gram90_run32Rows.map Grid.ofRows
private theorem box5674_12_gram90_run32_eq : (box5674_12_gram90_run24.bind (run row5674Orientation.signs 8 0x3210219442b3b2434291b4302130321042b6b396b09464936492b062b932)) = box5674_12_gram90_run32 := by decide +kernel

private def box5674_12_gram90_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram90_run32.bind (run row5674Orientation.signs 7 0x3210219442b3b2434291b4302130))).map Grid.toRows)
private def box5674_12_gram90_run40 : Option (Grid 12) := box5674_12_gram90_run40Rows.map Grid.ofRows
private theorem box5674_12_gram90_run40_eq : (box5674_12_gram90_run32.bind (run row5674Orientation.signs 7 0x3210219442b3b2434291b4302130)) = box5674_12_gram90_run40 := by decide +kernel

private theorem box5674_12_gram90_run : box5674_12_gram88_right.bind (run row5674Orientation.signs 47 0x3210219442b3b2434291b4302130321042b6b396b09464936492b062b9324391429140919031b4302130321042b6b396649391737163b2436492b062b9324391429140919031b4302130b0a6b3963296a6937693b293609391739063b932) = box5674_12_gram90_run40 :=
  run_from_eq row5674Orientation.signs 8 39 0x3210219442b3b2434291b4302130321042b6b396b09464936492b062b9324391429140919031b4302130321042b6b396649391737163b2436492b062b9324391429140919031b4302130b0a6b3963296a6937693b293609391739063b932 box5674_12_gram90_run0_eq (run_from_eq row5674Orientation.signs 8 31 0x3210219442b3b2434291b4302130321042b6b396b09464936492b062b9324391429140919031b4302130321042b6b396649391737163b2436492b062b9324391429140919031b4302130b0a6b396 box5674_12_gram90_run8_eq (run_from_eq row5674Orientation.signs 8 23 0x3210219442b3b2434291b4302130321042b6b396b09464936492b062b9324391429140919031b4302130321042b6b396649391737163b2436492b062b932 box5674_12_gram90_run16_eq (run_from_eq row5674Orientation.signs 8 15 0x3210219442b3b2434291b4302130321042b6b396b09464936492b062b9324391429140919031b4302130321042b6 box5674_12_gram90_run24_eq (run_from_eq row5674Orientation.signs 8 7 0x3210219442b3b2434291b4302130321042b6b396b09464936492b062b932 box5674_12_gram90_run32_eq (box5674_12_gram90_run40_eq)))))

def box5674_12_gram90 : Tree 12 := .close 47 0x3210219442b3b2434291b4302130321042b6b396b09464936492b062b9324391429140919031b4302130321042b6b396649391737163b2436492b062b9324391429140919031b4302130b0a6b3963296a6937693b293609391739063b932
private theorem box5674_12_gram90_checked : box5674_12_gram90.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram88_right = true :=
  Tree.checkToFrom_close_eq box5674_12_gram90_run (by decide +kernel)

def box5674_12_gram88 : Tree 12 := .split 10 0xa0977163a063439140919031a697a39776939173 3 9 (-143638821059269) box5674_12_gram89 box5674_12_gram90
private theorem box5674_12_gram88_checked : box5674_12_gram88.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram87_left = true :=
  Tree.checkToFrom_split_eq box5674_12_gram88_run box5674_12_gram88_left_eq box5674_12_gram88_right_eq box5674_12_gram89_checked box5674_12_gram90_checked

private def box5674_12_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram87_right.bind (run row5674Orientation.signs 7 0xb073439140919031b79676939173))).map Grid.toRows)
private def box5674_12_gram91_run0 : Option (Grid 12) := box5674_12_gram91_run0Rows.map Grid.ofRows
private theorem box5674_12_gram91_run0_eq : (box5674_12_gram87_right.bind (run row5674Orientation.signs 7 0xb073439140919031b79676939173)) = box5674_12_gram91_run0 := by decide +kernel

private theorem box5674_12_gram91_run : box5674_12_gram87_right.bind (run row5674Orientation.signs 7 0xb073439140919031b79676939173) = box5674_12_gram91_run0 :=
  box5674_12_gram91_run0_eq

private def box5674_12_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram91_run0 0 0 3 9 (-143638821059269) false).map Grid.toRows)
private def box5674_12_gram91_left : Option (Grid 12) := box5674_12_gram91_leftRows.map Grid.ofRows
private theorem box5674_12_gram91_left_eq : splitChild? row5674Orientation.signs box5674_12_gram91_run0 0 0 3 9 (-143638821059269) false = box5674_12_gram91_left := by decide +kernel

private def box5674_12_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram91_run0 0 0 3 9 (-143638821059269) true).map Grid.toRows)
private def box5674_12_gram91_right : Option (Grid 12) := box5674_12_gram91_rightRows.map Grid.ofRows
private theorem box5674_12_gram91_right_eq : splitChild? row5674Orientation.signs box5674_12_gram91_run0 0 0 3 9 (-143638821059269) true = box5674_12_gram91_right := by decide +kernel

private def box5674_12_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram91_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_12_gram92_run0 : Option (Grid 12) := box5674_12_gram92_run0Rows.map Grid.ofRows
private theorem box5674_12_gram92_run0_eq : (box5674_12_gram91_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_12_gram92_run0 := by decide +kernel

private theorem box5674_12_gram92_run : box5674_12_gram91_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_12_gram92_run0 :=
  box5674_12_gram92_run0_eq

def box5674_12_gram92 : Tree 12 := .close 1 0x9031
private theorem box5674_12_gram92_checked : box5674_12_gram92.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram91_left = true :=
  Tree.checkToFrom_close_eq box5674_12_gram92_run (by decide +kernel)

private def box5674_12_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram91_right.bind (run row5674Orientation.signs 8 0x321021b6b18481747490b4302130321074b8b796b396b0737163b062b932439140919031b4302130b796b39632967693b29391739063b932))).map Grid.toRows)
private def box5674_12_gram93_run0 : Option (Grid 12) := box5674_12_gram93_run0Rows.map Grid.ofRows
private theorem box5674_12_gram93_run0_eq : (box5674_12_gram91_right.bind (run row5674Orientation.signs 8 0x321021b6b18481747490b4302130321074b8b796b396b0737163b062b932439140919031b4302130b796b39632967693b29391739063b932)) = box5674_12_gram93_run0 := by decide +kernel

private def box5674_12_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram93_run0.bind (run row5674Orientation.signs 8 0x321021b6b18481747490b4302130321074b8b796b396b0737163b062b932439140919031b4302130))).map Grid.toRows)
private def box5674_12_gram93_run8 : Option (Grid 12) := box5674_12_gram93_run8Rows.map Grid.ofRows
private theorem box5674_12_gram93_run8_eq : (box5674_12_gram93_run0.bind (run row5674Orientation.signs 8 0x321021b6b18481747490b4302130321074b8b796b396b0737163b062b932439140919031b4302130)) = box5674_12_gram93_run8 := by decide +kernel

private def box5674_12_gram93_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram93_run8.bind (run row5674Orientation.signs 8 0x321021b6b18481747490b4302130321074b8b796b396b073))).map Grid.toRows)
private def box5674_12_gram93_run16 : Option (Grid 12) := box5674_12_gram93_run16Rows.map Grid.ofRows
private theorem box5674_12_gram93_run16_eq : (box5674_12_gram93_run8.bind (run row5674Orientation.signs 8 0x321021b6b18481747490b4302130321074b8b796b396b073)) = box5674_12_gram93_run16 := by decide +kernel

private def box5674_12_gram93_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram93_run16.bind (run row5674Orientation.signs 4 0x321021b6b1848174))).map Grid.toRows)
private def box5674_12_gram93_run24 : Option (Grid 12) := box5674_12_gram93_run24Rows.map Grid.ofRows
private theorem box5674_12_gram93_run24_eq : (box5674_12_gram93_run16.bind (run row5674Orientation.signs 4 0x321021b6b1848174)) = box5674_12_gram93_run24 := by decide +kernel

private theorem box5674_12_gram93_run : box5674_12_gram91_right.bind (run row5674Orientation.signs 28 0x321021b6b18481747490b4302130321074b8b796b396b0737163b062b932439140919031b4302130b796b39632967693b29391739063b932) = box5674_12_gram93_run24 :=
  run_from_eq row5674Orientation.signs 8 20 0x321021b6b18481747490b4302130321074b8b796b396b0737163b062b932439140919031b4302130b796b39632967693b29391739063b932 box5674_12_gram93_run0_eq (run_from_eq row5674Orientation.signs 8 12 0x321021b6b18481747490b4302130321074b8b796b396b0737163b062b932439140919031b4302130 box5674_12_gram93_run8_eq (run_from_eq row5674Orientation.signs 8 4 0x321021b6b18481747490b4302130321074b8b796b396b073 box5674_12_gram93_run16_eq (box5674_12_gram93_run24_eq)))

def box5674_12_gram93 : Tree 12 := .close 28 0x321021b6b18481747490b4302130321074b8b796b396b0737163b062b932439140919031b4302130b796b39632967693b29391739063b932
private theorem box5674_12_gram93_checked : box5674_12_gram93.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram91_right = true :=
  Tree.checkToFrom_close_eq box5674_12_gram93_run (by decide +kernel)

def box5674_12_gram91 : Tree 12 := .split 7 0xb073439140919031b79676939173 3 9 (-143638821059269) box5674_12_gram92 box5674_12_gram93
private theorem box5674_12_gram91_checked : box5674_12_gram91.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram87_right = true :=
  Tree.checkToFrom_split_eq box5674_12_gram91_run box5674_12_gram91_left_eq box5674_12_gram91_right_eq box5674_12_gram92_checked box5674_12_gram93_checked

def box5674_12_gram87 : Tree 12 := .split 15 0x32104290213032107163b062b93240919031213032967693b29391739063 7 9 (-94839057151027) box5674_12_gram88 box5674_12_gram91
private theorem box5674_12_gram87_checked : box5674_12_gram87.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram85_right = true :=
  Tree.checkToFrom_split_eq box5674_12_gram87_run box5674_12_gram87_left_eq box5674_12_gram87_right_eq box5674_12_gram88_checked box5674_12_gram91_checked

def box5674_12_gram85 : Tree 12 := .split 0 0x0 3 9 (-157737539748479) box5674_12_gram86 box5674_12_gram87
theorem box5674_12_gram85_checked : box5674_12_gram85.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram61_right = true :=
  Tree.checkToFrom_split_eq box5674_12_gram85_run box5674_12_gram85_left_eq box5674_12_gram85_right_eq box5674_12_gram86_checked box5674_12_gram87_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
