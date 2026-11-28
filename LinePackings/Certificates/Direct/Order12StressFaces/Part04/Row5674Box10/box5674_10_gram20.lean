module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box10.Bounds

/-! # Gram checks for row 5674 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5674_10_gram20_run : box5674_10_gram19_left.bind (run row5674Orientation.signs 0 0x0) = box5674_10_gram19_left :=
  run_from_zero row5674Orientation.signs 0 box5674_10_gram19_left

private def box5674_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram19_left 0 0 3 9 (-168393114622709) false).map Grid.toRows)
private def box5674_10_gram20_left : Option (Grid 12) := box5674_10_gram20_leftRows.map Grid.ofRows
private theorem box5674_10_gram20_left_eq : splitChild? row5674Orientation.signs box5674_10_gram19_left 0 0 3 9 (-168393114622709) false = box5674_10_gram20_left := by decide +kernel

private def box5674_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram19_left 0 0 3 9 (-168393114622709) true).map Grid.toRows)
private def box5674_10_gram20_right : Option (Grid 12) := box5674_10_gram20_rightRows.map Grid.ofRows
private theorem box5674_10_gram20_right_eq : splitChild? row5674Orientation.signs box5674_10_gram19_left 0 0 3 9 (-168393114622709) true = box5674_10_gram20_right := by decide +kernel

private def box5674_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram20_left.bind (run row5674Orientation.signs 8 0xb430b062b932b2436091987042309043804380414031439142919261429091737163403176934093906381434391))).map Grid.toRows)
private def box5674_10_gram21_run0 : Option (Grid 12) := box5674_10_gram21_run0Rows.map Grid.ofRows
private theorem box5674_10_gram21_run0_eq : (box5674_10_gram20_left.bind (run row5674Orientation.signs 8 0xb430b062b932b2436091987042309043804380414031439142919261429091737163403176934093906381434391)) = box5674_10_gram21_run0 := by decide +kernel

private def box5674_10_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram21_run0.bind (run row5674Orientation.signs 8 0xb430b062b932b24360919870423090438043804140314391429192614290))).map Grid.toRows)
private def box5674_10_gram21_run8 : Option (Grid 12) := box5674_10_gram21_run8Rows.map Grid.ofRows
private theorem box5674_10_gram21_run8_eq : (box5674_10_gram21_run0.bind (run row5674Orientation.signs 8 0xb430b062b932b24360919870423090438043804140314391429192614290)) = box5674_10_gram21_run8 := by decide +kernel

private def box5674_10_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram21_run8.bind (run row5674Orientation.signs 7 0xb430b062b932b243609198704230))).map Grid.toRows)
private def box5674_10_gram21_run16 : Option (Grid 12) := box5674_10_gram21_run16Rows.map Grid.ofRows
private theorem box5674_10_gram21_run16_eq : (box5674_10_gram21_run8.bind (run row5674Orientation.signs 7 0xb430b062b932b243609198704230)) = box5674_10_gram21_run16 := by decide +kernel

private theorem box5674_10_gram21_run : box5674_10_gram20_left.bind (run row5674Orientation.signs 23 0xb430b062b932b2436091987042309043804380414031439142919261429091737163403176934093906381434391) = box5674_10_gram21_run16 :=
  run_from_eq row5674Orientation.signs 8 15 0xb430b062b932b2436091987042309043804380414031439142919261429091737163403176934093906381434391 box5674_10_gram21_run0_eq (run_from_eq row5674Orientation.signs 8 7 0xb430b062b932b24360919870423090438043804140314391429192614290 box5674_10_gram21_run8_eq (box5674_10_gram21_run16_eq))

private def box5674_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram21_run16 0 0 7 9 (-139059443395828) false).map Grid.toRows)
private def box5674_10_gram21_left : Option (Grid 12) := box5674_10_gram21_leftRows.map Grid.ofRows
private theorem box5674_10_gram21_left_eq : splitChild? row5674Orientation.signs box5674_10_gram21_run16 0 0 7 9 (-139059443395828) false = box5674_10_gram21_left := by decide +kernel

private def box5674_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram21_run16 0 0 7 9 (-139059443395828) true).map Grid.toRows)
private def box5674_10_gram21_right : Option (Grid 12) := box5674_10_gram21_rightRows.map Grid.ofRows
private theorem box5674_10_gram21_right_eq : splitChild? row5674Orientation.signs box5674_10_gram21_run16 0 0 7 9 (-139059443395828) true = box5674_10_gram21_right := by decide +kernel

private def box5674_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram21_left.bind (run row5674Orientation.signs 8 0x6132326121306120321021b6b184b430b062b291b921b184b430b162b062b291b18481949870))).map Grid.toRows)
private def box5674_10_gram22_run0 : Option (Grid 12) := box5674_10_gram22_run0Rows.map Grid.ofRows
private theorem box5674_10_gram22_run0_eq : (box5674_10_gram21_left.bind (run row5674Orientation.signs 8 0x6132326121306120321021b6b184b430b062b291b921b184b430b162b062b291b18481949870)) = box5674_10_gram22_run0 := by decide +kernel

private def box5674_10_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram22_run0.bind (run row5674Orientation.signs 8 0x6132326121306120321021b6b184b430b062b291b921))).map Grid.toRows)
private def box5674_10_gram22_run8 : Option (Grid 12) := box5674_10_gram22_run8Rows.map Grid.ofRows
private theorem box5674_10_gram22_run8_eq : (box5674_10_gram22_run0.bind (run row5674Orientation.signs 8 0x6132326121306120321021b6b184b430b062b291b921)) = box5674_10_gram22_run8 := by decide +kernel

private def box5674_10_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram22_run8.bind (run row5674Orientation.signs 3 0x613232612130))).map Grid.toRows)
private def box5674_10_gram22_run16 : Option (Grid 12) := box5674_10_gram22_run16Rows.map Grid.ofRows
private theorem box5674_10_gram22_run16_eq : (box5674_10_gram22_run8.bind (run row5674Orientation.signs 3 0x613232612130)) = box5674_10_gram22_run16 := by decide +kernel

private theorem box5674_10_gram22_run : box5674_10_gram21_left.bind (run row5674Orientation.signs 19 0x6132326121306120321021b6b184b430b062b291b921b184b430b162b062b291b18481949870) = box5674_10_gram22_run16 :=
  run_from_eq row5674Orientation.signs 8 11 0x6132326121306120321021b6b184b430b062b291b921b184b430b162b062b291b18481949870 box5674_10_gram22_run0_eq (run_from_eq row5674Orientation.signs 8 3 0x6132326121306120321021b6b184b430b062b291b921 box5674_10_gram22_run8_eq (box5674_10_gram22_run16_eq))

def box5674_10_gram22 : Tree 12 := .close 19 0x6132326121306120321021b6b184b430b062b291b921b184b430b162b062b291b18481949870
private theorem box5674_10_gram22_checked : box5674_10_gram22.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram21_left = true :=
  Tree.checkToFrom_close_eq box5674_10_gram22_run (by decide +kernel)

private def box5674_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram21_right.bind (run row5674Orientation.signs 8 0xb184b1626132b2613261b430b1302130321081b921b6b396b184b062b291b091b961b921b430b184b162b062b291b921b430b184b162b062b291b43060978194b1849043b06240319870b4306097b24390438043b0624391429192618041609781949173))).map Grid.toRows)
private def box5674_10_gram23_run0 : Option (Grid 12) := box5674_10_gram23_run0Rows.map Grid.ofRows
private theorem box5674_10_gram23_run0_eq : (box5674_10_gram21_right.bind (run row5674Orientation.signs 8 0xb184b1626132b2613261b430b1302130321081b921b6b396b184b062b291b091b961b921b430b184b162b062b291b921b430b184b162b062b291b43060978194b1849043b06240319870b4306097b24390438043b0624391429192618041609781949173)) = box5674_10_gram23_run0 := by decide +kernel

private def box5674_10_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram23_run0.bind (run row5674Orientation.signs 8 0xb184b1626132b2613261b430b1302130321081b921b6b396b184b062b291b091b961b921b430b184b162b062b291b921b430b184b162b062b291b43060978194b1849043b06240319870b4306097b24390438043))).map Grid.toRows)
private def box5674_10_gram23_run8 : Option (Grid 12) := box5674_10_gram23_run8Rows.map Grid.ofRows
private theorem box5674_10_gram23_run8_eq : (box5674_10_gram23_run0.bind (run row5674Orientation.signs 8 0xb184b1626132b2613261b430b1302130321081b921b6b396b184b062b291b091b961b921b430b184b162b062b291b921b430b184b162b062b291b43060978194b1849043b06240319870b4306097b24390438043)) = box5674_10_gram23_run8 := by decide +kernel

private def box5674_10_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram23_run8.bind (run row5674Orientation.signs 8 0xb184b1626132b2613261b430b1302130321081b921b6b396b184b062b291b091b961b921b430b184b162b062b291b921b430b184b162b062b291b43060978194b1849043))).map Grid.toRows)
private def box5674_10_gram23_run16 : Option (Grid 12) := box5674_10_gram23_run16Rows.map Grid.ofRows
private theorem box5674_10_gram23_run16_eq : (box5674_10_gram23_run8.bind (run row5674Orientation.signs 8 0xb184b1626132b2613261b430b1302130321081b921b6b396b184b062b291b091b961b921b430b184b162b062b291b921b430b184b162b062b291b43060978194b1849043)) = box5674_10_gram23_run16 := by decide +kernel

private def box5674_10_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram23_run16.bind (run row5674Orientation.signs 8 0xb184b1626132b2613261b430b1302130321081b921b6b396b184b062b291b091b961b921b430b184b162b062b291b921b430b184))).map Grid.toRows)
private def box5674_10_gram23_run24 : Option (Grid 12) := box5674_10_gram23_run24Rows.map Grid.ofRows
private theorem box5674_10_gram23_run24_eq : (box5674_10_gram23_run16.bind (run row5674Orientation.signs 8 0xb184b1626132b2613261b430b1302130321081b921b6b396b184b062b291b091b961b921b430b184b162b062b291b921b430b184)) = box5674_10_gram23_run24 := by decide +kernel

private def box5674_10_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram23_run24.bind (run row5674Orientation.signs 8 0xb184b1626132b2613261b430b1302130321081b921b6b396b184b062b291b091b961b921))).map Grid.toRows)
private def box5674_10_gram23_run32 : Option (Grid 12) := box5674_10_gram23_run32Rows.map Grid.ofRows
private theorem box5674_10_gram23_run32_eq : (box5674_10_gram23_run24.bind (run row5674Orientation.signs 8 0xb184b1626132b2613261b430b1302130321081b921b6b396b184b062b291b091b961b921)) = box5674_10_gram23_run32 := by decide +kernel

private def box5674_10_gram23_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram23_run32.bind (run row5674Orientation.signs 8 0xb184b1626132b2613261b430b1302130321081b9))).map Grid.toRows)
private def box5674_10_gram23_run40 : Option (Grid 12) := box5674_10_gram23_run40Rows.map Grid.ofRows
private theorem box5674_10_gram23_run40_eq : (box5674_10_gram23_run32.bind (run row5674Orientation.signs 8 0xb184b1626132b2613261b430b1302130321081b9)) = box5674_10_gram23_run40 := by decide +kernel

private def box5674_10_gram23_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram23_run40.bind (run row5674Orientation.signs 2 0xb184b162))).map Grid.toRows)
private def box5674_10_gram23_run48 : Option (Grid 12) := box5674_10_gram23_run48Rows.map Grid.ofRows
private theorem box5674_10_gram23_run48_eq : (box5674_10_gram23_run40.bind (run row5674Orientation.signs 2 0xb184b162)) = box5674_10_gram23_run48 := by decide +kernel

private theorem box5674_10_gram23_run : box5674_10_gram21_right.bind (run row5674Orientation.signs 50 0xb184b1626132b2613261b430b1302130321081b921b6b396b184b062b291b091b961b921b430b184b162b062b291b921b430b184b162b062b291b43060978194b1849043b06240319870b4306097b24390438043b0624391429192618041609781949173) = box5674_10_gram23_run48 :=
  run_from_eq row5674Orientation.signs 8 42 0xb184b1626132b2613261b430b1302130321081b921b6b396b184b062b291b091b961b921b430b184b162b062b291b921b430b184b162b062b291b43060978194b1849043b06240319870b4306097b24390438043b0624391429192618041609781949173 box5674_10_gram23_run0_eq (run_from_eq row5674Orientation.signs 8 34 0xb184b1626132b2613261b430b1302130321081b921b6b396b184b062b291b091b961b921b430b184b162b062b291b921b430b184b162b062b291b43060978194b1849043b06240319870b4306097b24390438043 box5674_10_gram23_run8_eq (run_from_eq row5674Orientation.signs 8 26 0xb184b1626132b2613261b430b1302130321081b921b6b396b184b062b291b091b961b921b430b184b162b062b291b921b430b184b162b062b291b43060978194b1849043 box5674_10_gram23_run16_eq (run_from_eq row5674Orientation.signs 8 18 0xb184b1626132b2613261b430b1302130321081b921b6b396b184b062b291b091b961b921b430b184b162b062b291b921b430b184 box5674_10_gram23_run24_eq (run_from_eq row5674Orientation.signs 8 10 0xb184b1626132b2613261b430b1302130321081b921b6b396b184b062b291b091b961b921 box5674_10_gram23_run32_eq (run_from_eq row5674Orientation.signs 8 2 0xb184b1626132b2613261b430b1302130321081b9 box5674_10_gram23_run40_eq (box5674_10_gram23_run48_eq))))))

def box5674_10_gram23 : Tree 12 := .close 50 0xb184b1626132b2613261b430b1302130321081b921b6b396b184b062b291b091b961b921b430b184b162b062b291b921b430b184b162b062b291b43060978194b1849043b06240319870b4306097b24390438043b0624391429192618041609781949173
private theorem box5674_10_gram23_checked : box5674_10_gram23.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram21_right = true :=
  Tree.checkToFrom_close_eq box5674_10_gram23_run (by decide +kernel)

def box5674_10_gram21 : Tree 12 := .split 23 0xb430b062b932b2436091987042309043804380414031439142919261429091737163403176934093906381434391 7 9 (-139059443395828) box5674_10_gram22 box5674_10_gram23
private theorem box5674_10_gram21_checked : box5674_10_gram21.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram20_left = true :=
  Tree.checkToFrom_split_eq box5674_10_gram21_run box5674_10_gram21_left_eq box5674_10_gram21_right_eq box5674_10_gram22_checked box5674_10_gram23_checked

private def box5674_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram20_right.bind (run row5674Orientation.signs 5 0xb396b162b932b2939063))).map Grid.toRows)
private def box5674_10_gram24_run0 : Option (Grid 12) := box5674_10_gram24_run0Rows.map Grid.ofRows
private theorem box5674_10_gram24_run0_eq : (box5674_10_gram20_right.bind (run row5674Orientation.signs 5 0xb396b162b932b2939063)) = box5674_10_gram24_run0 := by decide +kernel

private theorem box5674_10_gram24_run : box5674_10_gram20_right.bind (run row5674Orientation.signs 5 0xb396b162b932b2939063) = box5674_10_gram24_run0 :=
  box5674_10_gram24_run0_eq

private def box5674_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram24_run0 0 0 7 9 (-139059443395828) false).map Grid.toRows)
private def box5674_10_gram24_left : Option (Grid 12) := box5674_10_gram24_leftRows.map Grid.ofRows
private theorem box5674_10_gram24_left_eq : splitChild? row5674Orientation.signs box5674_10_gram24_run0 0 0 7 9 (-139059443395828) false = box5674_10_gram24_left := by decide +kernel

private def box5674_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram24_run0 0 0 7 9 (-139059443395828) true).map Grid.toRows)
private def box5674_10_gram24_right : Option (Grid 12) := box5674_10_gram24_rightRows.map Grid.ofRows
private theorem box5674_10_gram24_right_eq : splitChild? row5674Orientation.signs box5674_10_gram24_run0 0 0 7 9 (-139059443395828) true = box5674_10_gram24_right := by decide +kernel

private def box5674_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram24_left.bind (run row5674Orientation.signs 4 0xa1b3a063a697a397))).map Grid.toRows)
private def box5674_10_gram25_run0 : Option (Grid 12) := box5674_10_gram25_run0Rows.map Grid.ofRows
private theorem box5674_10_gram25_run0_eq : (box5674_10_gram24_left.bind (run row5674Orientation.signs 4 0xa1b3a063a697a397)) = box5674_10_gram25_run0 := by decide +kernel

private theorem box5674_10_gram25_run : box5674_10_gram24_left.bind (run row5674Orientation.signs 4 0xa1b3a063a697a397) = box5674_10_gram25_run0 :=
  box5674_10_gram25_run0_eq

private def box5674_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram25_run0 0 0 1 9 (45260457447350) false).map Grid.toRows)
private def box5674_10_gram25_left : Option (Grid 12) := box5674_10_gram25_leftRows.map Grid.ofRows
private theorem box5674_10_gram25_left_eq : splitChild? row5674Orientation.signs box5674_10_gram25_run0 0 0 1 9 (45260457447350) false = box5674_10_gram25_left := by decide +kernel

private def box5674_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram25_run0 0 0 1 9 (45260457447350) true).map Grid.toRows)
private def box5674_10_gram25_right : Option (Grid 12) := box5674_10_gram25_rightRows.map Grid.ofRows
private theorem box5674_10_gram25_right_eq : splitChild? row5674Orientation.signs box5674_10_gram25_run0 0 0 1 9 (45260457447350) true = box5674_10_gram25_right := by decide +kernel

private def box5674_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram25_left.bind (run row5674Orientation.signs 8 0x95b8987080918041403181947194439192619870))).map Grid.toRows)
private def box5674_10_gram26_run0 : Option (Grid 12) := box5674_10_gram26_run0Rows.map Grid.ofRows
private theorem box5674_10_gram26_run0_eq : (box5674_10_gram25_left.bind (run row5674Orientation.signs 8 0x95b8987080918041403181947194439192619870)) = box5674_10_gram26_run0 := by decide +kernel

private def box5674_10_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram26_run0.bind (run row5674Orientation.signs 2 0x95b89870))).map Grid.toRows)
private def box5674_10_gram26_run8 : Option (Grid 12) := box5674_10_gram26_run8Rows.map Grid.ofRows
private theorem box5674_10_gram26_run8_eq : (box5674_10_gram26_run0.bind (run row5674Orientation.signs 2 0x95b89870)) = box5674_10_gram26_run8 := by decide +kernel

private theorem box5674_10_gram26_run : box5674_10_gram25_left.bind (run row5674Orientation.signs 10 0x95b8987080918041403181947194439192619870) = box5674_10_gram26_run8 :=
  run_from_eq row5674Orientation.signs 8 2 0x95b8987080918041403181947194439192619870 box5674_10_gram26_run0_eq (box5674_10_gram26_run8_eq)

private def box5674_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram26_run8 0 0 3 9 (-148663832876677) false).map Grid.toRows)
private def box5674_10_gram26_left : Option (Grid 12) := box5674_10_gram26_leftRows.map Grid.ofRows
private theorem box5674_10_gram26_left_eq : splitChild? row5674Orientation.signs box5674_10_gram26_run8 0 0 3 9 (-148663832876677) false = box5674_10_gram26_left := by decide +kernel

private def box5674_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram26_run8 0 0 3 9 (-148663832876677) true).map Grid.toRows)
private def box5674_10_gram26_right : Option (Grid 12) := box5674_10_gram26_rightRows.map Grid.ofRows
private theorem box5674_10_gram26_right_eq : splitChild? row5674Orientation.signs box5674_10_gram26_run8 0 0 3 9 (-148663832876677) true = box5674_10_gram26_right := by decide +kernel

private def box5674_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram26_left.bind (run row5674Orientation.signs 8 0xba32ba91b231b921321021b6b184b2a3ba93b932b291a2912190b4303210b0a6b396a295b184a1b3906395a2b162b062b932a1326032a291926132612190b4303210a097b0a6b396a176a2958194b2a3ba93a693b2637163a063906395a2b062b932a1326032a29140919261326140312190a697a397b396a176a295a6937693b293a19390634391))).map Grid.toRows)
private def box5674_10_gram27_run0 : Option (Grid 12) := box5674_10_gram27_run0Rows.map Grid.ofRows
private theorem box5674_10_gram27_run0_eq : (box5674_10_gram26_left.bind (run row5674Orientation.signs 8 0xba32ba91b231b921321021b6b184b2a3ba93b932b291a2912190b4303210b0a6b396a295b184a1b3906395a2b162b062b932a1326032a291926132612190b4303210a097b0a6b396a176a2958194b2a3ba93a693b2637163a063906395a2b062b932a1326032a29140919261326140312190a697a397b396a176a295a6937693b293a19390634391)) = box5674_10_gram27_run0 := by decide +kernel

private def box5674_10_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram27_run0.bind (run row5674Orientation.signs 8 0xba32ba91b231b921321021b6b184b2a3ba93b932b291a2912190b4303210b0a6b396a295b184a1b3906395a2b162b062b932a1326032a291926132612190b4303210a097b0a6b396a176a2958194b2a3ba93a693b2637163a063906395a2b062b932a1326032a29140919261326140312190a697a397b396))).map Grid.toRows)
private def box5674_10_gram27_run8 : Option (Grid 12) := box5674_10_gram27_run8Rows.map Grid.ofRows
private theorem box5674_10_gram27_run8_eq : (box5674_10_gram27_run0.bind (run row5674Orientation.signs 8 0xba32ba91b231b921321021b6b184b2a3ba93b932b291a2912190b4303210b0a6b396a295b184a1b3906395a2b162b062b932a1326032a291926132612190b4303210a097b0a6b396a176a2958194b2a3ba93a693b2637163a063906395a2b062b932a1326032a29140919261326140312190a697a397b396)) = box5674_10_gram27_run8 := by decide +kernel

private def box5674_10_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram27_run8.bind (run row5674Orientation.signs 8 0xba32ba91b231b921321021b6b184b2a3ba93b932b291a2912190b4303210b0a6b396a295b184a1b3906395a2b162b062b932a1326032a291926132612190b4303210a097b0a6b396a176a2958194b2a3ba93a693b2637163a063906395a2b062b932a1326032a291))).map Grid.toRows)
private def box5674_10_gram27_run16 : Option (Grid 12) := box5674_10_gram27_run16Rows.map Grid.ofRows
private theorem box5674_10_gram27_run16_eq : (box5674_10_gram27_run8.bind (run row5674Orientation.signs 8 0xba32ba91b231b921321021b6b184b2a3ba93b932b291a2912190b4303210b0a6b396a295b184a1b3906395a2b162b062b932a1326032a291926132612190b4303210a097b0a6b396a176a2958194b2a3ba93a693b2637163a063906395a2b062b932a1326032a291)) = box5674_10_gram27_run16 := by decide +kernel

private def box5674_10_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram27_run16.bind (run row5674Orientation.signs 8 0xba32ba91b231b921321021b6b184b2a3ba93b932b291a2912190b4303210b0a6b396a295b184a1b3906395a2b162b062b932a1326032a291926132612190b4303210a097b0a6b396a176a2958194b2a3ba93a693b2637163))).map Grid.toRows)
private def box5674_10_gram27_run24 : Option (Grid 12) := box5674_10_gram27_run24Rows.map Grid.ofRows
private theorem box5674_10_gram27_run24_eq : (box5674_10_gram27_run16.bind (run row5674Orientation.signs 8 0xba32ba91b231b921321021b6b184b2a3ba93b932b291a2912190b4303210b0a6b396a295b184a1b3906395a2b162b062b932a1326032a291926132612190b4303210a097b0a6b396a176a2958194b2a3ba93a693b2637163)) = box5674_10_gram27_run24 := by decide +kernel

private def box5674_10_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram27_run24.bind (run row5674Orientation.signs 8 0xba32ba91b231b921321021b6b184b2a3ba93b932b291a2912190b4303210b0a6b396a295b184a1b3906395a2b162b062b932a1326032a291926132612190b4303210a097b0a6b396))).map Grid.toRows)
private def box5674_10_gram27_run32 : Option (Grid 12) := box5674_10_gram27_run32Rows.map Grid.ofRows
private theorem box5674_10_gram27_run32_eq : (box5674_10_gram27_run24.bind (run row5674Orientation.signs 8 0xba32ba91b231b921321021b6b184b2a3ba93b932b291a2912190b4303210b0a6b396a295b184a1b3906395a2b162b062b932a1326032a291926132612190b4303210a097b0a6b396)) = box5674_10_gram27_run32 := by decide +kernel

private def box5674_10_gram27_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram27_run32.bind (run row5674Orientation.signs 8 0xba32ba91b231b921321021b6b184b2a3ba93b932b291a2912190b4303210b0a6b396a295b184a1b3906395a2b162b062b932a1326032a291))).map Grid.toRows)
private def box5674_10_gram27_run40 : Option (Grid 12) := box5674_10_gram27_run40Rows.map Grid.ofRows
private theorem box5674_10_gram27_run40_eq : (box5674_10_gram27_run32.bind (run row5674Orientation.signs 8 0xba32ba91b231b921321021b6b184b2a3ba93b932b291a2912190b4303210b0a6b396a295b184a1b3906395a2b162b062b932a1326032a291)) = box5674_10_gram27_run40 := by decide +kernel

private def box5674_10_gram27_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram27_run40.bind (run row5674Orientation.signs 8 0xba32ba91b231b921321021b6b184b2a3ba93b932b291a2912190b4303210b0a6b396a295b184a1b3))).map Grid.toRows)
private def box5674_10_gram27_run48 : Option (Grid 12) := box5674_10_gram27_run48Rows.map Grid.ofRows
private theorem box5674_10_gram27_run48_eq : (box5674_10_gram27_run40.bind (run row5674Orientation.signs 8 0xba32ba91b231b921321021b6b184b2a3ba93b932b291a2912190b4303210b0a6b396a295b184a1b3)) = box5674_10_gram27_run48 := by decide +kernel

private def box5674_10_gram27_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram27_run48.bind (run row5674Orientation.signs 8 0xba32ba91b231b921321021b6b184b2a3ba93b932b291a291))).map Grid.toRows)
private def box5674_10_gram27_run56 : Option (Grid 12) := box5674_10_gram27_run56Rows.map Grid.ofRows
private theorem box5674_10_gram27_run56_eq : (box5674_10_gram27_run48.bind (run row5674Orientation.signs 8 0xba32ba91b231b921321021b6b184b2a3ba93b932b291a291)) = box5674_10_gram27_run56 := by decide +kernel

private def box5674_10_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram27_run56.bind (run row5674Orientation.signs 4 0xba32ba91b231b921))).map Grid.toRows)
private def box5674_10_gram27_run64 : Option (Grid 12) := box5674_10_gram27_run64Rows.map Grid.ofRows
private theorem box5674_10_gram27_run64_eq : (box5674_10_gram27_run56.bind (run row5674Orientation.signs 4 0xba32ba91b231b921)) = box5674_10_gram27_run64 := by decide +kernel

private theorem box5674_10_gram27_run : box5674_10_gram26_left.bind (run row5674Orientation.signs 68 0xba32ba91b231b921321021b6b184b2a3ba93b932b291a2912190b4303210b0a6b396a295b184a1b3906395a2b162b062b932a1326032a291926132612190b4303210a097b0a6b396a176a2958194b2a3ba93a693b2637163a063906395a2b062b932a1326032a29140919261326140312190a697a397b396a176a295a6937693b293a19390634391) = box5674_10_gram27_run64 :=
  run_from_eq row5674Orientation.signs 8 60 0xba32ba91b231b921321021b6b184b2a3ba93b932b291a2912190b4303210b0a6b396a295b184a1b3906395a2b162b062b932a1326032a291926132612190b4303210a097b0a6b396a176a2958194b2a3ba93a693b2637163a063906395a2b062b932a1326032a29140919261326140312190a697a397b396a176a295a6937693b293a19390634391 box5674_10_gram27_run0_eq (run_from_eq row5674Orientation.signs 8 52 0xba32ba91b231b921321021b6b184b2a3ba93b932b291a2912190b4303210b0a6b396a295b184a1b3906395a2b162b062b932a1326032a291926132612190b4303210a097b0a6b396a176a2958194b2a3ba93a693b2637163a063906395a2b062b932a1326032a29140919261326140312190a697a397b396 box5674_10_gram27_run8_eq (run_from_eq row5674Orientation.signs 8 44 0xba32ba91b231b921321021b6b184b2a3ba93b932b291a2912190b4303210b0a6b396a295b184a1b3906395a2b162b062b932a1326032a291926132612190b4303210a097b0a6b396a176a2958194b2a3ba93a693b2637163a063906395a2b062b932a1326032a291 box5674_10_gram27_run16_eq (run_from_eq row5674Orientation.signs 8 36 0xba32ba91b231b921321021b6b184b2a3ba93b932b291a2912190b4303210b0a6b396a295b184a1b3906395a2b162b062b932a1326032a291926132612190b4303210a097b0a6b396a176a2958194b2a3ba93a693b2637163 box5674_10_gram27_run24_eq (run_from_eq row5674Orientation.signs 8 28 0xba32ba91b231b921321021b6b184b2a3ba93b932b291a2912190b4303210b0a6b396a295b184a1b3906395a2b162b062b932a1326032a291926132612190b4303210a097b0a6b396 box5674_10_gram27_run32_eq (run_from_eq row5674Orientation.signs 8 20 0xba32ba91b231b921321021b6b184b2a3ba93b932b291a2912190b4303210b0a6b396a295b184a1b3906395a2b162b062b932a1326032a291 box5674_10_gram27_run40_eq (run_from_eq row5674Orientation.signs 8 12 0xba32ba91b231b921321021b6b184b2a3ba93b932b291a2912190b4303210b0a6b396a295b184a1b3 box5674_10_gram27_run48_eq (run_from_eq row5674Orientation.signs 8 4 0xba32ba91b231b921321021b6b184b2a3ba93b932b291a291 box5674_10_gram27_run56_eq (box5674_10_gram27_run64_eq))))))))

def box5674_10_gram27 : Tree 12 := .close 68 0xba32ba91b231b921321021b6b184b2a3ba93b932b291a2912190b4303210b0a6b396a295b184a1b3906395a2b162b062b932a1326032a291926132612190b4303210a097b0a6b396a176a2958194b2a3ba93a693b2637163a063906395a2b062b932a1326032a29140919261326140312190a697a397b396a176a295a6937693b293a19390634391
private theorem box5674_10_gram27_checked : box5674_10_gram27.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram26_left = true :=
  Tree.checkToFrom_close_eq box5674_10_gram27_run (by decide +kernel)

private def box5674_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram26_right.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3b3a2ba32ba91b291b92195212130321051a9a295b18495b3a2b351b3b2a3ba93b162b932b432a13242913291926142902130431053a9a397b3963296a176a2958194a6937693b293a293a193b93240919031))).map Grid.toRows)
private def box5674_10_gram28_run0 : Option (Grid 12) := box5674_10_gram28_run0Rows.map Grid.ofRows
private theorem box5674_10_gram28_run0_eq : (box5674_10_gram26_right.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3b3a2ba32ba91b291b92195212130321051a9a295b18495b3a2b351b3b2a3ba93b162b932b432a13242913291926142902130431053a9a397b3963296a176a2958194a6937693b293a293a193b93240919031)) = box5674_10_gram28_run0 := by decide +kernel

private def box5674_10_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram28_run0.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3b3a2ba32ba91b291b92195212130321051a9a295b18495b3a2b351b3b2a3ba93b162b932b432a13242913291926142902130431053a9a397b3963296a176a2958194))).map Grid.toRows)
private def box5674_10_gram28_run8 : Option (Grid 12) := box5674_10_gram28_run8Rows.map Grid.ofRows
private theorem box5674_10_gram28_run8_eq : (box5674_10_gram28_run0.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3b3a2ba32ba91b291b92195212130321051a9a295b18495b3a2b351b3b2a3ba93b162b932b432a13242913291926142902130431053a9a397b3963296a176a2958194)) = box5674_10_gram28_run8 := by decide +kernel

private def box5674_10_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram28_run8.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3b3a2ba32ba91b291b92195212130321051a9a295b18495b3a2b351b3b2a3ba93b162b932b432a13242913291926142902130))).map Grid.toRows)
private def box5674_10_gram28_run16 : Option (Grid 12) := box5674_10_gram28_run16Rows.map Grid.ofRows
private theorem box5674_10_gram28_run16_eq : (box5674_10_gram28_run8.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3b3a2ba32ba91b291b92195212130321051a9a295b18495b3a2b351b3b2a3ba93b162b932b432a13242913291926142902130)) = box5674_10_gram28_run16 := by decide +kernel

private def box5674_10_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram28_run16.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3b3a2ba32ba91b291b92195212130321051a9a295b18495b3a2b351b3b2a3ba93b162))).map Grid.toRows)
private def box5674_10_gram28_run24 : Option (Grid 12) := box5674_10_gram28_run24Rows.map Grid.ofRows
private theorem box5674_10_gram28_run24_eq : (box5674_10_gram28_run16.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3b3a2ba32ba91b291b92195212130321051a9a295b18495b3a2b351b3b2a3ba93b162)) = box5674_10_gram28_run24 := by decide +kernel

private def box5674_10_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram28_run24.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3b3a2ba32ba91b291b92195212130321051a9))).map Grid.toRows)
private def box5674_10_gram28_run32 : Option (Grid 12) := box5674_10_gram28_run32Rows.map Grid.ofRows
private theorem box5674_10_gram28_run32_eq : (box5674_10_gram28_run24.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3b3a2ba32ba91b291b92195212130321051a9)) = box5674_10_gram28_run32 := by decide +kernel

private def box5674_10_gram28_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram28_run32.bind (run row5674Orientation.signs 4 0x92a5a2b3b2a3b3a2))).map Grid.toRows)
private def box5674_10_gram28_run40 : Option (Grid 12) := box5674_10_gram28_run40Rows.map Grid.ofRows
private theorem box5674_10_gram28_run40_eq : (box5674_10_gram28_run32.bind (run row5674Orientation.signs 4 0x92a5a2b3b2a3b3a2)) = box5674_10_gram28_run40 := by decide +kernel

private theorem box5674_10_gram28_run : box5674_10_gram26_right.bind (run row5674Orientation.signs 44 0x92a5a2b3b2a3b3a2ba32ba91b291b92195212130321051a9a295b18495b3a2b351b3b2a3ba93b162b932b432a13242913291926142902130431053a9a397b3963296a176a2958194a6937693b293a293a193b93240919031) = box5674_10_gram28_run40 :=
  run_from_eq row5674Orientation.signs 8 36 0x92a5a2b3b2a3b3a2ba32ba91b291b92195212130321051a9a295b18495b3a2b351b3b2a3ba93b162b932b432a13242913291926142902130431053a9a397b3963296a176a2958194a6937693b293a293a193b93240919031 box5674_10_gram28_run0_eq (run_from_eq row5674Orientation.signs 8 28 0x92a5a2b3b2a3b3a2ba32ba91b291b92195212130321051a9a295b18495b3a2b351b3b2a3ba93b162b932b432a13242913291926142902130431053a9a397b3963296a176a2958194 box5674_10_gram28_run8_eq (run_from_eq row5674Orientation.signs 8 20 0x92a5a2b3b2a3b3a2ba32ba91b291b92195212130321051a9a295b18495b3a2b351b3b2a3ba93b162b932b432a13242913291926142902130 box5674_10_gram28_run16_eq (run_from_eq row5674Orientation.signs 8 12 0x92a5a2b3b2a3b3a2ba32ba91b291b92195212130321051a9a295b18495b3a2b351b3b2a3ba93b162 box5674_10_gram28_run24_eq (run_from_eq row5674Orientation.signs 8 4 0x92a5a2b3b2a3b3a2ba32ba91b291b92195212130321051a9 box5674_10_gram28_run32_eq (box5674_10_gram28_run40_eq)))))

def box5674_10_gram28 : Tree 12 := .close 44 0x92a5a2b3b2a3b3a2ba32ba91b291b92195212130321051a9a295b18495b3a2b351b3b2a3ba93b162b932b432a13242913291926142902130431053a9a397b3963296a176a2958194a6937693b293a293a193b93240919031
private theorem box5674_10_gram28_checked : box5674_10_gram28.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram26_right = true :=
  Tree.checkToFrom_close_eq box5674_10_gram28_run (by decide +kernel)

def box5674_10_gram26 : Tree 12 := .split 10 0x95b8987080918041403181947194439192619870 3 9 (-148663832876677) box5674_10_gram27 box5674_10_gram28
private theorem box5674_10_gram26_checked : box5674_10_gram26.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram25_left = true :=
  Tree.checkToFrom_split_eq box5674_10_gram26_run box5674_10_gram26_left_eq box5674_10_gram26_right_eq box5674_10_gram27_checked box5674_10_gram28_checked

private def box5674_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram25_right.bind (run row5674Orientation.signs 7 0xa29595b898708041403180434391))).map Grid.toRows)
private def box5674_10_gram29_run0 : Option (Grid 12) := box5674_10_gram29_run0Rows.map Grid.ofRows
private theorem box5674_10_gram29_run0_eq : (box5674_10_gram25_right.bind (run row5674Orientation.signs 7 0xa29595b898708041403180434391)) = box5674_10_gram29_run0 := by decide +kernel

private theorem box5674_10_gram29_run : box5674_10_gram25_right.bind (run row5674Orientation.signs 7 0xa29595b898708041403180434391) = box5674_10_gram29_run0 :=
  box5674_10_gram29_run0_eq

private def box5674_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram29_run0 0 0 3 9 (-148663832876677) false).map Grid.toRows)
private def box5674_10_gram29_left : Option (Grid 12) := box5674_10_gram29_leftRows.map Grid.ofRows
private theorem box5674_10_gram29_left_eq : splitChild? row5674Orientation.signs box5674_10_gram29_run0 0 0 3 9 (-148663832876677) false = box5674_10_gram29_left := by decide +kernel

private def box5674_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram29_run0 0 0 3 9 (-148663832876677) true).map Grid.toRows)
private def box5674_10_gram29_right : Option (Grid 12) := box5674_10_gram29_rightRows.map Grid.ofRows
private theorem box5674_10_gram29_right_eq : splitChild? row5674Orientation.signs box5674_10_gram29_run0 0 0 3 9 (-148663832876677) true = box5674_10_gram29_right := by decide +kernel

private def box5674_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram29_left.bind (run row5674Orientation.signs 8 0xba32ba91b2613261b9212130321021b6a295b18495a2b291a291b430b396a2958194b184a1b395a2b162b062b932b291a2919870b430b0a6b396a295b184a1b395a2b162b9326032a2918041b4303210b0a6b396a176a2958194b2a3ba93a6937163b24395a2b062b9326032a291429140913261429021909870a397a097b3967693b293a19390638043b932439140919031))).map Grid.toRows)
private def box5674_10_gram30_run0 : Option (Grid 12) := box5674_10_gram30_run0Rows.map Grid.ofRows
private theorem box5674_10_gram30_run0_eq : (box5674_10_gram29_left.bind (run row5674Orientation.signs 8 0xba32ba91b2613261b9212130321021b6a295b18495a2b291a291b430b396a2958194b184a1b395a2b162b062b932b291a2919870b430b0a6b396a295b184a1b395a2b162b9326032a2918041b4303210b0a6b396a176a2958194b2a3ba93a6937163b24395a2b062b9326032a291429140913261429021909870a397a097b3967693b293a19390638043b932439140919031)) = box5674_10_gram30_run0 := by decide +kernel

private def box5674_10_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram30_run0.bind (run row5674Orientation.signs 8 0xba32ba91b2613261b9212130321021b6a295b18495a2b291a291b430b396a2958194b184a1b395a2b162b062b932b291a2919870b430b0a6b396a295b184a1b395a2b162b9326032a2918041b4303210b0a6b396a176a2958194b2a3ba93a6937163b24395a2b062b9326032a291429140913261429021909870a397a097b3967693))).map Grid.toRows)
private def box5674_10_gram30_run8 : Option (Grid 12) := box5674_10_gram30_run8Rows.map Grid.ofRows
private theorem box5674_10_gram30_run8_eq : (box5674_10_gram30_run0.bind (run row5674Orientation.signs 8 0xba32ba91b2613261b9212130321021b6a295b18495a2b291a291b430b396a2958194b184a1b395a2b162b062b932b291a2919870b430b0a6b396a295b184a1b395a2b162b9326032a2918041b4303210b0a6b396a176a2958194b2a3ba93a6937163b24395a2b062b9326032a291429140913261429021909870a397a097b3967693)) = box5674_10_gram30_run8 := by decide +kernel

private def box5674_10_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram30_run8.bind (run row5674Orientation.signs 8 0xba32ba91b2613261b9212130321021b6a295b18495a2b291a291b430b396a2958194b184a1b395a2b162b062b932b291a2919870b430b0a6b396a295b184a1b395a2b162b9326032a2918041b4303210b0a6b396a176a2958194b2a3ba93a6937163b24395a2b062b9326032a29142914091))).map Grid.toRows)
private def box5674_10_gram30_run16 : Option (Grid 12) := box5674_10_gram30_run16Rows.map Grid.ofRows
private theorem box5674_10_gram30_run16_eq : (box5674_10_gram30_run8.bind (run row5674Orientation.signs 8 0xba32ba91b2613261b9212130321021b6a295b18495a2b291a291b430b396a2958194b184a1b395a2b162b062b932b291a2919870b430b0a6b396a295b184a1b395a2b162b9326032a2918041b4303210b0a6b396a176a2958194b2a3ba93a6937163b24395a2b062b9326032a29142914091)) = box5674_10_gram30_run16 := by decide +kernel

private def box5674_10_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram30_run16.bind (run row5674Orientation.signs 8 0xba32ba91b2613261b9212130321021b6a295b18495a2b291a291b430b396a2958194b184a1b395a2b162b062b932b291a2919870b430b0a6b396a295b184a1b395a2b162b9326032a2918041b4303210b0a6b396a176a2958194b2a3ba93a6937163))).map Grid.toRows)
private def box5674_10_gram30_run24 : Option (Grid 12) := box5674_10_gram30_run24Rows.map Grid.ofRows
private theorem box5674_10_gram30_run24_eq : (box5674_10_gram30_run16.bind (run row5674Orientation.signs 8 0xba32ba91b2613261b9212130321021b6a295b18495a2b291a291b430b396a2958194b184a1b395a2b162b062b932b291a2919870b430b0a6b396a295b184a1b395a2b162b9326032a2918041b4303210b0a6b396a176a2958194b2a3ba93a6937163)) = box5674_10_gram30_run24 := by decide +kernel

private def box5674_10_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram30_run24.bind (run row5674Orientation.signs 8 0xba32ba91b2613261b9212130321021b6a295b18495a2b291a291b430b396a2958194b184a1b395a2b162b062b932b291a2919870b430b0a6b396a295b184a1b395a2b162b9326032a2918041b4303210b0a6))).map Grid.toRows)
private def box5674_10_gram30_run32 : Option (Grid 12) := box5674_10_gram30_run32Rows.map Grid.ofRows
private theorem box5674_10_gram30_run32_eq : (box5674_10_gram30_run24.bind (run row5674Orientation.signs 8 0xba32ba91b2613261b9212130321021b6a295b18495a2b291a291b430b396a2958194b184a1b395a2b162b062b932b291a2919870b430b0a6b396a295b184a1b395a2b162b9326032a2918041b4303210b0a6)) = box5674_10_gram30_run32 := by decide +kernel

private def box5674_10_gram30_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram30_run32.bind (run row5674Orientation.signs 8 0xba32ba91b2613261b9212130321021b6a295b18495a2b291a291b430b396a2958194b184a1b395a2b162b062b932b291a2919870b430b0a6b396a295b184a1b395a2))).map Grid.toRows)
private def box5674_10_gram30_run40 : Option (Grid 12) := box5674_10_gram30_run40Rows.map Grid.ofRows
private theorem box5674_10_gram30_run40_eq : (box5674_10_gram30_run32.bind (run row5674Orientation.signs 8 0xba32ba91b2613261b9212130321021b6a295b18495a2b291a291b430b396a2958194b184a1b395a2b162b062b932b291a2919870b430b0a6b396a295b184a1b395a2)) = box5674_10_gram30_run40 := by decide +kernel

private def box5674_10_gram30_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram30_run40.bind (run row5674Orientation.signs 8 0xba32ba91b2613261b9212130321021b6a295b18495a2b291a291b430b396a2958194b184a1b395a2b162b062b932b291a291))).map Grid.toRows)
private def box5674_10_gram30_run48 : Option (Grid 12) := box5674_10_gram30_run48Rows.map Grid.ofRows
private theorem box5674_10_gram30_run48_eq : (box5674_10_gram30_run40.bind (run row5674Orientation.signs 8 0xba32ba91b2613261b9212130321021b6a295b18495a2b291a291b430b396a2958194b184a1b395a2b162b062b932b291a291)) = box5674_10_gram30_run48 := by decide +kernel

private def box5674_10_gram30_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram30_run48.bind (run row5674Orientation.signs 8 0xba32ba91b2613261b9212130321021b6a295b18495a2b291a291b430b396a2958194))).map Grid.toRows)
private def box5674_10_gram30_run56 : Option (Grid 12) := box5674_10_gram30_run56Rows.map Grid.ofRows
private theorem box5674_10_gram30_run56_eq : (box5674_10_gram30_run48.bind (run row5674Orientation.signs 8 0xba32ba91b2613261b9212130321021b6a295b18495a2b291a291b430b396a2958194)) = box5674_10_gram30_run56 := by decide +kernel

private def box5674_10_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram30_run56.bind (run row5674Orientation.signs 8 0xba32ba91b2613261b9212130321021b6a295))).map Grid.toRows)
private def box5674_10_gram30_run64 : Option (Grid 12) := box5674_10_gram30_run64Rows.map Grid.ofRows
private theorem box5674_10_gram30_run64_eq : (box5674_10_gram30_run56.bind (run row5674Orientation.signs 8 0xba32ba91b2613261b9212130321021b6a295)) = box5674_10_gram30_run64 := by decide +kernel

private def box5674_10_gram30_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram30_run64.bind (run row5674Orientation.signs 1 0xba32))).map Grid.toRows)
private def box5674_10_gram30_run72 : Option (Grid 12) := box5674_10_gram30_run72Rows.map Grid.ofRows
private theorem box5674_10_gram30_run72_eq : (box5674_10_gram30_run64.bind (run row5674Orientation.signs 1 0xba32)) = box5674_10_gram30_run72 := by decide +kernel

private theorem box5674_10_gram30_run : box5674_10_gram29_left.bind (run row5674Orientation.signs 73 0xba32ba91b2613261b9212130321021b6a295b18495a2b291a291b430b396a2958194b184a1b395a2b162b062b932b291a2919870b430b0a6b396a295b184a1b395a2b162b9326032a2918041b4303210b0a6b396a176a2958194b2a3ba93a6937163b24395a2b062b9326032a291429140913261429021909870a397a097b3967693b293a19390638043b932439140919031) = box5674_10_gram30_run72 :=
  run_from_eq row5674Orientation.signs 8 65 0xba32ba91b2613261b9212130321021b6a295b18495a2b291a291b430b396a2958194b184a1b395a2b162b062b932b291a2919870b430b0a6b396a295b184a1b395a2b162b9326032a2918041b4303210b0a6b396a176a2958194b2a3ba93a6937163b24395a2b062b9326032a291429140913261429021909870a397a097b3967693b293a19390638043b932439140919031 box5674_10_gram30_run0_eq (run_from_eq row5674Orientation.signs 8 57 0xba32ba91b2613261b9212130321021b6a295b18495a2b291a291b430b396a2958194b184a1b395a2b162b062b932b291a2919870b430b0a6b396a295b184a1b395a2b162b9326032a2918041b4303210b0a6b396a176a2958194b2a3ba93a6937163b24395a2b062b9326032a291429140913261429021909870a397a097b3967693 box5674_10_gram30_run8_eq (run_from_eq row5674Orientation.signs 8 49 0xba32ba91b2613261b9212130321021b6a295b18495a2b291a291b430b396a2958194b184a1b395a2b162b062b932b291a2919870b430b0a6b396a295b184a1b395a2b162b9326032a2918041b4303210b0a6b396a176a2958194b2a3ba93a6937163b24395a2b062b9326032a29142914091 box5674_10_gram30_run16_eq (run_from_eq row5674Orientation.signs 8 41 0xba32ba91b2613261b9212130321021b6a295b18495a2b291a291b430b396a2958194b184a1b395a2b162b062b932b291a2919870b430b0a6b396a295b184a1b395a2b162b9326032a2918041b4303210b0a6b396a176a2958194b2a3ba93a6937163 box5674_10_gram30_run24_eq (run_from_eq row5674Orientation.signs 8 33 0xba32ba91b2613261b9212130321021b6a295b18495a2b291a291b430b396a2958194b184a1b395a2b162b062b932b291a2919870b430b0a6b396a295b184a1b395a2b162b9326032a2918041b4303210b0a6 box5674_10_gram30_run32_eq (run_from_eq row5674Orientation.signs 8 25 0xba32ba91b2613261b9212130321021b6a295b18495a2b291a291b430b396a2958194b184a1b395a2b162b062b932b291a2919870b430b0a6b396a295b184a1b395a2 box5674_10_gram30_run40_eq (run_from_eq row5674Orientation.signs 8 17 0xba32ba91b2613261b9212130321021b6a295b18495a2b291a291b430b396a2958194b184a1b395a2b162b062b932b291a291 box5674_10_gram30_run48_eq (run_from_eq row5674Orientation.signs 8 9 0xba32ba91b2613261b9212130321021b6a295b18495a2b291a291b430b396a2958194 box5674_10_gram30_run56_eq (run_from_eq row5674Orientation.signs 8 1 0xba32ba91b2613261b9212130321021b6a295 box5674_10_gram30_run64_eq (box5674_10_gram30_run72_eq)))))))))

def box5674_10_gram30 : Tree 12 := .close 73 0xba32ba91b2613261b9212130321021b6a295b18495a2b291a291b430b396a2958194b184a1b395a2b162b062b932b291a2919870b430b0a6b396a295b184a1b395a2b162b9326032a2918041b4303210b0a6b396a176a2958194b2a3ba93a6937163b24395a2b062b9326032a291429140913261429021909870a397a097b3967693b293a19390638043b932439140919031
private theorem box5674_10_gram30_checked : box5674_10_gram30.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram29_left = true :=
  Tree.checkToFrom_close_eq box5674_10_gram30_run (by decide +kernel)

private def box5674_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram29_right.bind (run row5674Orientation.signs 8 0x32a992a5a295a2b3b2a395a2b3a2ba3292a5a295a2b3b2a395a2b3a2ba523210a295a2b3b2a3ba9395a2b93221303210b396a29595b3a2b3b2a3ba93b932213053a9a397b3963296b293a293b932))).map Grid.toRows)
private def box5674_10_gram31_run0 : Option (Grid 12) := box5674_10_gram31_run0Rows.map Grid.ofRows
private theorem box5674_10_gram31_run0_eq : (box5674_10_gram29_right.bind (run row5674Orientation.signs 8 0x32a992a5a295a2b3b2a395a2b3a2ba3292a5a295a2b3b2a395a2b3a2ba523210a295a2b3b2a3ba9395a2b93221303210b396a29595b3a2b3b2a3ba93b932213053a9a397b3963296b293a293b932)) = box5674_10_gram31_run0 := by decide +kernel

private def box5674_10_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram31_run0.bind (run row5674Orientation.signs 8 0x32a992a5a295a2b3b2a395a2b3a2ba3292a5a295a2b3b2a395a2b3a2ba523210a295a2b3b2a3ba9395a2b93221303210b396a29595b3a2b3b2a3ba93b932))).map Grid.toRows)
private def box5674_10_gram31_run8 : Option (Grid 12) := box5674_10_gram31_run8Rows.map Grid.ofRows
private theorem box5674_10_gram31_run8_eq : (box5674_10_gram31_run0.bind (run row5674Orientation.signs 8 0x32a992a5a295a2b3b2a395a2b3a2ba3292a5a295a2b3b2a395a2b3a2ba523210a295a2b3b2a3ba9395a2b93221303210b396a29595b3a2b3b2a3ba93b932)) = box5674_10_gram31_run8 := by decide +kernel

private def box5674_10_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram31_run8.bind (run row5674Orientation.signs 8 0x32a992a5a295a2b3b2a395a2b3a2ba3292a5a295a2b3b2a395a2b3a2ba523210a295a2b3b2a3ba9395a2b9322130))).map Grid.toRows)
private def box5674_10_gram31_run16 : Option (Grid 12) := box5674_10_gram31_run16Rows.map Grid.ofRows
private theorem box5674_10_gram31_run16_eq : (box5674_10_gram31_run8.bind (run row5674Orientation.signs 8 0x32a992a5a295a2b3b2a395a2b3a2ba3292a5a295a2b3b2a395a2b3a2ba523210a295a2b3b2a3ba9395a2b9322130)) = box5674_10_gram31_run16 := by decide +kernel

private def box5674_10_gram31_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram31_run16.bind (run row5674Orientation.signs 8 0x32a992a5a295a2b3b2a395a2b3a2ba3292a5a295a2b3b2a395a2b3a2ba52))).map Grid.toRows)
private def box5674_10_gram31_run24 : Option (Grid 12) := box5674_10_gram31_run24Rows.map Grid.ofRows
private theorem box5674_10_gram31_run24_eq : (box5674_10_gram31_run16.bind (run row5674Orientation.signs 8 0x32a992a5a295a2b3b2a395a2b3a2ba3292a5a295a2b3b2a395a2b3a2ba52)) = box5674_10_gram31_run24 := by decide +kernel

private def box5674_10_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram31_run24.bind (run row5674Orientation.signs 7 0x32a992a5a295a2b3b2a395a2b3a2))).map Grid.toRows)
private def box5674_10_gram31_run32 : Option (Grid 12) := box5674_10_gram31_run32Rows.map Grid.ofRows
private theorem box5674_10_gram31_run32_eq : (box5674_10_gram31_run24.bind (run row5674Orientation.signs 7 0x32a992a5a295a2b3b2a395a2b3a2)) = box5674_10_gram31_run32 := by decide +kernel

private theorem box5674_10_gram31_run : box5674_10_gram29_right.bind (run row5674Orientation.signs 39 0x32a992a5a295a2b3b2a395a2b3a2ba3292a5a295a2b3b2a395a2b3a2ba523210a295a2b3b2a3ba9395a2b93221303210b396a29595b3a2b3b2a3ba93b932213053a9a397b3963296b293a293b932) = box5674_10_gram31_run32 :=
  run_from_eq row5674Orientation.signs 8 31 0x32a992a5a295a2b3b2a395a2b3a2ba3292a5a295a2b3b2a395a2b3a2ba523210a295a2b3b2a3ba9395a2b93221303210b396a29595b3a2b3b2a3ba93b932213053a9a397b3963296b293a293b932 box5674_10_gram31_run0_eq (run_from_eq row5674Orientation.signs 8 23 0x32a992a5a295a2b3b2a395a2b3a2ba3292a5a295a2b3b2a395a2b3a2ba523210a295a2b3b2a3ba9395a2b93221303210b396a29595b3a2b3b2a3ba93b932 box5674_10_gram31_run8_eq (run_from_eq row5674Orientation.signs 8 15 0x32a992a5a295a2b3b2a395a2b3a2ba3292a5a295a2b3b2a395a2b3a2ba523210a295a2b3b2a3ba9395a2b9322130 box5674_10_gram31_run16_eq (run_from_eq row5674Orientation.signs 8 7 0x32a992a5a295a2b3b2a395a2b3a2ba3292a5a295a2b3b2a395a2b3a2ba52 box5674_10_gram31_run24_eq (box5674_10_gram31_run32_eq))))

def box5674_10_gram31 : Tree 12 := .close 39 0x32a992a5a295a2b3b2a395a2b3a2ba3292a5a295a2b3b2a395a2b3a2ba523210a295a2b3b2a3ba9395a2b93221303210b396a29595b3a2b3b2a3ba93b932213053a9a397b3963296b293a293b932
private theorem box5674_10_gram31_checked : box5674_10_gram31.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram29_right = true :=
  Tree.checkToFrom_close_eq box5674_10_gram31_run (by decide +kernel)

def box5674_10_gram29 : Tree 12 := .split 7 0xa29595b898708041403180434391 3 9 (-148663832876677) box5674_10_gram30 box5674_10_gram31
private theorem box5674_10_gram29_checked : box5674_10_gram29.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram25_right = true :=
  Tree.checkToFrom_split_eq box5674_10_gram29_run box5674_10_gram29_left_eq box5674_10_gram29_right_eq box5674_10_gram30_checked box5674_10_gram31_checked

def box5674_10_gram25 : Tree 12 := .split 4 0xa1b3a063a697a397 1 9 (45260457447350) box5674_10_gram26 box5674_10_gram29
private theorem box5674_10_gram25_checked : box5674_10_gram25.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram24_left = true :=
  Tree.checkToFrom_split_eq box5674_10_gram25_run box5674_10_gram25_left_eq box5674_10_gram25_right_eq box5674_10_gram26_checked box5674_10_gram29_checked

private def box5674_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram24_right.bind (run row5674Orientation.signs 4 0xa063a697a3977693))).map Grid.toRows)
private def box5674_10_gram32_run0 : Option (Grid 12) := box5674_10_gram32_run0Rows.map Grid.ofRows
private theorem box5674_10_gram32_run0_eq : (box5674_10_gram24_right.bind (run row5674Orientation.signs 4 0xa063a697a3977693)) = box5674_10_gram32_run0 := by decide +kernel

private theorem box5674_10_gram32_run : box5674_10_gram24_right.bind (run row5674Orientation.signs 4 0xa063a697a3977693) = box5674_10_gram32_run0 :=
  box5674_10_gram32_run0_eq

private def box5674_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram32_run0 0 0 1 9 (45260457447350) false).map Grid.toRows)
private def box5674_10_gram32_left : Option (Grid 12) := box5674_10_gram32_leftRows.map Grid.ofRows
private theorem box5674_10_gram32_left_eq : splitChild? row5674Orientation.signs box5674_10_gram32_run0 0 0 1 9 (45260457447350) false = box5674_10_gram32_left := by decide +kernel

private def box5674_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram32_run0 0 0 1 9 (45260457447350) true).map Grid.toRows)
private def box5674_10_gram32_right : Option (Grid 12) := box5674_10_gram32_rightRows.map Grid.ofRows
private theorem box5674_10_gram32_right_eq : splitChild? row5674Orientation.signs box5674_10_gram32_run0 0 0 1 9 (45260457447350) true = box5674_10_gram32_right := by decide +kernel

private def box5674_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram32_left.bind (run row5674Orientation.signs 7 0x8041819440319870439140919261))).map Grid.toRows)
private def box5674_10_gram33_run0 : Option (Grid 12) := box5674_10_gram33_run0Rows.map Grid.ofRows
private theorem box5674_10_gram33_run0_eq : (box5674_10_gram32_left.bind (run row5674Orientation.signs 7 0x8041819440319870439140919261)) = box5674_10_gram33_run0 := by decide +kernel

private theorem box5674_10_gram33_run : box5674_10_gram32_left.bind (run row5674Orientation.signs 7 0x8041819440319870439140919261) = box5674_10_gram33_run0 :=
  box5674_10_gram33_run0_eq

private def box5674_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram33_run0 0 0 3 9 (-148663832876677) false).map Grid.toRows)
private def box5674_10_gram33_left : Option (Grid 12) := box5674_10_gram33_leftRows.map Grid.ofRows
private theorem box5674_10_gram33_left_eq : splitChild? row5674Orientation.signs box5674_10_gram33_run0 0 0 3 9 (-148663832876677) false = box5674_10_gram33_left := by decide +kernel

private def box5674_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram33_run0 0 0 3 9 (-148663832876677) true).map Grid.toRows)
private def box5674_10_gram33_right : Option (Grid 12) := box5674_10_gram33_rightRows.map Grid.ofRows
private theorem box5674_10_gram33_right_eq : splitChild? row5674Orientation.signs box5674_10_gram33_run0 0 0 3 9 (-148663832876677) true = box5674_10_gram33_right := by decide +kernel

private def box5674_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram33_left.bind (run row5674Orientation.signs 8 0x62b1b291b961b921b13021309210321021b6b396b184b062b291b031b921b430b3968194b184b162b062b9326032b2919261326121909870b4303210b0a6b396b1849063b062b932b432603242918091429021903210a0978194b2638043409192613261403121909870a697b3967693906380434391))).map Grid.toRows)
private def box5674_10_gram34_run0 : Option (Grid 12) := box5674_10_gram34_run0Rows.map Grid.ofRows
private theorem box5674_10_gram34_run0_eq : (box5674_10_gram33_left.bind (run row5674Orientation.signs 8 0x62b1b291b961b921b13021309210321021b6b396b184b062b291b031b921b430b3968194b184b162b062b9326032b2919261326121909870b4303210b0a6b396b1849063b062b932b432603242918091429021903210a0978194b2638043409192613261403121909870a697b3967693906380434391)) = box5674_10_gram34_run0 := by decide +kernel

private def box5674_10_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram34_run0.bind (run row5674Orientation.signs 8 0x62b1b291b961b921b13021309210321021b6b396b184b062b291b031b921b430b3968194b184b162b062b9326032b2919261326121909870b4303210b0a6b396b1849063b062b932b432603242918091429021903210a0978194b26380434091926132614031))).map Grid.toRows)
private def box5674_10_gram34_run8 : Option (Grid 12) := box5674_10_gram34_run8Rows.map Grid.ofRows
private theorem box5674_10_gram34_run8_eq : (box5674_10_gram34_run0.bind (run row5674Orientation.signs 8 0x62b1b291b961b921b13021309210321021b6b396b184b062b291b031b921b430b3968194b184b162b062b9326032b2919261326121909870b4303210b0a6b396b1849063b062b932b432603242918091429021903210a0978194b26380434091926132614031)) = box5674_10_gram34_run8 := by decide +kernel

private def box5674_10_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram34_run8.bind (run row5674Orientation.signs 8 0x62b1b291b961b921b13021309210321021b6b396b184b062b291b031b921b430b3968194b184b162b062b9326032b2919261326121909870b4303210b0a6b396b1849063b062b932b432603242918091429021903210))).map Grid.toRows)
private def box5674_10_gram34_run16 : Option (Grid 12) := box5674_10_gram34_run16Rows.map Grid.ofRows
private theorem box5674_10_gram34_run16_eq : (box5674_10_gram34_run8.bind (run row5674Orientation.signs 8 0x62b1b291b961b921b13021309210321021b6b396b184b062b291b031b921b430b3968194b184b162b062b9326032b2919261326121909870b4303210b0a6b396b1849063b062b932b432603242918091429021903210)) = box5674_10_gram34_run16 := by decide +kernel

private def box5674_10_gram34_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram34_run16.bind (run row5674Orientation.signs 8 0x62b1b291b961b921b13021309210321021b6b396b184b062b291b031b921b430b3968194b184b162b062b9326032b2919261326121909870b4303210b0a6b396b1849063b062))).map Grid.toRows)
private def box5674_10_gram34_run24 : Option (Grid 12) := box5674_10_gram34_run24Rows.map Grid.ofRows
private theorem box5674_10_gram34_run24_eq : (box5674_10_gram34_run16.bind (run row5674Orientation.signs 8 0x62b1b291b961b921b13021309210321021b6b396b184b062b291b031b921b430b3968194b184b162b062b9326032b2919261326121909870b4303210b0a6b396b1849063b062)) = box5674_10_gram34_run24 := by decide +kernel

private def box5674_10_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram34_run24.bind (run row5674Orientation.signs 8 0x62b1b291b961b921b13021309210321021b6b396b184b062b291b031b921b430b3968194b184b162b062b9326032b291926132612190))).map Grid.toRows)
private def box5674_10_gram34_run32 : Option (Grid 12) := box5674_10_gram34_run32Rows.map Grid.ofRows
private theorem box5674_10_gram34_run32_eq : (box5674_10_gram34_run24.bind (run row5674Orientation.signs 8 0x62b1b291b961b921b13021309210321021b6b396b184b062b291b031b921b430b3968194b184b162b062b9326032b291926132612190)) = box5674_10_gram34_run32 := by decide +kernel

private def box5674_10_gram34_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram34_run32.bind (run row5674Orientation.signs 8 0x62b1b291b961b921b13021309210321021b6b396b184b062b291b031b921b430b3968194b184))).map Grid.toRows)
private def box5674_10_gram34_run40 : Option (Grid 12) := box5674_10_gram34_run40Rows.map Grid.ofRows
private theorem box5674_10_gram34_run40_eq : (box5674_10_gram34_run32.bind (run row5674Orientation.signs 8 0x62b1b291b961b921b13021309210321021b6b396b184b062b291b031b921b430b3968194b184)) = box5674_10_gram34_run40 := by decide +kernel

private def box5674_10_gram34_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram34_run40.bind (run row5674Orientation.signs 8 0x62b1b291b961b921b13021309210321021b6b396b184))).map Grid.toRows)
private def box5674_10_gram34_run48 : Option (Grid 12) := box5674_10_gram34_run48Rows.map Grid.ofRows
private theorem box5674_10_gram34_run48_eq : (box5674_10_gram34_run40.bind (run row5674Orientation.signs 8 0x62b1b291b961b921b13021309210321021b6b396b184)) = box5674_10_gram34_run48 := by decide +kernel

private def box5674_10_gram34_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram34_run48.bind (run row5674Orientation.signs 3 0x62b1b291b961))).map Grid.toRows)
private def box5674_10_gram34_run56 : Option (Grid 12) := box5674_10_gram34_run56Rows.map Grid.ofRows
private theorem box5674_10_gram34_run56_eq : (box5674_10_gram34_run48.bind (run row5674Orientation.signs 3 0x62b1b291b961)) = box5674_10_gram34_run56 := by decide +kernel

private theorem box5674_10_gram34_run : box5674_10_gram33_left.bind (run row5674Orientation.signs 59 0x62b1b291b961b921b13021309210321021b6b396b184b062b291b031b921b430b3968194b184b162b062b9326032b2919261326121909870b4303210b0a6b396b1849063b062b932b432603242918091429021903210a0978194b2638043409192613261403121909870a697b3967693906380434391) = box5674_10_gram34_run56 :=
  run_from_eq row5674Orientation.signs 8 51 0x62b1b291b961b921b13021309210321021b6b396b184b062b291b031b921b430b3968194b184b162b062b9326032b2919261326121909870b4303210b0a6b396b1849063b062b932b432603242918091429021903210a0978194b2638043409192613261403121909870a697b3967693906380434391 box5674_10_gram34_run0_eq (run_from_eq row5674Orientation.signs 8 43 0x62b1b291b961b921b13021309210321021b6b396b184b062b291b031b921b430b3968194b184b162b062b9326032b2919261326121909870b4303210b0a6b396b1849063b062b932b432603242918091429021903210a0978194b26380434091926132614031 box5674_10_gram34_run8_eq (run_from_eq row5674Orientation.signs 8 35 0x62b1b291b961b921b13021309210321021b6b396b184b062b291b031b921b430b3968194b184b162b062b9326032b2919261326121909870b4303210b0a6b396b1849063b062b932b432603242918091429021903210 box5674_10_gram34_run16_eq (run_from_eq row5674Orientation.signs 8 27 0x62b1b291b961b921b13021309210321021b6b396b184b062b291b031b921b430b3968194b184b162b062b9326032b2919261326121909870b4303210b0a6b396b1849063b062 box5674_10_gram34_run24_eq (run_from_eq row5674Orientation.signs 8 19 0x62b1b291b961b921b13021309210321021b6b396b184b062b291b031b921b430b3968194b184b162b062b9326032b291926132612190 box5674_10_gram34_run32_eq (run_from_eq row5674Orientation.signs 8 11 0x62b1b291b961b921b13021309210321021b6b396b184b062b291b031b921b430b3968194b184 box5674_10_gram34_run40_eq (run_from_eq row5674Orientation.signs 8 3 0x62b1b291b961b921b13021309210321021b6b396b184 box5674_10_gram34_run48_eq (box5674_10_gram34_run56_eq)))))))

def box5674_10_gram34 : Tree 12 := .close 59 0x62b1b291b961b921b13021309210321021b6b396b184b062b291b031b921b430b3968194b184b162b062b9326032b2919261326121909870b4303210b0a6b396b1849063b062b932b432603242918091429021903210a0978194b2638043409192613261403121909870a697b3967693906380434391
private theorem box5674_10_gram34_checked : box5674_10_gram34.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram33_left = true :=
  Tree.checkToFrom_close_eq box5674_10_gram34_run (by decide +kernel)

private def box5674_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram33_right.bind (run row5674Orientation.signs 8 0x321021b6b184b432b291429132914230213043103210b3968194b184b932b432429132919261403142909870213043103296b29340919031))).map Grid.toRows)
private def box5674_10_gram35_run0 : Option (Grid 12) := box5674_10_gram35_run0Rows.map Grid.ofRows
private theorem box5674_10_gram35_run0_eq : (box5674_10_gram33_right.bind (run row5674Orientation.signs 8 0x321021b6b184b432b291429132914230213043103210b3968194b184b932b432429132919261403142909870213043103296b29340919031)) = box5674_10_gram35_run0 := by decide +kernel

private def box5674_10_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram35_run0.bind (run row5674Orientation.signs 8 0x321021b6b184b432b291429132914230213043103210b3968194b184b932b4324291329192614031))).map Grid.toRows)
private def box5674_10_gram35_run8 : Option (Grid 12) := box5674_10_gram35_run8Rows.map Grid.ofRows
private theorem box5674_10_gram35_run8_eq : (box5674_10_gram35_run0.bind (run row5674Orientation.signs 8 0x321021b6b184b432b291429132914230213043103210b3968194b184b932b4324291329192614031)) = box5674_10_gram35_run8 := by decide +kernel

private def box5674_10_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram35_run8.bind (run row5674Orientation.signs 8 0x321021b6b184b432b291429132914230213043103210b396))).map Grid.toRows)
private def box5674_10_gram35_run16 : Option (Grid 12) := box5674_10_gram35_run16Rows.map Grid.ofRows
private theorem box5674_10_gram35_run16_eq : (box5674_10_gram35_run8.bind (run row5674Orientation.signs 8 0x321021b6b184b432b291429132914230213043103210b396)) = box5674_10_gram35_run16 := by decide +kernel

private def box5674_10_gram35_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram35_run16.bind (run row5674Orientation.signs 4 0x321021b6b184b432))).map Grid.toRows)
private def box5674_10_gram35_run24 : Option (Grid 12) := box5674_10_gram35_run24Rows.map Grid.ofRows
private theorem box5674_10_gram35_run24_eq : (box5674_10_gram35_run16.bind (run row5674Orientation.signs 4 0x321021b6b184b432)) = box5674_10_gram35_run24 := by decide +kernel

private theorem box5674_10_gram35_run : box5674_10_gram33_right.bind (run row5674Orientation.signs 28 0x321021b6b184b432b291429132914230213043103210b3968194b184b932b432429132919261403142909870213043103296b29340919031) = box5674_10_gram35_run24 :=
  run_from_eq row5674Orientation.signs 8 20 0x321021b6b184b432b291429132914230213043103210b3968194b184b932b432429132919261403142909870213043103296b29340919031 box5674_10_gram35_run0_eq (run_from_eq row5674Orientation.signs 8 12 0x321021b6b184b432b291429132914230213043103210b3968194b184b932b4324291329192614031 box5674_10_gram35_run8_eq (run_from_eq row5674Orientation.signs 8 4 0x321021b6b184b432b291429132914230213043103210b396 box5674_10_gram35_run16_eq (box5674_10_gram35_run24_eq)))

def box5674_10_gram35 : Tree 12 := .close 28 0x321021b6b184b432b291429132914230213043103210b3968194b184b932b432429132919261403142909870213043103296b29340919031
private theorem box5674_10_gram35_checked : box5674_10_gram35.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram33_right = true :=
  Tree.checkToFrom_close_eq box5674_10_gram35_run (by decide +kernel)

def box5674_10_gram33 : Tree 12 := .split 7 0x8041819440319870439140919261 3 9 (-148663832876677) box5674_10_gram34 box5674_10_gram35
private theorem box5674_10_gram33_checked : box5674_10_gram33.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram32_left = true :=
  Tree.checkToFrom_split_eq box5674_10_gram33_run box5674_10_gram33_left_eq box5674_10_gram33_right_eq box5674_10_gram34_checked box5674_10_gram35_checked

private def box5674_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram32_right.bind (run row5674Orientation.signs 2 0x80414031))).map Grid.toRows)
private def box5674_10_gram36_run0 : Option (Grid 12) := box5674_10_gram36_run0Rows.map Grid.ofRows
private theorem box5674_10_gram36_run0_eq : (box5674_10_gram32_right.bind (run row5674Orientation.signs 2 0x80414031)) = box5674_10_gram36_run0 := by decide +kernel

private theorem box5674_10_gram36_run : box5674_10_gram32_right.bind (run row5674Orientation.signs 2 0x80414031) = box5674_10_gram36_run0 :=
  box5674_10_gram36_run0_eq

private def box5674_10_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram36_run0 0 0 3 9 (-148663832876677) false).map Grid.toRows)
private def box5674_10_gram36_left : Option (Grid 12) := box5674_10_gram36_leftRows.map Grid.ofRows
private theorem box5674_10_gram36_left_eq : splitChild? row5674Orientation.signs box5674_10_gram36_run0 0 0 3 9 (-148663832876677) false = box5674_10_gram36_left := by decide +kernel

private def box5674_10_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram36_run0 0 0 3 9 (-148663832876677) true).map Grid.toRows)
private def box5674_10_gram36_right : Option (Grid 12) := box5674_10_gram36_rightRows.map Grid.ofRows
private theorem box5674_10_gram36_right_eq : splitChild? row5674Orientation.signs box5674_10_gram36_run0 0 0 3 9 (-148663832876677) true = box5674_10_gram36_right := by decide +kernel

private def box5674_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram36_left.bind (run row5674Orientation.signs 8 0x973292b132b1b961b921b13021303210329721b6b39672a5a295b1847293b04395a2a291b031b9217590b43021303297b39672a5a2958194b184a1b3729395a2b162b06250626032a291b92175909870b4303210b0a6a295b184a1b3b24395a2b162b0625062b4326032b291a291429132618041429021903210b396a2958194b184804395a2b9324391a2914091903121909870b4303210b0a6a176a295819491737163b243b0624291409132618041429021909870a697a397a097b3967693b293a19390638043b932439140919031))).map Grid.toRows)
private def box5674_10_gram37_run0 : Option (Grid 12) := box5674_10_gram37_run0Rows.map Grid.ofRows
private theorem box5674_10_gram37_run0_eq : (box5674_10_gram36_left.bind (run row5674Orientation.signs 8 0x973292b132b1b961b921b13021303210329721b6b39672a5a295b1847293b04395a2a291b031b9217590b43021303297b39672a5a2958194b184a1b3729395a2b162b06250626032a291b92175909870b4303210b0a6a295b184a1b3b24395a2b162b0625062b4326032b291a291429132618041429021903210b396a2958194b184804395a2b9324391a2914091903121909870b4303210b0a6a176a295819491737163b243b0624291409132618041429021909870a697a397a097b3967693b293a19390638043b932439140919031)) = box5674_10_gram37_run0 := by decide +kernel

private def box5674_10_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram37_run0.bind (run row5674Orientation.signs 8 0x973292b132b1b961b921b13021303210329721b6b39672a5a295b1847293b04395a2a291b031b9217590b43021303297b39672a5a2958194b184a1b3729395a2b162b06250626032a291b92175909870b4303210b0a6a295b184a1b3b24395a2b162b0625062b4326032b291a291429132618041429021903210b396a2958194b184804395a2b9324391a2914091903121909870b4303210b0a6a176a295819491737163b243b0624291409132618041429021909870a697a397a097b3967693))).map Grid.toRows)
private def box5674_10_gram37_run8 : Option (Grid 12) := box5674_10_gram37_run8Rows.map Grid.ofRows
private theorem box5674_10_gram37_run8_eq : (box5674_10_gram37_run0.bind (run row5674Orientation.signs 8 0x973292b132b1b961b921b13021303210329721b6b39672a5a295b1847293b04395a2a291b031b9217590b43021303297b39672a5a2958194b184a1b3729395a2b162b06250626032a291b92175909870b4303210b0a6a295b184a1b3b24395a2b162b0625062b4326032b291a291429132618041429021903210b396a2958194b184804395a2b9324391a2914091903121909870b4303210b0a6a176a295819491737163b243b0624291409132618041429021909870a697a397a097b3967693)) = box5674_10_gram37_run8 := by decide +kernel

private def box5674_10_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram37_run8.bind (run row5674Orientation.signs 8 0x973292b132b1b961b921b13021303210329721b6b39672a5a295b1847293b04395a2a291b031b9217590b43021303297b39672a5a2958194b184a1b3729395a2b162b06250626032a291b92175909870b4303210b0a6a295b184a1b3b24395a2b162b0625062b4326032b291a291429132618041429021903210b396a2958194b184804395a2b9324391a2914091903121909870b4303210b0a6a176a295819491737163b243b0624291409132618041))).map Grid.toRows)
private def box5674_10_gram37_run16 : Option (Grid 12) := box5674_10_gram37_run16Rows.map Grid.ofRows
private theorem box5674_10_gram37_run16_eq : (box5674_10_gram37_run8.bind (run row5674Orientation.signs 8 0x973292b132b1b961b921b13021303210329721b6b39672a5a295b1847293b04395a2a291b031b9217590b43021303297b39672a5a2958194b184a1b3729395a2b162b06250626032a291b92175909870b4303210b0a6a295b184a1b3b24395a2b162b0625062b4326032b291a291429132618041429021903210b396a2958194b184804395a2b9324391a2914091903121909870b4303210b0a6a176a295819491737163b243b0624291409132618041)) = box5674_10_gram37_run16 := by decide +kernel

private def box5674_10_gram37_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram37_run16.bind (run row5674Orientation.signs 8 0x973292b132b1b961b921b13021303210329721b6b39672a5a295b1847293b04395a2a291b031b9217590b43021303297b39672a5a2958194b184a1b3729395a2b162b06250626032a291b92175909870b4303210b0a6a295b184a1b3b24395a2b162b0625062b4326032b291a291429132618041429021903210b396a2958194b184804395a2b9324391a2914091903121909870b4303210b0a6a176a2958194))).map Grid.toRows)
private def box5674_10_gram37_run24 : Option (Grid 12) := box5674_10_gram37_run24Rows.map Grid.ofRows
private theorem box5674_10_gram37_run24_eq : (box5674_10_gram37_run16.bind (run row5674Orientation.signs 8 0x973292b132b1b961b921b13021303210329721b6b39672a5a295b1847293b04395a2a291b031b9217590b43021303297b39672a5a2958194b184a1b3729395a2b162b06250626032a291b92175909870b4303210b0a6a295b184a1b3b24395a2b162b0625062b4326032b291a291429132618041429021903210b396a2958194b184804395a2b9324391a2914091903121909870b4303210b0a6a176a2958194)) = box5674_10_gram37_run24 := by decide +kernel

private def box5674_10_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram37_run24.bind (run row5674Orientation.signs 8 0x973292b132b1b961b921b13021303210329721b6b39672a5a295b1847293b04395a2a291b031b9217590b43021303297b39672a5a2958194b184a1b3729395a2b162b06250626032a291b92175909870b4303210b0a6a295b184a1b3b24395a2b162b0625062b4326032b291a291429132618041429021903210b396a2958194b184804395a2b9324391a29140919031))).map Grid.toRows)
private def box5674_10_gram37_run32 : Option (Grid 12) := box5674_10_gram37_run32Rows.map Grid.ofRows
private theorem box5674_10_gram37_run32_eq : (box5674_10_gram37_run24.bind (run row5674Orientation.signs 8 0x973292b132b1b961b921b13021303210329721b6b39672a5a295b1847293b04395a2a291b031b9217590b43021303297b39672a5a2958194b184a1b3729395a2b162b06250626032a291b92175909870b4303210b0a6a295b184a1b3b24395a2b162b0625062b4326032b291a291429132618041429021903210b396a2958194b184804395a2b9324391a29140919031)) = box5674_10_gram37_run32 := by decide +kernel

private def box5674_10_gram37_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram37_run32.bind (run row5674Orientation.signs 8 0x973292b132b1b961b921b13021303210329721b6b39672a5a295b1847293b04395a2a291b031b9217590b43021303297b39672a5a2958194b184a1b3729395a2b162b06250626032a291b92175909870b4303210b0a6a295b184a1b3b24395a2b162b0625062b4326032b291a291429132618041429021903210b396a2958194))).map Grid.toRows)
private def box5674_10_gram37_run40 : Option (Grid 12) := box5674_10_gram37_run40Rows.map Grid.ofRows
private theorem box5674_10_gram37_run40_eq : (box5674_10_gram37_run32.bind (run row5674Orientation.signs 8 0x973292b132b1b961b921b13021303210329721b6b39672a5a295b1847293b04395a2a291b031b9217590b43021303297b39672a5a2958194b184a1b3729395a2b162b06250626032a291b92175909870b4303210b0a6a295b184a1b3b24395a2b162b0625062b4326032b291a291429132618041429021903210b396a2958194)) = box5674_10_gram37_run40 := by decide +kernel

private def box5674_10_gram37_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram37_run40.bind (run row5674Orientation.signs 8 0x973292b132b1b961b921b13021303210329721b6b39672a5a295b1847293b04395a2a291b031b9217590b43021303297b39672a5a2958194b184a1b3729395a2b162b06250626032a291b92175909870b4303210b0a6a295b184a1b3b24395a2b162b0625062b4326032b291a2914291))).map Grid.toRows)
private def box5674_10_gram37_run48 : Option (Grid 12) := box5674_10_gram37_run48Rows.map Grid.ofRows
private theorem box5674_10_gram37_run48_eq : (box5674_10_gram37_run40.bind (run row5674Orientation.signs 8 0x973292b132b1b961b921b13021303210329721b6b39672a5a295b1847293b04395a2a291b031b9217590b43021303297b39672a5a2958194b184a1b3729395a2b162b06250626032a291b92175909870b4303210b0a6a295b184a1b3b24395a2b162b0625062b4326032b291a2914291)) = box5674_10_gram37_run48 := by decide +kernel

private def box5674_10_gram37_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram37_run48.bind (run row5674Orientation.signs 8 0x973292b132b1b961b921b13021303210329721b6b39672a5a295b1847293b04395a2a291b031b9217590b43021303297b39672a5a2958194b184a1b3729395a2b162b06250626032a291b92175909870b4303210b0a6a295b184a1b3b24395a2))).map Grid.toRows)
private def box5674_10_gram37_run56 : Option (Grid 12) := box5674_10_gram37_run56Rows.map Grid.ofRows
private theorem box5674_10_gram37_run56_eq : (box5674_10_gram37_run48.bind (run row5674Orientation.signs 8 0x973292b132b1b961b921b13021303210329721b6b39672a5a295b1847293b04395a2a291b031b9217590b43021303297b39672a5a2958194b184a1b3729395a2b162b06250626032a291b92175909870b4303210b0a6a295b184a1b3b24395a2)) = box5674_10_gram37_run56 := by decide +kernel

private def box5674_10_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram37_run56.bind (run row5674Orientation.signs 8 0x973292b132b1b961b921b13021303210329721b6b39672a5a295b1847293b04395a2a291b031b9217590b43021303297b39672a5a2958194b184a1b3729395a2b162b06250626032a291b92175909870))).map Grid.toRows)
private def box5674_10_gram37_run64 : Option (Grid 12) := box5674_10_gram37_run64Rows.map Grid.ofRows
private theorem box5674_10_gram37_run64_eq : (box5674_10_gram37_run56.bind (run row5674Orientation.signs 8 0x973292b132b1b961b921b13021303210329721b6b39672a5a295b1847293b04395a2a291b031b9217590b43021303297b39672a5a2958194b184a1b3729395a2b162b06250626032a291b92175909870)) = box5674_10_gram37_run64 := by decide +kernel

private def box5674_10_gram37_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram37_run64.bind (run row5674Orientation.signs 8 0x973292b132b1b961b921b13021303210329721b6b39672a5a295b1847293b04395a2a291b031b9217590b43021303297b39672a5a2958194b184a1b3729395a2))).map Grid.toRows)
private def box5674_10_gram37_run72 : Option (Grid 12) := box5674_10_gram37_run72Rows.map Grid.ofRows
private theorem box5674_10_gram37_run72_eq : (box5674_10_gram37_run64.bind (run row5674Orientation.signs 8 0x973292b132b1b961b921b13021303210329721b6b39672a5a295b1847293b04395a2a291b031b9217590b43021303297b39672a5a2958194b184a1b3729395a2)) = box5674_10_gram37_run72 := by decide +kernel

private def box5674_10_gram37_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram37_run72.bind (run row5674Orientation.signs 8 0x973292b132b1b961b921b13021303210329721b6b39672a5a295b1847293b04395a2a291b031b9217590b43021303297))).map Grid.toRows)
private def box5674_10_gram37_run80 : Option (Grid 12) := box5674_10_gram37_run80Rows.map Grid.ofRows
private theorem box5674_10_gram37_run80_eq : (box5674_10_gram37_run72.bind (run row5674Orientation.signs 8 0x973292b132b1b961b921b13021303210329721b6b39672a5a295b1847293b04395a2a291b031b9217590b43021303297)) = box5674_10_gram37_run80 := by decide +kernel

private def box5674_10_gram37_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram37_run80.bind (run row5674Orientation.signs 8 0x973292b132b1b961b921b13021303210329721b6b39672a5a295b1847293b043))).map Grid.toRows)
private def box5674_10_gram37_run88 : Option (Grid 12) := box5674_10_gram37_run88Rows.map Grid.ofRows
private theorem box5674_10_gram37_run88_eq : (box5674_10_gram37_run80.bind (run row5674Orientation.signs 8 0x973292b132b1b961b921b13021303210329721b6b39672a5a295b1847293b043)) = box5674_10_gram37_run88 := by decide +kernel

private def box5674_10_gram37_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram37_run88.bind (run row5674Orientation.signs 8 0x973292b132b1b961b921b13021303210))).map Grid.toRows)
private def box5674_10_gram37_run96 : Option (Grid 12) := box5674_10_gram37_run96Rows.map Grid.ofRows
private theorem box5674_10_gram37_run96_eq : (box5674_10_gram37_run88.bind (run row5674Orientation.signs 8 0x973292b132b1b961b921b13021303210)) = box5674_10_gram37_run96 := by decide +kernel

private theorem box5674_10_gram37_run : box5674_10_gram36_left.bind (run row5674Orientation.signs 104 0x973292b132b1b961b921b13021303210329721b6b39672a5a295b1847293b04395a2a291b031b9217590b43021303297b39672a5a2958194b184a1b3729395a2b162b06250626032a291b92175909870b4303210b0a6a295b184a1b3b24395a2b162b0625062b4326032b291a291429132618041429021903210b396a2958194b184804395a2b9324391a2914091903121909870b4303210b0a6a176a295819491737163b243b0624291409132618041429021909870a697a397a097b3967693b293a19390638043b932439140919031) = box5674_10_gram37_run96 :=
  run_from_eq row5674Orientation.signs 8 96 0x973292b132b1b961b921b13021303210329721b6b39672a5a295b1847293b04395a2a291b031b9217590b43021303297b39672a5a2958194b184a1b3729395a2b162b06250626032a291b92175909870b4303210b0a6a295b184a1b3b24395a2b162b0625062b4326032b291a291429132618041429021903210b396a2958194b184804395a2b9324391a2914091903121909870b4303210b0a6a176a295819491737163b243b0624291409132618041429021909870a697a397a097b3967693b293a19390638043b932439140919031 box5674_10_gram37_run0_eq (run_from_eq row5674Orientation.signs 8 88 0x973292b132b1b961b921b13021303210329721b6b39672a5a295b1847293b04395a2a291b031b9217590b43021303297b39672a5a2958194b184a1b3729395a2b162b06250626032a291b92175909870b4303210b0a6a295b184a1b3b24395a2b162b0625062b4326032b291a291429132618041429021903210b396a2958194b184804395a2b9324391a2914091903121909870b4303210b0a6a176a295819491737163b243b0624291409132618041429021909870a697a397a097b3967693 box5674_10_gram37_run8_eq (run_from_eq row5674Orientation.signs 8 80 0x973292b132b1b961b921b13021303210329721b6b39672a5a295b1847293b04395a2a291b031b9217590b43021303297b39672a5a2958194b184a1b3729395a2b162b06250626032a291b92175909870b4303210b0a6a295b184a1b3b24395a2b162b0625062b4326032b291a291429132618041429021903210b396a2958194b184804395a2b9324391a2914091903121909870b4303210b0a6a176a295819491737163b243b0624291409132618041 box5674_10_gram37_run16_eq (run_from_eq row5674Orientation.signs 8 72 0x973292b132b1b961b921b13021303210329721b6b39672a5a295b1847293b04395a2a291b031b9217590b43021303297b39672a5a2958194b184a1b3729395a2b162b06250626032a291b92175909870b4303210b0a6a295b184a1b3b24395a2b162b0625062b4326032b291a291429132618041429021903210b396a2958194b184804395a2b9324391a2914091903121909870b4303210b0a6a176a2958194 box5674_10_gram37_run24_eq (run_from_eq row5674Orientation.signs 8 64 0x973292b132b1b961b921b13021303210329721b6b39672a5a295b1847293b04395a2a291b031b9217590b43021303297b39672a5a2958194b184a1b3729395a2b162b06250626032a291b92175909870b4303210b0a6a295b184a1b3b24395a2b162b0625062b4326032b291a291429132618041429021903210b396a2958194b184804395a2b9324391a29140919031 box5674_10_gram37_run32_eq (run_from_eq row5674Orientation.signs 8 56 0x973292b132b1b961b921b13021303210329721b6b39672a5a295b1847293b04395a2a291b031b9217590b43021303297b39672a5a2958194b184a1b3729395a2b162b06250626032a291b92175909870b4303210b0a6a295b184a1b3b24395a2b162b0625062b4326032b291a291429132618041429021903210b396a2958194 box5674_10_gram37_run40_eq (run_from_eq row5674Orientation.signs 8 48 0x973292b132b1b961b921b13021303210329721b6b39672a5a295b1847293b04395a2a291b031b9217590b43021303297b39672a5a2958194b184a1b3729395a2b162b06250626032a291b92175909870b4303210b0a6a295b184a1b3b24395a2b162b0625062b4326032b291a2914291 box5674_10_gram37_run48_eq (run_from_eq row5674Orientation.signs 8 40 0x973292b132b1b961b921b13021303210329721b6b39672a5a295b1847293b04395a2a291b031b9217590b43021303297b39672a5a2958194b184a1b3729395a2b162b06250626032a291b92175909870b4303210b0a6a295b184a1b3b24395a2 box5674_10_gram37_run56_eq (run_from_eq row5674Orientation.signs 8 32 0x973292b132b1b961b921b13021303210329721b6b39672a5a295b1847293b04395a2a291b031b9217590b43021303297b39672a5a2958194b184a1b3729395a2b162b06250626032a291b92175909870 box5674_10_gram37_run64_eq (run_from_eq row5674Orientation.signs 8 24 0x973292b132b1b961b921b13021303210329721b6b39672a5a295b1847293b04395a2a291b031b9217590b43021303297b39672a5a2958194b184a1b3729395a2 box5674_10_gram37_run72_eq (run_from_eq row5674Orientation.signs 8 16 0x973292b132b1b961b921b13021303210329721b6b39672a5a295b1847293b04395a2a291b031b9217590b43021303297 box5674_10_gram37_run80_eq (run_from_eq row5674Orientation.signs 8 8 0x973292b132b1b961b921b13021303210329721b6b39672a5a295b1847293b043 box5674_10_gram37_run88_eq (box5674_10_gram37_run96_eq))))))))))))

def box5674_10_gram37 : Tree 12 := .close 104 0x973292b132b1b961b921b13021303210329721b6b39672a5a295b1847293b04395a2a291b031b9217590b43021303297b39672a5a2958194b184a1b3729395a2b162b06250626032a291b92175909870b4303210b0a6a295b184a1b3b24395a2b162b0625062b4326032b291a291429132618041429021903210b396a2958194b184804395a2b9324391a2914091903121909870b4303210b0a6a176a295819491737163b243b0624291409132618041429021909870a697a397a097b3967693b293a19390638043b932439140919031
private theorem box5674_10_gram37_checked : box5674_10_gram37.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram36_left = true :=
  Tree.checkToFrom_close_eq box5674_10_gram37_run (by decide +kernel)

private def box5674_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram36_right.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba93906395a2b932603253203210b396a295a2b3b2a3ba9395a25062b932603221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295b293a293a193b9322130a3973296))).map Grid.toRows)
private def box5674_10_gram38_run0 : Option (Grid 12) := box5674_10_gram38_run0Rows.map Grid.ofRows
private theorem box5674_10_gram38_run0_eq : (box5674_10_gram36_right.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba93906395a2b932603253203210b396a295a2b3b2a3ba9395a25062b932603221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295b293a293a193b9322130a3973296)) = box5674_10_gram38_run0 := by decide +kernel

private def box5674_10_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram38_run0.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba93906395a2b932603253203210b396a295a2b3b2a3ba9395a25062b932603221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210b396))).map Grid.toRows)
private def box5674_10_gram38_run8 : Option (Grid 12) := box5674_10_gram38_run8Rows.map Grid.ofRows
private theorem box5674_10_gram38_run8_eq : (box5674_10_gram38_run0.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba93906395a2b932603253203210b396a295a2b3b2a3ba9395a25062b932603221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210b396)) = box5674_10_gram38_run8 := by decide +kernel

private def box5674_10_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram38_run8.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba93906395a2b932603253203210b396a295a2b3b2a3ba9395a25062b932603221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295))).map Grid.toRows)
private def box5674_10_gram38_run16 : Option (Grid 12) := box5674_10_gram38_run16Rows.map Grid.ofRows
private theorem box5674_10_gram38_run16_eq : (box5674_10_gram38_run8.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba93906395a2b932603253203210b396a295a2b3b2a3ba9395a25062b932603221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295)) = box5674_10_gram38_run16 := by decide +kernel

private def box5674_10_gram38_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram38_run16.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba93906395a2b932603253203210b396a295a2b3b2a3ba9395a25062b932603221303210b396a295a2b3))).map Grid.toRows)
private def box5674_10_gram38_run24 : Option (Grid 12) := box5674_10_gram38_run24Rows.map Grid.ofRows
private theorem box5674_10_gram38_run24_eq : (box5674_10_gram38_run16.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba93906395a2b932603253203210b396a295a2b3b2a3ba9395a25062b932603221303210b396a295a2b3)) = box5674_10_gram38_run24 := by decide +kernel

private def box5674_10_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram38_run24.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba93906395a2b932603253203210b396a295a2b3b2a3ba9395a2))).map Grid.toRows)
private def box5674_10_gram38_run32 : Option (Grid 12) := box5674_10_gram38_run32Rows.map Grid.ofRows
private theorem box5674_10_gram38_run32_eq : (box5674_10_gram38_run24.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba93906395a2b932603253203210b396a295a2b3b2a3ba9395a2)) = box5674_10_gram38_run32 := by decide +kernel

private def box5674_10_gram38_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram38_run32.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba93906395a2b9326032))).map Grid.toRows)
private def box5674_10_gram38_run40 : Option (Grid 12) := box5674_10_gram38_run40Rows.map Grid.ofRows
private theorem box5674_10_gram38_run40_eq : (box5674_10_gram38_run32.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba93906395a2b9326032)) = box5674_10_gram38_run40 := by decide +kernel

private def box5674_10_gram38_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram38_run40.bind (run row5674Orientation.signs 7 0xb396a295a2b3b2a3ba9395a2b932))).map Grid.toRows)
private def box5674_10_gram38_run48 : Option (Grid 12) := box5674_10_gram38_run48Rows.map Grid.ofRows
private theorem box5674_10_gram38_run48_eq : (box5674_10_gram38_run40.bind (run row5674Orientation.signs 7 0xb396a295a2b3b2a3ba9395a2b932)) = box5674_10_gram38_run48 := by decide +kernel

private theorem box5674_10_gram38_run : box5674_10_gram36_right.bind (run row5674Orientation.signs 55 0xb396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba93906395a2b932603253203210b396a295a2b3b2a3ba9395a25062b932603221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295b293a293a193b9322130a3973296) = box5674_10_gram38_run48 :=
  run_from_eq row5674Orientation.signs 8 47 0xb396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba93906395a2b932603253203210b396a295a2b3b2a3ba9395a25062b932603221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295b293a293a193b9322130a3973296 box5674_10_gram38_run0_eq (run_from_eq row5674Orientation.signs 8 39 0xb396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba93906395a2b932603253203210b396a295a2b3b2a3ba9395a25062b932603221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210b396 box5674_10_gram38_run8_eq (run_from_eq row5674Orientation.signs 8 31 0xb396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba93906395a2b932603253203210b396a295a2b3b2a3ba9395a25062b932603221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295 box5674_10_gram38_run16_eq (run_from_eq row5674Orientation.signs 8 23 0xb396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba93906395a2b932603253203210b396a295a2b3b2a3ba9395a25062b932603221303210b396a295a2b3 box5674_10_gram38_run24_eq (run_from_eq row5674Orientation.signs 8 15 0xb396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba93906395a2b932603253203210b396a295a2b3b2a3ba9395a2 box5674_10_gram38_run32_eq (run_from_eq row5674Orientation.signs 8 7 0xb396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba93906395a2b9326032 box5674_10_gram38_run40_eq (box5674_10_gram38_run48_eq))))))

private def box5674_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram38_run48 0 0 7 9 (-127594070942670) false).map Grid.toRows)
private def box5674_10_gram38_left : Option (Grid 12) := box5674_10_gram38_leftRows.map Grid.ofRows
private theorem box5674_10_gram38_left_eq : splitChild? row5674Orientation.signs box5674_10_gram38_run48 0 0 7 9 (-127594070942670) false = box5674_10_gram38_left := by decide +kernel

private def box5674_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram38_run48 0 0 7 9 (-127594070942670) true).map Grid.toRows)
private def box5674_10_gram38_right : Option (Grid 12) := box5674_10_gram38_rightRows.map Grid.ofRows
private theorem box5674_10_gram38_right_eq : splitChild? row5674Orientation.signs box5674_10_gram38_run48 0 0 7 9 (-127594070942670) true = box5674_10_gram38_right := by decide +kernel

private def box5674_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram38_left.bind (run row5674Orientation.signs 8 0x92a5a2b3ba329521213051a9329792b672a5a2b351b3b9a3b2a37293b162a1327590a397))).map Grid.toRows)
private def box5674_10_gram39_run0 : Option (Grid 12) := box5674_10_gram39_run0Rows.map Grid.ofRows
private theorem box5674_10_gram39_run0_eq : (box5674_10_gram38_left.bind (run row5674Orientation.signs 8 0x92a5a2b3ba329521213051a9329792b672a5a2b351b3b9a3b2a37293b162a1327590a397)) = box5674_10_gram39_run0 := by decide +kernel

private def box5674_10_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram39_run0.bind (run row5674Orientation.signs 8 0x92a5a2b3ba329521213051a9329792b672a5a2b3))).map Grid.toRows)
private def box5674_10_gram39_run8 : Option (Grid 12) := box5674_10_gram39_run8Rows.map Grid.ofRows
private theorem box5674_10_gram39_run8_eq : (box5674_10_gram39_run0.bind (run row5674Orientation.signs 8 0x92a5a2b3ba329521213051a9329792b672a5a2b3)) = box5674_10_gram39_run8 := by decide +kernel

private def box5674_10_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram39_run8.bind (run row5674Orientation.signs 2 0x92a5a2b3))).map Grid.toRows)
private def box5674_10_gram39_run16 : Option (Grid 12) := box5674_10_gram39_run16Rows.map Grid.ofRows
private theorem box5674_10_gram39_run16_eq : (box5674_10_gram39_run8.bind (run row5674Orientation.signs 2 0x92a5a2b3)) = box5674_10_gram39_run16 := by decide +kernel

private theorem box5674_10_gram39_run : box5674_10_gram38_left.bind (run row5674Orientation.signs 18 0x92a5a2b3ba329521213051a9329792b672a5a2b351b3b9a3b2a37293b162a1327590a397) = box5674_10_gram39_run16 :=
  run_from_eq row5674Orientation.signs 8 10 0x92a5a2b3ba329521213051a9329792b672a5a2b351b3b9a3b2a37293b162a1327590a397 box5674_10_gram39_run0_eq (run_from_eq row5674Orientation.signs 8 2 0x92a5a2b3ba329521213051a9329792b672a5a2b3 box5674_10_gram39_run8_eq (box5674_10_gram39_run16_eq))

def box5674_10_gram39 : Tree 12 := .close 18 0x92a5a2b3ba329521213051a9329792b672a5a2b351b3b9a3b2a37293b162a1327590a397
private theorem box5674_10_gram39_checked : box5674_10_gram39.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram38_left = true :=
  Tree.checkToFrom_close_eq box5674_10_gram39_run (by decide +kernel)

private def box5674_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram38_right.bind (run row5674Orientation.signs 8 0x92a792a572a5a29595b3a2b3b2a37293b3a2ba32b93275905320321053a7a297329792b672a5a295a2b3b9a3b2a3ba937293906395a2b932603275902130a397a2973297b39672a5a295a2b3b2a3ba93729395a2b9327590))).map Grid.toRows)
private def box5674_10_gram40_run0 : Option (Grid 12) := box5674_10_gram40_run0Rows.map Grid.ofRows
private theorem box5674_10_gram40_run0_eq : (box5674_10_gram38_right.bind (run row5674Orientation.signs 8 0x92a792a572a5a29595b3a2b3b2a37293b3a2ba32b93275905320321053a7a297329792b672a5a295a2b3b9a3b2a3ba937293906395a2b932603275902130a397a2973297b39672a5a295a2b3b2a3ba93729395a2b9327590)) = box5674_10_gram40_run0 := by decide +kernel

private def box5674_10_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram40_run0.bind (run row5674Orientation.signs 8 0x92a792a572a5a29595b3a2b3b2a37293b3a2ba32b93275905320321053a7a297329792b672a5a295a2b3b9a3b2a3ba937293906395a2b932603275902130a397a2973297b39672a5))).map Grid.toRows)
private def box5674_10_gram40_run8 : Option (Grid 12) := box5674_10_gram40_run8Rows.map Grid.ofRows
private theorem box5674_10_gram40_run8_eq : (box5674_10_gram40_run0.bind (run row5674Orientation.signs 8 0x92a792a572a5a29595b3a2b3b2a37293b3a2ba32b93275905320321053a7a297329792b672a5a295a2b3b9a3b2a3ba937293906395a2b932603275902130a397a2973297b39672a5)) = box5674_10_gram40_run8 := by decide +kernel

private def box5674_10_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram40_run8.bind (run row5674Orientation.signs 8 0x92a792a572a5a29595b3a2b3b2a37293b3a2ba32b93275905320321053a7a297329792b672a5a295a2b3b9a3b2a3ba937293906395a2b932))).map Grid.toRows)
private def box5674_10_gram40_run16 : Option (Grid 12) := box5674_10_gram40_run16Rows.map Grid.ofRows
private theorem box5674_10_gram40_run16_eq : (box5674_10_gram40_run8.bind (run row5674Orientation.signs 8 0x92a792a572a5a29595b3a2b3b2a37293b3a2ba32b93275905320321053a7a297329792b672a5a295a2b3b9a3b2a3ba937293906395a2b932)) = box5674_10_gram40_run16 := by decide +kernel

private def box5674_10_gram40_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram40_run16.bind (run row5674Orientation.signs 8 0x92a792a572a5a29595b3a2b3b2a37293b3a2ba32b93275905320321053a7a297329792b672a5a295))).map Grid.toRows)
private def box5674_10_gram40_run24 : Option (Grid 12) := box5674_10_gram40_run24Rows.map Grid.ofRows
private theorem box5674_10_gram40_run24_eq : (box5674_10_gram40_run16.bind (run row5674Orientation.signs 8 0x92a792a572a5a29595b3a2b3b2a37293b3a2ba32b93275905320321053a7a297329792b672a5a295)) = box5674_10_gram40_run24 := by decide +kernel

private def box5674_10_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram40_run24.bind (run row5674Orientation.signs 8 0x92a792a572a5a29595b3a2b3b2a37293b3a2ba32b9327590))).map Grid.toRows)
private def box5674_10_gram40_run32 : Option (Grid 12) := box5674_10_gram40_run32Rows.map Grid.ofRows
private theorem box5674_10_gram40_run32_eq : (box5674_10_gram40_run24.bind (run row5674Orientation.signs 8 0x92a792a572a5a29595b3a2b3b2a37293b3a2ba32b9327590)) = box5674_10_gram40_run32 := by decide +kernel

private def box5674_10_gram40_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram40_run32.bind (run row5674Orientation.signs 4 0x92a792a572a5a295))).map Grid.toRows)
private def box5674_10_gram40_run40 : Option (Grid 12) := box5674_10_gram40_run40Rows.map Grid.ofRows
private theorem box5674_10_gram40_run40_eq : (box5674_10_gram40_run32.bind (run row5674Orientation.signs 4 0x92a792a572a5a295)) = box5674_10_gram40_run40 := by decide +kernel

private theorem box5674_10_gram40_run : box5674_10_gram38_right.bind (run row5674Orientation.signs 44 0x92a792a572a5a29595b3a2b3b2a37293b3a2ba32b93275905320321053a7a297329792b672a5a295a2b3b9a3b2a3ba937293906395a2b932603275902130a397a2973297b39672a5a295a2b3b2a3ba93729395a2b9327590) = box5674_10_gram40_run40 :=
  run_from_eq row5674Orientation.signs 8 36 0x92a792a572a5a29595b3a2b3b2a37293b3a2ba32b93275905320321053a7a297329792b672a5a295a2b3b9a3b2a3ba937293906395a2b932603275902130a397a2973297b39672a5a295a2b3b2a3ba93729395a2b9327590 box5674_10_gram40_run0_eq (run_from_eq row5674Orientation.signs 8 28 0x92a792a572a5a29595b3a2b3b2a37293b3a2ba32b93275905320321053a7a297329792b672a5a295a2b3b9a3b2a3ba937293906395a2b932603275902130a397a2973297b39672a5 box5674_10_gram40_run8_eq (run_from_eq row5674Orientation.signs 8 20 0x92a792a572a5a29595b3a2b3b2a37293b3a2ba32b93275905320321053a7a297329792b672a5a295a2b3b9a3b2a3ba937293906395a2b932 box5674_10_gram40_run16_eq (run_from_eq row5674Orientation.signs 8 12 0x92a792a572a5a29595b3a2b3b2a37293b3a2ba32b93275905320321053a7a297329792b672a5a295 box5674_10_gram40_run24_eq (run_from_eq row5674Orientation.signs 8 4 0x92a792a572a5a29595b3a2b3b2a37293b3a2ba32b9327590 box5674_10_gram40_run32_eq (box5674_10_gram40_run40_eq)))))

def box5674_10_gram40 : Tree 12 := .close 44 0x92a792a572a5a29595b3a2b3b2a37293b3a2ba32b93275905320321053a7a297329792b672a5a295a2b3b9a3b2a3ba937293906395a2b932603275902130a397a2973297b39672a5a295a2b3b2a3ba93729395a2b9327590
private theorem box5674_10_gram40_checked : box5674_10_gram40.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram38_right = true :=
  Tree.checkToFrom_close_eq box5674_10_gram40_run (by decide +kernel)

def box5674_10_gram38 : Tree 12 := .split 55 0xb396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba93906395a2b932603253203210b396a295a2b3b2a3ba9395a25062b932603221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295b293a293a193b9322130a3973296 7 9 (-127594070942670) box5674_10_gram39 box5674_10_gram40
private theorem box5674_10_gram38_checked : box5674_10_gram38.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram36_right = true :=
  Tree.checkToFrom_split_eq box5674_10_gram38_run box5674_10_gram38_left_eq box5674_10_gram38_right_eq box5674_10_gram39_checked box5674_10_gram40_checked

def box5674_10_gram36 : Tree 12 := .split 2 0x80414031 3 9 (-148663832876677) box5674_10_gram37 box5674_10_gram38
private theorem box5674_10_gram36_checked : box5674_10_gram36.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram32_right = true :=
  Tree.checkToFrom_split_eq box5674_10_gram36_run box5674_10_gram36_left_eq box5674_10_gram36_right_eq box5674_10_gram37_checked box5674_10_gram38_checked

def box5674_10_gram32 : Tree 12 := .split 4 0xa063a697a3977693 1 9 (45260457447350) box5674_10_gram33 box5674_10_gram36
private theorem box5674_10_gram32_checked : box5674_10_gram32.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram24_right = true :=
  Tree.checkToFrom_split_eq box5674_10_gram32_run box5674_10_gram32_left_eq box5674_10_gram32_right_eq box5674_10_gram33_checked box5674_10_gram36_checked

def box5674_10_gram24 : Tree 12 := .split 5 0xb396b162b932b2939063 7 9 (-139059443395828) box5674_10_gram25 box5674_10_gram32
private theorem box5674_10_gram24_checked : box5674_10_gram24.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram20_right = true :=
  Tree.checkToFrom_split_eq box5674_10_gram24_run box5674_10_gram24_left_eq box5674_10_gram24_right_eq box5674_10_gram25_checked box5674_10_gram32_checked

def box5674_10_gram20 : Tree 12 := .split 0 0x0 3 9 (-168393114622709) box5674_10_gram21 box5674_10_gram24
theorem box5674_10_gram20_checked : box5674_10_gram20.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram19_left = true :=
  Tree.checkToFrom_split_eq box5674_10_gram20_run box5674_10_gram20_left_eq box5674_10_gram20_right_eq box5674_10_gram21_checked box5674_10_gram24_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
