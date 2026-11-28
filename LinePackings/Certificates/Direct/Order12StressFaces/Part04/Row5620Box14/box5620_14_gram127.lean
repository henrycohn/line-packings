module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box14.Bounds

/-! # Gram checks for row 5620 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5620_14_gram127_run : box5620_14_gram126_left.bind (run row5620Orientation.signs 0 0x0) = box5620_14_gram126_left :=
  run_from_zero row5620Orientation.signs 0 box5620_14_gram126_left

private def box5620_14_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram126_left 0 0 3 9 (-149939572190111) false).map Grid.toRows)
private def box5620_14_gram127_left : Option (Grid 12) := box5620_14_gram127_leftRows.map Grid.ofRows
private theorem box5620_14_gram127_left_eq : splitChild? row5620Orientation.signs box5620_14_gram126_left 0 0 3 9 (-149939572190111) false = box5620_14_gram127_left := by decide +kernel

private def box5620_14_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram126_left 0 0 3 9 (-149939572190111) true).map Grid.toRows)
private def box5620_14_gram127_right : Option (Grid 12) := box5620_14_gram127_rightRows.map Grid.ofRows
private theorem box5620_14_gram127_right_eq : splitChild? row5620Orientation.signs box5620_14_gram126_left 0 0 3 9 (-149939572190111) true = box5620_14_gram127_right := by decide +kernel

private def box5620_14_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram127_left.bind (run row5620Orientation.signs 8 0xa1737163a0638031a697a3978396769390739063984381434391))).map Grid.toRows)
private def box5620_14_gram128_run0 : Option (Grid 12) := box5620_14_gram128_run0Rows.map Grid.ofRows
private theorem box5620_14_gram128_run0_eq : (box5620_14_gram127_left.bind (run row5620Orientation.signs 8 0xa1737163a0638031a697a3978396769390739063984381434391)) = box5620_14_gram128_run0 := by decide +kernel

private def box5620_14_gram128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram128_run0.bind (run row5620Orientation.signs 5 0xa1737163a0638031a697))).map Grid.toRows)
private def box5620_14_gram128_run8 : Option (Grid 12) := box5620_14_gram128_run8Rows.map Grid.ofRows
private theorem box5620_14_gram128_run8_eq : (box5620_14_gram128_run0.bind (run row5620Orientation.signs 5 0xa1737163a0638031a697)) = box5620_14_gram128_run8 := by decide +kernel

private theorem box5620_14_gram128_run : box5620_14_gram127_left.bind (run row5620Orientation.signs 13 0xa1737163a0638031a697a3978396769390739063984381434391) = box5620_14_gram128_run8 :=
  run_from_eq row5620Orientation.signs 8 5 0xa1737163a0638031a697a3978396769390739063984381434391 box5620_14_gram128_run0_eq (box5620_14_gram128_run8_eq)

private def box5620_14_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram128_run8 0 0 1 9 (45051599095779) false).map Grid.toRows)
private def box5620_14_gram128_left : Option (Grid 12) := box5620_14_gram128_leftRows.map Grid.ofRows
private theorem box5620_14_gram128_left_eq : splitChild? row5620Orientation.signs box5620_14_gram128_run8 0 0 1 9 (45051599095779) false = box5620_14_gram128_left := by decide +kernel

private def box5620_14_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram128_run8 0 0 1 9 (45051599095779) true).map Grid.toRows)
private def box5620_14_gram128_right : Option (Grid 12) := box5620_14_gram128_rightRows.map Grid.ofRows
private theorem box5620_14_gram128_right_eq : splitChild? row5620Orientation.signs box5620_14_gram128_run8 0 0 1 9 (45051599095779) true = box5620_14_gram128_right := by decide +kernel

private def box5620_14_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram128_left.bind (run row5620Orientation.signs 8 0xa29595a2a29595a25062603232106592a29192612190))).map Grid.toRows)
private def box5620_14_gram129_run0 : Option (Grid 12) := box5620_14_gram129_run0Rows.map Grid.ofRows
private theorem box5620_14_gram129_run0_eq : (box5620_14_gram128_left.bind (run row5620Orientation.signs 8 0xa29595a2a29595a25062603232106592a29192612190)) = box5620_14_gram129_run0 := by decide +kernel

private def box5620_14_gram129_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram129_run0.bind (run row5620Orientation.signs 3 0xa29595a2a295))).map Grid.toRows)
private def box5620_14_gram129_run8 : Option (Grid 12) := box5620_14_gram129_run8Rows.map Grid.ofRows
private theorem box5620_14_gram129_run8_eq : (box5620_14_gram129_run0.bind (run row5620Orientation.signs 3 0xa29595a2a295)) = box5620_14_gram129_run8 := by decide +kernel

private theorem box5620_14_gram129_run : box5620_14_gram128_left.bind (run row5620Orientation.signs 11 0xa29595a2a29595a25062603232106592a29192612190) = box5620_14_gram129_run8 :=
  run_from_eq row5620Orientation.signs 8 3 0xa29595a2a29595a25062603232106592a29192612190 box5620_14_gram129_run0_eq (box5620_14_gram129_run8_eq)

private def box5620_14_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram129_run8 0 0 7 9 (-107769450782871) false).map Grid.toRows)
private def box5620_14_gram129_left : Option (Grid 12) := box5620_14_gram129_leftRows.map Grid.ofRows
private theorem box5620_14_gram129_left_eq : splitChild? row5620Orientation.signs box5620_14_gram129_run8 0 0 7 9 (-107769450782871) false = box5620_14_gram129_left := by decide +kernel

private def box5620_14_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram129_run8 0 0 7 9 (-107769450782871) true).map Grid.toRows)
private def box5620_14_gram129_right : Option (Grid 12) := box5620_14_gram129_rightRows.map Grid.ofRows
private theorem box5620_14_gram129_right_eq : splitChild? row5620Orientation.signs box5620_14_gram129_run8 0 0 7 9 (-107769450782871) true = box5620_14_gram129_right := by decide +kernel

private def box5620_14_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram129_left.bind (run row5620Orientation.signs 6 0x95a2a29595a2a291a173a397))).map Grid.toRows)
private def box5620_14_gram130_run0 : Option (Grid 12) := box5620_14_gram130_run0Rows.map Grid.ofRows
private theorem box5620_14_gram130_run0_eq : (box5620_14_gram129_left.bind (run row5620Orientation.signs 6 0x95a2a29595a2a291a173a397)) = box5620_14_gram130_run0 := by decide +kernel

private theorem box5620_14_gram130_run : box5620_14_gram129_left.bind (run row5620Orientation.signs 6 0x95a2a29595a2a291a173a397) = box5620_14_gram130_run0 :=
  box5620_14_gram130_run0_eq

private def box5620_14_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram130_run0 0 0 3 9 (-159837880448844) false).map Grid.toRows)
private def box5620_14_gram130_left : Option (Grid 12) := box5620_14_gram130_leftRows.map Grid.ofRows
private theorem box5620_14_gram130_left_eq : splitChild? row5620Orientation.signs box5620_14_gram130_run0 0 0 3 9 (-159837880448844) false = box5620_14_gram130_left := by decide +kernel

private def box5620_14_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram130_run0 0 0 3 9 (-159837880448844) true).map Grid.toRows)
private def box5620_14_gram130_right : Option (Grid 12) := box5620_14_gram130_rightRows.map Grid.ofRows
private theorem box5620_14_gram130_right_eq : splitChild? row5620Orientation.signs box5620_14_gram130_run0 0 0 3 9 (-159837880448844) true = box5620_14_gram130_right := by decide +kernel

private def box5620_14_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram130_left.bind (run row5620Orientation.signs 8 0x72a5a2957293759095a250a2a2919261a097a1936193709390639031))).map Grid.toRows)
private def box5620_14_gram131_run0 : Option (Grid 12) := box5620_14_gram131_run0Rows.map Grid.ofRows
private theorem box5620_14_gram131_run0_eq : (box5620_14_gram130_left.bind (run row5620Orientation.signs 8 0x72a5a2957293759095a250a2a2919261a097a1936193709390639031)) = box5620_14_gram131_run0 := by decide +kernel

private def box5620_14_gram131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram131_run0.bind (run row5620Orientation.signs 6 0x72a5a2957293759095a250a2))).map Grid.toRows)
private def box5620_14_gram131_run8 : Option (Grid 12) := box5620_14_gram131_run8Rows.map Grid.ofRows
private theorem box5620_14_gram131_run8_eq : (box5620_14_gram131_run0.bind (run row5620Orientation.signs 6 0x72a5a2957293759095a250a2)) = box5620_14_gram131_run8 := by decide +kernel

private theorem box5620_14_gram131_run : box5620_14_gram130_left.bind (run row5620Orientation.signs 14 0x72a5a2957293759095a250a2a2919261a097a1936193709390639031) = box5620_14_gram131_run8 :=
  run_from_eq row5620Orientation.signs 8 6 0x72a5a2957293759095a250a2a2919261a097a1936193709390639031 box5620_14_gram131_run0_eq (box5620_14_gram131_run8_eq)

def box5620_14_gram131 : Tree 12 := .close 14 0x72a5a2957293759095a250a2a2919261a097a1936193709390639031
private theorem box5620_14_gram131_checked : box5620_14_gram131.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram130_left = true :=
  Tree.checkToFrom_close_eq box5620_14_gram131_run (by decide +kernel)

private def box5620_14_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram130_right.bind (run row5620Orientation.signs 8 0x72a5729375903210a297329772a5a29595a250a27590a29772a57293a06395a2a291926175902190a3979063))).map Grid.toRows)
private def box5620_14_gram132_run0 : Option (Grid 12) := box5620_14_gram132_run0Rows.map Grid.ofRows
private theorem box5620_14_gram132_run0_eq : (box5620_14_gram130_right.bind (run row5620Orientation.signs 8 0x72a5729375903210a297329772a5a29595a250a27590a29772a57293a06395a2a291926175902190a3979063)) = box5620_14_gram132_run0 := by decide +kernel

private def box5620_14_gram132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram132_run0.bind (run row5620Orientation.signs 8 0x72a5729375903210a297329772a5a29595a250a27590a29772a57293))).map Grid.toRows)
private def box5620_14_gram132_run8 : Option (Grid 12) := box5620_14_gram132_run8Rows.map Grid.ofRows
private theorem box5620_14_gram132_run8_eq : (box5620_14_gram132_run0.bind (run row5620Orientation.signs 8 0x72a5729375903210a297329772a5a29595a250a27590a29772a57293)) = box5620_14_gram132_run8 := by decide +kernel

private def box5620_14_gram132_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram132_run8.bind (run row5620Orientation.signs 6 0x72a5729375903210a2973297))).map Grid.toRows)
private def box5620_14_gram132_run16 : Option (Grid 12) := box5620_14_gram132_run16Rows.map Grid.ofRows
private theorem box5620_14_gram132_run16_eq : (box5620_14_gram132_run8.bind (run row5620Orientation.signs 6 0x72a5729375903210a2973297)) = box5620_14_gram132_run16 := by decide +kernel

private theorem box5620_14_gram132_run : box5620_14_gram130_right.bind (run row5620Orientation.signs 22 0x72a5729375903210a297329772a5a29595a250a27590a29772a57293a06395a2a291926175902190a3979063) = box5620_14_gram132_run16 :=
  run_from_eq row5620Orientation.signs 8 14 0x72a5729375903210a297329772a5a29595a250a27590a29772a57293a06395a2a291926175902190a3979063 box5620_14_gram132_run0_eq (run_from_eq row5620Orientation.signs 8 6 0x72a5729375903210a297329772a5a29595a250a27590a29772a57293 box5620_14_gram132_run8_eq (box5620_14_gram132_run16_eq))

def box5620_14_gram132 : Tree 12 := .close 22 0x72a5729375903210a297329772a5a29595a250a27590a29772a57293a06395a2a291926175902190a3979063
private theorem box5620_14_gram132_checked : box5620_14_gram132.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram130_right = true :=
  Tree.checkToFrom_close_eq box5620_14_gram132_run (by decide +kernel)

def box5620_14_gram130 : Tree 12 := .split 6 0x95a2a29595a2a291a173a397 3 9 (-159837880448844) box5620_14_gram131 box5620_14_gram132
private theorem box5620_14_gram130_checked : box5620_14_gram130.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram129_left = true :=
  Tree.checkToFrom_split_eq box5620_14_gram130_run box5620_14_gram130_left_eq box5620_14_gram130_right_eq box5620_14_gram131_checked box5620_14_gram132_checked

private def box5620_14_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram129_right.bind (run row5620Orientation.signs 8 0x9720927672a5a295729395a2a2919261759092702130321032a772a5a29595a250a29072a2919261759072902130321032a772a5a29595a250a2a2919261759072902130321032a7a29772a5a29595a250626032a29192617590213032a772a595a2506260327590321032a772a5a29595a275907290a29595a26592a29192612190a295a173a06395a25062a29192612190a697a397a197a0976097719676939073))).map Grid.toRows)
private def box5620_14_gram133_run0 : Option (Grid 12) := box5620_14_gram133_run0Rows.map Grid.ofRows
private theorem box5620_14_gram133_run0_eq : (box5620_14_gram129_right.bind (run row5620Orientation.signs 8 0x9720927672a5a295729395a2a2919261759092702130321032a772a5a29595a250a29072a2919261759072902130321032a772a5a29595a250a2a2919261759072902130321032a7a29772a5a29595a250626032a29192617590213032a772a595a2506260327590321032a772a5a29595a275907290a29595a26592a29192612190a295a173a06395a25062a29192612190a697a397a197a0976097719676939073)) = box5620_14_gram133_run0 := by decide +kernel

private def box5620_14_gram133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram133_run0.bind (run row5620Orientation.signs 8 0x9720927672a5a295729395a2a2919261759092702130321032a772a5a29595a250a29072a2919261759072902130321032a772a5a29595a250a2a2919261759072902130321032a7a29772a5a29595a250626032a29192617590213032a772a595a2506260327590321032a772a5a29595a275907290a29595a26592a29192612190a295a173a06395a25062a29192612190))).map Grid.toRows)
private def box5620_14_gram133_run8 : Option (Grid 12) := box5620_14_gram133_run8Rows.map Grid.ofRows
private theorem box5620_14_gram133_run8_eq : (box5620_14_gram133_run0.bind (run row5620Orientation.signs 8 0x9720927672a5a295729395a2a2919261759092702130321032a772a5a29595a250a29072a2919261759072902130321032a772a5a29595a250a2a2919261759072902130321032a7a29772a5a29595a250626032a29192617590213032a772a595a2506260327590321032a772a5a29595a275907290a29595a26592a29192612190a295a173a06395a25062a29192612190)) = box5620_14_gram133_run8 := by decide +kernel

private def box5620_14_gram133_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram133_run8.bind (run row5620Orientation.signs 8 0x9720927672a5a295729395a2a2919261759092702130321032a772a5a29595a250a29072a2919261759072902130321032a772a5a29595a250a2a2919261759072902130321032a7a29772a5a29595a250626032a29192617590213032a772a595a2506260327590321032a772a5a29595a275907290a29595a26592a29192612190))).map Grid.toRows)
private def box5620_14_gram133_run16 : Option (Grid 12) := box5620_14_gram133_run16Rows.map Grid.ofRows
private theorem box5620_14_gram133_run16_eq : (box5620_14_gram133_run8.bind (run row5620Orientation.signs 8 0x9720927672a5a295729395a2a2919261759092702130321032a772a5a29595a250a29072a2919261759072902130321032a772a5a29595a250a2a2919261759072902130321032a7a29772a5a29595a250626032a29192617590213032a772a595a2506260327590321032a772a5a29595a275907290a29595a26592a29192612190)) = box5620_14_gram133_run16 := by decide +kernel

private def box5620_14_gram133_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram133_run16.bind (run row5620Orientation.signs 8 0x9720927672a5a295729395a2a2919261759092702130321032a772a5a29595a250a29072a2919261759072902130321032a772a5a29595a250a2a2919261759072902130321032a7a29772a5a29595a250626032a29192617590213032a772a595a2506260327590321032a772a5a29595a2))).map Grid.toRows)
private def box5620_14_gram133_run24 : Option (Grid 12) := box5620_14_gram133_run24Rows.map Grid.ofRows
private theorem box5620_14_gram133_run24_eq : (box5620_14_gram133_run16.bind (run row5620Orientation.signs 8 0x9720927672a5a295729395a2a2919261759092702130321032a772a5a29595a250a29072a2919261759072902130321032a772a5a29595a250a2a2919261759072902130321032a7a29772a5a29595a250626032a29192617590213032a772a595a2506260327590321032a772a5a29595a2)) = box5620_14_gram133_run24 := by decide +kernel

private def box5620_14_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram133_run24.bind (run row5620Orientation.signs 8 0x9720927672a5a295729395a2a2919261759092702130321032a772a5a29595a250a29072a2919261759072902130321032a772a5a29595a250a2a2919261759072902130321032a7a29772a5a29595a250626032a29192617590213032a772a595a2))).map Grid.toRows)
private def box5620_14_gram133_run32 : Option (Grid 12) := box5620_14_gram133_run32Rows.map Grid.ofRows
private theorem box5620_14_gram133_run32_eq : (box5620_14_gram133_run24.bind (run row5620Orientation.signs 8 0x9720927672a5a295729395a2a2919261759092702130321032a772a5a29595a250a29072a2919261759072902130321032a772a5a29595a250a2a2919261759072902130321032a7a29772a5a29595a250626032a29192617590213032a772a595a2)) = box5620_14_gram133_run32 := by decide +kernel

private def box5620_14_gram133_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram133_run32.bind (run row5620Orientation.signs 8 0x9720927672a5a295729395a2a2919261759092702130321032a772a5a29595a250a29072a2919261759072902130321032a772a5a29595a250a2a2919261759072902130321032a7a29772a5a29595a25062))).map Grid.toRows)
private def box5620_14_gram133_run40 : Option (Grid 12) := box5620_14_gram133_run40Rows.map Grid.ofRows
private theorem box5620_14_gram133_run40_eq : (box5620_14_gram133_run32.bind (run row5620Orientation.signs 8 0x9720927672a5a295729395a2a2919261759092702130321032a772a5a29595a250a29072a2919261759072902130321032a772a5a29595a250a2a2919261759072902130321032a7a29772a5a29595a25062)) = box5620_14_gram133_run40 := by decide +kernel

private def box5620_14_gram133_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram133_run40.bind (run row5620Orientation.signs 8 0x9720927672a5a295729395a2a2919261759092702130321032a772a5a29595a250a29072a2919261759072902130321032a772a5a29595a250a2a291926175907290))).map Grid.toRows)
private def box5620_14_gram133_run48 : Option (Grid 12) := box5620_14_gram133_run48Rows.map Grid.ofRows
private theorem box5620_14_gram133_run48_eq : (box5620_14_gram133_run40.bind (run row5620Orientation.signs 8 0x9720927672a5a295729395a2a2919261759092702130321032a772a5a29595a250a29072a2919261759072902130321032a772a5a29595a250a2a291926175907290)) = box5620_14_gram133_run48 := by decide +kernel

private def box5620_14_gram133_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram133_run48.bind (run row5620Orientation.signs 8 0x9720927672a5a295729395a2a2919261759092702130321032a772a5a29595a250a29072a2919261759072902130321032a7))).map Grid.toRows)
private def box5620_14_gram133_run56 : Option (Grid 12) := box5620_14_gram133_run56Rows.map Grid.ofRows
private theorem box5620_14_gram133_run56_eq : (box5620_14_gram133_run48.bind (run row5620Orientation.signs 8 0x9720927672a5a295729395a2a2919261759092702130321032a772a5a29595a250a29072a2919261759072902130321032a7)) = box5620_14_gram133_run56 := by decide +kernel

private def box5620_14_gram133_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram133_run56.bind (run row5620Orientation.signs 8 0x9720927672a5a295729395a2a2919261759092702130321032a772a5a29595a250a2))).map Grid.toRows)
private def box5620_14_gram133_run64 : Option (Grid 12) := box5620_14_gram133_run64Rows.map Grid.ofRows
private theorem box5620_14_gram133_run64_eq : (box5620_14_gram133_run56.bind (run row5620Orientation.signs 8 0x9720927672a5a295729395a2a2919261759092702130321032a772a5a29595a250a2)) = box5620_14_gram133_run64 := by decide +kernel

private def box5620_14_gram133_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram133_run64.bind (run row5620Orientation.signs 8 0x9720927672a5a295729395a2a29192617590))).map Grid.toRows)
private def box5620_14_gram133_run72 : Option (Grid 12) := box5620_14_gram133_run72Rows.map Grid.ofRows
private theorem box5620_14_gram133_run72_eq : (box5620_14_gram133_run64.bind (run row5620Orientation.signs 8 0x9720927672a5a295729395a2a29192617590)) = box5620_14_gram133_run72 := by decide +kernel

private def box5620_14_gram133_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram133_run72.bind (run row5620Orientation.signs 1 0x9720))).map Grid.toRows)
private def box5620_14_gram133_run80 : Option (Grid 12) := box5620_14_gram133_run80Rows.map Grid.ofRows
private theorem box5620_14_gram133_run80_eq : (box5620_14_gram133_run72.bind (run row5620Orientation.signs 1 0x9720)) = box5620_14_gram133_run80 := by decide +kernel

private theorem box5620_14_gram133_run : box5620_14_gram129_right.bind (run row5620Orientation.signs 81 0x9720927672a5a295729395a2a2919261759092702130321032a772a5a29595a250a29072a2919261759072902130321032a772a5a29595a250a2a2919261759072902130321032a7a29772a5a29595a250626032a29192617590213032a772a595a2506260327590321032a772a5a29595a275907290a29595a26592a29192612190a295a173a06395a25062a29192612190a697a397a197a0976097719676939073) = box5620_14_gram133_run80 :=
  run_from_eq row5620Orientation.signs 8 73 0x9720927672a5a295729395a2a2919261759092702130321032a772a5a29595a250a29072a2919261759072902130321032a772a5a29595a250a2a2919261759072902130321032a7a29772a5a29595a250626032a29192617590213032a772a595a2506260327590321032a772a5a29595a275907290a29595a26592a29192612190a295a173a06395a25062a29192612190a697a397a197a0976097719676939073 box5620_14_gram133_run0_eq (run_from_eq row5620Orientation.signs 8 65 0x9720927672a5a295729395a2a2919261759092702130321032a772a5a29595a250a29072a2919261759072902130321032a772a5a29595a250a2a2919261759072902130321032a7a29772a5a29595a250626032a29192617590213032a772a595a2506260327590321032a772a5a29595a275907290a29595a26592a29192612190a295a173a06395a25062a29192612190 box5620_14_gram133_run8_eq (run_from_eq row5620Orientation.signs 8 57 0x9720927672a5a295729395a2a2919261759092702130321032a772a5a29595a250a29072a2919261759072902130321032a772a5a29595a250a2a2919261759072902130321032a7a29772a5a29595a250626032a29192617590213032a772a595a2506260327590321032a772a5a29595a275907290a29595a26592a29192612190 box5620_14_gram133_run16_eq (run_from_eq row5620Orientation.signs 8 49 0x9720927672a5a295729395a2a2919261759092702130321032a772a5a29595a250a29072a2919261759072902130321032a772a5a29595a250a2a2919261759072902130321032a7a29772a5a29595a250626032a29192617590213032a772a595a2506260327590321032a772a5a29595a2 box5620_14_gram133_run24_eq (run_from_eq row5620Orientation.signs 8 41 0x9720927672a5a295729395a2a2919261759092702130321032a772a5a29595a250a29072a2919261759072902130321032a772a5a29595a250a2a2919261759072902130321032a7a29772a5a29595a250626032a29192617590213032a772a595a2 box5620_14_gram133_run32_eq (run_from_eq row5620Orientation.signs 8 33 0x9720927672a5a295729395a2a2919261759092702130321032a772a5a29595a250a29072a2919261759072902130321032a772a5a29595a250a2a2919261759072902130321032a7a29772a5a29595a25062 box5620_14_gram133_run40_eq (run_from_eq row5620Orientation.signs 8 25 0x9720927672a5a295729395a2a2919261759092702130321032a772a5a29595a250a29072a2919261759072902130321032a772a5a29595a250a2a291926175907290 box5620_14_gram133_run48_eq (run_from_eq row5620Orientation.signs 8 17 0x9720927672a5a295729395a2a2919261759092702130321032a772a5a29595a250a29072a2919261759072902130321032a7 box5620_14_gram133_run56_eq (run_from_eq row5620Orientation.signs 8 9 0x9720927672a5a295729395a2a2919261759092702130321032a772a5a29595a250a2 box5620_14_gram133_run64_eq (run_from_eq row5620Orientation.signs 8 1 0x9720927672a5a295729395a2a29192617590 box5620_14_gram133_run72_eq (box5620_14_gram133_run80_eq))))))))))

def box5620_14_gram133 : Tree 12 := .close 81 0x9720927672a5a295729395a2a2919261759092702130321032a772a5a29595a250a29072a2919261759072902130321032a772a5a29595a250a2a2919261759072902130321032a7a29772a5a29595a250626032a29192617590213032a772a595a2506260327590321032a772a5a29595a275907290a29595a26592a29192612190a295a173a06395a25062a29192612190a697a397a197a0976097719676939073
private theorem box5620_14_gram133_checked : box5620_14_gram133.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram129_right = true :=
  Tree.checkToFrom_close_eq box5620_14_gram133_run (by decide +kernel)

def box5620_14_gram129 : Tree 12 := .split 11 0xa29595a2a29595a25062603232106592a29192612190 7 9 (-107769450782871) box5620_14_gram130 box5620_14_gram133
private theorem box5620_14_gram129_checked : box5620_14_gram129.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram128_left = true :=
  Tree.checkToFrom_split_eq box5620_14_gram129_run box5620_14_gram129_left_eq box5620_14_gram129_right_eq box5620_14_gram130_checked box5620_14_gram133_checked

private def box5620_14_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram128_right.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a291729021903280532053a7839632969286a2958294428395a280625062a29182914291984190418031759021908130321083963296928681944083804395a2659280625062a291829198412190813083969286a2958194804395a28062a2918291984142902190813083969286819480628291984181308062829121908194a19360938043439140919031))).map Grid.toRows)
private def box5620_14_gram134_run0 : Option (Grid 12) := box5620_14_gram134_run0Rows.map Grid.ofRows
private theorem box5620_14_gram134_run0_eq : (box5620_14_gram128_right.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a291729021903280532053a7839632969286a2958294428395a280625062a29182914291984190418031759021908130321083963296928681944083804395a2659280625062a291829198412190813083969286a2958194804395a28062a2918291984142902190813083969286819480628291984181308062829121908194a19360938043439140919031)) = box5620_14_gram134_run0 := by decide +kernel

private def box5620_14_gram134_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram134_run0.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a291729021903280532053a7839632969286a2958294428395a280625062a29182914291984190418031759021908130321083963296928681944083804395a2659280625062a291829198412190813083969286a2958194804395a28062a29182919841429021908130839692868194806282919841813080628291))).map Grid.toRows)
private def box5620_14_gram134_run8 : Option (Grid 12) := box5620_14_gram134_run8Rows.map Grid.ofRows
private theorem box5620_14_gram134_run8_eq : (box5620_14_gram134_run0.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a291729021903280532053a7839632969286a2958294428395a280625062a29182914291984190418031759021908130321083963296928681944083804395a2659280625062a291829198412190813083969286a2958194804395a28062a29182919841429021908130839692868194806282919841813080628291)) = box5620_14_gram134_run8 := by decide +kernel

private def box5620_14_gram134_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram134_run8.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a291729021903280532053a7839632969286a2958294428395a280625062a29182914291984190418031759021908130321083963296928681944083804395a2659280625062a291829198412190813083969286a2958194804395a28062a291829198414290219081308396))).map Grid.toRows)
private def box5620_14_gram134_run16 : Option (Grid 12) := box5620_14_gram134_run16Rows.map Grid.ofRows
private theorem box5620_14_gram134_run16_eq : (box5620_14_gram134_run8.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a291729021903280532053a7839632969286a2958294428395a280625062a29182914291984190418031759021908130321083963296928681944083804395a2659280625062a291829198412190813083969286a2958194804395a28062a291829198414290219081308396)) = box5620_14_gram134_run16 := by decide +kernel

private def box5620_14_gram134_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram134_run16.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a291729021903280532053a7839632969286a2958294428395a280625062a29182914291984190418031759021908130321083963296928681944083804395a2659280625062a291829198412190813083969286a2958194804395a2))).map Grid.toRows)
private def box5620_14_gram134_run24 : Option (Grid 12) := box5620_14_gram134_run24Rows.map Grid.ofRows
private theorem box5620_14_gram134_run24_eq : (box5620_14_gram134_run16.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a291729021903280532053a7839632969286a2958294428395a280625062a29182914291984190418031759021908130321083963296928681944083804395a2659280625062a291829198412190813083969286a2958194804395a2)) = box5620_14_gram134_run24 := by decide +kernel

private def box5620_14_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram134_run24.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a291729021903280532053a7839632969286a2958294428395a280625062a29182914291984190418031759021908130321083963296928681944083804395a2659280625062a29182919841))).map Grid.toRows)
private def box5620_14_gram134_run32 : Option (Grid 12) := box5620_14_gram134_run32Rows.map Grid.ofRows
private theorem box5620_14_gram134_run32_eq : (box5620_14_gram134_run24.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a291729021903280532053a7839632969286a2958294428395a280625062a29182914291984190418031759021908130321083963296928681944083804395a2659280625062a29182919841)) = box5620_14_gram134_run32 := by decide +kernel

private def box5620_14_gram134_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram134_run32.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a291729021903280532053a7839632969286a2958294428395a280625062a29182914291984190418031759021908130321083963296928681944083))).map Grid.toRows)
private def box5620_14_gram134_run40 : Option (Grid 12) := box5620_14_gram134_run40Rows.map Grid.ofRows
private theorem box5620_14_gram134_run40_eq : (box5620_14_gram134_run32.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a291729021903280532053a7839632969286a2958294428395a280625062a29182914291984190418031759021908130321083963296928681944083)) = box5620_14_gram134_run40 := by decide +kernel

private def box5620_14_gram134_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram134_run40.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a291729021903280532053a7839632969286a2958294428395a280625062a291829142919841904180317590))).map Grid.toRows)
private def box5620_14_gram134_run48 : Option (Grid 12) := box5620_14_gram134_run48Rows.map Grid.ofRows
private theorem box5620_14_gram134_run48_eq : (box5620_14_gram134_run40.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a291729021903280532053a7839632969286a2958294428395a280625062a291829142919841904180317590)) = box5620_14_gram134_run48 := by decide +kernel

private def box5620_14_gram134_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram134_run48.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a291729021903280532053a7839632969286a2958294428395a28062))).map Grid.toRows)
private def box5620_14_gram134_run56 : Option (Grid 12) := box5620_14_gram134_run56Rows.map Grid.ofRows
private theorem box5620_14_gram134_run56_eq : (box5620_14_gram134_run48.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a291729021903280532053a7839632969286a2958294428395a28062)) = box5620_14_gram134_run56 := by decide +kernel

private def box5620_14_gram134_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram134_run56.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a291729021903280532053a7))).map Grid.toRows)
private def box5620_14_gram134_run64 : Option (Grid 12) := box5620_14_gram134_run64Rows.map Grid.ofRows
private theorem box5620_14_gram134_run64_eq : (box5620_14_gram134_run56.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a291729021903280532053a7)) = box5620_14_gram134_run64 := by decide +kernel

private def box5620_14_gram134_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram134_run64.bind (run row5620Orientation.signs 4 0x72a5a295759395a2))).map Grid.toRows)
private def box5620_14_gram134_run72 : Option (Grid 12) := box5620_14_gram134_run72Rows.map Grid.ofRows
private theorem box5620_14_gram134_run72_eq : (box5620_14_gram134_run64.bind (run row5620Orientation.signs 4 0x72a5a295759395a2)) = box5620_14_gram134_run72 := by decide +kernel

private theorem box5620_14_gram134_run : box5620_14_gram128_right.bind (run row5620Orientation.signs 76 0x72a5a295759395a253828562a291729021903280532053a7839632969286a2958294428395a280625062a29182914291984190418031759021908130321083963296928681944083804395a2659280625062a291829198412190813083969286a2958194804395a28062a2918291984142902190813083969286819480628291984181308062829121908194a19360938043439140919031) = box5620_14_gram134_run72 :=
  run_from_eq row5620Orientation.signs 8 68 0x72a5a295759395a253828562a291729021903280532053a7839632969286a2958294428395a280625062a29182914291984190418031759021908130321083963296928681944083804395a2659280625062a291829198412190813083969286a2958194804395a28062a2918291984142902190813083969286819480628291984181308062829121908194a19360938043439140919031 box5620_14_gram134_run0_eq (run_from_eq row5620Orientation.signs 8 60 0x72a5a295759395a253828562a291729021903280532053a7839632969286a2958294428395a280625062a29182914291984190418031759021908130321083963296928681944083804395a2659280625062a291829198412190813083969286a2958194804395a28062a29182919841429021908130839692868194806282919841813080628291 box5620_14_gram134_run8_eq (run_from_eq row5620Orientation.signs 8 52 0x72a5a295759395a253828562a291729021903280532053a7839632969286a2958294428395a280625062a29182914291984190418031759021908130321083963296928681944083804395a2659280625062a291829198412190813083969286a2958194804395a28062a291829198414290219081308396 box5620_14_gram134_run16_eq (run_from_eq row5620Orientation.signs 8 44 0x72a5a295759395a253828562a291729021903280532053a7839632969286a2958294428395a280625062a29182914291984190418031759021908130321083963296928681944083804395a2659280625062a291829198412190813083969286a2958194804395a2 box5620_14_gram134_run24_eq (run_from_eq row5620Orientation.signs 8 36 0x72a5a295759395a253828562a291729021903280532053a7839632969286a2958294428395a280625062a29182914291984190418031759021908130321083963296928681944083804395a2659280625062a29182919841 box5620_14_gram134_run32_eq (run_from_eq row5620Orientation.signs 8 28 0x72a5a295759395a253828562a291729021903280532053a7839632969286a2958294428395a280625062a29182914291984190418031759021908130321083963296928681944083 box5620_14_gram134_run40_eq (run_from_eq row5620Orientation.signs 8 20 0x72a5a295759395a253828562a291729021903280532053a7839632969286a2958294428395a280625062a291829142919841904180317590 box5620_14_gram134_run48_eq (run_from_eq row5620Orientation.signs 8 12 0x72a5a295759395a253828562a291729021903280532053a7839632969286a2958294428395a28062 box5620_14_gram134_run56_eq (run_from_eq row5620Orientation.signs 8 4 0x72a5a295759395a253828562a291729021903280532053a7 box5620_14_gram134_run64_eq (box5620_14_gram134_run72_eq)))))))))

def box5620_14_gram134 : Tree 12 := .close 76 0x72a5a295759395a253828562a291729021903280532053a7839632969286a2958294428395a280625062a29182914291984190418031759021908130321083963296928681944083804395a2659280625062a291829198412190813083969286a2958194804395a28062a2918291984142902190813083969286819480628291984181308062829121908194a19360938043439140919031
private theorem box5620_14_gram134_checked : box5620_14_gram134.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram128_right = true :=
  Tree.checkToFrom_close_eq box5620_14_gram134_run (by decide +kernel)

def box5620_14_gram128 : Tree 12 := .split 13 0xa1737163a0638031a697a3978396769390739063984381434391 1 9 (45051599095779) box5620_14_gram129 box5620_14_gram134
private theorem box5620_14_gram128_checked : box5620_14_gram128.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram127_left = true :=
  Tree.checkToFrom_split_eq box5620_14_gram128_run box5620_14_gram128_left_eq box5620_14_gram128_right_eq box5620_14_gram129_checked box5620_14_gram134_checked

private def box5620_14_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram127_right.bind (run row5620Orientation.signs 8 0x506260323210a29390632130321021303210213032102130a3973296))).map Grid.toRows)
private def box5620_14_gram135_run0 : Option (Grid 12) := box5620_14_gram135_run0Rows.map Grid.ofRows
private theorem box5620_14_gram135_run0_eq : (box5620_14_gram127_right.bind (run row5620Orientation.signs 8 0x506260323210a29390632130321021303210213032102130a3973296)) = box5620_14_gram135_run0 := by decide +kernel

private def box5620_14_gram135_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram135_run0.bind (run row5620Orientation.signs 6 0x506260323210a29390632130))).map Grid.toRows)
private def box5620_14_gram135_run8 : Option (Grid 12) := box5620_14_gram135_run8Rows.map Grid.ofRows
private theorem box5620_14_gram135_run8_eq : (box5620_14_gram135_run0.bind (run row5620Orientation.signs 6 0x506260323210a29390632130)) = box5620_14_gram135_run8 := by decide +kernel

private theorem box5620_14_gram135_run : box5620_14_gram127_right.bind (run row5620Orientation.signs 14 0x506260323210a29390632130321021303210213032102130a3973296) = box5620_14_gram135_run8 :=
  run_from_eq row5620Orientation.signs 8 6 0x506260323210a29390632130321021303210213032102130a3973296 box5620_14_gram135_run0_eq (box5620_14_gram135_run8_eq)

private def box5620_14_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram135_run8 0 0 1 9 (45051599095779) false).map Grid.toRows)
private def box5620_14_gram135_left : Option (Grid 12) := box5620_14_gram135_leftRows.map Grid.ofRows
private theorem box5620_14_gram135_left_eq : splitChild? row5620Orientation.signs box5620_14_gram135_run8 0 0 1 9 (45051599095779) false = box5620_14_gram135_left := by decide +kernel

private def box5620_14_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram135_run8 0 0 1 9 (45051599095779) true).map Grid.toRows)
private def box5620_14_gram135_right : Option (Grid 12) := box5620_14_gram135_rightRows.map Grid.ofRows
private theorem box5620_14_gram135_right_eq : splitChild? row5620Orientation.signs box5620_14_gram135_run8 0 0 1 9 (45051599095779) true = box5620_14_gram135_right := by decide +kernel

private def box5620_14_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram135_left.bind (run row5620Orientation.signs 8 0xa297329772a5a295729395a29261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a2957293906395a265926032926175902130a297329772a5a295729395a27590a297329672a5a29595a27590a29772a5a2957293906395a250626032926175903210a29772a5a295729395a2759021303210a297329672a5a2957293906395a26592506260329261759021303210a297329672a5a295a2937293906395a265925062603292617590213032103296a295a293906395a2659250626032a2919261213032103296a29595a26592a291926121303296a295a17395a2926190317190))).map Grid.toRows)
private def box5620_14_gram136_run0 : Option (Grid 12) := box5620_14_gram136_run0Rows.map Grid.ofRows
private theorem box5620_14_gram136_run0_eq : (box5620_14_gram135_left.bind (run row5620Orientation.signs 8 0xa297329772a5a295729395a29261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a2957293906395a265926032926175902130a297329772a5a295729395a27590a297329672a5a29595a27590a29772a5a2957293906395a250626032926175903210a29772a5a295729395a2759021303210a297329672a5a2957293906395a26592506260329261759021303210a297329672a5a295a2937293906395a265925062603292617590213032103296a295a293906395a2659250626032a2919261213032103296a29595a26592a291926121303296a295a17395a2926190317190)) = box5620_14_gram136_run0 := by decide +kernel

private def box5620_14_gram136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram136_run0.bind (run row5620Orientation.signs 8 0xa297329772a5a295729395a29261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a2957293906395a265926032926175902130a297329772a5a295729395a27590a297329672a5a29595a27590a29772a5a2957293906395a250626032926175903210a29772a5a295729395a2759021303210a297329672a5a2957293906395a26592506260329261759021303210a297329672a5a295a2937293906395a265925062603292617590213032103296a295a293906395a2659250626032a2919261213032103296a29595a26592a2919261))).map Grid.toRows)
private def box5620_14_gram136_run8 : Option (Grid 12) := box5620_14_gram136_run8Rows.map Grid.ofRows
private theorem box5620_14_gram136_run8_eq : (box5620_14_gram136_run0.bind (run row5620Orientation.signs 8 0xa297329772a5a295729395a29261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a2957293906395a265926032926175902130a297329772a5a295729395a27590a297329672a5a29595a27590a29772a5a2957293906395a250626032926175903210a29772a5a295729395a2759021303210a297329672a5a2957293906395a26592506260329261759021303210a297329672a5a295a2937293906395a265925062603292617590213032103296a295a293906395a2659250626032a2919261213032103296a29595a26592a2919261)) = box5620_14_gram136_run8 := by decide +kernel

private def box5620_14_gram136_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram136_run8.bind (run row5620Orientation.signs 8 0xa297329772a5a295729395a29261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a2957293906395a265926032926175902130a297329772a5a295729395a27590a297329672a5a29595a27590a29772a5a2957293906395a250626032926175903210a29772a5a295729395a2759021303210a297329672a5a2957293906395a26592506260329261759021303210a297329672a5a295a2937293906395a265925062603292617590213032103296a295a293906395a2659250626032a2919261))).map Grid.toRows)
private def box5620_14_gram136_run16 : Option (Grid 12) := box5620_14_gram136_run16Rows.map Grid.ofRows
private theorem box5620_14_gram136_run16_eq : (box5620_14_gram136_run8.bind (run row5620Orientation.signs 8 0xa297329772a5a295729395a29261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a2957293906395a265926032926175902130a297329772a5a295729395a27590a297329672a5a29595a27590a29772a5a2957293906395a250626032926175903210a29772a5a295729395a2759021303210a297329672a5a2957293906395a26592506260329261759021303210a297329672a5a295a2937293906395a265925062603292617590213032103296a295a293906395a2659250626032a2919261)) = box5620_14_gram136_run16 := by decide +kernel

private def box5620_14_gram136_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram136_run16.bind (run row5620Orientation.signs 8 0xa297329772a5a295729395a29261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a2957293906395a265926032926175902130a297329772a5a295729395a27590a297329672a5a29595a27590a29772a5a2957293906395a250626032926175903210a29772a5a295729395a2759021303210a297329672a5a2957293906395a26592506260329261759021303210a297329672a5a295a2937293906395a265925062603292617590213032103296a295))).map Grid.toRows)
private def box5620_14_gram136_run24 : Option (Grid 12) := box5620_14_gram136_run24Rows.map Grid.ofRows
private theorem box5620_14_gram136_run24_eq : (box5620_14_gram136_run16.bind (run row5620Orientation.signs 8 0xa297329772a5a295729395a29261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a2957293906395a265926032926175902130a297329772a5a295729395a27590a297329672a5a29595a27590a29772a5a2957293906395a250626032926175903210a29772a5a295729395a2759021303210a297329672a5a2957293906395a26592506260329261759021303210a297329672a5a295a2937293906395a265925062603292617590213032103296a295)) = box5620_14_gram136_run24 := by decide +kernel

private def box5620_14_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram136_run24.bind (run row5620Orientation.signs 8 0xa297329772a5a295729395a29261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a2957293906395a265926032926175902130a297329772a5a295729395a27590a297329672a5a29595a27590a29772a5a2957293906395a250626032926175903210a29772a5a295729395a2759021303210a297329672a5a2957293906395a26592506260329261759021303210a297329672a5a295a2937293906395a26592))).map Grid.toRows)
private def box5620_14_gram136_run32 : Option (Grid 12) := box5620_14_gram136_run32Rows.map Grid.ofRows
private theorem box5620_14_gram136_run32_eq : (box5620_14_gram136_run24.bind (run row5620Orientation.signs 8 0xa297329772a5a295729395a29261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a2957293906395a265926032926175902130a297329772a5a295729395a27590a297329672a5a29595a27590a29772a5a2957293906395a250626032926175903210a29772a5a295729395a2759021303210a297329672a5a2957293906395a26592506260329261759021303210a297329672a5a295a2937293906395a26592)) = box5620_14_gram136_run32 := by decide +kernel

private def box5620_14_gram136_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram136_run32.bind (run row5620Orientation.signs 8 0xa297329772a5a295729395a29261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a2957293906395a265926032926175902130a297329772a5a295729395a27590a297329672a5a29595a27590a29772a5a2957293906395a250626032926175903210a29772a5a295729395a2759021303210a297329672a5a2957293906395a26592506260329261759021303210a297))).map Grid.toRows)
private def box5620_14_gram136_run40 : Option (Grid 12) := box5620_14_gram136_run40Rows.map Grid.ofRows
private theorem box5620_14_gram136_run40_eq : (box5620_14_gram136_run32.bind (run row5620Orientation.signs 8 0xa297329772a5a295729395a29261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a2957293906395a265926032926175902130a297329772a5a295729395a27590a297329672a5a29595a27590a29772a5a2957293906395a250626032926175903210a29772a5a295729395a2759021303210a297329672a5a2957293906395a26592506260329261759021303210a297)) = box5620_14_gram136_run40 := by decide +kernel

private def box5620_14_gram136_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram136_run40.bind (run row5620Orientation.signs 8 0xa297329772a5a295729395a29261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a2957293906395a265926032926175902130a297329772a5a295729395a27590a297329672a5a29595a27590a29772a5a2957293906395a250626032926175903210a29772a5a295729395a2759021303210a297329672a5a2957293906395a2))).map Grid.toRows)
private def box5620_14_gram136_run48 : Option (Grid 12) := box5620_14_gram136_run48Rows.map Grid.ofRows
private theorem box5620_14_gram136_run48_eq : (box5620_14_gram136_run40.bind (run row5620Orientation.signs 8 0xa297329772a5a295729395a29261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a2957293906395a265926032926175902130a297329772a5a295729395a27590a297329672a5a29595a27590a29772a5a2957293906395a250626032926175903210a29772a5a295729395a2759021303210a297329672a5a2957293906395a2)) = box5620_14_gram136_run48 := by decide +kernel

private def box5620_14_gram136_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram136_run48.bind (run row5620Orientation.signs 8 0xa297329772a5a295729395a29261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a2957293906395a265926032926175902130a297329772a5a295729395a27590a297329672a5a29595a27590a29772a5a2957293906395a250626032926175903210a29772a5a295729395a275902130))).map Grid.toRows)
private def box5620_14_gram136_run56 : Option (Grid 12) := box5620_14_gram136_run56Rows.map Grid.ofRows
private theorem box5620_14_gram136_run56_eq : (box5620_14_gram136_run48.bind (run row5620Orientation.signs 8 0xa297329772a5a295729395a29261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a2957293906395a265926032926175902130a297329772a5a295729395a27590a297329672a5a29595a27590a29772a5a2957293906395a250626032926175903210a29772a5a295729395a275902130)) = box5620_14_gram136_run56 := by decide +kernel

private def box5620_14_gram136_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram136_run56.bind (run row5620Orientation.signs 8 0xa297329772a5a295729395a29261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a2957293906395a265926032926175902130a297329772a5a295729395a27590a297329672a5a29595a27590a29772a5a2957293906395a25062603292617590))).map Grid.toRows)
private def box5620_14_gram136_run64 : Option (Grid 12) := box5620_14_gram136_run64Rows.map Grid.ofRows
private theorem box5620_14_gram136_run64_eq : (box5620_14_gram136_run56.bind (run row5620Orientation.signs 8 0xa297329772a5a295729395a29261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a2957293906395a265926032926175902130a297329772a5a295729395a27590a297329672a5a29595a27590a29772a5a2957293906395a25062603292617590)) = box5620_14_gram136_run64 := by decide +kernel

private def box5620_14_gram136_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram136_run64.bind (run row5620Orientation.signs 8 0xa297329772a5a295729395a29261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a2957293906395a265926032926175902130a297329772a5a295729395a27590a297329672a5a29595a27590a29772a5))).map Grid.toRows)
private def box5620_14_gram136_run72 : Option (Grid 12) := box5620_14_gram136_run72Rows.map Grid.ofRows
private theorem box5620_14_gram136_run72_eq : (box5620_14_gram136_run64.bind (run row5620Orientation.signs 8 0xa297329772a5a295729395a29261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a2957293906395a265926032926175902130a297329772a5a295729395a27590a297329672a5a29595a27590a29772a5)) = box5620_14_gram136_run72 := by decide +kernel

private def box5620_14_gram136_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram136_run72.bind (run row5620Orientation.signs 8 0xa297329772a5a295729395a29261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a2957293906395a265926032926175902130a297329772a5a295729395a27590))).map Grid.toRows)
private def box5620_14_gram136_run80 : Option (Grid 12) := box5620_14_gram136_run80Rows.map Grid.ofRows
private theorem box5620_14_gram136_run80_eq : (box5620_14_gram136_run72.bind (run row5620Orientation.signs 8 0xa297329772a5a295729395a29261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a2957293906395a265926032926175902130a297329772a5a295729395a27590)) = box5620_14_gram136_run80 := by decide +kernel

private def box5620_14_gram136_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram136_run80.bind (run row5620Orientation.signs 8 0xa297329772a5a295729395a29261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a2957293906395a26592603292617590))).map Grid.toRows)
private def box5620_14_gram136_run88 : Option (Grid 12) := box5620_14_gram136_run88Rows.map Grid.ofRows
private theorem box5620_14_gram136_run88_eq : (box5620_14_gram136_run80.bind (run row5620Orientation.signs 8 0xa297329772a5a295729395a29261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a2957293906395a26592603292617590)) = box5620_14_gram136_run88 := by decide +kernel

private def box5620_14_gram136_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram136_run88.bind (run row5620Orientation.signs 8 0xa297329772a5a295729395a29261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5))).map Grid.toRows)
private def box5620_14_gram136_run96 : Option (Grid 12) := box5620_14_gram136_run96Rows.map Grid.ofRows
private theorem box5620_14_gram136_run96_eq : (box5620_14_gram136_run88.bind (run row5620Orientation.signs 8 0xa297329772a5a295729395a29261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5)) = box5620_14_gram136_run96 := by decide +kernel

private def box5620_14_gram136_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram136_run96.bind (run row5620Orientation.signs 8 0xa297329772a5a295729395a29261759021303210a297329772a5a2957293906395a25062))).map Grid.toRows)
private def box5620_14_gram136_run104 : Option (Grid 12) := box5620_14_gram136_run104Rows.map Grid.ofRows
private theorem box5620_14_gram136_run104_eq : (box5620_14_gram136_run96.bind (run row5620Orientation.signs 8 0xa297329772a5a295729395a29261759021303210a297329772a5a2957293906395a25062)) = box5620_14_gram136_run104 := by decide +kernel

private def box5620_14_gram136_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram136_run104.bind (run row5620Orientation.signs 8 0xa297329772a5a295729395a29261759021303210))).map Grid.toRows)
private def box5620_14_gram136_run112 : Option (Grid 12) := box5620_14_gram136_run112Rows.map Grid.ofRows
private theorem box5620_14_gram136_run112_eq : (box5620_14_gram136_run104.bind (run row5620Orientation.signs 8 0xa297329772a5a295729395a29261759021303210)) = box5620_14_gram136_run112 := by decide +kernel

private def box5620_14_gram136_run120Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram136_run112.bind (run row5620Orientation.signs 2 0xa2973297))).map Grid.toRows)
private def box5620_14_gram136_run120 : Option (Grid 12) := box5620_14_gram136_run120Rows.map Grid.ofRows
private theorem box5620_14_gram136_run120_eq : (box5620_14_gram136_run112.bind (run row5620Orientation.signs 2 0xa2973297)) = box5620_14_gram136_run120 := by decide +kernel

private theorem box5620_14_gram136_run : box5620_14_gram135_left.bind (run row5620Orientation.signs 122 0xa297329772a5a295729395a29261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a2957293906395a265926032926175902130a297329772a5a295729395a27590a297329672a5a29595a27590a29772a5a2957293906395a250626032926175903210a29772a5a295729395a2759021303210a297329672a5a2957293906395a26592506260329261759021303210a297329672a5a295a2937293906395a265925062603292617590213032103296a295a293906395a2659250626032a2919261213032103296a29595a26592a291926121303296a295a17395a2926190317190) = box5620_14_gram136_run120 :=
  run_from_eq row5620Orientation.signs 8 114 0xa297329772a5a295729395a29261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a2957293906395a265926032926175902130a297329772a5a295729395a27590a297329672a5a29595a27590a29772a5a2957293906395a250626032926175903210a29772a5a295729395a2759021303210a297329672a5a2957293906395a26592506260329261759021303210a297329672a5a295a2937293906395a265925062603292617590213032103296a295a293906395a2659250626032a2919261213032103296a29595a26592a291926121303296a295a17395a2926190317190 box5620_14_gram136_run0_eq (run_from_eq row5620Orientation.signs 8 106 0xa297329772a5a295729395a29261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a2957293906395a265926032926175902130a297329772a5a295729395a27590a297329672a5a29595a27590a29772a5a2957293906395a250626032926175903210a29772a5a295729395a2759021303210a297329672a5a2957293906395a26592506260329261759021303210a297329672a5a295a2937293906395a265925062603292617590213032103296a295a293906395a2659250626032a2919261213032103296a29595a26592a2919261 box5620_14_gram136_run8_eq (run_from_eq row5620Orientation.signs 8 98 0xa297329772a5a295729395a29261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a2957293906395a265926032926175902130a297329772a5a295729395a27590a297329672a5a29595a27590a29772a5a2957293906395a250626032926175903210a29772a5a295729395a2759021303210a297329672a5a2957293906395a26592506260329261759021303210a297329672a5a295a2937293906395a265925062603292617590213032103296a295a293906395a2659250626032a2919261 box5620_14_gram136_run16_eq (run_from_eq row5620Orientation.signs 8 90 0xa297329772a5a295729395a29261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a2957293906395a265926032926175902130a297329772a5a295729395a27590a297329672a5a29595a27590a29772a5a2957293906395a250626032926175903210a29772a5a295729395a2759021303210a297329672a5a2957293906395a26592506260329261759021303210a297329672a5a295a2937293906395a265925062603292617590213032103296a295 box5620_14_gram136_run24_eq (run_from_eq row5620Orientation.signs 8 82 0xa297329772a5a295729395a29261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a2957293906395a265926032926175902130a297329772a5a295729395a27590a297329672a5a29595a27590a29772a5a2957293906395a250626032926175903210a29772a5a295729395a2759021303210a297329672a5a2957293906395a26592506260329261759021303210a297329672a5a295a2937293906395a26592 box5620_14_gram136_run32_eq (run_from_eq row5620Orientation.signs 8 74 0xa297329772a5a295729395a29261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a2957293906395a265926032926175902130a297329772a5a295729395a27590a297329672a5a29595a27590a29772a5a2957293906395a250626032926175903210a29772a5a295729395a2759021303210a297329672a5a2957293906395a26592506260329261759021303210a297 box5620_14_gram136_run40_eq (run_from_eq row5620Orientation.signs 8 66 0xa297329772a5a295729395a29261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a2957293906395a265926032926175902130a297329772a5a295729395a27590a297329672a5a29595a27590a29772a5a2957293906395a250626032926175903210a29772a5a295729395a2759021303210a297329672a5a2957293906395a2 box5620_14_gram136_run48_eq (run_from_eq row5620Orientation.signs 8 58 0xa297329772a5a295729395a29261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a2957293906395a265926032926175902130a297329772a5a295729395a27590a297329672a5a29595a27590a29772a5a2957293906395a250626032926175903210a29772a5a295729395a275902130 box5620_14_gram136_run56_eq (run_from_eq row5620Orientation.signs 8 50 0xa297329772a5a295729395a29261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a2957293906395a265926032926175902130a297329772a5a295729395a27590a297329672a5a29595a27590a29772a5a2957293906395a25062603292617590 box5620_14_gram136_run64_eq (run_from_eq row5620Orientation.signs 8 42 0xa297329772a5a295729395a29261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a2957293906395a265926032926175902130a297329772a5a295729395a27590a297329672a5a29595a27590a29772a5 box5620_14_gram136_run72_eq (run_from_eq row5620Orientation.signs 8 34 0xa297329772a5a295729395a29261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a2957293906395a265926032926175902130a297329772a5a295729395a27590 box5620_14_gram136_run80_eq (run_from_eq row5620Orientation.signs 8 26 0xa297329772a5a295729395a29261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a2957293906395a26592603292617590 box5620_14_gram136_run88_eq (run_from_eq row5620Orientation.signs 8 18 0xa297329772a5a295729395a29261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5 box5620_14_gram136_run96_eq (run_from_eq row5620Orientation.signs 8 10 0xa297329772a5a295729395a29261759021303210a297329772a5a2957293906395a25062 box5620_14_gram136_run104_eq (run_from_eq row5620Orientation.signs 8 2 0xa297329772a5a295729395a29261759021303210 box5620_14_gram136_run112_eq (box5620_14_gram136_run120_eq)))))))))))))))

private def box5620_14_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram136_run120 0 0 7 9 (-107769450782871) false).map Grid.toRows)
private def box5620_14_gram136_left : Option (Grid 12) := box5620_14_gram136_leftRows.map Grid.ofRows
private theorem box5620_14_gram136_left_eq : splitChild? row5620Orientation.signs box5620_14_gram136_run120 0 0 7 9 (-107769450782871) false = box5620_14_gram136_left := by decide +kernel

private def box5620_14_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram136_run120 0 0 7 9 (-107769450782871) true).map Grid.toRows)
private def box5620_14_gram136_right : Option (Grid 12) := box5620_14_gram136_rightRows.map Grid.ofRows
private theorem box5620_14_gram136_right_eq : splitChild? row5620Orientation.signs box5620_14_gram136_run120 0 0 7 9 (-107769450782871) true = box5620_14_gram136_right := by decide +kernel

private def box5620_14_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram136_left.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729392737192759021303210))).map Grid.toRows)
private def box5620_14_gram137_run0 : Option (Grid 12) := box5620_14_gram137_run0Rows.map Grid.ofRows
private theorem box5620_14_gram137_run0_eq : (box5620_14_gram136_left.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729392737192759021303210)) = box5620_14_gram137_run0 := by decide +kernel

private def box5620_14_gram137_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram137_run0.bind (run row5620Orientation.signs 4 0x7132213032103297))).map Grid.toRows)
private def box5620_14_gram137_run8 : Option (Grid 12) := box5620_14_gram137_run8Rows.map Grid.ofRows
private theorem box5620_14_gram137_run8_eq : (box5620_14_gram137_run0.bind (run row5620Orientation.signs 4 0x7132213032103297)) = box5620_14_gram137_run8 := by decide +kernel

private theorem box5620_14_gram137_run : box5620_14_gram136_left.bind (run row5620Orientation.signs 12 0x713221303210329772a5a295729392737192759021303210) = box5620_14_gram137_run8 :=
  run_from_eq row5620Orientation.signs 8 4 0x713221303210329772a5a295729392737192759021303210 box5620_14_gram137_run0_eq (box5620_14_gram137_run8_eq)

def box5620_14_gram137 : Tree 12 := .close 12 0x713221303210329772a5a295729392737192759021303210
private theorem box5620_14_gram137_checked : box5620_14_gram137.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram136_left = true :=
  Tree.checkToFrom_close_eq box5620_14_gram137_run (by decide +kernel)

private def box5620_14_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram136_right.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192759021303210))).map Grid.toRows)
private def box5620_14_gram138_run0 : Option (Grid 12) := box5620_14_gram138_run0Rows.map Grid.ofRows
private theorem box5620_14_gram138_run0_eq : (box5620_14_gram136_right.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192759021303210)) = box5620_14_gram138_run0 := by decide +kernel

private def box5620_14_gram138_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram138_run0.bind (run row5620Orientation.signs 4 0x7132213032103297))).map Grid.toRows)
private def box5620_14_gram138_run8 : Option (Grid 12) := box5620_14_gram138_run8Rows.map Grid.ofRows
private theorem box5620_14_gram138_run8_eq : (box5620_14_gram138_run0.bind (run row5620Orientation.signs 4 0x7132213032103297)) = box5620_14_gram138_run8 := by decide +kernel

private theorem box5620_14_gram138_run : box5620_14_gram136_right.bind (run row5620Orientation.signs 12 0x713221303210329772a5a295729395a27192759021303210) = box5620_14_gram138_run8 :=
  run_from_eq row5620Orientation.signs 8 4 0x713221303210329772a5a295729395a27192759021303210 box5620_14_gram138_run0_eq (box5620_14_gram138_run8_eq)

def box5620_14_gram138 : Tree 12 := .close 12 0x713221303210329772a5a295729395a27192759021303210
private theorem box5620_14_gram138_checked : box5620_14_gram138.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram136_right = true :=
  Tree.checkToFrom_close_eq box5620_14_gram138_run (by decide +kernel)

def box5620_14_gram136 : Tree 12 := .split 122 0xa297329772a5a295729395a29261759021303210a297329772a5a2957293906395a2506260329261759021303210a297329772a5a2957293906395a265926032926175902130a297329772a5a295729395a27590a297329672a5a29595a27590a29772a5a2957293906395a250626032926175903210a29772a5a295729395a2759021303210a297329672a5a2957293906395a26592506260329261759021303210a297329672a5a295a2937293906395a265925062603292617590213032103296a295a293906395a2659250626032a2919261213032103296a29595a26592a291926121303296a295a17395a2926190317190 7 9 (-107769450782871) box5620_14_gram137 box5620_14_gram138
private theorem box5620_14_gram136_checked : box5620_14_gram136.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram135_left = true :=
  Tree.checkToFrom_split_eq box5620_14_gram136_run box5620_14_gram136_left_eq box5620_14_gram136_right_eq box5620_14_gram137_checked box5620_14_gram138_checked

private theorem box5620_14_gram139_run : box5620_14_gram135_right.bind (run row5620Orientation.signs 0 0x0) = box5620_14_gram135_right :=
  run_from_zero row5620Orientation.signs 0 box5620_14_gram135_right

private def box5620_14_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram135_right 0 0 7 9 (-107769450782871) false).map Grid.toRows)
private def box5620_14_gram139_left : Option (Grid 12) := box5620_14_gram139_leftRows.map Grid.ofRows
private theorem box5620_14_gram139_left_eq : splitChild? row5620Orientation.signs box5620_14_gram135_right 0 0 7 9 (-107769450782871) false = box5620_14_gram139_left := by decide +kernel

private def box5620_14_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram135_right 0 0 7 9 (-107769450782871) true).map Grid.toRows)
private def box5620_14_gram139_right : Option (Grid 12) := box5620_14_gram139_rightRows.map Grid.ofRows
private theorem box5620_14_gram139_right_eq : splitChild? row5620Orientation.signs box5620_14_gram135_right 0 0 7 9 (-107769450782871) true = box5620_14_gram139_right := by decide +kernel

private def box5620_14_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram139_left.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2a29595a2a293a397))).map Grid.toRows)
private def box5620_14_gram140_run0 : Option (Grid 12) := box5620_14_gram140_run0Rows.map Grid.ofRows
private theorem box5620_14_gram140_run0_eq : (box5620_14_gram139_left.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2a29595a2a293a397)) = box5620_14_gram140_run0 := by decide +kernel

private theorem box5620_14_gram140_run : box5620_14_gram139_left.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2a29595a2a293a397) = box5620_14_gram140_run0 :=
  box5620_14_gram140_run0_eq

private def box5620_14_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram140_run0 0 0 3 9 (-140041263931378) false).map Grid.toRows)
private def box5620_14_gram140_left : Option (Grid 12) := box5620_14_gram140_leftRows.map Grid.ofRows
private theorem box5620_14_gram140_left_eq : splitChild? row5620Orientation.signs box5620_14_gram140_run0 0 0 3 9 (-140041263931378) false = box5620_14_gram140_left := by decide +kernel

private def box5620_14_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram140_run0 0 0 3 9 (-140041263931378) true).map Grid.toRows)
private def box5620_14_gram140_right : Option (Grid 12) := box5620_14_gram140_rightRows.map Grid.ofRows
private theorem box5620_14_gram140_right_eq : splitChild? row5620Orientation.signs box5620_14_gram140_run0 0 0 3 9 (-140041263931378) true = box5620_14_gram140_right := by decide +kernel

private def box5620_14_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram140_left.bind (run row5620Orientation.signs 8 0x973232103297927672a5a295729395a2759021303210a297329772a5a295729395a250a275902130a297329772a5a29595a27590a29772a5a29595a27590a295a293a06395a2a697a3977693a293729390639031))).map Grid.toRows)
private def box5620_14_gram141_run0 : Option (Grid 12) := box5620_14_gram141_run0Rows.map Grid.ofRows
private theorem box5620_14_gram141_run0_eq : (box5620_14_gram140_left.bind (run row5620Orientation.signs 8 0x973232103297927672a5a295729395a2759021303210a297329772a5a295729395a250a275902130a297329772a5a29595a27590a29772a5a29595a27590a295a293a06395a2a697a3977693a293729390639031)) = box5620_14_gram141_run0 := by decide +kernel

private def box5620_14_gram141_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram141_run0.bind (run row5620Orientation.signs 8 0x973232103297927672a5a295729395a2759021303210a297329772a5a295729395a250a275902130a297329772a5a29595a27590a29772a5a29595a27590a295a293a063))).map Grid.toRows)
private def box5620_14_gram141_run8 : Option (Grid 12) := box5620_14_gram141_run8Rows.map Grid.ofRows
private theorem box5620_14_gram141_run8_eq : (box5620_14_gram141_run0.bind (run row5620Orientation.signs 8 0x973232103297927672a5a295729395a2759021303210a297329772a5a295729395a250a275902130a297329772a5a29595a27590a29772a5a29595a27590a295a293a063)) = box5620_14_gram141_run8 := by decide +kernel

private def box5620_14_gram141_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram141_run8.bind (run row5620Orientation.signs 8 0x973232103297927672a5a295729395a2759021303210a297329772a5a295729395a250a275902130a297329772a5a29595a27590))).map Grid.toRows)
private def box5620_14_gram141_run16 : Option (Grid 12) := box5620_14_gram141_run16Rows.map Grid.ofRows
private theorem box5620_14_gram141_run16_eq : (box5620_14_gram141_run8.bind (run row5620Orientation.signs 8 0x973232103297927672a5a295729395a2759021303210a297329772a5a295729395a250a275902130a297329772a5a29595a27590)) = box5620_14_gram141_run16 := by decide +kernel

private def box5620_14_gram141_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram141_run16.bind (run row5620Orientation.signs 8 0x973232103297927672a5a295729395a2759021303210a297329772a5a295729395a250a2))).map Grid.toRows)
private def box5620_14_gram141_run24 : Option (Grid 12) := box5620_14_gram141_run24Rows.map Grid.ofRows
private theorem box5620_14_gram141_run24_eq : (box5620_14_gram141_run16.bind (run row5620Orientation.signs 8 0x973232103297927672a5a295729395a2759021303210a297329772a5a295729395a250a2)) = box5620_14_gram141_run24 := by decide +kernel

private def box5620_14_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram141_run24.bind (run row5620Orientation.signs 8 0x973232103297927672a5a295729395a275902130))).map Grid.toRows)
private def box5620_14_gram141_run32 : Option (Grid 12) := box5620_14_gram141_run32Rows.map Grid.ofRows
private theorem box5620_14_gram141_run32_eq : (box5620_14_gram141_run24.bind (run row5620Orientation.signs 8 0x973232103297927672a5a295729395a275902130)) = box5620_14_gram141_run32 := by decide +kernel

private def box5620_14_gram141_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram141_run32.bind (run row5620Orientation.signs 2 0x97323210))).map Grid.toRows)
private def box5620_14_gram141_run40 : Option (Grid 12) := box5620_14_gram141_run40Rows.map Grid.ofRows
private theorem box5620_14_gram141_run40_eq : (box5620_14_gram141_run32.bind (run row5620Orientation.signs 2 0x97323210)) = box5620_14_gram141_run40 := by decide +kernel

private theorem box5620_14_gram141_run : box5620_14_gram140_left.bind (run row5620Orientation.signs 42 0x973232103297927672a5a295729395a2759021303210a297329772a5a295729395a250a275902130a297329772a5a29595a27590a29772a5a29595a27590a295a293a06395a2a697a3977693a293729390639031) = box5620_14_gram141_run40 :=
  run_from_eq row5620Orientation.signs 8 34 0x973232103297927672a5a295729395a2759021303210a297329772a5a295729395a250a275902130a297329772a5a29595a27590a29772a5a29595a27590a295a293a06395a2a697a3977693a293729390639031 box5620_14_gram141_run0_eq (run_from_eq row5620Orientation.signs 8 26 0x973232103297927672a5a295729395a2759021303210a297329772a5a295729395a250a275902130a297329772a5a29595a27590a29772a5a29595a27590a295a293a063 box5620_14_gram141_run8_eq (run_from_eq row5620Orientation.signs 8 18 0x973232103297927672a5a295729395a2759021303210a297329772a5a295729395a250a275902130a297329772a5a29595a27590 box5620_14_gram141_run16_eq (run_from_eq row5620Orientation.signs 8 10 0x973232103297927672a5a295729395a2759021303210a297329772a5a295729395a250a2 box5620_14_gram141_run24_eq (run_from_eq row5620Orientation.signs 8 2 0x973232103297927672a5a295729395a275902130 box5620_14_gram141_run32_eq (box5620_14_gram141_run40_eq)))))

def box5620_14_gram141 : Tree 12 := .close 42 0x973232103297927672a5a295729395a2759021303210a297329772a5a295729395a250a275902130a297329772a5a29595a27590a29772a5a29595a27590a295a293a06395a2a697a3977693a293729390639031
private theorem box5620_14_gram141_checked : box5620_14_gram141.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram140_left = true :=
  Tree.checkToFrom_close_eq box5620_14_gram141_run (by decide +kernel)

private def box5620_14_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram140_right.bind (run row5620Orientation.signs 8 0x763232103297927672a5a295729395a275902130a297329772a5906395a250a2603275903210a295a2937293a063906395a2603221303210a295a29395a2506260322130a697a39732967693a293))).map Grid.toRows)
private def box5620_14_gram142_run0 : Option (Grid 12) := box5620_14_gram142_run0Rows.map Grid.ofRows
private theorem box5620_14_gram142_run0_eq : (box5620_14_gram140_right.bind (run row5620Orientation.signs 8 0x763232103297927672a5a295729395a275902130a297329772a5906395a250a2603275903210a295a2937293a063906395a2603221303210a295a29395a2506260322130a697a39732967693a293)) = box5620_14_gram142_run0 := by decide +kernel

private def box5620_14_gram142_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram142_run0.bind (run row5620Orientation.signs 8 0x763232103297927672a5a295729395a275902130a297329772a5906395a250a2603275903210a295a2937293a063906395a2603221303210a295a29395a2))).map Grid.toRows)
private def box5620_14_gram142_run8 : Option (Grid 12) := box5620_14_gram142_run8Rows.map Grid.ofRows
private theorem box5620_14_gram142_run8_eq : (box5620_14_gram142_run0.bind (run row5620Orientation.signs 8 0x763232103297927672a5a295729395a275902130a297329772a5906395a250a2603275903210a295a2937293a063906395a2603221303210a295a29395a2)) = box5620_14_gram142_run8 := by decide +kernel

private def box5620_14_gram142_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram142_run8.bind (run row5620Orientation.signs 8 0x763232103297927672a5a295729395a275902130a297329772a5906395a250a2603275903210a295a2937293a063))).map Grid.toRows)
private def box5620_14_gram142_run16 : Option (Grid 12) := box5620_14_gram142_run16Rows.map Grid.ofRows
private theorem box5620_14_gram142_run16_eq : (box5620_14_gram142_run8.bind (run row5620Orientation.signs 8 0x763232103297927672a5a295729395a275902130a297329772a5906395a250a2603275903210a295a2937293a063)) = box5620_14_gram142_run16 := by decide +kernel

private def box5620_14_gram142_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram142_run16.bind (run row5620Orientation.signs 8 0x763232103297927672a5a295729395a275902130a297329772a5906395a2))).map Grid.toRows)
private def box5620_14_gram142_run24 : Option (Grid 12) := box5620_14_gram142_run24Rows.map Grid.ofRows
private theorem box5620_14_gram142_run24_eq : (box5620_14_gram142_run16.bind (run row5620Orientation.signs 8 0x763232103297927672a5a295729395a275902130a297329772a5906395a2)) = box5620_14_gram142_run24 := by decide +kernel

private def box5620_14_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram142_run24.bind (run row5620Orientation.signs 7 0x763232103297927672a5a2957293))).map Grid.toRows)
private def box5620_14_gram142_run32 : Option (Grid 12) := box5620_14_gram142_run32Rows.map Grid.ofRows
private theorem box5620_14_gram142_run32_eq : (box5620_14_gram142_run24.bind (run row5620Orientation.signs 7 0x763232103297927672a5a2957293)) = box5620_14_gram142_run32 := by decide +kernel

private theorem box5620_14_gram142_run : box5620_14_gram140_right.bind (run row5620Orientation.signs 39 0x763232103297927672a5a295729395a275902130a297329772a5906395a250a2603275903210a295a2937293a063906395a2603221303210a295a29395a2506260322130a697a39732967693a293) = box5620_14_gram142_run32 :=
  run_from_eq row5620Orientation.signs 8 31 0x763232103297927672a5a295729395a275902130a297329772a5906395a250a2603275903210a295a2937293a063906395a2603221303210a295a29395a2506260322130a697a39732967693a293 box5620_14_gram142_run0_eq (run_from_eq row5620Orientation.signs 8 23 0x763232103297927672a5a295729395a275902130a297329772a5906395a250a2603275903210a295a2937293a063906395a2603221303210a295a29395a2 box5620_14_gram142_run8_eq (run_from_eq row5620Orientation.signs 8 15 0x763232103297927672a5a295729395a275902130a297329772a5906395a250a2603275903210a295a2937293a063 box5620_14_gram142_run16_eq (run_from_eq row5620Orientation.signs 8 7 0x763232103297927672a5a295729395a275902130a297329772a5906395a2 box5620_14_gram142_run24_eq (box5620_14_gram142_run32_eq))))

def box5620_14_gram142 : Tree 12 := .close 39 0x763232103297927672a5a295729395a275902130a297329772a5906395a250a2603275903210a295a2937293a063906395a2603221303210a295a29395a2506260322130a697a39732967693a293
private theorem box5620_14_gram142_checked : box5620_14_gram142.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram140_right = true :=
  Tree.checkToFrom_close_eq box5620_14_gram142_run (by decide +kernel)

def box5620_14_gram140 : Tree 12 := .split 8 0xa29595a2a29595a2a29595a2a293a397 3 9 (-140041263931378) box5620_14_gram141 box5620_14_gram142
private theorem box5620_14_gram140_checked : box5620_14_gram140.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram139_left = true :=
  Tree.checkToFrom_split_eq box5620_14_gram140_run box5620_14_gram140_left_eq box5620_14_gram140_right_eq box5620_14_gram141_checked box5620_14_gram142_checked

private def box5620_14_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram139_right.bind (run row5620Orientation.signs 6 0xa29595a2a29595a2a293a397))).map Grid.toRows)
private def box5620_14_gram143_run0 : Option (Grid 12) := box5620_14_gram143_run0Rows.map Grid.ofRows
private theorem box5620_14_gram143_run0_eq : (box5620_14_gram139_right.bind (run row5620Orientation.signs 6 0xa29595a2a29595a2a293a397)) = box5620_14_gram143_run0 := by decide +kernel

private theorem box5620_14_gram143_run : box5620_14_gram139_right.bind (run row5620Orientation.signs 6 0xa29595a2a29595a2a293a397) = box5620_14_gram143_run0 :=
  box5620_14_gram143_run0_eq

private def box5620_14_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram143_run0 0 0 3 9 (-140041263931378) false).map Grid.toRows)
private def box5620_14_gram143_left : Option (Grid 12) := box5620_14_gram143_leftRows.map Grid.ofRows
private theorem box5620_14_gram143_left_eq : splitChild? row5620Orientation.signs box5620_14_gram143_run0 0 0 3 9 (-140041263931378) false = box5620_14_gram143_left := by decide +kernel

private def box5620_14_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram143_run0 0 0 3 9 (-140041263931378) true).map Grid.toRows)
private def box5620_14_gram143_right : Option (Grid 12) := box5620_14_gram143_rightRows.map Grid.ofRows
private theorem box5620_14_gram143_right_eq : splitChild? row5620Orientation.signs box5620_14_gram143_run0 0 0 3 9 (-140041263931378) true = box5620_14_gram143_right := by decide +kernel

private def box5620_14_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram143_left.bind (run row5620Orientation.signs 8 0x9273321072a5a29595a275902130a297329772a5a29595a250a27590a29772a5a29595a25062759065a7a29772a5729395a25062759065a7a295a293a06395a2506275903210a295a293607395a22190a697a3977693a29390739063))).map Grid.toRows)
private def box5620_14_gram144_run0 : Option (Grid 12) := box5620_14_gram144_run0Rows.map Grid.ofRows
private theorem box5620_14_gram144_run0_eq : (box5620_14_gram143_left.bind (run row5620Orientation.signs 8 0x9273321072a5a29595a275902130a297329772a5a29595a250a27590a29772a5a29595a25062759065a7a29772a5729395a25062759065a7a295a293a06395a2506275903210a295a293607395a22190a697a3977693a29390739063)) = box5620_14_gram144_run0 := by decide +kernel

private def box5620_14_gram144_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram144_run0.bind (run row5620Orientation.signs 8 0x9273321072a5a29595a275902130a297329772a5a29595a250a27590a29772a5a29595a25062759065a7a29772a5729395a25062759065a7a295a293a06395a2506275903210a295a2936073))).map Grid.toRows)
private def box5620_14_gram144_run8 : Option (Grid 12) := box5620_14_gram144_run8Rows.map Grid.ofRows
private theorem box5620_14_gram144_run8_eq : (box5620_14_gram144_run0.bind (run row5620Orientation.signs 8 0x9273321072a5a29595a275902130a297329772a5a29595a250a27590a29772a5a29595a25062759065a7a29772a5729395a25062759065a7a295a293a06395a2506275903210a295a2936073)) = box5620_14_gram144_run8 := by decide +kernel

private def box5620_14_gram144_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram144_run8.bind (run row5620Orientation.signs 8 0x9273321072a5a29595a275902130a297329772a5a29595a250a27590a29772a5a29595a25062759065a7a29772a5729395a25062759065a7a295a293))).map Grid.toRows)
private def box5620_14_gram144_run16 : Option (Grid 12) := box5620_14_gram144_run16Rows.map Grid.ofRows
private theorem box5620_14_gram144_run16_eq : (box5620_14_gram144_run8.bind (run row5620Orientation.signs 8 0x9273321072a5a29595a275902130a297329772a5a29595a250a27590a29772a5a29595a25062759065a7a29772a5729395a25062759065a7a295a293)) = box5620_14_gram144_run16 := by decide +kernel

private def box5620_14_gram144_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram144_run16.bind (run row5620Orientation.signs 8 0x9273321072a5a29595a275902130a297329772a5a29595a250a27590a29772a5a29595a25062759065a7a297))).map Grid.toRows)
private def box5620_14_gram144_run24 : Option (Grid 12) := box5620_14_gram144_run24Rows.map Grid.ofRows
private theorem box5620_14_gram144_run24_eq : (box5620_14_gram144_run16.bind (run row5620Orientation.signs 8 0x9273321072a5a29595a275902130a297329772a5a29595a250a27590a29772a5a29595a25062759065a7a297)) = box5620_14_gram144_run24 := by decide +kernel

private def box5620_14_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram144_run24.bind (run row5620Orientation.signs 8 0x9273321072a5a29595a275902130a297329772a5a29595a250a27590))).map Grid.toRows)
private def box5620_14_gram144_run32 : Option (Grid 12) := box5620_14_gram144_run32Rows.map Grid.ofRows
private theorem box5620_14_gram144_run32_eq : (box5620_14_gram144_run24.bind (run row5620Orientation.signs 8 0x9273321072a5a29595a275902130a297329772a5a29595a250a27590)) = box5620_14_gram144_run32 := by decide +kernel

private def box5620_14_gram144_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram144_run32.bind (run row5620Orientation.signs 6 0x9273321072a5a29595a27590))).map Grid.toRows)
private def box5620_14_gram144_run40 : Option (Grid 12) := box5620_14_gram144_run40Rows.map Grid.ofRows
private theorem box5620_14_gram144_run40_eq : (box5620_14_gram144_run32.bind (run row5620Orientation.signs 6 0x9273321072a5a29595a27590)) = box5620_14_gram144_run40 := by decide +kernel

private theorem box5620_14_gram144_run : box5620_14_gram143_left.bind (run row5620Orientation.signs 46 0x9273321072a5a29595a275902130a297329772a5a29595a250a27590a29772a5a29595a25062759065a7a29772a5729395a25062759065a7a295a293a06395a2506275903210a295a293607395a22190a697a3977693a29390739063) = box5620_14_gram144_run40 :=
  run_from_eq row5620Orientation.signs 8 38 0x9273321072a5a29595a275902130a297329772a5a29595a250a27590a29772a5a29595a25062759065a7a29772a5729395a25062759065a7a295a293a06395a2506275903210a295a293607395a22190a697a3977693a29390739063 box5620_14_gram144_run0_eq (run_from_eq row5620Orientation.signs 8 30 0x9273321072a5a29595a275902130a297329772a5a29595a250a27590a29772a5a29595a25062759065a7a29772a5729395a25062759065a7a295a293a06395a2506275903210a295a2936073 box5620_14_gram144_run8_eq (run_from_eq row5620Orientation.signs 8 22 0x9273321072a5a29595a275902130a297329772a5a29595a250a27590a29772a5a29595a25062759065a7a29772a5729395a25062759065a7a295a293 box5620_14_gram144_run16_eq (run_from_eq row5620Orientation.signs 8 14 0x9273321072a5a29595a275902130a297329772a5a29595a250a27590a29772a5a29595a25062759065a7a297 box5620_14_gram144_run24_eq (run_from_eq row5620Orientation.signs 8 6 0x9273321072a5a29595a275902130a297329772a5a29595a250a27590 box5620_14_gram144_run32_eq (box5620_14_gram144_run40_eq)))))

def box5620_14_gram144 : Tree 12 := .close 46 0x9273321072a5a29595a275902130a297329772a5a29595a250a27590a29772a5a29595a25062759065a7a29772a5729395a25062759065a7a295a293a06395a2506275903210a295a293607395a22190a697a3977693a29390739063
private theorem box5620_14_gram144_checked : box5620_14_gram144.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram143_left = true :=
  Tree.checkToFrom_close_eq box5620_14_gram144_run (by decide +kernel)

private def box5620_14_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram143_right.bind (run row5620Orientation.signs 8 0x72a5a295759095a250a2a29772a57590a2937293906395a260323210a293a063506260322130a3973296a693))).map Grid.toRows)
private def box5620_14_gram145_run0 : Option (Grid 12) := box5620_14_gram145_run0Rows.map Grid.ofRows
private theorem box5620_14_gram145_run0_eq : (box5620_14_gram143_right.bind (run row5620Orientation.signs 8 0x72a5a295759095a250a2a29772a57590a2937293906395a260323210a293a063506260322130a3973296a693)) = box5620_14_gram145_run0 := by decide +kernel

private def box5620_14_gram145_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram145_run0.bind (run row5620Orientation.signs 8 0x72a5a295759095a250a2a29772a57590a2937293906395a260323210))).map Grid.toRows)
private def box5620_14_gram145_run8 : Option (Grid 12) := box5620_14_gram145_run8Rows.map Grid.ofRows
private theorem box5620_14_gram145_run8_eq : (box5620_14_gram145_run0.bind (run row5620Orientation.signs 8 0x72a5a295759095a250a2a29772a57590a2937293906395a260323210)) = box5620_14_gram145_run8 := by decide +kernel

private def box5620_14_gram145_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram145_run8.bind (run row5620Orientation.signs 6 0x72a5a295759095a250a2a297))).map Grid.toRows)
private def box5620_14_gram145_run16 : Option (Grid 12) := box5620_14_gram145_run16Rows.map Grid.ofRows
private theorem box5620_14_gram145_run16_eq : (box5620_14_gram145_run8.bind (run row5620Orientation.signs 6 0x72a5a295759095a250a2a297)) = box5620_14_gram145_run16 := by decide +kernel

private theorem box5620_14_gram145_run : box5620_14_gram143_right.bind (run row5620Orientation.signs 22 0x72a5a295759095a250a2a29772a57590a2937293906395a260323210a293a063506260322130a3973296a693) = box5620_14_gram145_run16 :=
  run_from_eq row5620Orientation.signs 8 14 0x72a5a295759095a250a2a29772a57590a2937293906395a260323210a293a063506260322130a3973296a693 box5620_14_gram145_run0_eq (run_from_eq row5620Orientation.signs 8 6 0x72a5a295759095a250a2a29772a57590a2937293906395a260323210 box5620_14_gram145_run8_eq (box5620_14_gram145_run16_eq))

def box5620_14_gram145 : Tree 12 := .close 22 0x72a5a295759095a250a2a29772a57590a2937293906395a260323210a293a063506260322130a3973296a693
private theorem box5620_14_gram145_checked : box5620_14_gram145.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram143_right = true :=
  Tree.checkToFrom_close_eq box5620_14_gram145_run (by decide +kernel)

def box5620_14_gram143 : Tree 12 := .split 6 0xa29595a2a29595a2a293a397 3 9 (-140041263931378) box5620_14_gram144 box5620_14_gram145
private theorem box5620_14_gram143_checked : box5620_14_gram143.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram139_right = true :=
  Tree.checkToFrom_split_eq box5620_14_gram143_run box5620_14_gram143_left_eq box5620_14_gram143_right_eq box5620_14_gram144_checked box5620_14_gram145_checked

def box5620_14_gram139 : Tree 12 := .split 0 0x0 7 9 (-107769450782871) box5620_14_gram140 box5620_14_gram143
private theorem box5620_14_gram139_checked : box5620_14_gram139.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram135_right = true :=
  Tree.checkToFrom_split_eq box5620_14_gram139_run box5620_14_gram139_left_eq box5620_14_gram139_right_eq box5620_14_gram140_checked box5620_14_gram143_checked

def box5620_14_gram135 : Tree 12 := .split 14 0x506260323210a29390632130321021303210213032102130a3973296 1 9 (45051599095779) box5620_14_gram136 box5620_14_gram139
private theorem box5620_14_gram135_checked : box5620_14_gram135.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram127_right = true :=
  Tree.checkToFrom_split_eq box5620_14_gram135_run box5620_14_gram135_left_eq box5620_14_gram135_right_eq box5620_14_gram136_checked box5620_14_gram139_checked

def box5620_14_gram127 : Tree 12 := .split 0 0x0 3 9 (-149939572190111) box5620_14_gram128 box5620_14_gram135
theorem box5620_14_gram127_checked : box5620_14_gram127.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram126_left = true :=
  Tree.checkToFrom_split_eq box5620_14_gram127_run box5620_14_gram127_left_eq box5620_14_gram127_right_eq box5620_14_gram128_checked box5620_14_gram135_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
