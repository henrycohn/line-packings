module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5390Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5390Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5390 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5390_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5390Pattern row5390Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box5390_5_start : Option (Grid 12) := box5390_5_startRows.map Grid.ofRows
private theorem box5390_5_start_eq : (some (angleStart row5390Pattern row5390Cuts (207112806300908, 207482242207841))) = box5390_5_start := by decide +kernel

private def box5390_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_5_start.bind (run row5390Orientation.signs 8 0x2130321065a776b332612130321085bab7a8b163516332612130))).map Grid.toRows)
private def box5390_5_gram0_run0 : Option (Grid 12) := box5390_5_gram0_run0Rows.map Grid.ofRows
private theorem box5390_5_gram0_run0_eq : (box5390_5_start.bind (run row5390Orientation.signs 8 0x2130321065a776b332612130321085bab7a8b163516332612130)) = box5390_5_gram0_run0 := by decide +kernel

private def box5390_5_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_5_gram0_run0.bind (run row5390Orientation.signs 5 0x2130321065a776b33261))).map Grid.toRows)
private def box5390_5_gram0_run8 : Option (Grid 12) := box5390_5_gram0_run8Rows.map Grid.ofRows
private theorem box5390_5_gram0_run8_eq : (box5390_5_gram0_run0.bind (run row5390Orientation.signs 5 0x2130321065a776b33261)) = box5390_5_gram0_run8 := by decide +kernel

private theorem box5390_5_gram0_run : box5390_5_start.bind (run row5390Orientation.signs 13 0x2130321065a776b332612130321085bab7a8b163516332612130) = box5390_5_gram0_run8 :=
  run_from_eq row5390Orientation.signs 8 5 0x2130321065a776b332612130321085bab7a8b163516332612130 box5390_5_gram0_run0_eq (box5390_5_gram0_run8_eq)

private def box5390_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_5_gram0_run8 0 0 5 6 (112281932989139) false).map Grid.toRows)
private def box5390_5_gram0_left : Option (Grid 12) := box5390_5_gram0_leftRows.map Grid.ofRows
private theorem box5390_5_gram0_left_eq : splitChild? row5390Orientation.signs box5390_5_gram0_run8 0 0 5 6 (112281932989139) false = box5390_5_gram0_left := by decide +kernel

private def box5390_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_5_gram0_run8 0 0 5 6 (112281932989139) true).map Grid.toRows)
private def box5390_5_gram0_right : Option (Grid 12) := box5390_5_gram0_rightRows.map Grid.ofRows
private theorem box5390_5_gram0_right_eq : splitChild? row5390Orientation.signs box5390_5_gram0_run8 0 0 5 6 (112281932989139) true = box5390_5_gram0_right := by decide +kernel

private def box5390_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_5_gram0_left.bind (run row5390Orientation.signs 8 0x93623210213032102130321082b532b5b265))).map Grid.toRows)
private def box5390_5_gram1_run0 : Option (Grid 12) := box5390_5_gram1_run0Rows.map Grid.ofRows
private theorem box5390_5_gram1_run0_eq : (box5390_5_gram0_left.bind (run row5390Orientation.signs 8 0x93623210213032102130321082b532b5b265)) = box5390_5_gram1_run0 := by decide +kernel

private def box5390_5_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_5_gram1_run0.bind (run row5390Orientation.signs 1 0x9362))).map Grid.toRows)
private def box5390_5_gram1_run8 : Option (Grid 12) := box5390_5_gram1_run8Rows.map Grid.ofRows
private theorem box5390_5_gram1_run8_eq : (box5390_5_gram1_run0.bind (run row5390Orientation.signs 1 0x9362)) = box5390_5_gram1_run8 := by decide +kernel

private theorem box5390_5_gram1_run : box5390_5_gram0_left.bind (run row5390Orientation.signs 9 0x93623210213032102130321082b532b5b265) = box5390_5_gram1_run8 :=
  run_from_eq row5390Orientation.signs 8 1 0x93623210213032102130321082b532b5b265 box5390_5_gram1_run0_eq (box5390_5_gram1_run8_eq)

private def box5390_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_5_gram1_run8 0 0 6 7 (106569190118218) false).map Grid.toRows)
private def box5390_5_gram1_left : Option (Grid 12) := box5390_5_gram1_leftRows.map Grid.ofRows
private theorem box5390_5_gram1_left_eq : splitChild? row5390Orientation.signs box5390_5_gram1_run8 0 0 6 7 (106569190118218) false = box5390_5_gram1_left := by decide +kernel

private def box5390_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_5_gram1_run8 0 0 6 7 (106569190118218) true).map Grid.toRows)
private def box5390_5_gram1_right : Option (Grid 12) := box5390_5_gram1_rightRows.map Grid.ofRows
private theorem box5390_5_gram1_right_eq : splitChild? row5390Orientation.signs box5390_5_gram1_run8 0 0 6 7 (106569190118218) true = box5390_5_gram1_right := by decide +kernel

private theorem box5390_5_gram2_run : box5390_5_gram1_left.bind (run row5390Orientation.signs 0 0x0) = box5390_5_gram1_left :=
  run_from_zero row5390Orientation.signs 0 box5390_5_gram1_left

private def box5390_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_5_gram1_left 0 0 5 6 (67799669925526) false).map Grid.toRows)
private def box5390_5_gram2_left : Option (Grid 12) := box5390_5_gram2_leftRows.map Grid.ofRows
private theorem box5390_5_gram2_left_eq : splitChild? row5390Orientation.signs box5390_5_gram1_left 0 0 5 6 (67799669925526) false = box5390_5_gram2_left := by decide +kernel

private def box5390_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_5_gram1_left 0 0 5 6 (67799669925526) true).map Grid.toRows)
private def box5390_5_gram2_right : Option (Grid 12) := box5390_5_gram2_rightRows.map Grid.ofRows
private theorem box5390_5_gram2_right_eq : splitChild? row5390Orientation.signs box5390_5_gram1_left 0 0 5 6 (67799669925526) true = box5390_5_gram2_right := by decide +kernel

private def box5390_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_5_gram2_left.bind (run row5390Orientation.signs 4 0xb25353b232b5b265))).map Grid.toRows)
private def box5390_5_gram3_run0 : Option (Grid 12) := box5390_5_gram3_run0Rows.map Grid.ofRows
private theorem box5390_5_gram3_run0_eq : (box5390_5_gram2_left.bind (run row5390Orientation.signs 4 0xb25353b232b5b265)) = box5390_5_gram3_run0 := by decide +kernel

private theorem box5390_5_gram3_run : box5390_5_gram2_left.bind (run row5390Orientation.signs 4 0xb25353b232b5b265) = box5390_5_gram3_run0 :=
  box5390_5_gram3_run0_eq

def box5390_5_gram3 : Tree 12 := .close 4 0xb25353b232b5b265
private theorem box5390_5_gram3_checked : box5390_5_gram3.checkToFrom row5390Orientation.signs (fun _ => false) box5390_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box5390_5_gram3_run (by decide +kernel)

private def box5390_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_5_gram2_right.bind (run row5390Orientation.signs 8 0xb062506260329561321097a55162956121303210213032b5b2655162))).map Grid.toRows)
private def box5390_5_gram4_run0 : Option (Grid 12) := box5390_5_gram4_run0Rows.map Grid.ofRows
private theorem box5390_5_gram4_run0_eq : (box5390_5_gram2_right.bind (run row5390Orientation.signs 8 0xb062506260329561321097a55162956121303210213032b5b2655162)) = box5390_5_gram4_run0 := by decide +kernel

private def box5390_5_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_5_gram4_run0.bind (run row5390Orientation.signs 6 0xb062506260329561321097a5))).map Grid.toRows)
private def box5390_5_gram4_run8 : Option (Grid 12) := box5390_5_gram4_run8Rows.map Grid.ofRows
private theorem box5390_5_gram4_run8_eq : (box5390_5_gram4_run0.bind (run row5390Orientation.signs 6 0xb062506260329561321097a5)) = box5390_5_gram4_run8 := by decide +kernel

private theorem box5390_5_gram4_run : box5390_5_gram2_right.bind (run row5390Orientation.signs 14 0xb062506260329561321097a55162956121303210213032b5b2655162) = box5390_5_gram4_run8 :=
  run_from_eq row5390Orientation.signs 8 6 0xb062506260329561321097a55162956121303210213032b5b2655162 box5390_5_gram4_run0_eq (box5390_5_gram4_run8_eq)

private def box5390_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_5_gram4_run8 0 0 6 7 (68517669951229) false).map Grid.toRows)
private def box5390_5_gram4_left : Option (Grid 12) := box5390_5_gram4_leftRows.map Grid.ofRows
private theorem box5390_5_gram4_left_eq : splitChild? row5390Orientation.signs box5390_5_gram4_run8 0 0 6 7 (68517669951229) false = box5390_5_gram4_left := by decide +kernel

private def box5390_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_5_gram4_run8 0 0 6 7 (68517669951229) true).map Grid.toRows)
private def box5390_5_gram4_right : Option (Grid 12) := box5390_5_gram4_rightRows.map Grid.ofRows
private theorem box5390_5_gram4_right_eq : splitChild? row5390Orientation.signs box5390_5_gram4_run8 0 0 6 7 (68517669951229) true = box5390_5_gram4_right := by decide +kernel

private def box5390_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_5_gram4_left.bind (run row5390Orientation.signs 2 0x20636072))).map Grid.toRows)
private def box5390_5_gram5_run0 : Option (Grid 12) := box5390_5_gram5_run0Rows.map Grid.ofRows
private theorem box5390_5_gram5_run0_eq : (box5390_5_gram4_left.bind (run row5390Orientation.signs 2 0x20636072)) = box5390_5_gram5_run0 := by decide +kernel

private theorem box5390_5_gram5_run : box5390_5_gram4_left.bind (run row5390Orientation.signs 2 0x20636072) = box5390_5_gram5_run0 :=
  box5390_5_gram5_run0_eq

def box5390_5_gram5 : Tree 12 := .close 2 0x20636072
private theorem box5390_5_gram5_checked : box5390_5_gram5.checkToFrom row5390Orientation.signs (fun _ => false) box5390_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box5390_5_gram5_run (by decide +kernel)

private def box5390_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_5_gram4_right.bind (run row5390Orientation.signs 8 0x51b8b1a8518771a5b18451a3a3b281a2a18282a1a3b0b470a12082ba85b7a2b7a0b77496a295ba75a1537153a3b28192a09298724031b7509750513082baa2b795a797a5a2959165b162b06250629561b7509750613082769076b765726390636072))).map Grid.toRows)
private def box5390_5_gram6_run0 : Option (Grid 12) := box5390_5_gram6_run0Rows.map Grid.ofRows
private theorem box5390_5_gram6_run0_eq : (box5390_5_gram4_right.bind (run row5390Orientation.signs 8 0x51b8b1a8518771a5b18451a3a3b281a2a18282a1a3b0b470a12082ba85b7a2b7a0b77496a295ba75a1537153a3b28192a09298724031b7509750513082baa2b795a797a5a2959165b162b06250629561b7509750613082769076b765726390636072)) = box5390_5_gram6_run0 := by decide +kernel

private def box5390_5_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_5_gram6_run0.bind (run row5390Orientation.signs 8 0x51b8b1a8518771a5b18451a3a3b281a2a18282a1a3b0b470a12082ba85b7a2b7a0b77496a295ba75a1537153a3b28192a09298724031b7509750513082baa2b795a797a5a2959165b162b06250629561b750))).map Grid.toRows)
private def box5390_5_gram6_run8 : Option (Grid 12) := box5390_5_gram6_run8Rows.map Grid.ofRows
private theorem box5390_5_gram6_run8_eq : (box5390_5_gram6_run0.bind (run row5390Orientation.signs 8 0x51b8b1a8518771a5b18451a3a3b281a2a18282a1a3b0b470a12082ba85b7a2b7a0b77496a295ba75a1537153a3b28192a09298724031b7509750513082baa2b795a797a5a2959165b162b06250629561b750)) = box5390_5_gram6_run8 := by decide +kernel

private def box5390_5_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_5_gram6_run8.bind (run row5390Orientation.signs 8 0x51b8b1a8518771a5b18451a3a3b281a2a18282a1a3b0b470a12082ba85b7a2b7a0b77496a295ba75a1537153a3b28192a09298724031b7509750513082baa2b795a7))).map Grid.toRows)
private def box5390_5_gram6_run16 : Option (Grid 12) := box5390_5_gram6_run16Rows.map Grid.ofRows
private theorem box5390_5_gram6_run16_eq : (box5390_5_gram6_run8.bind (run row5390Orientation.signs 8 0x51b8b1a8518771a5b18451a3a3b281a2a18282a1a3b0b470a12082ba85b7a2b7a0b77496a295ba75a1537153a3b28192a09298724031b7509750513082baa2b795a7)) = box5390_5_gram6_run16 := by decide +kernel

private def box5390_5_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_5_gram6_run16.bind (run row5390Orientation.signs 8 0x51b8b1a8518771a5b18451a3a3b281a2a18282a1a3b0b470a12082ba85b7a2b7a0b77496a295ba75a1537153a3b28192a092))).map Grid.toRows)
private def box5390_5_gram6_run24 : Option (Grid 12) := box5390_5_gram6_run24Rows.map Grid.ofRows
private theorem box5390_5_gram6_run24_eq : (box5390_5_gram6_run16.bind (run row5390Orientation.signs 8 0x51b8b1a8518771a5b18451a3a3b281a2a18282a1a3b0b470a12082ba85b7a2b7a0b77496a295ba75a1537153a3b28192a092)) = box5390_5_gram6_run24 := by decide +kernel

private def box5390_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_5_gram6_run24.bind (run row5390Orientation.signs 8 0x51b8b1a8518771a5b18451a3a3b281a2a18282a1a3b0b470a12082ba85b7a2b7a0b7))).map Grid.toRows)
private def box5390_5_gram6_run32 : Option (Grid 12) := box5390_5_gram6_run32Rows.map Grid.ofRows
private theorem box5390_5_gram6_run32_eq : (box5390_5_gram6_run24.bind (run row5390Orientation.signs 8 0x51b8b1a8518771a5b18451a3a3b281a2a18282a1a3b0b470a12082ba85b7a2b7a0b7)) = box5390_5_gram6_run32 := by decide +kernel

private def box5390_5_gram6_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_5_gram6_run32.bind (run row5390Orientation.signs 8 0x51b8b1a8518771a5b18451a3a3b281a2a182))).map Grid.toRows)
private def box5390_5_gram6_run40 : Option (Grid 12) := box5390_5_gram6_run40Rows.map Grid.ofRows
private theorem box5390_5_gram6_run40_eq : (box5390_5_gram6_run32.bind (run row5390Orientation.signs 8 0x51b8b1a8518771a5b18451a3a3b281a2a182)) = box5390_5_gram6_run40 := by decide +kernel

private def box5390_5_gram6_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_5_gram6_run40.bind (run row5390Orientation.signs 1 0x51b8))).map Grid.toRows)
private def box5390_5_gram6_run48 : Option (Grid 12) := box5390_5_gram6_run48Rows.map Grid.ofRows
private theorem box5390_5_gram6_run48_eq : (box5390_5_gram6_run40.bind (run row5390Orientation.signs 1 0x51b8)) = box5390_5_gram6_run48 := by decide +kernel

private theorem box5390_5_gram6_run : box5390_5_gram4_right.bind (run row5390Orientation.signs 49 0x51b8b1a8518771a5b18451a3a3b281a2a18282a1a3b0b470a12082ba85b7a2b7a0b77496a295ba75a1537153a3b28192a09298724031b7509750513082baa2b795a797a5a2959165b162b06250629561b7509750613082769076b765726390636072) = box5390_5_gram6_run48 :=
  run_from_eq row5390Orientation.signs 8 41 0x51b8b1a8518771a5b18451a3a3b281a2a18282a1a3b0b470a12082ba85b7a2b7a0b77496a295ba75a1537153a3b28192a09298724031b7509750513082baa2b795a797a5a2959165b162b06250629561b7509750613082769076b765726390636072 box5390_5_gram6_run0_eq (run_from_eq row5390Orientation.signs 8 33 0x51b8b1a8518771a5b18451a3a3b281a2a18282a1a3b0b470a12082ba85b7a2b7a0b77496a295ba75a1537153a3b28192a09298724031b7509750513082baa2b795a797a5a2959165b162b06250629561b750 box5390_5_gram6_run8_eq (run_from_eq row5390Orientation.signs 8 25 0x51b8b1a8518771a5b18451a3a3b281a2a18282a1a3b0b470a12082ba85b7a2b7a0b77496a295ba75a1537153a3b28192a09298724031b7509750513082baa2b795a7 box5390_5_gram6_run16_eq (run_from_eq row5390Orientation.signs 8 17 0x51b8b1a8518771a5b18451a3a3b281a2a18282a1a3b0b470a12082ba85b7a2b7a0b77496a295ba75a1537153a3b28192a092 box5390_5_gram6_run24_eq (run_from_eq row5390Orientation.signs 8 9 0x51b8b1a8518771a5b18451a3a3b281a2a18282a1a3b0b470a12082ba85b7a2b7a0b7 box5390_5_gram6_run32_eq (run_from_eq row5390Orientation.signs 8 1 0x51b8b1a8518771a5b18451a3a3b281a2a182 box5390_5_gram6_run40_eq (box5390_5_gram6_run48_eq))))))

def box5390_5_gram6 : Tree 12 := .close 49 0x51b8b1a8518771a5b18451a3a3b281a2a18282a1a3b0b470a12082ba85b7a2b7a0b77496a295ba75a1537153a3b28192a09298724031b7509750513082baa2b795a797a5a2959165b162b06250629561b7509750613082769076b765726390636072
private theorem box5390_5_gram6_checked : box5390_5_gram6.checkToFrom row5390Orientation.signs (fun _ => false) box5390_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box5390_5_gram6_run (by decide +kernel)

def box5390_5_gram4 : Tree 12 := .split 14 0xb062506260329561321097a55162956121303210213032b5b2655162 6 7 (68517669951229) box5390_5_gram5 box5390_5_gram6
private theorem box5390_5_gram4_checked : box5390_5_gram4.checkToFrom row5390Orientation.signs (fun _ => false) box5390_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box5390_5_gram4_run box5390_5_gram4_left_eq box5390_5_gram4_right_eq box5390_5_gram5_checked box5390_5_gram6_checked

def box5390_5_gram2 : Tree 12 := .split 0 0x0 5 6 (67799669925526) box5390_5_gram3 box5390_5_gram4
private theorem box5390_5_gram2_checked : box5390_5_gram2.checkToFrom row5390Orientation.signs (fun _ => false) box5390_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box5390_5_gram2_run box5390_5_gram2_left_eq box5390_5_gram2_right_eq box5390_5_gram3_checked box5390_5_gram4_checked

private def box5390_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_5_gram1_right.bind (run row5390Orientation.signs 8 0x826186212130321082baa2b8b2a832b5a295b2656182816282616521827021305120321095a7508732b597a551b397639362b16281628031837021303210b2a895a797a5a2959763706393628162806260328031213095a732b597a5768286728162b2a895a782b597a5a29595a78576827697638672))).map Grid.toRows)
private def box5390_5_gram7_run0 : Option (Grid 12) := box5390_5_gram7_run0Rows.map Grid.ofRows
private theorem box5390_5_gram7_run0_eq : (box5390_5_gram1_right.bind (run row5390Orientation.signs 8 0x826186212130321082baa2b8b2a832b5a295b2656182816282616521827021305120321095a7508732b597a551b397639362b16281628031837021303210b2a895a797a5a2959763706393628162806260328031213095a732b597a5768286728162b2a895a782b597a5a29595a78576827697638672)) = box5390_5_gram7_run0 := by decide +kernel

private def box5390_5_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_5_gram7_run0.bind (run row5390Orientation.signs 8 0x826186212130321082baa2b8b2a832b5a295b2656182816282616521827021305120321095a7508732b597a551b397639362b16281628031837021303210b2a895a797a5a2959763706393628162806260328031213095a732b597a5768286728162b2a895a7))).map Grid.toRows)
private def box5390_5_gram7_run8 : Option (Grid 12) := box5390_5_gram7_run8Rows.map Grid.ofRows
private theorem box5390_5_gram7_run8_eq : (box5390_5_gram7_run0.bind (run row5390Orientation.signs 8 0x826186212130321082baa2b8b2a832b5a295b2656182816282616521827021305120321095a7508732b597a551b397639362b16281628031837021303210b2a895a797a5a2959763706393628162806260328031213095a732b597a5768286728162b2a895a7)) = box5390_5_gram7_run8 := by decide +kernel

private def box5390_5_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_5_gram7_run8.bind (run row5390Orientation.signs 8 0x826186212130321082baa2b8b2a832b5a295b2656182816282616521827021305120321095a7508732b597a551b397639362b16281628031837021303210b2a895a797a5a29597637063936281628062603280312130))).map Grid.toRows)
private def box5390_5_gram7_run16 : Option (Grid 12) := box5390_5_gram7_run16Rows.map Grid.ofRows
private theorem box5390_5_gram7_run16_eq : (box5390_5_gram7_run8.bind (run row5390Orientation.signs 8 0x826186212130321082baa2b8b2a832b5a295b2656182816282616521827021305120321095a7508732b597a551b397639362b16281628031837021303210b2a895a797a5a29597637063936281628062603280312130)) = box5390_5_gram7_run16 := by decide +kernel

private def box5390_5_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_5_gram7_run16.bind (run row5390Orientation.signs 8 0x826186212130321082baa2b8b2a832b5a295b2656182816282616521827021305120321095a7508732b597a551b397639362b16281628031837021303210b2a895a797a5a295))).map Grid.toRows)
private def box5390_5_gram7_run24 : Option (Grid 12) := box5390_5_gram7_run24Rows.map Grid.ofRows
private theorem box5390_5_gram7_run24_eq : (box5390_5_gram7_run16.bind (run row5390Orientation.signs 8 0x826186212130321082baa2b8b2a832b5a295b2656182816282616521827021305120321095a7508732b597a551b397639362b16281628031837021303210b2a895a797a5a295)) = box5390_5_gram7_run24 := by decide +kernel

private def box5390_5_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_5_gram7_run24.bind (run row5390Orientation.signs 8 0x826186212130321082baa2b8b2a832b5a295b2656182816282616521827021305120321095a7508732b597a551b397639362b1628162))).map Grid.toRows)
private def box5390_5_gram7_run32 : Option (Grid 12) := box5390_5_gram7_run32Rows.map Grid.ofRows
private theorem box5390_5_gram7_run32_eq : (box5390_5_gram7_run24.bind (run row5390Orientation.signs 8 0x826186212130321082baa2b8b2a832b5a295b2656182816282616521827021305120321095a7508732b597a551b397639362b1628162)) = box5390_5_gram7_run32 := by decide +kernel

private def box5390_5_gram7_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_5_gram7_run32.bind (run row5390Orientation.signs 8 0x826186212130321082baa2b8b2a832b5a295b2656182816282616521827021305120321095a7))).map Grid.toRows)
private def box5390_5_gram7_run40 : Option (Grid 12) := box5390_5_gram7_run40Rows.map Grid.ofRows
private theorem box5390_5_gram7_run40_eq : (box5390_5_gram7_run32.bind (run row5390Orientation.signs 8 0x826186212130321082baa2b8b2a832b5a295b2656182816282616521827021305120321095a7)) = box5390_5_gram7_run40 := by decide +kernel

private def box5390_5_gram7_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_5_gram7_run40.bind (run row5390Orientation.signs 8 0x826186212130321082baa2b8b2a832b5a295b2656182))).map Grid.toRows)
private def box5390_5_gram7_run48 : Option (Grid 12) := box5390_5_gram7_run48Rows.map Grid.ofRows
private theorem box5390_5_gram7_run48_eq : (box5390_5_gram7_run40.bind (run row5390Orientation.signs 8 0x826186212130321082baa2b8b2a832b5a295b2656182)) = box5390_5_gram7_run48 := by decide +kernel

private def box5390_5_gram7_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_5_gram7_run48.bind (run row5390Orientation.signs 3 0x826186212130))).map Grid.toRows)
private def box5390_5_gram7_run56 : Option (Grid 12) := box5390_5_gram7_run56Rows.map Grid.ofRows
private theorem box5390_5_gram7_run56_eq : (box5390_5_gram7_run48.bind (run row5390Orientation.signs 3 0x826186212130)) = box5390_5_gram7_run56 := by decide +kernel

private theorem box5390_5_gram7_run : box5390_5_gram1_right.bind (run row5390Orientation.signs 59 0x826186212130321082baa2b8b2a832b5a295b2656182816282616521827021305120321095a7508732b597a551b397639362b16281628031837021303210b2a895a797a5a2959763706393628162806260328031213095a732b597a5768286728162b2a895a782b597a5a29595a78576827697638672) = box5390_5_gram7_run56 :=
  run_from_eq row5390Orientation.signs 8 51 0x826186212130321082baa2b8b2a832b5a295b2656182816282616521827021305120321095a7508732b597a551b397639362b16281628031837021303210b2a895a797a5a2959763706393628162806260328031213095a732b597a5768286728162b2a895a782b597a5a29595a78576827697638672 box5390_5_gram7_run0_eq (run_from_eq row5390Orientation.signs 8 43 0x826186212130321082baa2b8b2a832b5a295b2656182816282616521827021305120321095a7508732b597a551b397639362b16281628031837021303210b2a895a797a5a2959763706393628162806260328031213095a732b597a5768286728162b2a895a7 box5390_5_gram7_run8_eq (run_from_eq row5390Orientation.signs 8 35 0x826186212130321082baa2b8b2a832b5a295b2656182816282616521827021305120321095a7508732b597a551b397639362b16281628031837021303210b2a895a797a5a29597637063936281628062603280312130 box5390_5_gram7_run16_eq (run_from_eq row5390Orientation.signs 8 27 0x826186212130321082baa2b8b2a832b5a295b2656182816282616521827021305120321095a7508732b597a551b397639362b16281628031837021303210b2a895a797a5a295 box5390_5_gram7_run24_eq (run_from_eq row5390Orientation.signs 8 19 0x826186212130321082baa2b8b2a832b5a295b2656182816282616521827021305120321095a7508732b597a551b397639362b1628162 box5390_5_gram7_run32_eq (run_from_eq row5390Orientation.signs 8 11 0x826186212130321082baa2b8b2a832b5a295b2656182816282616521827021305120321095a7 box5390_5_gram7_run40_eq (run_from_eq row5390Orientation.signs 8 3 0x826186212130321082baa2b8b2a832b5a295b2656182 box5390_5_gram7_run48_eq (box5390_5_gram7_run56_eq)))))))

def box5390_5_gram7 : Tree 12 := .close 59 0x826186212130321082baa2b8b2a832b5a295b2656182816282616521827021305120321095a7508732b597a551b397639362b16281628031837021303210b2a895a797a5a2959763706393628162806260328031213095a732b597a5768286728162b2a895a782b597a5a29595a78576827697638672
private theorem box5390_5_gram7_checked : box5390_5_gram7.checkToFrom row5390Orientation.signs (fun _ => false) box5390_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box5390_5_gram7_run (by decide +kernel)

def box5390_5_gram1 : Tree 12 := .split 9 0x93623210213032102130321082b532b5b265 6 7 (106569190118218) box5390_5_gram2 box5390_5_gram7
private theorem box5390_5_gram1_checked : box5390_5_gram1.checkToFrom row5390Orientation.signs (fun _ => false) box5390_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box5390_5_gram1_run box5390_5_gram1_left_eq box5390_5_gram1_right_eq box5390_5_gram2_checked box5390_5_gram7_checked

private def box5390_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_5_gram0_right.bind (run row5390Orientation.signs 8 0xa095a075907590635062a052603295615130321065a797a5a29593659563765350626052603221303210))).map Grid.toRows)
private def box5390_5_gram8_run0 : Option (Grid 12) := box5390_5_gram8_run0Rows.map Grid.ofRows
private theorem box5390_5_gram8_run0_eq : (box5390_5_gram0_right.bind (run row5390Orientation.signs 8 0xa095a075907590635062a052603295615130321065a797a5a29593659563765350626052603221303210)) = box5390_5_gram8_run0 := by decide +kernel

private def box5390_5_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_5_gram8_run0.bind (run row5390Orientation.signs 8 0xa095a075907590635062a052603295615130321065a797a5a295))).map Grid.toRows)
private def box5390_5_gram8_run8 : Option (Grid 12) := box5390_5_gram8_run8Rows.map Grid.ofRows
private theorem box5390_5_gram8_run8_eq : (box5390_5_gram8_run0.bind (run row5390Orientation.signs 8 0xa095a075907590635062a052603295615130321065a797a5a295)) = box5390_5_gram8_run8 := by decide +kernel

private def box5390_5_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_5_gram8_run8.bind (run row5390Orientation.signs 5 0xa095a075907590635062))).map Grid.toRows)
private def box5390_5_gram8_run16 : Option (Grid 12) := box5390_5_gram8_run16Rows.map Grid.ofRows
private theorem box5390_5_gram8_run16_eq : (box5390_5_gram8_run8.bind (run row5390Orientation.signs 5 0xa095a075907590635062)) = box5390_5_gram8_run16 := by decide +kernel

private theorem box5390_5_gram8_run : box5390_5_gram0_right.bind (run row5390Orientation.signs 21 0xa095a075907590635062a052603295615130321065a797a5a29593659563765350626052603221303210) = box5390_5_gram8_run16 :=
  run_from_eq row5390Orientation.signs 8 13 0xa095a075907590635062a052603295615130321065a797a5a29593659563765350626052603221303210 box5390_5_gram8_run0_eq (run_from_eq row5390Orientation.signs 8 5 0xa095a075907590635062a052603295615130321065a797a5a295 box5390_5_gram8_run8_eq (box5390_5_gram8_run16_eq))

def box5390_5_gram8 : Tree 12 := .close 21 0xa095a075907590635062a052603295615130321065a797a5a29593659563765350626052603221303210
private theorem box5390_5_gram8_checked : box5390_5_gram8.checkToFrom row5390Orientation.signs (fun _ => false) box5390_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box5390_5_gram8_run (by decide +kernel)

def box5390_5_gram0 : Tree 12 := .split 13 0x2130321065a776b332612130321085bab7a8b163516332612130 5 6 (112281932989139) box5390_5_gram1 box5390_5_gram8
private theorem box5390_5_gram0_checked : box5390_5_gram0.checkToFrom row5390Orientation.signs (fun _ => false) box5390_5_start = true :=
  Tree.checkToFrom_split_eq box5390_5_gram0_run box5390_5_gram0_left_eq box5390_5_gram0_right_eq box5390_5_gram1_checked box5390_5_gram8_checked

def box5390_5 : CoherenceTree 12 := .box box5390_5_gram0

theorem box5390_5_checked : box5390_5.withAngles row5390Pattern row5390Orientation.signs row5390Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5390Pattern) (s := row5390Orientation.signs) (cuts := row5390Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box5390_5_gram0)
    box5390_5_start_eq box5390_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
