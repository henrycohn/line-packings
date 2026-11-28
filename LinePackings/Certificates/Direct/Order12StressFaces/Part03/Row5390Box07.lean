module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5390Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5390Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5390 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5390_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5390Pattern row5390Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box5390_7_start : Option (Grid 12) := box5390_7_startRows.map Grid.ofRows
private theorem box5390_7_start_eq : (some (angleStart row5390Pattern row5390Cuts (207851678114774, 208221114021707))) = box5390_7_start := by decide +kernel

private def box5390_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_7_start.bind (run row5390Orientation.signs 8 0x32612130321065a776b332612130321085bab7a85163326121303210))).map Grid.toRows)
private def box5390_7_gram0_run0 : Option (Grid 12) := box5390_7_gram0_run0Rows.map Grid.ofRows
private theorem box5390_7_gram0_run0_eq : (box5390_7_start.bind (run row5390Orientation.signs 8 0x32612130321065a776b332612130321085bab7a85163326121303210)) = box5390_7_gram0_run0 := by decide +kernel

private def box5390_7_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_7_gram0_run0.bind (run row5390Orientation.signs 6 0x32612130321065a776b33261))).map Grid.toRows)
private def box5390_7_gram0_run8 : Option (Grid 12) := box5390_7_gram0_run8Rows.map Grid.ofRows
private theorem box5390_7_gram0_run8_eq : (box5390_7_gram0_run0.bind (run row5390Orientation.signs 6 0x32612130321065a776b33261)) = box5390_7_gram0_run8 := by decide +kernel

private theorem box5390_7_gram0_run : box5390_7_start.bind (run row5390Orientation.signs 14 0x32612130321065a776b332612130321085bab7a85163326121303210) = box5390_7_gram0_run8 :=
  run_from_eq row5390Orientation.signs 8 6 0x32612130321065a776b332612130321085bab7a85163326121303210 box5390_7_gram0_run0_eq (box5390_7_gram0_run8_eq)

private def box5390_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_7_gram0_run8 0 0 5 6 (111517429722227) false).map Grid.toRows)
private def box5390_7_gram0_left : Option (Grid 12) := box5390_7_gram0_leftRows.map Grid.ofRows
private theorem box5390_7_gram0_left_eq : splitChild? row5390Orientation.signs box5390_7_gram0_run8 0 0 5 6 (111517429722227) false = box5390_7_gram0_left := by decide +kernel

private def box5390_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_7_gram0_run8 0 0 5 6 (111517429722227) true).map Grid.toRows)
private def box5390_7_gram0_right : Option (Grid 12) := box5390_7_gram0_rightRows.map Grid.ofRows
private theorem box5390_7_gram0_right_eq : splitChild? row5390Orientation.signs box5390_7_gram0_run8 0 0 5 6 (111517429722227) true = box5390_7_gram0_right := by decide +kernel

private def box5390_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_7_gram0_left.bind (run row5390Orientation.signs 8 0x936232102130321082b5b265326121303210))).map Grid.toRows)
private def box5390_7_gram1_run0 : Option (Grid 12) := box5390_7_gram1_run0Rows.map Grid.ofRows
private theorem box5390_7_gram1_run0_eq : (box5390_7_gram0_left.bind (run row5390Orientation.signs 8 0x936232102130321082b5b265326121303210)) = box5390_7_gram1_run0 := by decide +kernel

private def box5390_7_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_7_gram1_run0.bind (run row5390Orientation.signs 1 0x9362))).map Grid.toRows)
private def box5390_7_gram1_run8 : Option (Grid 12) := box5390_7_gram1_run8Rows.map Grid.ofRows
private theorem box5390_7_gram1_run8_eq : (box5390_7_gram1_run0.bind (run row5390Orientation.signs 1 0x9362)) = box5390_7_gram1_run8 := by decide +kernel

private theorem box5390_7_gram1_run : box5390_7_gram0_left.bind (run row5390Orientation.signs 9 0x936232102130321082b5b265326121303210) = box5390_7_gram1_run8 :=
  run_from_eq row5390Orientation.signs 8 1 0x936232102130321082b5b265326121303210 box5390_7_gram1_run0_eq (box5390_7_gram1_run8_eq)

private def box5390_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_7_gram1_run8 0 0 6 7 (106685567307778) false).map Grid.toRows)
private def box5390_7_gram1_left : Option (Grid 12) := box5390_7_gram1_leftRows.map Grid.ofRows
private theorem box5390_7_gram1_left_eq : splitChild? row5390Orientation.signs box5390_7_gram1_run8 0 0 6 7 (106685567307778) false = box5390_7_gram1_left := by decide +kernel

private def box5390_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_7_gram1_run8 0 0 6 7 (106685567307778) true).map Grid.toRows)
private def box5390_7_gram1_right : Option (Grid 12) := box5390_7_gram1_rightRows.map Grid.ofRows
private theorem box5390_7_gram1_right_eq : splitChild? row5390Orientation.signs box5390_7_gram1_run8 0 0 6 7 (106685567307778) true = box5390_7_gram1_right := by decide +kernel

private theorem box5390_7_gram2_run : box5390_7_gram1_left.bind (run row5390Orientation.signs 0 0x0) = box5390_7_gram1_left :=
  run_from_zero row5390Orientation.signs 0 box5390_7_gram1_left

private def box5390_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_7_gram1_left 0 0 5 6 (68506700063662) false).map Grid.toRows)
private def box5390_7_gram2_left : Option (Grid 12) := box5390_7_gram2_leftRows.map Grid.ofRows
private theorem box5390_7_gram2_left_eq : splitChild? row5390Orientation.signs box5390_7_gram1_left 0 0 5 6 (68506700063662) false = box5390_7_gram2_left := by decide +kernel

private def box5390_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_7_gram1_left 0 0 5 6 (68506700063662) true).map Grid.toRows)
private def box5390_7_gram2_right : Option (Grid 12) := box5390_7_gram2_rightRows.map Grid.ofRows
private theorem box5390_7_gram2_right_eq : splitChild? row5390Orientation.signs box5390_7_gram1_left 0 0 5 6 (68506700063662) true = box5390_7_gram2_right := by decide +kernel

private def box5390_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_7_gram2_left.bind (run row5390Orientation.signs 2 0xb652b265))).map Grid.toRows)
private def box5390_7_gram3_run0 : Option (Grid 12) := box5390_7_gram3_run0Rows.map Grid.ofRows
private theorem box5390_7_gram3_run0_eq : (box5390_7_gram2_left.bind (run row5390Orientation.signs 2 0xb652b265)) = box5390_7_gram3_run0 := by decide +kernel

private theorem box5390_7_gram3_run : box5390_7_gram2_left.bind (run row5390Orientation.signs 2 0xb652b265) = box5390_7_gram3_run0 :=
  box5390_7_gram3_run0_eq

def box5390_7_gram3 : Tree 12 := .close 2 0xb652b265
private theorem box5390_7_gram3_checked : box5390_7_gram3.checkToFrom row5390Orientation.signs (fun _ => false) box5390_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box5390_7_gram3_run (by decide +kernel)

private def box5390_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_7_gram2_right.bind (run row5390Orientation.signs 8 0x6032321097a595612130321051622130321021303210213032b59365b265))).map Grid.toRows)
private def box5390_7_gram4_run0 : Option (Grid 12) := box5390_7_gram4_run0Rows.map Grid.ofRows
private theorem box5390_7_gram4_run0_eq : (box5390_7_gram2_right.bind (run row5390Orientation.signs 8 0x6032321097a595612130321051622130321021303210213032b59365b265)) = box5390_7_gram4_run0 := by decide +kernel

private def box5390_7_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_7_gram4_run0.bind (run row5390Orientation.signs 7 0x6032321097a59561213032105162))).map Grid.toRows)
private def box5390_7_gram4_run8 : Option (Grid 12) := box5390_7_gram4_run8Rows.map Grid.ofRows
private theorem box5390_7_gram4_run8_eq : (box5390_7_gram4_run0.bind (run row5390Orientation.signs 7 0x6032321097a59561213032105162)) = box5390_7_gram4_run8 := by decide +kernel

private theorem box5390_7_gram4_run : box5390_7_gram2_right.bind (run row5390Orientation.signs 15 0x6032321097a595612130321051622130321021303210213032b59365b265) = box5390_7_gram4_run8 :=
  run_from_eq row5390Orientation.signs 8 7 0x6032321097a595612130321051622130321021303210213032b59365b265 box5390_7_gram4_run0_eq (box5390_7_gram4_run8_eq)

private def box5390_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_7_gram4_run8 0 0 6 7 (68154828115270) false).map Grid.toRows)
private def box5390_7_gram4_left : Option (Grid 12) := box5390_7_gram4_leftRows.map Grid.ofRows
private theorem box5390_7_gram4_left_eq : splitChild? row5390Orientation.signs box5390_7_gram4_run8 0 0 6 7 (68154828115270) false = box5390_7_gram4_left := by decide +kernel

private def box5390_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_7_gram4_run8 0 0 6 7 (68154828115270) true).map Grid.toRows)
private def box5390_7_gram4_right : Option (Grid 12) := box5390_7_gram4_rightRows.map Grid.ofRows
private theorem box5390_7_gram4_right_eq : splitChild? row5390Orientation.signs box5390_7_gram4_run8 0 0 6 7 (68154828115270) true = box5390_7_gram4_right := by decide +kernel

private def box5390_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_7_gram4_left.bind (run row5390Orientation.signs 2 0x20636072))).map Grid.toRows)
private def box5390_7_gram5_run0 : Option (Grid 12) := box5390_7_gram5_run0Rows.map Grid.ofRows
private theorem box5390_7_gram5_run0_eq : (box5390_7_gram4_left.bind (run row5390Orientation.signs 2 0x20636072)) = box5390_7_gram5_run0 := by decide +kernel

private theorem box5390_7_gram5_run : box5390_7_gram4_left.bind (run row5390Orientation.signs 2 0x20636072) = box5390_7_gram5_run0 :=
  box5390_7_gram5_run0_eq

def box5390_7_gram5 : Tree 12 := .close 2 0x20636072
private theorem box5390_7_gram5_checked : box5390_7_gram5.checkToFrom row5390Orientation.signs (fun _ => false) box5390_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box5390_7_gram5_run (by decide +kernel)

private def box5390_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_7_gram4_right.bind (run row5390Orientation.signs 8 0x531051a99165a18282a182baa295a153a3b281a25092a182a3b0a250a120912082ba95a797a590a5a295a075a153a3b2a052a3b09750a0b795a797a5a295a0929750a2b795a797a590529561b750975051309072b0625062827690636072b762))).map Grid.toRows)
private def box5390_7_gram6_run0 : Option (Grid 12) := box5390_7_gram6_run0Rows.map Grid.ofRows
private theorem box5390_7_gram6_run0_eq : (box5390_7_gram4_right.bind (run row5390Orientation.signs 8 0x531051a99165a18282a182baa295a153a3b281a25092a182a3b0a250a120912082ba95a797a590a5a295a075a153a3b2a052a3b09750a0b795a797a5a295a0929750a2b795a797a590529561b750975051309072b0625062827690636072b762)) = box5390_7_gram6_run0 := by decide +kernel

private def box5390_7_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_7_gram6_run0.bind (run row5390Orientation.signs 8 0x531051a99165a18282a182baa295a153a3b281a25092a182a3b0a250a120912082ba95a797a590a5a295a075a153a3b2a052a3b09750a0b795a797a5a295a0929750a2b795a797a590529561b7509750))).map Grid.toRows)
private def box5390_7_gram6_run8 : Option (Grid 12) := box5390_7_gram6_run8Rows.map Grid.ofRows
private theorem box5390_7_gram6_run8_eq : (box5390_7_gram6_run0.bind (run row5390Orientation.signs 8 0x531051a99165a18282a182baa295a153a3b281a25092a182a3b0a250a120912082ba95a797a590a5a295a075a153a3b2a052a3b09750a0b795a797a5a295a0929750a2b795a797a590529561b7509750)) = box5390_7_gram6_run8 := by decide +kernel

private def box5390_7_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_7_gram6_run8.bind (run row5390Orientation.signs 8 0x531051a99165a18282a182baa295a153a3b281a25092a182a3b0a250a120912082ba95a797a590a5a295a075a153a3b2a052a3b09750a0b795a797a5a295a092))).map Grid.toRows)
private def box5390_7_gram6_run16 : Option (Grid 12) := box5390_7_gram6_run16Rows.map Grid.ofRows
private theorem box5390_7_gram6_run16_eq : (box5390_7_gram6_run8.bind (run row5390Orientation.signs 8 0x531051a99165a18282a182baa295a153a3b281a25092a182a3b0a250a120912082ba95a797a590a5a295a075a153a3b2a052a3b09750a0b795a797a5a295a092)) = box5390_7_gram6_run16 := by decide +kernel

private def box5390_7_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_7_gram6_run16.bind (run row5390Orientation.signs 8 0x531051a99165a18282a182baa295a153a3b281a25092a182a3b0a250a120912082ba95a797a590a5a295a075a153a3b2))).map Grid.toRows)
private def box5390_7_gram6_run24 : Option (Grid 12) := box5390_7_gram6_run24Rows.map Grid.ofRows
private theorem box5390_7_gram6_run24_eq : (box5390_7_gram6_run16.bind (run row5390Orientation.signs 8 0x531051a99165a18282a182baa295a153a3b281a25092a182a3b0a250a120912082ba95a797a590a5a295a075a153a3b2)) = box5390_7_gram6_run24 := by decide +kernel

private def box5390_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_7_gram6_run24.bind (run row5390Orientation.signs 8 0x531051a99165a18282a182baa295a153a3b281a25092a182a3b0a250a1209120))).map Grid.toRows)
private def box5390_7_gram6_run32 : Option (Grid 12) := box5390_7_gram6_run32Rows.map Grid.ofRows
private theorem box5390_7_gram6_run32_eq : (box5390_7_gram6_run24.bind (run row5390Orientation.signs 8 0x531051a99165a18282a182baa295a153a3b281a25092a182a3b0a250a1209120)) = box5390_7_gram6_run32 := by decide +kernel

private def box5390_7_gram6_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_7_gram6_run32.bind (run row5390Orientation.signs 8 0x531051a99165a18282a182baa295a153))).map Grid.toRows)
private def box5390_7_gram6_run40 : Option (Grid 12) := box5390_7_gram6_run40Rows.map Grid.ofRows
private theorem box5390_7_gram6_run40_eq : (box5390_7_gram6_run32.bind (run row5390Orientation.signs 8 0x531051a99165a18282a182baa295a153)) = box5390_7_gram6_run40 := by decide +kernel

private theorem box5390_7_gram6_run : box5390_7_gram4_right.bind (run row5390Orientation.signs 48 0x531051a99165a18282a182baa295a153a3b281a25092a182a3b0a250a120912082ba95a797a590a5a295a075a153a3b2a052a3b09750a0b795a797a5a295a0929750a2b795a797a590529561b750975051309072b0625062827690636072b762) = box5390_7_gram6_run40 :=
  run_from_eq row5390Orientation.signs 8 40 0x531051a99165a18282a182baa295a153a3b281a25092a182a3b0a250a120912082ba95a797a590a5a295a075a153a3b2a052a3b09750a0b795a797a5a295a0929750a2b795a797a590529561b750975051309072b0625062827690636072b762 box5390_7_gram6_run0_eq (run_from_eq row5390Orientation.signs 8 32 0x531051a99165a18282a182baa295a153a3b281a25092a182a3b0a250a120912082ba95a797a590a5a295a075a153a3b2a052a3b09750a0b795a797a5a295a0929750a2b795a797a590529561b7509750 box5390_7_gram6_run8_eq (run_from_eq row5390Orientation.signs 8 24 0x531051a99165a18282a182baa295a153a3b281a25092a182a3b0a250a120912082ba95a797a590a5a295a075a153a3b2a052a3b09750a0b795a797a5a295a092 box5390_7_gram6_run16_eq (run_from_eq row5390Orientation.signs 8 16 0x531051a99165a18282a182baa295a153a3b281a25092a182a3b0a250a120912082ba95a797a590a5a295a075a153a3b2 box5390_7_gram6_run24_eq (run_from_eq row5390Orientation.signs 8 8 0x531051a99165a18282a182baa295a153a3b281a25092a182a3b0a250a1209120 box5390_7_gram6_run32_eq (box5390_7_gram6_run40_eq)))))

def box5390_7_gram6 : Tree 12 := .close 48 0x531051a99165a18282a182baa295a153a3b281a25092a182a3b0a250a120912082ba95a797a590a5a295a075a153a3b2a052a3b09750a0b795a797a5a295a0929750a2b795a797a590529561b750975051309072b0625062827690636072b762
private theorem box5390_7_gram6_checked : box5390_7_gram6.checkToFrom row5390Orientation.signs (fun _ => false) box5390_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box5390_7_gram6_run (by decide +kernel)

def box5390_7_gram4 : Tree 12 := .split 15 0x6032321097a595612130321051622130321021303210213032b59365b265 6 7 (68154828115270) box5390_7_gram5 box5390_7_gram6
private theorem box5390_7_gram4_checked : box5390_7_gram4.checkToFrom row5390Orientation.signs (fun _ => false) box5390_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box5390_7_gram4_run box5390_7_gram4_left_eq box5390_7_gram4_right_eq box5390_7_gram5_checked box5390_7_gram6_checked

def box5390_7_gram2 : Tree 12 := .split 0 0x0 5 6 (68506700063662) box5390_7_gram3 box5390_7_gram4
private theorem box5390_7_gram2_checked : box5390_7_gram2.checkToFrom row5390Orientation.signs (fun _ => false) box5390_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box5390_7_gram2_run box5390_7_gram2_left_eq box5390_7_gram2_right_eq box5390_7_gram3_checked box5390_7_gram4_checked

private def box5390_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_7_gram1_right.bind (run row5390Orientation.signs 8 0x817671637682618286728162826186212130321032b58162826121303210b2a8816282612130321032b5867281622130b2a882b532b5a295a2b795a78576b276827697638672b762))).map Grid.toRows)
private def box5390_7_gram7_run0 : Option (Grid 12) := box5390_7_gram7_run0Rows.map Grid.ofRows
private theorem box5390_7_gram7_run0_eq : (box5390_7_gram1_right.bind (run row5390Orientation.signs 8 0x817671637682618286728162826186212130321032b58162826121303210b2a8816282612130321032b5867281622130b2a882b532b5a295a2b795a78576b276827697638672b762)) = box5390_7_gram7_run0 := by decide +kernel

private def box5390_7_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_7_gram7_run0.bind (run row5390Orientation.signs 8 0x817671637682618286728162826186212130321032b58162826121303210b2a8816282612130321032b5867281622130b2a882b532b5a295))).map Grid.toRows)
private def box5390_7_gram7_run8 : Option (Grid 12) := box5390_7_gram7_run8Rows.map Grid.ofRows
private theorem box5390_7_gram7_run8_eq : (box5390_7_gram7_run0.bind (run row5390Orientation.signs 8 0x817671637682618286728162826186212130321032b58162826121303210b2a8816282612130321032b5867281622130b2a882b532b5a295)) = box5390_7_gram7_run8 := by decide +kernel

private def box5390_7_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_7_gram7_run8.bind (run row5390Orientation.signs 8 0x817671637682618286728162826186212130321032b58162826121303210b2a88162826121303210))).map Grid.toRows)
private def box5390_7_gram7_run16 : Option (Grid 12) := box5390_7_gram7_run16Rows.map Grid.ofRows
private theorem box5390_7_gram7_run16_eq : (box5390_7_gram7_run8.bind (run row5390Orientation.signs 8 0x817671637682618286728162826186212130321032b58162826121303210b2a88162826121303210)) = box5390_7_gram7_run16 := by decide +kernel

private def box5390_7_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_7_gram7_run16.bind (run row5390Orientation.signs 8 0x817671637682618286728162826186212130321032b58162))).map Grid.toRows)
private def box5390_7_gram7_run24 : Option (Grid 12) := box5390_7_gram7_run24Rows.map Grid.ofRows
private theorem box5390_7_gram7_run24_eq : (box5390_7_gram7_run16.bind (run row5390Orientation.signs 8 0x817671637682618286728162826186212130321032b58162)) = box5390_7_gram7_run24 := by decide +kernel

private def box5390_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_7_gram7_run24.bind (run row5390Orientation.signs 4 0x8176716376826182))).map Grid.toRows)
private def box5390_7_gram7_run32 : Option (Grid 12) := box5390_7_gram7_run32Rows.map Grid.ofRows
private theorem box5390_7_gram7_run32_eq : (box5390_7_gram7_run24.bind (run row5390Orientation.signs 4 0x8176716376826182)) = box5390_7_gram7_run32 := by decide +kernel

private theorem box5390_7_gram7_run : box5390_7_gram1_right.bind (run row5390Orientation.signs 36 0x817671637682618286728162826186212130321032b58162826121303210b2a8816282612130321032b5867281622130b2a882b532b5a295a2b795a78576b276827697638672b762) = box5390_7_gram7_run32 :=
  run_from_eq row5390Orientation.signs 8 28 0x817671637682618286728162826186212130321032b58162826121303210b2a8816282612130321032b5867281622130b2a882b532b5a295a2b795a78576b276827697638672b762 box5390_7_gram7_run0_eq (run_from_eq row5390Orientation.signs 8 20 0x817671637682618286728162826186212130321032b58162826121303210b2a8816282612130321032b5867281622130b2a882b532b5a295 box5390_7_gram7_run8_eq (run_from_eq row5390Orientation.signs 8 12 0x817671637682618286728162826186212130321032b58162826121303210b2a88162826121303210 box5390_7_gram7_run16_eq (run_from_eq row5390Orientation.signs 8 4 0x817671637682618286728162826186212130321032b58162 box5390_7_gram7_run24_eq (box5390_7_gram7_run32_eq))))

def box5390_7_gram7 : Tree 12 := .close 36 0x817671637682618286728162826186212130321032b58162826121303210b2a8816282612130321032b5867281622130b2a882b532b5a295a2b795a78576b276827697638672b762
private theorem box5390_7_gram7_checked : box5390_7_gram7.checkToFrom row5390Orientation.signs (fun _ => false) box5390_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box5390_7_gram7_run (by decide +kernel)

def box5390_7_gram1 : Tree 12 := .split 9 0x936232102130321082b5b265326121303210 6 7 (106685567307778) box5390_7_gram2 box5390_7_gram7
private theorem box5390_7_gram1_checked : box5390_7_gram1.checkToFrom row5390Orientation.signs (fun _ => false) box5390_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box5390_7_gram1_run box5390_7_gram1_left_eq box5390_7_gram1_right_eq box5390_7_gram2_checked box5390_7_gram7_checked

private def box5390_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_7_gram0_right.bind (run row5390Orientation.signs 8 0xa095a075907590635062a052603295615130321065a797a5a29593659563506276526052603221303210))).map Grid.toRows)
private def box5390_7_gram8_run0 : Option (Grid 12) := box5390_7_gram8_run0Rows.map Grid.ofRows
private theorem box5390_7_gram8_run0_eq : (box5390_7_gram0_right.bind (run row5390Orientation.signs 8 0xa095a075907590635062a052603295615130321065a797a5a29593659563506276526052603221303210)) = box5390_7_gram8_run0 := by decide +kernel

private def box5390_7_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_7_gram8_run0.bind (run row5390Orientation.signs 8 0xa095a075907590635062a052603295615130321065a797a5a295))).map Grid.toRows)
private def box5390_7_gram8_run8 : Option (Grid 12) := box5390_7_gram8_run8Rows.map Grid.ofRows
private theorem box5390_7_gram8_run8_eq : (box5390_7_gram8_run0.bind (run row5390Orientation.signs 8 0xa095a075907590635062a052603295615130321065a797a5a295)) = box5390_7_gram8_run8 := by decide +kernel

private def box5390_7_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_7_gram8_run8.bind (run row5390Orientation.signs 5 0xa095a075907590635062))).map Grid.toRows)
private def box5390_7_gram8_run16 : Option (Grid 12) := box5390_7_gram8_run16Rows.map Grid.ofRows
private theorem box5390_7_gram8_run16_eq : (box5390_7_gram8_run8.bind (run row5390Orientation.signs 5 0xa095a075907590635062)) = box5390_7_gram8_run16 := by decide +kernel

private theorem box5390_7_gram8_run : box5390_7_gram0_right.bind (run row5390Orientation.signs 21 0xa095a075907590635062a052603295615130321065a797a5a29593659563506276526052603221303210) = box5390_7_gram8_run16 :=
  run_from_eq row5390Orientation.signs 8 13 0xa095a075907590635062a052603295615130321065a797a5a29593659563506276526052603221303210 box5390_7_gram8_run0_eq (run_from_eq row5390Orientation.signs 8 5 0xa095a075907590635062a052603295615130321065a797a5a295 box5390_7_gram8_run8_eq (box5390_7_gram8_run16_eq))

def box5390_7_gram8 : Tree 12 := .close 21 0xa095a075907590635062a052603295615130321065a797a5a29593659563506276526052603221303210
private theorem box5390_7_gram8_checked : box5390_7_gram8.checkToFrom row5390Orientation.signs (fun _ => false) box5390_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box5390_7_gram8_run (by decide +kernel)

def box5390_7_gram0 : Tree 12 := .split 14 0x32612130321065a776b332612130321085bab7a85163326121303210 5 6 (111517429722227) box5390_7_gram1 box5390_7_gram8
private theorem box5390_7_gram0_checked : box5390_7_gram0.checkToFrom row5390Orientation.signs (fun _ => false) box5390_7_start = true :=
  Tree.checkToFrom_split_eq box5390_7_gram0_run box5390_7_gram0_left_eq box5390_7_gram0_right_eq box5390_7_gram1_checked box5390_7_gram8_checked

def box5390_7 : CoherenceTree 12 := .box box5390_7_gram0

theorem box5390_7_checked : box5390_7.withAngles row5390Pattern row5390Orientation.signs row5390Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5390Pattern) (s := row5390Orientation.signs) (cuts := row5390Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box5390_7_gram0)
    box5390_7_start_eq box5390_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
