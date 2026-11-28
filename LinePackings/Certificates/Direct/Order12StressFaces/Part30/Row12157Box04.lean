module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12157Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12157Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12157 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12157_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12157Pattern row12157Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box12157_4_start : Option (Grid 12) := box12157_4_startRows.map Grid.ofRows
private theorem box12157_4_start_eq : (some (angleStart row12157Pattern row12157Cuts (205265626766245, 205635062673177))) = box12157_4_start := by decide +kernel

private def box12157_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_4_start.bind (run row12157Orientation.signs 19 0x2130321064b9b6a9a9b6b4a6729621303210b6a9a9b697b6506260522130b6a9b2964285a964))).map Grid.toRows)
private def box12157_4_gram0_run0 : Option (Grid 12) := box12157_4_gram0_run0Rows.map Grid.ofRows
private theorem box12157_4_gram0_run0_eq : (box12157_4_start.bind (run row12157Orientation.signs 19 0x2130321064b9b6a9a9b6b4a6729621303210b6a9a9b697b6506260522130b6a9b2964285a964)) = box12157_4_gram0_run0 := by decide +kernel

private theorem box12157_4_gram0_run : box12157_4_start.bind (run row12157Orientation.signs 19 0x2130321064b9b6a9a9b6b4a6729621303210b6a9a9b697b6506260522130b6a9b2964285a964) = box12157_4_gram0_run0 :=
  box12157_4_gram0_run0_eq

private def box12157_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_4_gram0_run0 0 0 5 11 (-120890481622420) false).map Grid.toRows)
private def box12157_4_gram0_left : Option (Grid 12) := box12157_4_gram0_leftRows.map Grid.ofRows
private theorem box12157_4_gram0_left_eq : splitChild? row12157Orientation.signs box12157_4_gram0_run0 0 0 5 11 (-120890481622420) false = box12157_4_gram0_left := by decide +kernel

private def box12157_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_4_gram0_run0 0 0 5 11 (-120890481622420) true).map Grid.toRows)
private def box12157_4_gram0_right : Option (Grid 12) := box12157_4_gram0_rightRows.map Grid.ofRows
private theorem box12157_4_gram0_right_eq : splitChild? row12157Orientation.signs box12157_4_gram0_run0 0 0 5 11 (-120890481622420) true = box12157_4_gram0_right := by decide +kernel

private def box12157_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_4_gram0_left.bind (run row12157Orientation.signs 1 0xb375))).map Grid.toRows)
private def box12157_4_gram1_run0 : Option (Grid 12) := box12157_4_gram1_run0Rows.map Grid.ofRows
private theorem box12157_4_gram1_run0_eq : (box12157_4_gram0_left.bind (run row12157Orientation.signs 1 0xb375)) = box12157_4_gram1_run0 := by decide +kernel

private theorem box12157_4_gram1_run : box12157_4_gram0_left.bind (run row12157Orientation.signs 1 0xb375) = box12157_4_gram1_run0 :=
  box12157_4_gram1_run0_eq

private def box12157_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_4_gram1_run0 0 0 6 11 (64834260634892) false).map Grid.toRows)
private def box12157_4_gram1_left : Option (Grid 12) := box12157_4_gram1_leftRows.map Grid.ofRows
private theorem box12157_4_gram1_left_eq : splitChild? row12157Orientation.signs box12157_4_gram1_run0 0 0 6 11 (64834260634892) false = box12157_4_gram1_left := by decide +kernel

private def box12157_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_4_gram1_run0 0 0 6 11 (64834260634892) true).map Grid.toRows)
private def box12157_4_gram1_right : Option (Grid 12) := box12157_4_gram1_rightRows.map Grid.ofRows
private theorem box12157_4_gram1_right_eq : splitChild? row12157Orientation.signs box12157_4_gram1_run0 0 0 6 11 (64834260634892) true = box12157_4_gram1_right := by decide +kernel

private def box12157_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_4_gram1_left.bind (run row12157Orientation.signs 2 0x729697b6))).map Grid.toRows)
private def box12157_4_gram2_run0 : Option (Grid 12) := box12157_4_gram2_run0Rows.map Grid.ofRows
private theorem box12157_4_gram2_run0_eq : (box12157_4_gram1_left.bind (run row12157Orientation.signs 2 0x729697b6)) = box12157_4_gram2_run0 := by decide +kernel

private theorem box12157_4_gram2_run : box12157_4_gram1_left.bind (run row12157Orientation.signs 2 0x729697b6) = box12157_4_gram2_run0 :=
  box12157_4_gram2_run0_eq

private def box12157_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_4_gram2_run0 0 0 5 11 (-163262772147799) false).map Grid.toRows)
private def box12157_4_gram2_left : Option (Grid 12) := box12157_4_gram2_leftRows.map Grid.ofRows
private theorem box12157_4_gram2_left_eq : splitChild? row12157Orientation.signs box12157_4_gram2_run0 0 0 5 11 (-163262772147799) false = box12157_4_gram2_left := by decide +kernel

private def box12157_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_4_gram2_run0 0 0 5 11 (-163262772147799) true).map Grid.toRows)
private def box12157_4_gram2_right : Option (Grid 12) := box12157_4_gram2_rightRows.map Grid.ofRows
private theorem box12157_4_gram2_right_eq : splitChild? row12157Orientation.signs box12157_4_gram2_run0 0 0 5 11 (-163262772147799) true = box12157_4_gram2_right := by decide +kernel

private def box12157_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_4_gram2_left.bind (run row12157Orientation.signs 32 0x90839053506260526032932190212130321032b85098b2939083938291829362635290212130321091b22130321032b8b2a5a285b183b173213032b895b6a8b5b375b265))).map Grid.toRows)
private def box12157_4_gram3_run0 : Option (Grid 12) := box12157_4_gram3_run0Rows.map Grid.ofRows
private theorem box12157_4_gram3_run0_eq : (box12157_4_gram2_left.bind (run row12157Orientation.signs 32 0x90839053506260526032932190212130321032b85098b2939083938291829362635290212130321091b22130321032b8b2a5a285b183b173213032b895b6a8b5b375b265)) = box12157_4_gram3_run0 := by decide +kernel

private def box12157_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_4_gram3_run0.bind (run row12157Orientation.signs 2 0x90839053))).map Grid.toRows)
private def box12157_4_gram3_run32 : Option (Grid 12) := box12157_4_gram3_run32Rows.map Grid.ofRows
private theorem box12157_4_gram3_run32_eq : (box12157_4_gram3_run0.bind (run row12157Orientation.signs 2 0x90839053)) = box12157_4_gram3_run32 := by decide +kernel

private theorem box12157_4_gram3_run : box12157_4_gram2_left.bind (run row12157Orientation.signs 34 0x90839053506260526032932190212130321032b85098b2939083938291829362635290212130321091b22130321032b8b2a5a285b183b173213032b895b6a8b5b375b265) = box12157_4_gram3_run32 :=
  run_from_eq row12157Orientation.signs 32 2 0x90839053506260526032932190212130321032b85098b2939083938291829362635290212130321091b22130321032b8b2a5a285b183b173213032b895b6a8b5b375b265 box12157_4_gram3_run0_eq (box12157_4_gram3_run32_eq)

def box12157_4_gram3 : Tree 12 := .close 34 0x90839053506260526032932190212130321032b85098b2939083938291829362635290212130321091b22130321032b8b2a5a285b183b173213032b895b6a8b5b375b265
private theorem box12157_4_gram3_checked : box12157_4_gram3.checkToFrom row12157Orientation.signs (fun _ => false) box12157_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box12157_4_gram3_run (by decide +kernel)

private def box12157_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_4_gram2_right.bind (run row12157Orientation.signs 2 0xa3b8a8b5))).map Grid.toRows)
private def box12157_4_gram4_run0 : Option (Grid 12) := box12157_4_gram4_run0Rows.map Grid.ofRows
private theorem box12157_4_gram4_run0_eq : (box12157_4_gram2_right.bind (run row12157Orientation.signs 2 0xa3b8a8b5)) = box12157_4_gram4_run0 := by decide +kernel

private theorem box12157_4_gram4_run : box12157_4_gram2_right.bind (run row12157Orientation.signs 2 0xa3b8a8b5) = box12157_4_gram4_run0 :=
  box12157_4_gram4_run0_eq

private def box12157_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_4_gram4_run0 0 0 6 11 (41369600281401) false).map Grid.toRows)
private def box12157_4_gram4_left : Option (Grid 12) := box12157_4_gram4_leftRows.map Grid.ofRows
private theorem box12157_4_gram4_left_eq : splitChild? row12157Orientation.signs box12157_4_gram4_run0 0 0 6 11 (41369600281401) false = box12157_4_gram4_left := by decide +kernel

private def box12157_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_4_gram4_run0 0 0 6 11 (41369600281401) true).map Grid.toRows)
private def box12157_4_gram4_right : Option (Grid 12) := box12157_4_gram4_rightRows.map Grid.ofRows
private theorem box12157_4_gram4_right_eq : splitChild? row12157Orientation.signs box12157_4_gram4_run0 0 0 6 11 (41369600281401) true = box12157_4_gram4_right := by decide +kernel

private def box12157_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_4_gram4_left.bind (run row12157Orientation.signs 6 0x95bab4a964a9a9b6a7b695b6))).map Grid.toRows)
private def box12157_4_gram5_run0 : Option (Grid 12) := box12157_4_gram5_run0Rows.map Grid.ofRows
private theorem box12157_4_gram5_run0_eq : (box12157_4_gram4_left.bind (run row12157Orientation.signs 6 0x95bab4a964a9a9b6a7b695b6)) = box12157_4_gram5_run0 := by decide +kernel

private theorem box12157_4_gram5_run : box12157_4_gram4_left.bind (run row12157Orientation.signs 6 0x95bab4a964a9a9b6a7b695b6) = box12157_4_gram5_run0 :=
  box12157_4_gram5_run0_eq

private def box12157_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_4_gram5_run0 0 0 5 11 (-142076626885110) false).map Grid.toRows)
private def box12157_4_gram5_left : Option (Grid 12) := box12157_4_gram5_leftRows.map Grid.ofRows
private theorem box12157_4_gram5_left_eq : splitChild? row12157Orientation.signs box12157_4_gram5_run0 0 0 5 11 (-142076626885110) false = box12157_4_gram5_left := by decide +kernel

private def box12157_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_4_gram5_run0 0 0 5 11 (-142076626885110) true).map Grid.toRows)
private def box12157_4_gram5_right : Option (Grid 12) := box12157_4_gram5_rightRows.map Grid.ofRows
private theorem box12157_4_gram5_right_eq : splitChild? row12157Orientation.signs box12157_4_gram5_run0 0 0 5 11 (-142076626885110) true = box12157_4_gram5_right := by decide +kernel

private def box12157_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_4_gram5_left.bind (run row12157Orientation.signs 32 0x321021b9b1763265b18391b261b2b3626352638061302130321053b832b8b176b2a56194b1836082b362635263808170213061203210a2b6b2a57083865370536082917250626352605221303210a2b687a586a563a5b2a5a28550832130a3b853b832b8a8b586b5b375b265))).map Grid.toRows)
private def box12157_4_gram6_run0 : Option (Grid 12) := box12157_4_gram6_run0Rows.map Grid.ofRows
private theorem box12157_4_gram6_run0_eq : (box12157_4_gram5_left.bind (run row12157Orientation.signs 32 0x321021b9b1763265b18391b261b2b3626352638061302130321053b832b8b176b2a56194b1836082b362635263808170213061203210a2b6b2a57083865370536082917250626352605221303210a2b687a586a563a5b2a5a28550832130a3b853b832b8a8b586b5b375b265)) = box12157_4_gram6_run0 := by decide +kernel

private def box12157_4_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_4_gram6_run0.bind (run row12157Orientation.signs 22 0x321021b9b1763265b18391b261b2b3626352638061302130321053b832b8b176b2a56194b1836082b3626352))).map Grid.toRows)
private def box12157_4_gram6_run32 : Option (Grid 12) := box12157_4_gram6_run32Rows.map Grid.ofRows
private theorem box12157_4_gram6_run32_eq : (box12157_4_gram6_run0.bind (run row12157Orientation.signs 22 0x321021b9b1763265b18391b261b2b3626352638061302130321053b832b8b176b2a56194b1836082b3626352)) = box12157_4_gram6_run32 := by decide +kernel

private theorem box12157_4_gram6_run : box12157_4_gram5_left.bind (run row12157Orientation.signs 54 0x321021b9b1763265b18391b261b2b3626352638061302130321053b832b8b176b2a56194b1836082b362635263808170213061203210a2b6b2a57083865370536082917250626352605221303210a2b687a586a563a5b2a5a28550832130a3b853b832b8a8b586b5b375b265) = box12157_4_gram6_run32 :=
  run_from_eq row12157Orientation.signs 32 22 0x321021b9b1763265b18391b261b2b3626352638061302130321053b832b8b176b2a56194b1836082b362635263808170213061203210a2b6b2a57083865370536082917250626352605221303210a2b687a586a563a5b2a5a28550832130a3b853b832b8a8b586b5b375b265 box12157_4_gram6_run0_eq (box12157_4_gram6_run32_eq)

def box12157_4_gram6 : Tree 12 := .close 54 0x321021b9b1763265b18391b261b2b3626352638061302130321053b832b8b176b2a56194b1836082b362635263808170213061203210a2b6b2a57083865370536082917250626352605221303210a2b687a586a563a5b2a5a28550832130a3b853b832b8a8b586b5b375b265
private theorem box12157_4_gram6_checked : box12157_4_gram6.checkToFrom row12157Orientation.signs (fun _ => false) box12157_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box12157_4_gram6_run (by decide +kernel)

private def box12157_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_4_gram5_right.bind (run row12157Orientation.signs 18 0x625363523241213053b863983298b38787b692b642b686b593b5b26586ba95b6a8b5b295))).map Grid.toRows)
private def box12157_4_gram7_run0 : Option (Grid 12) := box12157_4_gram7_run0Rows.map Grid.ofRows
private theorem box12157_4_gram7_run0_eq : (box12157_4_gram5_right.bind (run row12157Orientation.signs 18 0x625363523241213053b863983298b38787b692b642b686b593b5b26586ba95b6a8b5b295)) = box12157_4_gram7_run0 := by decide +kernel

private theorem box12157_4_gram7_run : box12157_4_gram5_right.bind (run row12157Orientation.signs 18 0x625363523241213053b863983298b38787b692b642b686b593b5b26586ba95b6a8b5b295) = box12157_4_gram7_run0 :=
  box12157_4_gram7_run0_eq

def box12157_4_gram7 : Tree 12 := .close 18 0x625363523241213053b863983298b38787b692b642b686b593b5b26586ba95b6a8b5b295
private theorem box12157_4_gram7_checked : box12157_4_gram7.checkToFrom row12157Orientation.signs (fun _ => false) box12157_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box12157_4_gram7_run (by decide +kernel)

def box12157_4_gram5 : Tree 12 := .split 6 0x95bab4a964a9a9b6a7b695b6 5 11 (-142076626885110) box12157_4_gram6 box12157_4_gram7
private theorem box12157_4_gram5_checked : box12157_4_gram5.checkToFrom row12157Orientation.signs (fun _ => false) box12157_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box12157_4_gram5_run box12157_4_gram5_left_eq box12157_4_gram5_right_eq box12157_4_gram6_checked box12157_4_gram7_checked

private def box12157_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_4_gram4_right.bind (run row12157Orientation.signs 15 0xb2a5b293a293b97393b2b39293829362635232102197a9b697b6b296b276))).map Grid.toRows)
private def box12157_4_gram8_run0 : Option (Grid 12) := box12157_4_gram8_run0Rows.map Grid.ofRows
private theorem box12157_4_gram8_run0_eq : (box12157_4_gram4_right.bind (run row12157Orientation.signs 15 0xb2a5b293a293b97393b2b39293829362635232102197a9b697b6b296b276)) = box12157_4_gram8_run0 := by decide +kernel

private theorem box12157_4_gram8_run : box12157_4_gram4_right.bind (run row12157Orientation.signs 15 0xb2a5b293a293b97393b2b39293829362635232102197a9b697b6b296b276) = box12157_4_gram8_run0 :=
  box12157_4_gram8_run0_eq

def box12157_4_gram8 : Tree 12 := .close 15 0xb2a5b293a293b97393b2b39293829362635232102197a9b697b6b296b276
private theorem box12157_4_gram8_checked : box12157_4_gram8.checkToFrom row12157Orientation.signs (fun _ => false) box12157_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box12157_4_gram8_run (by decide +kernel)

def box12157_4_gram4 : Tree 12 := .split 2 0xa3b8a8b5 6 11 (41369600281401) box12157_4_gram5 box12157_4_gram8
private theorem box12157_4_gram4_checked : box12157_4_gram4.checkToFrom row12157Orientation.signs (fun _ => false) box12157_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box12157_4_gram4_run box12157_4_gram4_left_eq box12157_4_gram4_right_eq box12157_4_gram5_checked box12157_4_gram8_checked

def box12157_4_gram2 : Tree 12 := .split 2 0x729697b6 5 11 (-163262772147799) box12157_4_gram3 box12157_4_gram4
private theorem box12157_4_gram2_checked : box12157_4_gram2.checkToFrom row12157Orientation.signs (fun _ => false) box12157_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box12157_4_gram2_run box12157_4_gram2_left_eq box12157_4_gram2_right_eq box12157_4_gram3_checked box12157_4_gram4_checked

private def box12157_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_4_gram1_right.bind (run row12157Orientation.signs 11 0x93b2b3929382936263523210219797b6b9a6b296b276))).map Grid.toRows)
private def box12157_4_gram9_run0 : Option (Grid 12) := box12157_4_gram9_run0Rows.map Grid.ofRows
private theorem box12157_4_gram9_run0_eq : (box12157_4_gram1_right.bind (run row12157Orientation.signs 11 0x93b2b3929382936263523210219797b6b9a6b296b276)) = box12157_4_gram9_run0 := by decide +kernel

private theorem box12157_4_gram9_run : box12157_4_gram1_right.bind (run row12157Orientation.signs 11 0x93b2b3929382936263523210219797b6b9a6b296b276) = box12157_4_gram9_run0 :=
  box12157_4_gram9_run0_eq

def box12157_4_gram9 : Tree 12 := .close 11 0x93b2b3929382936263523210219797b6b9a6b296b276
private theorem box12157_4_gram9_checked : box12157_4_gram9.checkToFrom row12157Orientation.signs (fun _ => false) box12157_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box12157_4_gram9_run (by decide +kernel)

def box12157_4_gram1 : Tree 12 := .split 1 0xb375 6 11 (64834260634892) box12157_4_gram2 box12157_4_gram9
private theorem box12157_4_gram1_checked : box12157_4_gram1.checkToFrom row12157Orientation.signs (fun _ => false) box12157_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box12157_4_gram1_run box12157_4_gram1_left_eq box12157_4_gram1_right_eq box12157_4_gram2_checked box12157_4_gram9_checked

private def box12157_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_4_gram0_right.bind (run row12157Orientation.signs 16 0x93626352932132109182917221303210329893b5213095bab5a995b8329893b5))).map Grid.toRows)
private def box12157_4_gram10_run0 : Option (Grid 12) := box12157_4_gram10_run0Rows.map Grid.ofRows
private theorem box12157_4_gram10_run0_eq : (box12157_4_gram0_right.bind (run row12157Orientation.signs 16 0x93626352932132109182917221303210329893b5213095bab5a995b8329893b5)) = box12157_4_gram10_run0 := by decide +kernel

private theorem box12157_4_gram10_run : box12157_4_gram0_right.bind (run row12157Orientation.signs 16 0x93626352932132109182917221303210329893b5213095bab5a995b8329893b5) = box12157_4_gram10_run0 :=
  box12157_4_gram10_run0_eq

def box12157_4_gram10 : Tree 12 := .close 16 0x93626352932132109182917221303210329893b5213095bab5a995b8329893b5
private theorem box12157_4_gram10_checked : box12157_4_gram10.checkToFrom row12157Orientation.signs (fun _ => false) box12157_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box12157_4_gram10_run (by decide +kernel)

def box12157_4_gram0 : Tree 12 := .split 19 0x2130321064b9b6a9a9b6b4a6729621303210b6a9a9b697b6506260522130b6a9b2964285a964 5 11 (-120890481622420) box12157_4_gram1 box12157_4_gram10
private theorem box12157_4_gram0_checked : box12157_4_gram0.checkToFrom row12157Orientation.signs (fun _ => false) box12157_4_start = true :=
  Tree.checkToFrom_split_eq box12157_4_gram0_run box12157_4_gram0_left_eq box12157_4_gram0_right_eq box12157_4_gram1_checked box12157_4_gram10_checked

def box12157_4 : CoherenceTree 12 := .box box12157_4_gram0

theorem box12157_4_checked : box12157_4.withAngles row12157Pattern row12157Orientation.signs row12157Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12157Pattern) (s := row12157Orientation.signs) (cuts := row12157Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box12157_4_gram0)
    box12157_4_start_eq box12157_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
