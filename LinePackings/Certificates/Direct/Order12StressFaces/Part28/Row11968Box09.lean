module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11968Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11968Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11968 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11968_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11968Pattern row11968Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box11968_9_start : Option (Grid 12) := box11968_9_startRows.map Grid.ofRows
private theorem box11968_9_start_eq : (some (angleStart row11968Pattern row11968Cuts (207112806300908, 207482242207841))) = box11968_9_start := by decide +kernel

private def box11968_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_9_start.bind (run row11968Orientation.signs 21 0xb37276326170213097b63276b263b592b3726172763270326032213032766173b2636592b37276323270))).map Grid.toRows)
private def box11968_9_gram0_run0 : Option (Grid 12) := box11968_9_gram0_run0Rows.map Grid.ofRows
private theorem box11968_9_gram0_run0_eq : (box11968_9_start.bind (run row11968Orientation.signs 21 0xb37276326170213097b63276b263b592b3726172763270326032213032766173b2636592b37276323270)) = box11968_9_gram0_run0 := by decide +kernel

private theorem box11968_9_gram0_run : box11968_9_start.bind (run row11968Orientation.signs 21 0xb37276326170213097b63276b263b592b3726172763270326032213032766173b2636592b37276323270) = box11968_9_gram0_run0 :=
  box11968_9_gram0_run0_eq

private def box11968_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_9_gram0_run0 0 0 5 11 (-107814041092981) false).map Grid.toRows)
private def box11968_9_gram0_left : Option (Grid 12) := box11968_9_gram0_leftRows.map Grid.ofRows
private theorem box11968_9_gram0_left_eq : splitChild? row11968Orientation.signs box11968_9_gram0_run0 0 0 5 11 (-107814041092981) false = box11968_9_gram0_left := by decide +kernel

private def box11968_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_9_gram0_run0 0 0 5 11 (-107814041092981) true).map Grid.toRows)
private def box11968_9_gram0_right : Option (Grid 12) := box11968_9_gram0_rightRows.map Grid.ofRows
private theorem box11968_9_gram0_right_eq : splitChild? row11968Orientation.signs box11968_9_gram0_run0 0 0 5 11 (-107814041092981) true = box11968_9_gram0_right := by decide +kernel

private def box11968_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_9_gram0_left.bind (run row11968Orientation.signs 6 0xb173b375875365b853b853b7))).map Grid.toRows)
private def box11968_9_gram1_run0 : Option (Grid 12) := box11968_9_gram1_run0Rows.map Grid.ofRows
private theorem box11968_9_gram1_run0_eq : (box11968_9_gram0_left.bind (run row11968Orientation.signs 6 0xb173b375875365b853b853b7)) = box11968_9_gram1_run0 := by decide +kernel

private theorem box11968_9_gram1_run : box11968_9_gram0_left.bind (run row11968Orientation.signs 6 0xb173b375875365b853b853b7) = box11968_9_gram1_run0 :=
  box11968_9_gram1_run0_eq

private def box11968_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_9_gram1_run0 0 0 5 6 (96181621331490) false).map Grid.toRows)
private def box11968_9_gram1_left : Option (Grid 12) := box11968_9_gram1_leftRows.map Grid.ofRows
private theorem box11968_9_gram1_left_eq : splitChild? row11968Orientation.signs box11968_9_gram1_run0 0 0 5 6 (96181621331490) false = box11968_9_gram1_left := by decide +kernel

private def box11968_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_9_gram1_run0 0 0 5 6 (96181621331490) true).map Grid.toRows)
private def box11968_9_gram1_right : Option (Grid 12) := box11968_9_gram1_rightRows.map Grid.ofRows
private theorem box11968_9_gram1_right_eq : splitChild? row11968Orientation.signs box11968_9_gram1_run0 0 0 5 6 (96181621331490) true = box11968_9_gram1_right := by decide +kernel

private def box11968_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_9_gram1_left.bind (run row11968Orientation.signs 32 0xa1b7a7b5b1a5a1945163917261725362b1327132513221303210a7b82197b596b2767295a975b375b965976597838763873276326532a7b86398b596958693658265873265322130639832859365826551735362))).map Grid.toRows)
private def box11968_9_gram2_run0 : Option (Grid 12) := box11968_9_gram2_run0Rows.map Grid.ofRows
private theorem box11968_9_gram2_run0_eq : (box11968_9_gram1_left.bind (run row11968Orientation.signs 32 0xa1b7a7b5b1a5a1945163917261725362b1327132513221303210a7b82197b596b2767295a975b375b965976597838763873276326532a7b86398b596958693658265873265322130639832859365826551735362)) = box11968_9_gram2_run0 := by decide +kernel

private def box11968_9_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_9_gram2_run0.bind (run row11968Orientation.signs 10 0xa1b7a7b5b1a5a1945163917261725362b1327132))).map Grid.toRows)
private def box11968_9_gram2_run32 : Option (Grid 12) := box11968_9_gram2_run32Rows.map Grid.ofRows
private theorem box11968_9_gram2_run32_eq : (box11968_9_gram2_run0.bind (run row11968Orientation.signs 10 0xa1b7a7b5b1a5a1945163917261725362b1327132)) = box11968_9_gram2_run32 := by decide +kernel

private theorem box11968_9_gram2_run : box11968_9_gram1_left.bind (run row11968Orientation.signs 42 0xa1b7a7b5b1a5a1945163917261725362b1327132513221303210a7b82197b596b2767295a975b375b965976597838763873276326532a7b86398b596958693658265873265322130639832859365826551735362) = box11968_9_gram2_run32 :=
  run_from_eq row11968Orientation.signs 32 10 0xa1b7a7b5b1a5a1945163917261725362b1327132513221303210a7b82197b596b2767295a975b375b965976597838763873276326532a7b86398b596958693658265873265322130639832859365826551735362 box11968_9_gram2_run0_eq (box11968_9_gram2_run32_eq)

def box11968_9_gram2 : Tree 12 := .close 42 0xa1b7a7b5b1a5a1945163917261725362b1327132513221303210a7b82197b596b2767295a975b375b965976597838763873276326532a7b86398b596958693658265873265322130639832859365826551735362
private theorem box11968_9_gram2_checked : box11968_9_gram2.checkToFrom row11968Orientation.signs (fun _ => false) box11968_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box11968_9_gram2_run (by decide +kernel)

private def box11968_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_9_gram1_right.bind (run row11968Orientation.signs 32 0xa163615351b2615263a1a631a32151ba61a7b1a4a194917261729732b132a1325132a9869286a6b57285a875b375a37597659365b26582658753a17265b8a3b853b8b4a8b896a7b587b5a2b5b965b173b59695867285b3758265b562))).map Grid.toRows)
private def box11968_9_gram3_run0 : Option (Grid 12) := box11968_9_gram3_run0Rows.map Grid.ofRows
private theorem box11968_9_gram3_run0_eq : (box11968_9_gram1_right.bind (run row11968Orientation.signs 32 0xa163615351b2615263a1a631a32151ba61a7b1a4a194917261729732b132a1325132a9869286a6b57285a875b375a37597659365b26582658753a17265b8a3b853b8b4a8b896a7b587b5a2b5b965b173b59695867285b3758265b562)) = box11968_9_gram3_run0 := by decide +kernel

private def box11968_9_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_9_gram3_run0.bind (run row11968Orientation.signs 14 0xa163615351b2615263a1a631a32151ba61a7b1a4a194917261729732))).map Grid.toRows)
private def box11968_9_gram3_run32 : Option (Grid 12) := box11968_9_gram3_run32Rows.map Grid.ofRows
private theorem box11968_9_gram3_run32_eq : (box11968_9_gram3_run0.bind (run row11968Orientation.signs 14 0xa163615351b2615263a1a631a32151ba61a7b1a4a194917261729732)) = box11968_9_gram3_run32 := by decide +kernel

private theorem box11968_9_gram3_run : box11968_9_gram1_right.bind (run row11968Orientation.signs 46 0xa163615351b2615263a1a631a32151ba61a7b1a4a194917261729732b132a1325132a9869286a6b57285a875b375a37597659365b26582658753a17265b8a3b853b8b4a8b896a7b587b5a2b5b965b173b59695867285b3758265b562) = box11968_9_gram3_run32 :=
  run_from_eq row11968Orientation.signs 32 14 0xa163615351b2615263a1a631a32151ba61a7b1a4a194917261729732b132a1325132a9869286a6b57285a875b375a37597659365b26582658753a17265b8a3b853b8b4a8b896a7b587b5a2b5b965b173b59695867285b3758265b562 box11968_9_gram3_run0_eq (box11968_9_gram3_run32_eq)

def box11968_9_gram3 : Tree 12 := .close 46 0xa163615351b2615263a1a631a32151ba61a7b1a4a194917261729732b132a1325132a9869286a6b57285a875b375a37597659365b26582658753a17265b8a3b853b8b4a8b896a7b587b5a2b5b965b173b59695867285b3758265b562
private theorem box11968_9_gram3_checked : box11968_9_gram3.checkToFrom row11968Orientation.signs (fun _ => false) box11968_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box11968_9_gram3_run (by decide +kernel)

def box11968_9_gram1 : Tree 12 := .split 6 0xb173b375875365b853b853b7 5 6 (96181621331490) box11968_9_gram2 box11968_9_gram3
private theorem box11968_9_gram1_checked : box11968_9_gram1.checkToFrom row11968Orientation.signs (fun _ => false) box11968_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box11968_9_gram1_run box11968_9_gram1_left_eq box11968_9_gram1_right_eq box11968_9_gram2_checked box11968_9_gram3_checked

private theorem box11968_9_gram4_run : box11968_9_gram0_right.bind (run row11968Orientation.signs 0 0x0) = box11968_9_gram0_right :=
  run_from_zero row11968Orientation.signs 0 box11968_9_gram0_right

private def box11968_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_9_gram0_right 0 0 5 6 (129475738619135) false).map Grid.toRows)
private def box11968_9_gram4_left : Option (Grid 12) := box11968_9_gram4_leftRows.map Grid.ofRows
private theorem box11968_9_gram4_left_eq : splitChild? row11968Orientation.signs box11968_9_gram0_right 0 0 5 6 (129475738619135) false = box11968_9_gram4_left := by decide +kernel

private def box11968_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_9_gram0_right 0 0 5 6 (129475738619135) true).map Grid.toRows)
private def box11968_9_gram4_right : Option (Grid 12) := box11968_9_gram4_rightRows.map Grid.ofRows
private theorem box11968_9_gram4_right_eq : splitChild? row11968Orientation.signs box11968_9_gram0_right 0 0 5 6 (129475738619135) true = box11968_9_gram4_right := by decide +kernel

private def box11968_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_9_gram4_left.bind (run row11968Orientation.signs 1 0x5362))).map Grid.toRows)
private def box11968_9_gram5_run0 : Option (Grid 12) := box11968_9_gram5_run0Rows.map Grid.ofRows
private theorem box11968_9_gram5_run0_eq : (box11968_9_gram4_left.bind (run row11968Orientation.signs 1 0x5362)) = box11968_9_gram5_run0 := by decide +kernel

private theorem box11968_9_gram5_run : box11968_9_gram4_left.bind (run row11968Orientation.signs 1 0x5362) = box11968_9_gram5_run0 :=
  box11968_9_gram5_run0_eq

private def box11968_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_9_gram5_run0 0 0 5 11 (-65565723977448) false).map Grid.toRows)
private def box11968_9_gram5_left : Option (Grid 12) := box11968_9_gram5_leftRows.map Grid.ofRows
private theorem box11968_9_gram5_left_eq : splitChild? row11968Orientation.signs box11968_9_gram5_run0 0 0 5 11 (-65565723977448) false = box11968_9_gram5_left := by decide +kernel

private def box11968_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_9_gram5_run0 0 0 5 11 (-65565723977448) true).map Grid.toRows)
private def box11968_9_gram5_right : Option (Grid 12) := box11968_9_gram5_rightRows.map Grid.ofRows
private theorem box11968_9_gram5_right_eq : splitChild? row11968Orientation.signs box11968_9_gram5_run0 0 0 5 11 (-65565723977448) true = box11968_9_gram5_right := by decide +kernel

private def box11968_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_9_gram5_left.bind (run row11968Orientation.signs 1 0xa7b5))).map Grid.toRows)
private def box11968_9_gram6_run0 : Option (Grid 12) := box11968_9_gram6_run0Rows.map Grid.ofRows
private theorem box11968_9_gram6_run0_eq : (box11968_9_gram5_left.bind (run row11968Orientation.signs 1 0xa7b5)) = box11968_9_gram6_run0 := by decide +kernel

private theorem box11968_9_gram6_run : box11968_9_gram5_left.bind (run row11968Orientation.signs 1 0xa7b5) = box11968_9_gram6_run0 :=
  box11968_9_gram6_run0_eq

private def box11968_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_9_gram6_run0 0 0 5 6 (90999953987706) false).map Grid.toRows)
private def box11968_9_gram6_left : Option (Grid 12) := box11968_9_gram6_leftRows.map Grid.ofRows
private theorem box11968_9_gram6_left_eq : splitChild? row11968Orientation.signs box11968_9_gram6_run0 0 0 5 6 (90999953987706) false = box11968_9_gram6_left := by decide +kernel

private def box11968_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_9_gram6_run0 0 0 5 6 (90999953987706) true).map Grid.toRows)
private def box11968_9_gram6_right : Option (Grid 12) := box11968_9_gram6_rightRows.map Grid.ofRows
private theorem box11968_9_gram6_right_eq : splitChild? row11968Orientation.signs box11968_9_gram6_run0 0 0 5 6 (90999953987706) true = box11968_9_gram6_right := by decide +kernel

private def box11968_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_9_gram6_left.bind (run row11968Orientation.signs 26 0x91a49172a13221302197a2b572953285a975a3759765826597838763b26353628732763265326398538632869365826595625362))).map Grid.toRows)
private def box11968_9_gram7_run0 : Option (Grid 12) := box11968_9_gram7_run0Rows.map Grid.ofRows
private theorem box11968_9_gram7_run0_eq : (box11968_9_gram6_left.bind (run row11968Orientation.signs 26 0x91a49172a13221302197a2b572953285a975a3759765826597838763b26353628732763265326398538632869365826595625362)) = box11968_9_gram7_run0 := by decide +kernel

private theorem box11968_9_gram7_run : box11968_9_gram6_left.bind (run row11968Orientation.signs 26 0x91a49172a13221302197a2b572953285a975a3759765826597838763b26353628732763265326398538632869365826595625362) = box11968_9_gram7_run0 :=
  box11968_9_gram7_run0_eq

def box11968_9_gram7 : Tree 12 := .close 26 0x91a49172a13221302197a2b572953285a975a3759765826597838763b26353628732763265326398538632869365826595625362
private theorem box11968_9_gram7_checked : box11968_9_gram7.checkToFrom row11968Orientation.signs (fun _ => false) box11968_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box11968_9_gram7_run (by decide +kernel)

private def box11968_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_9_gram6_right.bind (run row11968Orientation.signs 3 0x873253768265))).map Grid.toRows)
private def box11968_9_gram8_run0 : Option (Grid 12) := box11968_9_gram8_run0Rows.map Grid.ofRows
private theorem box11968_9_gram8_run0_eq : (box11968_9_gram6_right.bind (run row11968Orientation.signs 3 0x873253768265)) = box11968_9_gram8_run0 := by decide +kernel

private theorem box11968_9_gram8_run : box11968_9_gram6_right.bind (run row11968Orientation.signs 3 0x873253768265) = box11968_9_gram8_run0 :=
  box11968_9_gram8_run0_eq

private def box11968_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_9_gram8_run0 0 0 5 11 (-86689882535215) false).map Grid.toRows)
private def box11968_9_gram8_left : Option (Grid 12) := box11968_9_gram8_leftRows.map Grid.ofRows
private theorem box11968_9_gram8_left_eq : splitChild? row11968Orientation.signs box11968_9_gram8_run0 0 0 5 11 (-86689882535215) false = box11968_9_gram8_left := by decide +kernel

private def box11968_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_9_gram8_run0 0 0 5 11 (-86689882535215) true).map Grid.toRows)
private def box11968_9_gram8_right : Option (Grid 12) := box11968_9_gram8_rightRows.map Grid.ofRows
private theorem box11968_9_gram8_right_eq : splitChild? row11968Orientation.signs box11968_9_gram8_run0 0 0 5 11 (-86689882535215) true = box11968_9_gram8_right := by decide +kernel

private def box11968_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_9_gram8_left.bind (run row11968Orientation.signs 3 0xa7b587b5a2b5))).map Grid.toRows)
private def box11968_9_gram9_run0 : Option (Grid 12) := box11968_9_gram9_run0Rows.map Grid.ofRows
private theorem box11968_9_gram9_run0_eq : (box11968_9_gram8_left.bind (run row11968Orientation.signs 3 0xa7b587b5a2b5)) = box11968_9_gram9_run0 := by decide +kernel

private theorem box11968_9_gram9_run : box11968_9_gram8_left.bind (run row11968Orientation.signs 3 0xa7b587b5a2b5) = box11968_9_gram9_run0 :=
  box11968_9_gram9_run0_eq

private def box11968_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_9_gram9_run0 0 0 5 6 (110237846303420) false).map Grid.toRows)
private def box11968_9_gram9_left : Option (Grid 12) := box11968_9_gram9_leftRows.map Grid.ofRows
private theorem box11968_9_gram9_left_eq : splitChild? row11968Orientation.signs box11968_9_gram9_run0 0 0 5 6 (110237846303420) false = box11968_9_gram9_left := by decide +kernel

private def box11968_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_9_gram9_run0 0 0 5 6 (110237846303420) true).map Grid.toRows)
private def box11968_9_gram9_right : Option (Grid 12) := box11968_9_gram9_rightRows.map Grid.ofRows
private theorem box11968_9_gram9_right_eq : splitChild? row11968Orientation.signs box11968_9_gram9_run0 0 0 5 6 (110237846303420) true = box11968_9_gram9_right := by decide +kernel

private def box11968_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_9_gram9_left.bind (run row11968Orientation.signs 17 0x91a4a172917297322130321021977285a97597659732873295869286936582655362))).map Grid.toRows)
private def box11968_9_gram10_run0 : Option (Grid 12) := box11968_9_gram10_run0Rows.map Grid.ofRows
private theorem box11968_9_gram10_run0_eq : (box11968_9_gram9_left.bind (run row11968Orientation.signs 17 0x91a4a172917297322130321021977285a97597659732873295869286936582655362)) = box11968_9_gram10_run0 := by decide +kernel

private theorem box11968_9_gram10_run : box11968_9_gram9_left.bind (run row11968Orientation.signs 17 0x91a4a172917297322130321021977285a97597659732873295869286936582655362) = box11968_9_gram10_run0 :=
  box11968_9_gram10_run0_eq

def box11968_9_gram10 : Tree 12 := .close 17 0x91a4a172917297322130321021977285a97597659732873295869286936582655362
private theorem box11968_9_gram10_checked : box11968_9_gram10.checkToFrom row11968Orientation.signs (fun _ => false) box11968_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box11968_9_gram10_run (by decide +kernel)

private def box11968_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_9_gram9_right.bind (run row11968Orientation.signs 22 0x93212130321021a7219791a4a1949372a172917297329721a9869286a6b5a2857285a8759765876593658265))).map Grid.toRows)
private def box11968_9_gram11_run0 : Option (Grid 12) := box11968_9_gram11_run0Rows.map Grid.ofRows
private theorem box11968_9_gram11_run0_eq : (box11968_9_gram9_right.bind (run row11968Orientation.signs 22 0x93212130321021a7219791a4a1949372a172917297329721a9869286a6b5a2857285a8759765876593658265)) = box11968_9_gram11_run0 := by decide +kernel

private theorem box11968_9_gram11_run : box11968_9_gram9_right.bind (run row11968Orientation.signs 22 0x93212130321021a7219791a4a1949372a172917297329721a9869286a6b5a2857285a8759765876593658265) = box11968_9_gram11_run0 :=
  box11968_9_gram11_run0_eq

def box11968_9_gram11 : Tree 12 := .close 22 0x93212130321021a7219791a4a1949372a172917297329721a9869286a6b5a2857285a8759765876593658265
private theorem box11968_9_gram11_checked : box11968_9_gram11.checkToFrom row11968Orientation.signs (fun _ => false) box11968_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box11968_9_gram11_run (by decide +kernel)

def box11968_9_gram9 : Tree 12 := .split 3 0xa7b587b5a2b5 5 6 (110237846303420) box11968_9_gram10 box11968_9_gram11
private theorem box11968_9_gram9_checked : box11968_9_gram9.checkToFrom row11968Orientation.signs (fun _ => false) box11968_9_gram8_left = true :=
  Tree.checkToFrom_split_eq box11968_9_gram9_run box11968_9_gram9_left_eq box11968_9_gram9_right_eq box11968_9_gram10_checked box11968_9_gram11_checked

private def box11968_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_9_gram8_right.bind (run row11968Orientation.signs 3 0xa7b587b5a2b5))).map Grid.toRows)
private def box11968_9_gram12_run0 : Option (Grid 12) := box11968_9_gram12_run0Rows.map Grid.ofRows
private theorem box11968_9_gram12_run0_eq : (box11968_9_gram8_right.bind (run row11968Orientation.signs 3 0xa7b587b5a2b5)) = box11968_9_gram12_run0 := by decide +kernel

private theorem box11968_9_gram12_run : box11968_9_gram8_right.bind (run row11968Orientation.signs 3 0xa7b587b5a2b5) = box11968_9_gram12_run0 :=
  box11968_9_gram12_run0_eq

private def box11968_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_9_gram12_run0 0 0 5 6 (110237846303420) false).map Grid.toRows)
private def box11968_9_gram12_left : Option (Grid 12) := box11968_9_gram12_leftRows.map Grid.ofRows
private theorem box11968_9_gram12_left_eq : splitChild? row11968Orientation.signs box11968_9_gram12_run0 0 0 5 6 (110237846303420) false = box11968_9_gram12_left := by decide +kernel

private def box11968_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_9_gram12_run0 0 0 5 6 (110237846303420) true).map Grid.toRows)
private def box11968_9_gram12_right : Option (Grid 12) := box11968_9_gram12_rightRows.map Grid.ofRows
private theorem box11968_9_gram12_right_eq : splitChild? row11968Orientation.signs box11968_9_gram12_run0 0 0 5 6 (110237846303420) true = box11968_9_gram12_right := by decide +kernel

private def box11968_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_9_gram12_left.bind (run row11968Orientation.signs 25 0x923193212130321021a7a1949372917297212130321021977285a97597659783873295869286a2b5b2858765936582655362))).map Grid.toRows)
private def box11968_9_gram13_run0 : Option (Grid 12) := box11968_9_gram13_run0Rows.map Grid.ofRows
private theorem box11968_9_gram13_run0_eq : (box11968_9_gram12_left.bind (run row11968Orientation.signs 25 0x923193212130321021a7a1949372917297212130321021977285a97597659783873295869286a2b5b2858765936582655362)) = box11968_9_gram13_run0 := by decide +kernel

private theorem box11968_9_gram13_run : box11968_9_gram12_left.bind (run row11968Orientation.signs 25 0x923193212130321021a7a1949372917297212130321021977285a97597659783873295869286a2b5b2858765936582655362) = box11968_9_gram13_run0 :=
  box11968_9_gram13_run0_eq

def box11968_9_gram13 : Tree 12 := .close 25 0x923193212130321021a7a1949372917297212130321021977285a97597659783873295869286a2b5b2858765936582655362
private theorem box11968_9_gram13_checked : box11968_9_gram13.checkToFrom row11968Orientation.signs (fun _ => false) box11968_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box11968_9_gram13_run (by decide +kernel)

private def box11968_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_9_gram12_right.bind (run row11968Orientation.signs 22 0x93212130321021a7219791a4a194a952a271a194a9729172a9529732972195869286a2857285976593658265))).map Grid.toRows)
private def box11968_9_gram14_run0 : Option (Grid 12) := box11968_9_gram14_run0Rows.map Grid.ofRows
private theorem box11968_9_gram14_run0_eq : (box11968_9_gram12_right.bind (run row11968Orientation.signs 22 0x93212130321021a7219791a4a194a952a271a194a9729172a9529732972195869286a2857285976593658265)) = box11968_9_gram14_run0 := by decide +kernel

private theorem box11968_9_gram14_run : box11968_9_gram12_right.bind (run row11968Orientation.signs 22 0x93212130321021a7219791a4a194a952a271a194a9729172a9529732972195869286a2857285976593658265) = box11968_9_gram14_run0 :=
  box11968_9_gram14_run0_eq

def box11968_9_gram14 : Tree 12 := .close 22 0x93212130321021a7219791a4a194a952a271a194a9729172a9529732972195869286a2857285976593658265
private theorem box11968_9_gram14_checked : box11968_9_gram14.checkToFrom row11968Orientation.signs (fun _ => false) box11968_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box11968_9_gram14_run (by decide +kernel)

def box11968_9_gram12 : Tree 12 := .split 3 0xa7b587b5a2b5 5 6 (110237846303420) box11968_9_gram13 box11968_9_gram14
private theorem box11968_9_gram12_checked : box11968_9_gram12.checkToFrom row11968Orientation.signs (fun _ => false) box11968_9_gram8_right = true :=
  Tree.checkToFrom_split_eq box11968_9_gram12_run box11968_9_gram12_left_eq box11968_9_gram12_right_eq box11968_9_gram13_checked box11968_9_gram14_checked

def box11968_9_gram8 : Tree 12 := .split 3 0x873253768265 5 11 (-86689882535215) box11968_9_gram9 box11968_9_gram12
private theorem box11968_9_gram8_checked : box11968_9_gram8.checkToFrom row11968Orientation.signs (fun _ => false) box11968_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box11968_9_gram8_run box11968_9_gram8_left_eq box11968_9_gram8_right_eq box11968_9_gram9_checked box11968_9_gram12_checked

def box11968_9_gram6 : Tree 12 := .split 1 0xa7b5 5 6 (90999953987706) box11968_9_gram7 box11968_9_gram8
private theorem box11968_9_gram6_checked : box11968_9_gram6.checkToFrom row11968Orientation.signs (fun _ => false) box11968_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box11968_9_gram6_run box11968_9_gram6_left_eq box11968_9_gram6_right_eq box11968_9_gram7_checked box11968_9_gram8_checked

private def box11968_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_9_gram5_right.bind (run row11968Orientation.signs 2 0xa5b7a7b5))).map Grid.toRows)
private def box11968_9_gram15_run0 : Option (Grid 12) := box11968_9_gram15_run0Rows.map Grid.ofRows
private theorem box11968_9_gram15_run0_eq : (box11968_9_gram5_right.bind (run row11968Orientation.signs 2 0xa5b7a7b5)) = box11968_9_gram15_run0 := by decide +kernel

private theorem box11968_9_gram15_run : box11968_9_gram5_right.bind (run row11968Orientation.signs 2 0xa5b7a7b5) = box11968_9_gram15_run0 :=
  box11968_9_gram15_run0_eq

def box11968_9_gram15 : Tree 12 := .close 2 0xa5b7a7b5
private theorem box11968_9_gram15_checked : box11968_9_gram15.checkToFrom row11968Orientation.signs (fun _ => false) box11968_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box11968_9_gram15_run (by decide +kernel)

def box11968_9_gram5 : Tree 12 := .split 1 0x5362 5 11 (-65565723977448) box11968_9_gram6 box11968_9_gram15
private theorem box11968_9_gram5_checked : box11968_9_gram5.checkToFrom row11968Orientation.signs (fun _ => false) box11968_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box11968_9_gram5_run box11968_9_gram5_left_eq box11968_9_gram5_right_eq box11968_9_gram6_checked box11968_9_gram15_checked

private def box11968_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_9_gram4_right.bind (run row11968Orientation.signs 1 0x5376))).map Grid.toRows)
private def box11968_9_gram16_run0 : Option (Grid 12) := box11968_9_gram16_run0Rows.map Grid.ofRows
private theorem box11968_9_gram16_run0_eq : (box11968_9_gram4_right.bind (run row11968Orientation.signs 1 0x5376)) = box11968_9_gram16_run0 := by decide +kernel

private theorem box11968_9_gram16_run : box11968_9_gram4_right.bind (run row11968Orientation.signs 1 0x5376) = box11968_9_gram16_run0 :=
  box11968_9_gram16_run0_eq

private def box11968_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_9_gram16_run0 0 0 5 11 (-65565723977448) false).map Grid.toRows)
private def box11968_9_gram16_left : Option (Grid 12) := box11968_9_gram16_leftRows.map Grid.ofRows
private theorem box11968_9_gram16_left_eq : splitChild? row11968Orientation.signs box11968_9_gram16_run0 0 0 5 11 (-65565723977448) false = box11968_9_gram16_left := by decide +kernel

private def box11968_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_9_gram16_run0 0 0 5 11 (-65565723977448) true).map Grid.toRows)
private def box11968_9_gram16_right : Option (Grid 12) := box11968_9_gram16_rightRows.map Grid.ofRows
private theorem box11968_9_gram16_right_eq : splitChild? row11968Orientation.signs box11968_9_gram16_run0 0 0 5 11 (-65565723977448) true = box11968_9_gram16_right := by decide +kernel

private theorem box11968_9_gram17_run : box11968_9_gram16_left.bind (run row11968Orientation.signs 0 0x0) = box11968_9_gram16_left :=
  run_from_zero row11968Orientation.signs 0 box11968_9_gram16_left

private def box11968_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_9_gram16_left 0 0 5 6 (152496954064467) false).map Grid.toRows)
private def box11968_9_gram17_left : Option (Grid 12) := box11968_9_gram17_leftRows.map Grid.ofRows
private theorem box11968_9_gram17_left_eq : splitChild? row11968Orientation.signs box11968_9_gram16_left 0 0 5 6 (152496954064467) false = box11968_9_gram17_left := by decide +kernel

private def box11968_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_9_gram16_left 0 0 5 6 (152496954064467) true).map Grid.toRows)
private def box11968_9_gram17_right : Option (Grid 12) := box11968_9_gram17_rightRows.map Grid.ofRows
private theorem box11968_9_gram17_right_eq : splitChild? row11968Orientation.signs box11968_9_gram16_left 0 0 5 6 (152496954064467) true = box11968_9_gram17_right := by decide +kernel

private def box11968_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_9_gram17_left.bind (run row11968Orientation.signs 4 0x9172928697658265))).map Grid.toRows)
private def box11968_9_gram18_run0 : Option (Grid 12) := box11968_9_gram18_run0Rows.map Grid.ofRows
private theorem box11968_9_gram18_run0_eq : (box11968_9_gram17_left.bind (run row11968Orientation.signs 4 0x9172928697658265)) = box11968_9_gram18_run0 := by decide +kernel

private theorem box11968_9_gram18_run : box11968_9_gram17_left.bind (run row11968Orientation.signs 4 0x9172928697658265) = box11968_9_gram18_run0 :=
  box11968_9_gram18_run0_eq

private def box11968_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_9_gram18_run0 0 0 5 11 (-85631298834469) false).map Grid.toRows)
private def box11968_9_gram18_left : Option (Grid 12) := box11968_9_gram18_leftRows.map Grid.ofRows
private theorem box11968_9_gram18_left_eq : splitChild? row11968Orientation.signs box11968_9_gram18_run0 0 0 5 11 (-85631298834469) false = box11968_9_gram18_left := by decide +kernel

private def box11968_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_9_gram18_run0 0 0 5 11 (-85631298834469) true).map Grid.toRows)
private def box11968_9_gram18_right : Option (Grid 12) := box11968_9_gram18_rightRows.map Grid.ofRows
private theorem box11968_9_gram18_right_eq : splitChild? row11968Orientation.signs box11968_9_gram18_run0 0 0 5 11 (-85631298834469) true = box11968_9_gram18_right := by decide +kernel

private def box11968_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_9_gram18_left.bind (run row11968Orientation.signs 1 0xb065))).map Grid.toRows)
private def box11968_9_gram19_run0 : Option (Grid 12) := box11968_9_gram19_run0Rows.map Grid.ofRows
private theorem box11968_9_gram19_run0_eq : (box11968_9_gram18_left.bind (run row11968Orientation.signs 1 0xb065)) = box11968_9_gram19_run0 := by decide +kernel

private theorem box11968_9_gram19_run : box11968_9_gram18_left.bind (run row11968Orientation.signs 1 0xb065) = box11968_9_gram19_run0 :=
  box11968_9_gram19_run0_eq

def box11968_9_gram19 : Tree 12 := .close 1 0xb065
private theorem box11968_9_gram19_checked : box11968_9_gram19.checkToFrom row11968Orientation.signs (fun _ => false) box11968_9_gram18_left = true :=
  Tree.checkToFrom_close_eq box11968_9_gram19_run (by decide +kernel)

private def box11968_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_9_gram18_right.bind (run row11968Orientation.signs 6 0x517661a7a194a986a7b5a6b5))).map Grid.toRows)
private def box11968_9_gram20_run0 : Option (Grid 12) := box11968_9_gram20_run0Rows.map Grid.ofRows
private theorem box11968_9_gram20_run0_eq : (box11968_9_gram18_right.bind (run row11968Orientation.signs 6 0x517661a7a194a986a7b5a6b5)) = box11968_9_gram20_run0 := by decide +kernel

private theorem box11968_9_gram20_run : box11968_9_gram18_right.bind (run row11968Orientation.signs 6 0x517661a7a194a986a7b5a6b5) = box11968_9_gram20_run0 :=
  box11968_9_gram20_run0_eq

private def box11968_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_9_gram20_run0 0 0 5 6 (140986346341801) false).map Grid.toRows)
private def box11968_9_gram20_left : Option (Grid 12) := box11968_9_gram20_leftRows.map Grid.ofRows
private theorem box11968_9_gram20_left_eq : splitChild? row11968Orientation.signs box11968_9_gram20_run0 0 0 5 6 (140986346341801) false = box11968_9_gram20_left := by decide +kernel

private def box11968_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_9_gram20_run0 0 0 5 6 (140986346341801) true).map Grid.toRows)
private def box11968_9_gram20_right : Option (Grid 12) := box11968_9_gram20_rightRows.map Grid.ofRows
private theorem box11968_9_gram20_right_eq : splitChild? row11968Orientation.signs box11968_9_gram20_run0 0 0 5 6 (140986346341801) true = box11968_9_gram20_right := by decide +kernel

private def box11968_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_9_gram20_left.bind (run row11968Orientation.signs 24 0x61b5b1956195b965b1a491a4a183518391728172a95297328732a271a3219586a2869286a285a3758765936582655362))).map Grid.toRows)
private def box11968_9_gram21_run0 : Option (Grid 12) := box11968_9_gram21_run0Rows.map Grid.ofRows
private theorem box11968_9_gram21_run0_eq : (box11968_9_gram20_left.bind (run row11968Orientation.signs 24 0x61b5b1956195b965b1a491a4a183518391728172a95297328732a271a3219586a2869286a285a3758765936582655362)) = box11968_9_gram21_run0 := by decide +kernel

private theorem box11968_9_gram21_run : box11968_9_gram20_left.bind (run row11968Orientation.signs 24 0x61b5b1956195b965b1a491a4a183518391728172a95297328732a271a3219586a2869286a285a3758765936582655362) = box11968_9_gram21_run0 :=
  box11968_9_gram21_run0_eq

def box11968_9_gram21 : Tree 12 := .close 24 0x61b5b1956195b965b1a491a4a183518391728172a95297328732a271a3219586a2869286a285a3758765936582655362
private theorem box11968_9_gram21_checked : box11968_9_gram21.checkToFrom row11968Orientation.signs (fun _ => false) box11968_9_gram20_left = true :=
  Tree.checkToFrom_close_eq box11968_9_gram21_run (by decide +kernel)

private def box11968_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_9_gram20_right.bind (run row11968Orientation.signs 1 0xb065))).map Grid.toRows)
private def box11968_9_gram22_run0 : Option (Grid 12) := box11968_9_gram22_run0Rows.map Grid.ofRows
private theorem box11968_9_gram22_run0_eq : (box11968_9_gram20_right.bind (run row11968Orientation.signs 1 0xb065)) = box11968_9_gram22_run0 := by decide +kernel

private theorem box11968_9_gram22_run : box11968_9_gram20_right.bind (run row11968Orientation.signs 1 0xb065) = box11968_9_gram22_run0 :=
  box11968_9_gram22_run0_eq

def box11968_9_gram22 : Tree 12 := .close 1 0xb065
private theorem box11968_9_gram22_checked : box11968_9_gram22.checkToFrom row11968Orientation.signs (fun _ => false) box11968_9_gram20_right = true :=
  Tree.checkToFrom_close_eq box11968_9_gram22_run (by decide +kernel)

def box11968_9_gram20 : Tree 12 := .split 6 0x517661a7a194a986a7b5a6b5 5 6 (140986346341801) box11968_9_gram21 box11968_9_gram22
private theorem box11968_9_gram20_checked : box11968_9_gram20.checkToFrom row11968Orientation.signs (fun _ => false) box11968_9_gram18_right = true :=
  Tree.checkToFrom_split_eq box11968_9_gram20_run box11968_9_gram20_left_eq box11968_9_gram20_right_eq box11968_9_gram21_checked box11968_9_gram22_checked

def box11968_9_gram18 : Tree 12 := .split 4 0x9172928697658265 5 11 (-85631298834469) box11968_9_gram19 box11968_9_gram20
private theorem box11968_9_gram18_checked : box11968_9_gram18.checkToFrom row11968Orientation.signs (fun _ => false) box11968_9_gram17_left = true :=
  Tree.checkToFrom_split_eq box11968_9_gram18_run box11968_9_gram18_left_eq box11968_9_gram18_right_eq box11968_9_gram19_checked box11968_9_gram20_checked

private def box11968_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_9_gram17_right.bind (run row11968Orientation.signs 1 0xb065))).map Grid.toRows)
private def box11968_9_gram23_run0 : Option (Grid 12) := box11968_9_gram23_run0Rows.map Grid.ofRows
private theorem box11968_9_gram23_run0_eq : (box11968_9_gram17_right.bind (run row11968Orientation.signs 1 0xb065)) = box11968_9_gram23_run0 := by decide +kernel

private theorem box11968_9_gram23_run : box11968_9_gram17_right.bind (run row11968Orientation.signs 1 0xb065) = box11968_9_gram23_run0 :=
  box11968_9_gram23_run0_eq

def box11968_9_gram23 : Tree 12 := .close 1 0xb065
private theorem box11968_9_gram23_checked : box11968_9_gram23.checkToFrom row11968Orientation.signs (fun _ => false) box11968_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box11968_9_gram23_run (by decide +kernel)

def box11968_9_gram17 : Tree 12 := .split 0 0x0 5 6 (152496954064467) box11968_9_gram18 box11968_9_gram23
private theorem box11968_9_gram17_checked : box11968_9_gram17.checkToFrom row11968Orientation.signs (fun _ => false) box11968_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box11968_9_gram17_run box11968_9_gram17_left_eq box11968_9_gram17_right_eq box11968_9_gram18_checked box11968_9_gram23_checked

private def box11968_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_9_gram16_right.bind (run row11968Orientation.signs 2 0xa5b7a7b5))).map Grid.toRows)
private def box11968_9_gram24_run0 : Option (Grid 12) := box11968_9_gram24_run0Rows.map Grid.ofRows
private theorem box11968_9_gram24_run0_eq : (box11968_9_gram16_right.bind (run row11968Orientation.signs 2 0xa5b7a7b5)) = box11968_9_gram24_run0 := by decide +kernel

private theorem box11968_9_gram24_run : box11968_9_gram16_right.bind (run row11968Orientation.signs 2 0xa5b7a7b5) = box11968_9_gram24_run0 :=
  box11968_9_gram24_run0_eq

def box11968_9_gram24 : Tree 12 := .close 2 0xa5b7a7b5
private theorem box11968_9_gram24_checked : box11968_9_gram24.checkToFrom row11968Orientation.signs (fun _ => false) box11968_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box11968_9_gram24_run (by decide +kernel)

def box11968_9_gram16 : Tree 12 := .split 1 0x5376 5 11 (-65565723977448) box11968_9_gram17 box11968_9_gram24
private theorem box11968_9_gram16_checked : box11968_9_gram16.checkToFrom row11968Orientation.signs (fun _ => false) box11968_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box11968_9_gram16_run box11968_9_gram16_left_eq box11968_9_gram16_right_eq box11968_9_gram17_checked box11968_9_gram24_checked

def box11968_9_gram4 : Tree 12 := .split 0 0x0 5 6 (129475738619135) box11968_9_gram5 box11968_9_gram16
private theorem box11968_9_gram4_checked : box11968_9_gram4.checkToFrom row11968Orientation.signs (fun _ => false) box11968_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box11968_9_gram4_run box11968_9_gram4_left_eq box11968_9_gram4_right_eq box11968_9_gram5_checked box11968_9_gram16_checked

def box11968_9_gram0 : Tree 12 := .split 21 0xb37276326170213097b63276b263b592b3726172763270326032213032766173b2636592b37276323270 5 11 (-107814041092981) box11968_9_gram1 box11968_9_gram4
private theorem box11968_9_gram0_checked : box11968_9_gram0.checkToFrom row11968Orientation.signs (fun _ => false) box11968_9_start = true :=
  Tree.checkToFrom_split_eq box11968_9_gram0_run box11968_9_gram0_left_eq box11968_9_gram0_right_eq box11968_9_gram1_checked box11968_9_gram4_checked

def box11968_9 : CoherenceTree 12 := .box box11968_9_gram0

theorem box11968_9_checked : box11968_9.withAngles row11968Pattern row11968Orientation.signs row11968Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11968Pattern) (s := row11968Orientation.signs) (cuts := row11968Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box11968_9_gram0)
    box11968_9_start_eq box11968_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
