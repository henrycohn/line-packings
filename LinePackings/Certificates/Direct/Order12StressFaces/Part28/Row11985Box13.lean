module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11985Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11985Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11985 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11985_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11985Pattern row11985Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box11985_13_start : Option (Grid 12) := box11985_13_startRows.map Grid.ofRows
private theorem box11985_13_start_eq : (some (angleStart row11985Pattern row11985Cuts (208590549928640, 208959985835573))) = box11985_13_start := by decide +kernel

private def box11985_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_13_start.bind (run row11985Orientation.signs 6 0xa3b892b6b276a964b3726372))).map Grid.toRows)
private def box11985_13_gram0_run0 : Option (Grid 12) := box11985_13_gram0_run0Rows.map Grid.ofRows
private theorem box11985_13_gram0_run0_eq : (box11985_13_start.bind (run row11985Orientation.signs 6 0xa3b892b6b276a964b3726372)) = box11985_13_gram0_run0 := by decide +kernel

private theorem box11985_13_gram0_run : box11985_13_start.bind (run row11985Orientation.signs 6 0xa3b892b6b276a964b3726372) = box11985_13_gram0_run0 :=
  box11985_13_gram0_run0_eq

private def box11985_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_13_gram0_run0 0 0 5 11 (-115210183657350) false).map Grid.toRows)
private def box11985_13_gram0_left : Option (Grid 12) := box11985_13_gram0_leftRows.map Grid.ofRows
private theorem box11985_13_gram0_left_eq : splitChild? row11985Orientation.signs box11985_13_gram0_run0 0 0 5 11 (-115210183657350) false = box11985_13_gram0_left := by decide +kernel

private def box11985_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_13_gram0_run0 0 0 5 11 (-115210183657350) true).map Grid.toRows)
private def box11985_13_gram0_right : Option (Grid 12) := box11985_13_gram0_rightRows.map Grid.ofRows
private theorem box11985_13_gram0_right_eq : splitChild? row11985Orientation.signs box11985_13_gram0_run0 0 0 5 11 (-115210183657350) true = box11985_13_gram0_right := by decide +kernel

private def box11985_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_13_gram0_left.bind (run row11985Orientation.signs 32 0xb175b19491547183518351ba8175b19451b29172b132213051ba72853285b375b194a194b5838273875395b291725142b132213054ba42b953b7b19792b6b296429682b572853285b3758753b5929172213053b8329853b792b6b596b29692b582b5b49565b2))).map Grid.toRows)
private def box11985_13_gram1_run0 : Option (Grid 12) := box11985_13_gram1_run0Rows.map Grid.ofRows
private theorem box11985_13_gram1_run0_eq : (box11985_13_gram0_left.bind (run row11985Orientation.signs 32 0xb175b19491547183518351ba8175b19451b29172b132213051ba72853285b375b194a194b5838273875395b291725142b132213054ba42b953b7b19792b6b296429682b572853285b3758753b5929172213053b8329853b792b6b596b29692b582b5b49565b2)) = box11985_13_gram1_run0 := by decide +kernel

private def box11985_13_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_13_gram1_run0.bind (run row11985Orientation.signs 19 0xb175b19491547183518351ba8175b19451b29172b132213051ba72853285b375b194a194b583))).map Grid.toRows)
private def box11985_13_gram1_run32 : Option (Grid 12) := box11985_13_gram1_run32Rows.map Grid.ofRows
private theorem box11985_13_gram1_run32_eq : (box11985_13_gram1_run0.bind (run row11985Orientation.signs 19 0xb175b19491547183518351ba8175b19451b29172b132213051ba72853285b375b194a194b583)) = box11985_13_gram1_run32 := by decide +kernel

private theorem box11985_13_gram1_run : box11985_13_gram0_left.bind (run row11985Orientation.signs 51 0xb175b19491547183518351ba8175b19451b29172b132213051ba72853285b375b194a194b5838273875395b291725142b132213054ba42b953b7b19792b6b296429682b572853285b3758753b5929172213053b8329853b792b6b596b29692b582b5b49565b2) = box11985_13_gram1_run32 :=
  run_from_eq row11985Orientation.signs 32 19 0xb175b19491547183518351ba8175b19451b29172b132213051ba72853285b375b194a194b5838273875395b291725142b132213054ba42b953b7b19792b6b296429682b572853285b3758753b5929172213053b8329853b792b6b596b29692b582b5b49565b2 box11985_13_gram1_run0_eq (box11985_13_gram1_run32_eq)

def box11985_13_gram1 : Tree 12 := .close 51 0xb175b19491547183518351ba8175b19451b29172b132213051ba72853285b375b194a194b5838273875395b291725142b132213054ba42b953b7b19792b6b296429682b572853285b3758753b5929172213053b8329853b792b6b596b29692b582b5b49565b2
private theorem box11985_13_gram1_checked : box11985_13_gram1.checkToFrom row11985Orientation.signs (fun _ => false) box11985_13_gram0_left = true :=
  Tree.checkToFrom_close_eq box11985_13_gram1_run (by decide +kernel)

private theorem box11985_13_gram2_run : box11985_13_gram0_right.bind (run row11985Orientation.signs 0 0x0) = box11985_13_gram0_right :=
  run_from_zero row11985Orientation.signs 0 box11985_13_gram0_right

private def box11985_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_13_gram0_right 0 0 5 9 (-104777512056598) false).map Grid.toRows)
private def box11985_13_gram2_left : Option (Grid 12) := box11985_13_gram2_leftRows.map Grid.ofRows
private theorem box11985_13_gram2_left_eq : splitChild? row11985Orientation.signs box11985_13_gram0_right 0 0 5 9 (-104777512056598) false = box11985_13_gram2_left := by decide +kernel

private def box11985_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_13_gram0_right 0 0 5 9 (-104777512056598) true).map Grid.toRows)
private def box11985_13_gram2_right : Option (Grid 12) := box11985_13_gram2_rightRows.map Grid.ofRows
private theorem box11985_13_gram2_right_eq : splitChild? row11985Orientation.signs box11985_13_gram0_right 0 0 5 9 (-104777512056598) true = box11985_13_gram2_right := by decide +kernel

private def box11985_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_13_gram2_left.bind (run row11985Orientation.signs 11 0x74ba42a5a795957474ba92b6b296a795b49574959275))).map Grid.toRows)
private def box11985_13_gram3_run0 : Option (Grid 12) := box11985_13_gram3_run0Rows.map Grid.ofRows
private theorem box11985_13_gram3_run0_eq : (box11985_13_gram2_left.bind (run row11985Orientation.signs 11 0x74ba42a5a795957474ba92b6b296a795b49574959275)) = box11985_13_gram3_run0 := by decide +kernel

private theorem box11985_13_gram3_run : box11985_13_gram2_left.bind (run row11985Orientation.signs 11 0x74ba42a5a795957474ba92b6b296a795b49574959275) = box11985_13_gram3_run0 :=
  box11985_13_gram3_run0_eq

private def box11985_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_13_gram3_run0 0 0 5 11 (-71446237879839) false).map Grid.toRows)
private def box11985_13_gram3_left : Option (Grid 12) := box11985_13_gram3_leftRows.map Grid.ofRows
private theorem box11985_13_gram3_left_eq : splitChild? row11985Orientation.signs box11985_13_gram3_run0 0 0 5 11 (-71446237879839) false = box11985_13_gram3_left := by decide +kernel

private def box11985_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_13_gram3_run0 0 0 5 11 (-71446237879839) true).map Grid.toRows)
private def box11985_13_gram3_right : Option (Grid 12) := box11985_13_gram3_rightRows.map Grid.ofRows
private theorem box11985_13_gram3_right_eq : splitChild? row11985Orientation.signs box11985_13_gram3_run0 0 0 5 11 (-71446237879839) true = box11985_13_gram3_right := by decide +kernel

private def box11985_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_13_gram3_left.bind (run row11985Orientation.signs 17 0x74212130321074ba42b992b6b296a7b52174b592213042b9329792b6b29692b5b495))).map Grid.toRows)
private def box11985_13_gram4_run0 : Option (Grid 12) := box11985_13_gram4_run0Rows.map Grid.ofRows
private theorem box11985_13_gram4_run0_eq : (box11985_13_gram3_left.bind (run row11985Orientation.signs 17 0x74212130321074ba42b992b6b296a7b52174b592213042b9329792b6b29692b5b495)) = box11985_13_gram4_run0 := by decide +kernel

private theorem box11985_13_gram4_run : box11985_13_gram3_left.bind (run row11985Orientation.signs 17 0x74212130321074ba42b992b6b296a7b52174b592213042b9329792b6b29692b5b495) = box11985_13_gram4_run0 :=
  box11985_13_gram4_run0_eq

def box11985_13_gram4 : Tree 12 := .close 17 0x74212130321074ba42b992b6b296a7b52174b592213042b9329792b6b29692b5b495
private theorem box11985_13_gram4_checked : box11985_13_gram4.checkToFrom row11985Orientation.signs (fun _ => false) box11985_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box11985_13_gram4_run (by decide +kernel)

private def box11985_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_13_gram3_right.bind (run row11985Orientation.signs 4 0xb5a7a7b5b5a7a7b5))).map Grid.toRows)
private def box11985_13_gram5_run0 : Option (Grid 12) := box11985_13_gram5_run0Rows.map Grid.ofRows
private theorem box11985_13_gram5_run0_eq : (box11985_13_gram3_right.bind (run row11985Orientation.signs 4 0xb5a7a7b5b5a7a7b5)) = box11985_13_gram5_run0 := by decide +kernel

private theorem box11985_13_gram5_run : box11985_13_gram3_right.bind (run row11985Orientation.signs 4 0xb5a7a7b5b5a7a7b5) = box11985_13_gram5_run0 :=
  box11985_13_gram5_run0_eq

def box11985_13_gram5 : Tree 12 := .close 4 0xb5a7a7b5b5a7a7b5
private theorem box11985_13_gram5_checked : box11985_13_gram5.checkToFrom row11985Orientation.signs (fun _ => false) box11985_13_gram3_right = true :=
  Tree.checkToFrom_close_eq box11985_13_gram5_run (by decide +kernel)

def box11985_13_gram3 : Tree 12 := .split 11 0x74ba42a5a795957474ba92b6b296a795b49574959275 5 11 (-71446237879839) box11985_13_gram4 box11985_13_gram5
private theorem box11985_13_gram3_checked : box11985_13_gram3.checkToFrom row11985Orientation.signs (fun _ => false) box11985_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box11985_13_gram3_run box11985_13_gram3_left_eq box11985_13_gram3_right_eq box11985_13_gram4_checked box11985_13_gram5_checked

private theorem box11985_13_gram6_run : box11985_13_gram2_right.bind (run row11985Orientation.signs 0 0x0) = box11985_13_gram2_right :=
  run_from_zero row11985Orientation.signs 0 box11985_13_gram2_right

private def box11985_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_13_gram2_right 0 0 5 11 (-71446237879839) false).map Grid.toRows)
private def box11985_13_gram6_left : Option (Grid 12) := box11985_13_gram6_leftRows.map Grid.ofRows
private theorem box11985_13_gram6_left_eq : splitChild? row11985Orientation.signs box11985_13_gram2_right 0 0 5 11 (-71446237879839) false = box11985_13_gram6_left := by decide +kernel

private def box11985_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_13_gram2_right 0 0 5 11 (-71446237879839) true).map Grid.toRows)
private def box11985_13_gram6_right : Option (Grid 12) := box11985_13_gram6_rightRows.map Grid.ofRows
private theorem box11985_13_gram6_right_eq : splitChild? row11985Orientation.signs box11985_13_gram2_right 0 0 5 11 (-71446237879839) true = box11985_13_gram6_right := by decide +kernel

private def box11985_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_13_gram6_left.bind (run row11985Orientation.signs 1 0x53b8))).map Grid.toRows)
private def box11985_13_gram7_run0 : Option (Grid 12) := box11985_13_gram7_run0Rows.map Grid.ofRows
private theorem box11985_13_gram7_run0_eq : (box11985_13_gram6_left.bind (run row11985Orientation.signs 1 0x53b8)) = box11985_13_gram7_run0 := by decide +kernel

private theorem box11985_13_gram7_run : box11985_13_gram6_left.bind (run row11985Orientation.signs 1 0x53b8) = box11985_13_gram7_run0 :=
  box11985_13_gram7_run0_eq

private def box11985_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_13_gram7_run0 0 0 5 9 (-66229902079463) false).map Grid.toRows)
private def box11985_13_gram7_left : Option (Grid 12) := box11985_13_gram7_leftRows.map Grid.ofRows
private theorem box11985_13_gram7_left_eq : splitChild? row11985Orientation.signs box11985_13_gram7_run0 0 0 5 9 (-66229902079463) false = box11985_13_gram7_left := by decide +kernel

private def box11985_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_13_gram7_run0 0 0 5 9 (-66229902079463) true).map Grid.toRows)
private def box11985_13_gram7_right : Option (Grid 12) := box11985_13_gram7_rightRows.map Grid.ofRows
private theorem box11985_13_gram7_right_eq : splitChild? row11985Orientation.signs box11985_13_gram7_run0 0 0 5 9 (-66229902079463) true = box11985_13_gram7_right := by decide +kernel

private def box11985_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_13_gram7_left.bind (run row11985Orientation.signs 1 0x7495))).map Grid.toRows)
private def box11985_13_gram8_run0 : Option (Grid 12) := box11985_13_gram8_run0Rows.map Grid.ofRows
private theorem box11985_13_gram8_run0_eq : (box11985_13_gram7_left.bind (run row11985Orientation.signs 1 0x7495)) = box11985_13_gram8_run0 := by decide +kernel

private theorem box11985_13_gram8_run : box11985_13_gram7_left.bind (run row11985Orientation.signs 1 0x7495) = box11985_13_gram8_run0 :=
  box11985_13_gram8_run0_eq

private def box11985_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_13_gram8_run0 0 0 5 11 (-93328210768595) false).map Grid.toRows)
private def box11985_13_gram8_left : Option (Grid 12) := box11985_13_gram8_leftRows.map Grid.ofRows
private theorem box11985_13_gram8_left_eq : splitChild? row11985Orientation.signs box11985_13_gram8_run0 0 0 5 11 (-93328210768595) false = box11985_13_gram8_left := by decide +kernel

private def box11985_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_13_gram8_run0 0 0 5 11 (-93328210768595) true).map Grid.toRows)
private def box11985_13_gram8_right : Option (Grid 12) := box11985_13_gram8_rightRows.map Grid.ofRows
private theorem box11985_13_gram8_right_eq : splitChild? row11985Orientation.signs box11985_13_gram8_run0 0 0 5 11 (-93328210768595) true = box11985_13_gram8_right := by decide +kernel

private def box11985_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_13_gram8_left.bind (run row11985Orientation.signs 30 0x312021747421429772a597b27421213042b992b6b296a2b572a5328592b6b296a2b5a2b892b6b296829574ba53b892b642b6b296a7b592b582b5b495))).map Grid.toRows)
private def box11985_13_gram9_run0 : Option (Grid 12) := box11985_13_gram9_run0Rows.map Grid.ofRows
private theorem box11985_13_gram9_run0_eq : (box11985_13_gram8_left.bind (run row11985Orientation.signs 30 0x312021747421429772a597b27421213042b992b6b296a2b572a5328592b6b296a2b5a2b892b6b296829574ba53b892b642b6b296a7b592b582b5b495)) = box11985_13_gram9_run0 := by decide +kernel

private theorem box11985_13_gram9_run : box11985_13_gram8_left.bind (run row11985Orientation.signs 30 0x312021747421429772a597b27421213042b992b6b296a2b572a5328592b6b296a2b5a2b892b6b296829574ba53b892b642b6b296a7b592b582b5b495) = box11985_13_gram9_run0 :=
  box11985_13_gram9_run0_eq

def box11985_13_gram9 : Tree 12 := .close 30 0x312021747421429772a597b27421213042b992b6b296a2b572a5328592b6b296a2b5a2b892b6b296829574ba53b892b642b6b296a7b592b582b5b495
private theorem box11985_13_gram9_checked : box11985_13_gram9.checkToFrom row11985Orientation.signs (fun _ => false) box11985_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box11985_13_gram9_run (by decide +kernel)

private def box11985_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_13_gram8_right.bind (run row11985Orientation.signs 3 0x8732a7b582b5))).map Grid.toRows)
private def box11985_13_gram10_run0 : Option (Grid 12) := box11985_13_gram10_run0Rows.map Grid.ofRows
private theorem box11985_13_gram10_run0_eq : (box11985_13_gram8_right.bind (run row11985Orientation.signs 3 0x8732a7b582b5)) = box11985_13_gram10_run0 := by decide +kernel

private theorem box11985_13_gram10_run : box11985_13_gram8_right.bind (run row11985Orientation.signs 3 0x8732a7b582b5) = box11985_13_gram10_run0 :=
  box11985_13_gram10_run0_eq

private def box11985_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_13_gram10_run0 0 0 5 9 (-85503707068031) false).map Grid.toRows)
private def box11985_13_gram10_left : Option (Grid 12) := box11985_13_gram10_leftRows.map Grid.ofRows
private theorem box11985_13_gram10_left_eq : splitChild? row11985Orientation.signs box11985_13_gram10_run0 0 0 5 9 (-85503707068031) false = box11985_13_gram10_left := by decide +kernel

private def box11985_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_13_gram10_run0 0 0 5 9 (-85503707068031) true).map Grid.toRows)
private def box11985_13_gram10_right : Option (Grid 12) := box11985_13_gram10_rightRows.map Grid.ofRows
private theorem box11985_13_gram10_right_eq : splitChild? row11985Orientation.signs box11985_13_gram10_run0 0 0 5 9 (-85503707068031) true = box11985_13_gram10_right := by decide +kernel

private def box11985_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_13_gram10_left.bind (run row11985Orientation.signs 13 0x72a587b2a2b5b296a28592b6b296829592b642b6b29692b5b495))).map Grid.toRows)
private def box11985_13_gram11_run0 : Option (Grid 12) := box11985_13_gram11_run0Rows.map Grid.ofRows
private theorem box11985_13_gram11_run0_eq : (box11985_13_gram10_left.bind (run row11985Orientation.signs 13 0x72a587b2a2b5b296a28592b6b296829592b642b6b29692b5b495)) = box11985_13_gram11_run0 := by decide +kernel

private theorem box11985_13_gram11_run : box11985_13_gram10_left.bind (run row11985Orientation.signs 13 0x72a587b2a2b5b296a28592b6b296829592b642b6b29692b5b495) = box11985_13_gram11_run0 :=
  box11985_13_gram11_run0_eq

private def box11985_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_13_gram11_run0 0 0 5 11 (-82387224324217) false).map Grid.toRows)
private def box11985_13_gram11_left : Option (Grid 12) := box11985_13_gram11_leftRows.map Grid.ofRows
private theorem box11985_13_gram11_left_eq : splitChild? row11985Orientation.signs box11985_13_gram11_run0 0 0 5 11 (-82387224324217) false = box11985_13_gram11_left := by decide +kernel

private def box11985_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_13_gram11_run0 0 0 5 11 (-82387224324217) true).map Grid.toRows)
private def box11985_13_gram11_right : Option (Grid 12) := box11985_13_gram11_rightRows.map Grid.ofRows
private theorem box11985_13_gram11_right_eq : splitChild? row11985Orientation.signs box11985_13_gram11_run0 0 0 5 11 (-82387224324217) true = box11985_13_gram11_right := by decide +kernel

private def box11985_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_13_gram11_left.bind (run row11985Orientation.signs 8 0x3120217474ba42b992b6b296a7b592b5))).map Grid.toRows)
private def box11985_13_gram12_run0 : Option (Grid 12) := box11985_13_gram12_run0Rows.map Grid.ofRows
private theorem box11985_13_gram12_run0_eq : (box11985_13_gram11_left.bind (run row11985Orientation.signs 8 0x3120217474ba42b992b6b296a7b592b5)) = box11985_13_gram12_run0 := by decide +kernel

private theorem box11985_13_gram12_run : box11985_13_gram11_left.bind (run row11985Orientation.signs 8 0x3120217474ba42b992b6b296a7b592b5) = box11985_13_gram12_run0 :=
  box11985_13_gram12_run0_eq

def box11985_13_gram12 : Tree 12 := .close 8 0x3120217474ba42b992b6b296a7b592b5
private theorem box11985_13_gram12_checked : box11985_13_gram12.checkToFrom row11985Orientation.signs (fun _ => false) box11985_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box11985_13_gram12_run (by decide +kernel)

private def box11985_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_13_gram11_right.bind (run row11985Orientation.signs 18 0x7194917471839172817272a5829571949172213074ba92b6a7b597b587b5a2b5b8953270))).map Grid.toRows)
private def box11985_13_gram13_run0 : Option (Grid 12) := box11985_13_gram13_run0Rows.map Grid.ofRows
private theorem box11985_13_gram13_run0_eq : (box11985_13_gram11_right.bind (run row11985Orientation.signs 18 0x7194917471839172817272a5829571949172213074ba92b6a7b597b587b5a2b5b8953270)) = box11985_13_gram13_run0 := by decide +kernel

private theorem box11985_13_gram13_run : box11985_13_gram11_right.bind (run row11985Orientation.signs 18 0x7194917471839172817272a5829571949172213074ba92b6a7b597b587b5a2b5b8953270) = box11985_13_gram13_run0 :=
  box11985_13_gram13_run0_eq

def box11985_13_gram13 : Tree 12 := .close 18 0x7194917471839172817272a5829571949172213074ba92b6a7b597b587b5a2b5b8953270
private theorem box11985_13_gram13_checked : box11985_13_gram13.checkToFrom row11985Orientation.signs (fun _ => false) box11985_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box11985_13_gram13_run (by decide +kernel)

def box11985_13_gram11 : Tree 12 := .split 13 0x72a587b2a2b5b296a28592b6b296829592b642b6b29692b5b495 5 11 (-82387224324217) box11985_13_gram12 box11985_13_gram13
private theorem box11985_13_gram11_checked : box11985_13_gram11.checkToFrom row11985Orientation.signs (fun _ => false) box11985_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box11985_13_gram11_run box11985_13_gram11_left_eq box11985_13_gram11_right_eq box11985_13_gram12_checked box11985_13_gram13_checked

private def box11985_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_13_gram10_right.bind (run row11985Orientation.signs 2 0xa97597b5))).map Grid.toRows)
private def box11985_13_gram14_run0 : Option (Grid 12) := box11985_13_gram14_run0Rows.map Grid.ofRows
private theorem box11985_13_gram14_run0_eq : (box11985_13_gram10_right.bind (run row11985Orientation.signs 2 0xa97597b5)) = box11985_13_gram14_run0 := by decide +kernel

private theorem box11985_13_gram14_run : box11985_13_gram10_right.bind (run row11985Orientation.signs 2 0xa97597b5) = box11985_13_gram14_run0 :=
  box11985_13_gram14_run0_eq

private def box11985_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_13_gram14_run0 0 0 5 11 (-82387224324217) false).map Grid.toRows)
private def box11985_13_gram14_left : Option (Grid 12) := box11985_13_gram14_leftRows.map Grid.ofRows
private theorem box11985_13_gram14_left_eq : splitChild? row11985Orientation.signs box11985_13_gram14_run0 0 0 5 11 (-82387224324217) false = box11985_13_gram14_left := by decide +kernel

private def box11985_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_13_gram14_run0 0 0 5 11 (-82387224324217) true).map Grid.toRows)
private def box11985_13_gram14_right : Option (Grid 12) := box11985_13_gram14_rightRows.map Grid.ofRows
private theorem box11985_13_gram14_right_eq : splitChild? row11985Orientation.signs box11985_13_gram14_run0 0 0 5 11 (-82387224324217) true = box11985_13_gram14_right := by decide +kernel

private def box11985_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_13_gram14_left.bind (run row11985Orientation.signs 32 0x974191a7a19791a4a19471949172a19772a591a4a197a2b591722130a2b892b6b296829532957285a875937274ba53b853b792b6b296a9b5a7b597b587b592b582b5b895b495))).map Grid.toRows)
private def box11985_13_gram15_run0 : Option (Grid 12) := box11985_13_gram15_run0Rows.map Grid.ofRows
private theorem box11985_13_gram15_run0_eq : (box11985_13_gram14_left.bind (run row11985Orientation.signs 32 0x974191a7a19791a4a19471949172a19772a591a4a197a2b591722130a2b892b6b296829532957285a875937274ba53b853b792b6b296a9b5a7b597b587b592b582b5b895b495)) = box11985_13_gram15_run0 := by decide +kernel

private def box11985_13_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_13_gram15_run0.bind (run row11985Orientation.signs 3 0x974191a7a197))).map Grid.toRows)
private def box11985_13_gram15_run32 : Option (Grid 12) := box11985_13_gram15_run32Rows.map Grid.ofRows
private theorem box11985_13_gram15_run32_eq : (box11985_13_gram15_run0.bind (run row11985Orientation.signs 3 0x974191a7a197)) = box11985_13_gram15_run32 := by decide +kernel

private theorem box11985_13_gram15_run : box11985_13_gram14_left.bind (run row11985Orientation.signs 35 0x974191a7a19791a4a19471949172a19772a591a4a197a2b591722130a2b892b6b296829532957285a875937274ba53b853b792b6b296a9b5a7b597b587b592b582b5b895b495) = box11985_13_gram15_run32 :=
  run_from_eq row11985Orientation.signs 32 3 0x974191a7a19791a4a19471949172a19772a591a4a197a2b591722130a2b892b6b296829532957285a875937274ba53b853b792b6b296a9b5a7b597b587b592b582b5b895b495 box11985_13_gram15_run0_eq (box11985_13_gram15_run32_eq)

def box11985_13_gram15 : Tree 12 := .close 35 0x974191a7a19791a4a19471949172a19772a591a4a197a2b591722130a2b892b6b296829532957285a875937274ba53b853b792b6b296a9b5a7b597b587b592b582b5b895b495
private theorem box11985_13_gram15_checked : box11985_13_gram15.checkToFrom row11985Orientation.signs (fun _ => false) box11985_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box11985_13_gram15_run (by decide +kernel)

private def box11985_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_13_gram14_right.bind (run row11985Orientation.signs 3 0x21303270a7b5))).map Grid.toRows)
private def box11985_13_gram16_run0 : Option (Grid 12) := box11985_13_gram16_run0Rows.map Grid.ofRows
private theorem box11985_13_gram16_run0_eq : (box11985_13_gram14_right.bind (run row11985Orientation.signs 3 0x21303270a7b5)) = box11985_13_gram16_run0 := by decide +kernel

private theorem box11985_13_gram16_run : box11985_13_gram14_right.bind (run row11985Orientation.signs 3 0x21303270a7b5) = box11985_13_gram16_run0 :=
  box11985_13_gram16_run0_eq

private def box11985_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_13_gram16_run0 0 0 5 9 (-75866804573747) false).map Grid.toRows)
private def box11985_13_gram16_left : Option (Grid 12) := box11985_13_gram16_leftRows.map Grid.ofRows
private theorem box11985_13_gram16_left_eq : splitChild? row11985Orientation.signs box11985_13_gram16_run0 0 0 5 9 (-75866804573747) false = box11985_13_gram16_left := by decide +kernel

private def box11985_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_13_gram16_run0 0 0 5 9 (-75866804573747) true).map Grid.toRows)
private def box11985_13_gram16_right : Option (Grid 12) := box11985_13_gram16_rightRows.map Grid.ofRows
private theorem box11985_13_gram16_right_eq : splitChild? row11985Orientation.signs box11985_13_gram16_run0 0 0 5 9 (-75866804573747) true = box11985_13_gram16_right := by decide +kernel

private def box11985_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_13_gram16_left.bind (run row11985Orientation.signs 7 0x31202197917474bab4a9a9b597b5))).map Grid.toRows)
private def box11985_13_gram17_run0 : Option (Grid 12) := box11985_13_gram17_run0Rows.map Grid.ofRows
private theorem box11985_13_gram17_run0_eq : (box11985_13_gram16_left.bind (run row11985Orientation.signs 7 0x31202197917474bab4a9a9b597b5)) = box11985_13_gram17_run0 := by decide +kernel

private theorem box11985_13_gram17_run : box11985_13_gram16_left.bind (run row11985Orientation.signs 7 0x31202197917474bab4a9a9b597b5) = box11985_13_gram17_run0 :=
  box11985_13_gram17_run0_eq

def box11985_13_gram17 : Tree 12 := .close 7 0x31202197917474bab4a9a9b597b5
private theorem box11985_13_gram17_checked : box11985_13_gram17.checkToFrom row11985Orientation.signs (fun _ => false) box11985_13_gram16_left = true :=
  Tree.checkToFrom_close_eq box11985_13_gram17_run (by decide +kernel)

private def box11985_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_13_gram16_right.bind (run row11985Orientation.signs 8 0x21979265917474ba65b9b4a9a9b597b5))).map Grid.toRows)
private def box11985_13_gram18_run0 : Option (Grid 12) := box11985_13_gram18_run0Rows.map Grid.ofRows
private theorem box11985_13_gram18_run0_eq : (box11985_13_gram16_right.bind (run row11985Orientation.signs 8 0x21979265917474ba65b9b4a9a9b597b5)) = box11985_13_gram18_run0 := by decide +kernel

private theorem box11985_13_gram18_run : box11985_13_gram16_right.bind (run row11985Orientation.signs 8 0x21979265917474ba65b9b4a9a9b597b5) = box11985_13_gram18_run0 :=
  box11985_13_gram18_run0_eq

def box11985_13_gram18 : Tree 12 := .close 8 0x21979265917474ba65b9b4a9a9b597b5
private theorem box11985_13_gram18_checked : box11985_13_gram18.checkToFrom row11985Orientation.signs (fun _ => false) box11985_13_gram16_right = true :=
  Tree.checkToFrom_close_eq box11985_13_gram18_run (by decide +kernel)

def box11985_13_gram16 : Tree 12 := .split 3 0x21303270a7b5 5 9 (-75866804573747) box11985_13_gram17 box11985_13_gram18
private theorem box11985_13_gram16_checked : box11985_13_gram16.checkToFrom row11985Orientation.signs (fun _ => false) box11985_13_gram14_right = true :=
  Tree.checkToFrom_split_eq box11985_13_gram16_run box11985_13_gram16_left_eq box11985_13_gram16_right_eq box11985_13_gram17_checked box11985_13_gram18_checked

def box11985_13_gram14 : Tree 12 := .split 2 0xa97597b5 5 11 (-82387224324217) box11985_13_gram15 box11985_13_gram16
private theorem box11985_13_gram14_checked : box11985_13_gram14.checkToFrom row11985Orientation.signs (fun _ => false) box11985_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box11985_13_gram14_run box11985_13_gram14_left_eq box11985_13_gram14_right_eq box11985_13_gram15_checked box11985_13_gram16_checked

def box11985_13_gram10 : Tree 12 := .split 3 0x8732a7b582b5 5 9 (-85503707068031) box11985_13_gram11 box11985_13_gram14
private theorem box11985_13_gram10_checked : box11985_13_gram10.checkToFrom row11985Orientation.signs (fun _ => false) box11985_13_gram8_right = true :=
  Tree.checkToFrom_split_eq box11985_13_gram10_run box11985_13_gram10_left_eq box11985_13_gram10_right_eq box11985_13_gram11_checked box11985_13_gram14_checked

def box11985_13_gram8 : Tree 12 := .split 1 0x7495 5 11 (-93328210768595) box11985_13_gram9 box11985_13_gram10
private theorem box11985_13_gram8_checked : box11985_13_gram8.checkToFrom row11985Orientation.signs (fun _ => false) box11985_13_gram7_left = true :=
  Tree.checkToFrom_split_eq box11985_13_gram8_run box11985_13_gram8_left_eq box11985_13_gram8_right_eq box11985_13_gram9_checked box11985_13_gram10_checked

private theorem box11985_13_gram19_run : box11985_13_gram7_right.bind (run row11985Orientation.signs 0 0x0) = box11985_13_gram7_right :=
  run_from_zero row11985Orientation.signs 0 box11985_13_gram7_right

private def box11985_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_13_gram7_right 0 0 5 11 (-93328210768595) false).map Grid.toRows)
private def box11985_13_gram19_left : Option (Grid 12) := box11985_13_gram19_leftRows.map Grid.ofRows
private theorem box11985_13_gram19_left_eq : splitChild? row11985Orientation.signs box11985_13_gram7_right 0 0 5 11 (-93328210768595) false = box11985_13_gram19_left := by decide +kernel

private def box11985_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_13_gram7_right 0 0 5 11 (-93328210768595) true).map Grid.toRows)
private def box11985_13_gram19_right : Option (Grid 12) := box11985_13_gram19_rightRows.map Grid.ofRows
private theorem box11985_13_gram19_right_eq : splitChild? row11985Orientation.signs box11985_13_gram7_right 0 0 5 11 (-93328210768595) true = box11985_13_gram19_right := by decide +kernel

private def box11985_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_13_gram19_left.bind (run row11985Orientation.signs 6 0xa37554ba53b853b7a7b5b495))).map Grid.toRows)
private def box11985_13_gram20_run0 : Option (Grid 12) := box11985_13_gram20_run0Rows.map Grid.ofRows
private theorem box11985_13_gram20_run0_eq : (box11985_13_gram19_left.bind (run row11985Orientation.signs 6 0xa37554ba53b853b7a7b5b495)) = box11985_13_gram20_run0 := by decide +kernel

private theorem box11985_13_gram20_run : box11985_13_gram19_left.bind (run row11985Orientation.signs 6 0xa37554ba53b853b7a7b5b495) = box11985_13_gram20_run0 :=
  box11985_13_gram20_run0_eq

private def box11985_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_13_gram20_run0 0 0 5 9 (-46956097090896) false).map Grid.toRows)
private def box11985_13_gram20_left : Option (Grid 12) := box11985_13_gram20_leftRows.map Grid.ofRows
private theorem box11985_13_gram20_left_eq : splitChild? row11985Orientation.signs box11985_13_gram20_run0 0 0 5 9 (-46956097090896) false = box11985_13_gram20_left := by decide +kernel

private def box11985_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_13_gram20_run0 0 0 5 9 (-46956097090896) true).map Grid.toRows)
private def box11985_13_gram20_right : Option (Grid 12) := box11985_13_gram20_rightRows.map Grid.ofRows
private theorem box11985_13_gram20_right_eq : splitChild? row11985Orientation.signs box11985_13_gram20_run0 0 0 5 9 (-46956097090896) true = box11985_13_gram20_right := by decide +kernel

private def box11985_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_13_gram20_left.bind (run row11985Orientation.signs 12 0x213092b6b2963295a975937254ba92b6b29692b5b4957495))).map Grid.toRows)
private def box11985_13_gram21_run0 : Option (Grid 12) := box11985_13_gram21_run0Rows.map Grid.ofRows
private theorem box11985_13_gram21_run0_eq : (box11985_13_gram20_left.bind (run row11985Orientation.signs 12 0x213092b6b2963295a975937254ba92b6b29692b5b4957495)) = box11985_13_gram21_run0 := by decide +kernel

private theorem box11985_13_gram21_run : box11985_13_gram20_left.bind (run row11985Orientation.signs 12 0x213092b6b2963295a975937254ba92b6b29692b5b4957495) = box11985_13_gram21_run0 :=
  box11985_13_gram21_run0_eq

private def box11985_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_13_gram21_run0 0 0 5 11 (-104269197212973) false).map Grid.toRows)
private def box11985_13_gram21_left : Option (Grid 12) := box11985_13_gram21_leftRows.map Grid.ofRows
private theorem box11985_13_gram21_left_eq : splitChild? row11985Orientation.signs box11985_13_gram21_run0 0 0 5 11 (-104269197212973) false = box11985_13_gram21_left := by decide +kernel

private def box11985_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_13_gram21_run0 0 0 5 11 (-104269197212973) true).map Grid.toRows)
private def box11985_13_gram21_right : Option (Grid 12) := box11985_13_gram21_rightRows.map Grid.ofRows
private theorem box11985_13_gram21_right_eq : splitChild? row11985Orientation.signs box11985_13_gram21_run0 0 0 5 11 (-104269197212973) true = box11985_13_gram21_right := by decide +kernel

private def box11985_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_13_gram21_left.bind (run row11985Orientation.signs 23 0x51a7a197519791a451a4a1947194a1729172213074ba54ba3298a29792b6b296a9b5a7b597b5a2b592b582b5b495))).map Grid.toRows)
private def box11985_13_gram22_run0 : Option (Grid 12) := box11985_13_gram22_run0Rows.map Grid.ofRows
private theorem box11985_13_gram22_run0_eq : (box11985_13_gram21_left.bind (run row11985Orientation.signs 23 0x51a7a197519791a451a4a1947194a1729172213074ba54ba3298a29792b6b296a9b5a7b597b5a2b592b582b5b495)) = box11985_13_gram22_run0 := by decide +kernel

private theorem box11985_13_gram22_run : box11985_13_gram21_left.bind (run row11985Orientation.signs 23 0x51a7a197519791a451a4a1947194a1729172213074ba54ba3298a29792b6b296a9b5a7b597b5a2b592b582b5b495) = box11985_13_gram22_run0 :=
  box11985_13_gram22_run0_eq

def box11985_13_gram22 : Tree 12 := .close 23 0x51a7a197519791a451a4a1947194a1729172213074ba54ba3298a29792b6b296a9b5a7b597b5a2b592b582b5b495
private theorem box11985_13_gram22_checked : box11985_13_gram22.checkToFrom row11985Orientation.signs (fun _ => false) box11985_13_gram21_left = true :=
  Tree.checkToFrom_close_eq box11985_13_gram22_run (by decide +kernel)

private def box11985_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_13_gram21_right.bind (run row11985Orientation.signs 10 0x917491a791a4a194917274baa9b5a7b597b5b495))).map Grid.toRows)
private def box11985_13_gram23_run0 : Option (Grid 12) := box11985_13_gram23_run0Rows.map Grid.ofRows
private theorem box11985_13_gram23_run0_eq : (box11985_13_gram21_right.bind (run row11985Orientation.signs 10 0x917491a791a4a194917274baa9b5a7b597b5b495)) = box11985_13_gram23_run0 := by decide +kernel

private theorem box11985_13_gram23_run : box11985_13_gram21_right.bind (run row11985Orientation.signs 10 0x917491a791a4a194917274baa9b5a7b597b5b495) = box11985_13_gram23_run0 :=
  box11985_13_gram23_run0_eq

def box11985_13_gram23 : Tree 12 := .close 10 0x917491a791a4a194917274baa9b5a7b597b5b495
private theorem box11985_13_gram23_checked : box11985_13_gram23.checkToFrom row11985Orientation.signs (fun _ => false) box11985_13_gram21_right = true :=
  Tree.checkToFrom_close_eq box11985_13_gram23_run (by decide +kernel)

def box11985_13_gram21 : Tree 12 := .split 12 0x213092b6b2963295a975937254ba92b6b29692b5b4957495 5 11 (-104269197212973) box11985_13_gram22 box11985_13_gram23
private theorem box11985_13_gram21_checked : box11985_13_gram21.checkToFrom row11985Orientation.signs (fun _ => false) box11985_13_gram20_left = true :=
  Tree.checkToFrom_split_eq box11985_13_gram21_run box11985_13_gram21_left_eq box11985_13_gram21_right_eq box11985_13_gram22_checked box11985_13_gram23_checked

private def box11985_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_13_gram20_right.bind (run row11985Orientation.signs 32 0x30414095908590a4a0414031431050b843a6a194b0849172b0724031431063a892b643a686956395b285a085a975a875827387324031213065b943a6a9b597b58795b49584956395829532959385a975))).map Grid.toRows)
private def box11985_13_gram24_run0 : Option (Grid 12) := box11985_13_gram24_run0Rows.map Grid.ofRows
private theorem box11985_13_gram24_run0_eq : (box11985_13_gram20_right.bind (run row11985Orientation.signs 32 0x30414095908590a4a0414031431050b843a6a194b0849172b0724031431063a892b643a686956395b285a085a975a875827387324031213065b943a6a9b597b58795b49584956395829532959385a975)) = box11985_13_gram24_run0 := by decide +kernel

private def box11985_13_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_13_gram24_run0.bind (run row11985Orientation.signs 8 0x30414095908590a4a0414031431050b8))).map Grid.toRows)
private def box11985_13_gram24_run32 : Option (Grid 12) := box11985_13_gram24_run32Rows.map Grid.ofRows
private theorem box11985_13_gram24_run32_eq : (box11985_13_gram24_run0.bind (run row11985Orientation.signs 8 0x30414095908590a4a0414031431050b8)) = box11985_13_gram24_run32 := by decide +kernel

private theorem box11985_13_gram24_run : box11985_13_gram20_right.bind (run row11985Orientation.signs 40 0x30414095908590a4a0414031431050b843a6a194b0849172b0724031431063a892b643a686956395b285a085a975a875827387324031213065b943a6a9b597b58795b49584956395829532959385a975) = box11985_13_gram24_run32 :=
  run_from_eq row11985Orientation.signs 32 8 0x30414095908590a4a0414031431050b843a6a194b0849172b0724031431063a892b643a686956395b285a085a975a875827387324031213065b943a6a9b597b58795b49584956395829532959385a975 box11985_13_gram24_run0_eq (box11985_13_gram24_run32_eq)

def box11985_13_gram24 : Tree 12 := .close 40 0x30414095908590a4a0414031431050b843a6a194b0849172b0724031431063a892b643a686956395b285a085a975a875827387324031213065b943a6a9b597b58795b49584956395829532959385a975
private theorem box11985_13_gram24_checked : box11985_13_gram24.checkToFrom row11985Orientation.signs (fun _ => false) box11985_13_gram20_right = true :=
  Tree.checkToFrom_close_eq box11985_13_gram24_run (by decide +kernel)

def box11985_13_gram20 : Tree 12 := .split 6 0xa37554ba53b853b7a7b5b495 5 9 (-46956097090896) box11985_13_gram21 box11985_13_gram24
private theorem box11985_13_gram20_checked : box11985_13_gram20.checkToFrom row11985Orientation.signs (fun _ => false) box11985_13_gram19_left = true :=
  Tree.checkToFrom_split_eq box11985_13_gram20_run box11985_13_gram20_left_eq box11985_13_gram20_right_eq box11985_13_gram21_checked box11985_13_gram24_checked

private def box11985_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_13_gram19_right.bind (run row11985Orientation.signs 1 0xa7b5))).map Grid.toRows)
private def box11985_13_gram25_run0 : Option (Grid 12) := box11985_13_gram25_run0Rows.map Grid.ofRows
private theorem box11985_13_gram25_run0_eq : (box11985_13_gram19_right.bind (run row11985Orientation.signs 1 0xa7b5)) = box11985_13_gram25_run0 := by decide +kernel

private theorem box11985_13_gram25_run : box11985_13_gram19_right.bind (run row11985Orientation.signs 1 0xa7b5) = box11985_13_gram25_run0 :=
  box11985_13_gram25_run0_eq

private def box11985_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_13_gram25_run0 0 0 5 9 (-46956097090896) false).map Grid.toRows)
private def box11985_13_gram25_left : Option (Grid 12) := box11985_13_gram25_leftRows.map Grid.ofRows
private theorem box11985_13_gram25_left_eq : splitChild? row11985Orientation.signs box11985_13_gram25_run0 0 0 5 9 (-46956097090896) false = box11985_13_gram25_left := by decide +kernel

private def box11985_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_13_gram25_run0 0 0 5 9 (-46956097090896) true).map Grid.toRows)
private def box11985_13_gram25_right : Option (Grid 12) := box11985_13_gram25_rightRows.map Grid.ofRows
private theorem box11985_13_gram25_right_eq : splitChild? row11985Orientation.signs box11985_13_gram25_run0 0 0 5 9 (-46956097090896) true = box11985_13_gram25_right := by decide +kernel

private def box11985_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_13_gram25_left.bind (run row11985Orientation.signs 1 0xa975))).map Grid.toRows)
private def box11985_13_gram26_run0 : Option (Grid 12) := box11985_13_gram26_run0Rows.map Grid.ofRows
private theorem box11985_13_gram26_run0_eq : (box11985_13_gram25_left.bind (run row11985Orientation.signs 1 0xa975)) = box11985_13_gram26_run0 := by decide +kernel

private theorem box11985_13_gram26_run : box11985_13_gram25_left.bind (run row11985Orientation.signs 1 0xa975) = box11985_13_gram26_run0 :=
  box11985_13_gram26_run0_eq

private def box11985_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_13_gram26_run0 0 0 5 11 (-82387224324217) false).map Grid.toRows)
private def box11985_13_gram26_left : Option (Grid 12) := box11985_13_gram26_leftRows.map Grid.ofRows
private theorem box11985_13_gram26_left_eq : splitChild? row11985Orientation.signs box11985_13_gram26_run0 0 0 5 11 (-82387224324217) false = box11985_13_gram26_left := by decide +kernel

private def box11985_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_13_gram26_run0 0 0 5 11 (-82387224324217) true).map Grid.toRows)
private def box11985_13_gram26_right : Option (Grid 12) := box11985_13_gram26_rightRows.map Grid.ofRows
private theorem box11985_13_gram26_right_eq : splitChild? row11985Orientation.signs box11985_13_gram26_run0 0 0 5 11 (-82387224324217) true = box11985_13_gram26_right := by decide +kernel

private def box11985_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_13_gram26_left.bind (run row11985Orientation.signs 4 0x91a453b8a9b5a7b5))).map Grid.toRows)
private def box11985_13_gram27_run0 : Option (Grid 12) := box11985_13_gram27_run0Rows.map Grid.ofRows
private theorem box11985_13_gram27_run0_eq : (box11985_13_gram26_left.bind (run row11985Orientation.signs 4 0x91a453b8a9b5a7b5)) = box11985_13_gram27_run0 := by decide +kernel

private theorem box11985_13_gram27_run : box11985_13_gram26_left.bind (run row11985Orientation.signs 4 0x91a453b8a9b5a7b5) = box11985_13_gram27_run0 :=
  box11985_13_gram27_run0_eq

private def box11985_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_13_gram27_run0 0 0 5 9 (-56592999585180) false).map Grid.toRows)
private def box11985_13_gram27_left : Option (Grid 12) := box11985_13_gram27_leftRows.map Grid.ofRows
private theorem box11985_13_gram27_left_eq : splitChild? row11985Orientation.signs box11985_13_gram27_run0 0 0 5 9 (-56592999585180) false = box11985_13_gram27_left := by decide +kernel

private def box11985_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_13_gram27_run0 0 0 5 9 (-56592999585180) true).map Grid.toRows)
private def box11985_13_gram27_right : Option (Grid 12) := box11985_13_gram27_rightRows.map Grid.ofRows
private theorem box11985_13_gram27_right_eq : splitChild? row11985Orientation.signs box11985_13_gram27_run0 0 0 5 9 (-56592999585180) true = box11985_13_gram27_right := by decide +kernel

private def box11985_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_13_gram27_left.bind (run row11985Orientation.signs 11 0x219792659174213074ba65b9b4a9a9b597b5b4953295))).map Grid.toRows)
private def box11985_13_gram28_run0 : Option (Grid 12) := box11985_13_gram28_run0Rows.map Grid.ofRows
private theorem box11985_13_gram28_run0_eq : (box11985_13_gram27_left.bind (run row11985Orientation.signs 11 0x219792659174213074ba65b9b4a9a9b597b5b4953295)) = box11985_13_gram28_run0 := by decide +kernel

private theorem box11985_13_gram28_run : box11985_13_gram27_left.bind (run row11985Orientation.signs 11 0x219792659174213074ba65b9b4a9a9b597b5b4953295) = box11985_13_gram28_run0 :=
  box11985_13_gram28_run0_eq

def box11985_13_gram28 : Tree 12 := .close 11 0x219792659174213074ba65b9b4a9a9b597b5b4953295
private theorem box11985_13_gram28_checked : box11985_13_gram28.checkToFrom row11985Orientation.signs (fun _ => false) box11985_13_gram27_left = true :=
  Tree.checkToFrom_close_eq box11985_13_gram28_run (by decide +kernel)

private def box11985_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_13_gram27_right.bind (run row11985Orientation.signs 10 0x219792659174213074ba65b9b4a9a9b597b53295))).map Grid.toRows)
private def box11985_13_gram29_run0 : Option (Grid 12) := box11985_13_gram29_run0Rows.map Grid.ofRows
private theorem box11985_13_gram29_run0_eq : (box11985_13_gram27_right.bind (run row11985Orientation.signs 10 0x219792659174213074ba65b9b4a9a9b597b53295)) = box11985_13_gram29_run0 := by decide +kernel

private theorem box11985_13_gram29_run : box11985_13_gram27_right.bind (run row11985Orientation.signs 10 0x219792659174213074ba65b9b4a9a9b597b53295) = box11985_13_gram29_run0 :=
  box11985_13_gram29_run0_eq

def box11985_13_gram29 : Tree 12 := .close 10 0x219792659174213074ba65b9b4a9a9b597b53295
private theorem box11985_13_gram29_checked : box11985_13_gram29.checkToFrom row11985Orientation.signs (fun _ => false) box11985_13_gram27_right = true :=
  Tree.checkToFrom_close_eq box11985_13_gram29_run (by decide +kernel)

def box11985_13_gram27 : Tree 12 := .split 4 0x91a453b8a9b5a7b5 5 9 (-56592999585180) box11985_13_gram28 box11985_13_gram29
private theorem box11985_13_gram27_checked : box11985_13_gram27.checkToFrom row11985Orientation.signs (fun _ => false) box11985_13_gram26_left = true :=
  Tree.checkToFrom_split_eq box11985_13_gram27_run box11985_13_gram27_left_eq box11985_13_gram27_right_eq box11985_13_gram28_checked box11985_13_gram29_checked

private def box11985_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_13_gram26_right.bind (run row11985Orientation.signs 7 0x2130327091a465b9a9b5a7b597b5))).map Grid.toRows)
private def box11985_13_gram30_run0 : Option (Grid 12) := box11985_13_gram30_run0Rows.map Grid.ofRows
private theorem box11985_13_gram30_run0_eq : (box11985_13_gram26_right.bind (run row11985Orientation.signs 7 0x2130327091a465b9a9b5a7b597b5)) = box11985_13_gram30_run0 := by decide +kernel

private theorem box11985_13_gram30_run : box11985_13_gram26_right.bind (run row11985Orientation.signs 7 0x2130327091a465b9a9b5a7b597b5) = box11985_13_gram30_run0 :=
  box11985_13_gram30_run0_eq

private def box11985_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_13_gram30_run0 0 0 5 9 (-56592999585180) false).map Grid.toRows)
private def box11985_13_gram30_left : Option (Grid 12) := box11985_13_gram30_leftRows.map Grid.ofRows
private theorem box11985_13_gram30_left_eq : splitChild? row11985Orientation.signs box11985_13_gram30_run0 0 0 5 9 (-56592999585180) false = box11985_13_gram30_left := by decide +kernel

private def box11985_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_13_gram30_run0 0 0 5 9 (-56592999585180) true).map Grid.toRows)
private def box11985_13_gram30_right : Option (Grid 12) := box11985_13_gram30_rightRows.map Grid.ofRows
private theorem box11985_13_gram30_right_eq : splitChild? row11985Orientation.signs box11985_13_gram30_run0 0 0 5 9 (-56592999585180) true = box11985_13_gram30_right := by decide +kernel

private def box11985_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_13_gram30_left.bind (run row11985Orientation.signs 8 0x219772959265917474ba65b9b4a9a9b5))).map Grid.toRows)
private def box11985_13_gram31_run0 : Option (Grid 12) := box11985_13_gram31_run0Rows.map Grid.ofRows
private theorem box11985_13_gram31_run0_eq : (box11985_13_gram30_left.bind (run row11985Orientation.signs 8 0x219772959265917474ba65b9b4a9a9b5)) = box11985_13_gram31_run0 := by decide +kernel

private theorem box11985_13_gram31_run : box11985_13_gram30_left.bind (run row11985Orientation.signs 8 0x219772959265917474ba65b9b4a9a9b5) = box11985_13_gram31_run0 :=
  box11985_13_gram31_run0_eq

def box11985_13_gram31 : Tree 12 := .close 8 0x219772959265917474ba65b9b4a9a9b5
private theorem box11985_13_gram31_checked : box11985_13_gram31.checkToFrom row11985Orientation.signs (fun _ => false) box11985_13_gram30_left = true :=
  Tree.checkToFrom_close_eq box11985_13_gram31_run (by decide +kernel)

private def box11985_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_13_gram30_right.bind (run row11985Orientation.signs 11 0x917491722130321074bab4a92197a9b597b572959265))).map Grid.toRows)
private def box11985_13_gram32_run0 : Option (Grid 12) := box11985_13_gram32_run0Rows.map Grid.ofRows
private theorem box11985_13_gram32_run0_eq : (box11985_13_gram30_right.bind (run row11985Orientation.signs 11 0x917491722130321074bab4a92197a9b597b572959265)) = box11985_13_gram32_run0 := by decide +kernel

private theorem box11985_13_gram32_run : box11985_13_gram30_right.bind (run row11985Orientation.signs 11 0x917491722130321074bab4a92197a9b597b572959265) = box11985_13_gram32_run0 :=
  box11985_13_gram32_run0_eq

def box11985_13_gram32 : Tree 12 := .close 11 0x917491722130321074bab4a92197a9b597b572959265
private theorem box11985_13_gram32_checked : box11985_13_gram32.checkToFrom row11985Orientation.signs (fun _ => false) box11985_13_gram30_right = true :=
  Tree.checkToFrom_close_eq box11985_13_gram32_run (by decide +kernel)

def box11985_13_gram30 : Tree 12 := .split 7 0x2130327091a465b9a9b5a7b597b5 5 9 (-56592999585180) box11985_13_gram31 box11985_13_gram32
private theorem box11985_13_gram30_checked : box11985_13_gram30.checkToFrom row11985Orientation.signs (fun _ => false) box11985_13_gram26_right = true :=
  Tree.checkToFrom_split_eq box11985_13_gram30_run box11985_13_gram30_left_eq box11985_13_gram30_right_eq box11985_13_gram31_checked box11985_13_gram32_checked

def box11985_13_gram26 : Tree 12 := .split 1 0xa975 5 11 (-82387224324217) box11985_13_gram27 box11985_13_gram30
private theorem box11985_13_gram26_checked : box11985_13_gram26.checkToFrom row11985Orientation.signs (fun _ => false) box11985_13_gram25_left = true :=
  Tree.checkToFrom_split_eq box11985_13_gram26_run box11985_13_gram26_left_eq box11985_13_gram26_right_eq box11985_13_gram27_checked box11985_13_gram30_checked

private def box11985_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_13_gram25_right.bind (run row11985Orientation.signs 3 0x21303295a975))).map Grid.toRows)
private def box11985_13_gram33_run0 : Option (Grid 12) := box11985_13_gram33_run0Rows.map Grid.ofRows
private theorem box11985_13_gram33_run0_eq : (box11985_13_gram25_right.bind (run row11985Orientation.signs 3 0x21303295a975)) = box11985_13_gram33_run0 := by decide +kernel

private theorem box11985_13_gram33_run : box11985_13_gram25_right.bind (run row11985Orientation.signs 3 0x21303295a975) = box11985_13_gram33_run0 :=
  box11985_13_gram33_run0_eq

private def box11985_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_13_gram33_run0 0 0 5 11 (-82387224324217) false).map Grid.toRows)
private def box11985_13_gram33_left : Option (Grid 12) := box11985_13_gram33_leftRows.map Grid.ofRows
private theorem box11985_13_gram33_left_eq : splitChild? row11985Orientation.signs box11985_13_gram33_run0 0 0 5 11 (-82387224324217) false = box11985_13_gram33_left := by decide +kernel

private def box11985_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_13_gram33_run0 0 0 5 11 (-82387224324217) true).map Grid.toRows)
private def box11985_13_gram33_right : Option (Grid 12) := box11985_13_gram33_rightRows.map Grid.ofRows
private theorem box11985_13_gram33_right_eq : splitChild? row11985Orientation.signs box11985_13_gram33_run0 0 0 5 11 (-82387224324217) true = box11985_13_gram33_right := by decide +kernel

private def box11985_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_13_gram33_left.bind (run row11985Orientation.signs 15 0x917491722130321074ba2197b4957295926591a465b9b4a9a9b5a7b597b5))).map Grid.toRows)
private def box11985_13_gram34_run0 : Option (Grid 12) := box11985_13_gram34_run0Rows.map Grid.ofRows
private theorem box11985_13_gram34_run0_eq : (box11985_13_gram33_left.bind (run row11985Orientation.signs 15 0x917491722130321074ba2197b4957295926591a465b9b4a9a9b5a7b597b5)) = box11985_13_gram34_run0 := by decide +kernel

private theorem box11985_13_gram34_run : box11985_13_gram33_left.bind (run row11985Orientation.signs 15 0x917491722130321074ba2197b4957295926591a465b9b4a9a9b5a7b597b5) = box11985_13_gram34_run0 :=
  box11985_13_gram34_run0_eq

def box11985_13_gram34 : Tree 12 := .close 15 0x917491722130321074ba2197b4957295926591a465b9b4a9a9b5a7b597b5
private theorem box11985_13_gram34_checked : box11985_13_gram34.checkToFrom row11985Orientation.signs (fun _ => false) box11985_13_gram33_left = true :=
  Tree.checkToFrom_close_eq box11985_13_gram34_run (by decide +kernel)

private def box11985_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_13_gram33_right.bind (run row11985Orientation.signs 15 0x917491722130321074ba2197b4957295926591a465b9b4a9a9b5a7b597b5))).map Grid.toRows)
private def box11985_13_gram35_run0 : Option (Grid 12) := box11985_13_gram35_run0Rows.map Grid.ofRows
private theorem box11985_13_gram35_run0_eq : (box11985_13_gram33_right.bind (run row11985Orientation.signs 15 0x917491722130321074ba2197b4957295926591a465b9b4a9a9b5a7b597b5)) = box11985_13_gram35_run0 := by decide +kernel

private theorem box11985_13_gram35_run : box11985_13_gram33_right.bind (run row11985Orientation.signs 15 0x917491722130321074ba2197b4957295926591a465b9b4a9a9b5a7b597b5) = box11985_13_gram35_run0 :=
  box11985_13_gram35_run0_eq

def box11985_13_gram35 : Tree 12 := .close 15 0x917491722130321074ba2197b4957295926591a465b9b4a9a9b5a7b597b5
private theorem box11985_13_gram35_checked : box11985_13_gram35.checkToFrom row11985Orientation.signs (fun _ => false) box11985_13_gram33_right = true :=
  Tree.checkToFrom_close_eq box11985_13_gram35_run (by decide +kernel)

def box11985_13_gram33 : Tree 12 := .split 3 0x21303295a975 5 11 (-82387224324217) box11985_13_gram34 box11985_13_gram35
private theorem box11985_13_gram33_checked : box11985_13_gram33.checkToFrom row11985Orientation.signs (fun _ => false) box11985_13_gram25_right = true :=
  Tree.checkToFrom_split_eq box11985_13_gram33_run box11985_13_gram33_left_eq box11985_13_gram33_right_eq box11985_13_gram34_checked box11985_13_gram35_checked

def box11985_13_gram25 : Tree 12 := .split 1 0xa7b5 5 9 (-46956097090896) box11985_13_gram26 box11985_13_gram33
private theorem box11985_13_gram25_checked : box11985_13_gram25.checkToFrom row11985Orientation.signs (fun _ => false) box11985_13_gram19_right = true :=
  Tree.checkToFrom_split_eq box11985_13_gram25_run box11985_13_gram25_left_eq box11985_13_gram25_right_eq box11985_13_gram26_checked box11985_13_gram33_checked

def box11985_13_gram19 : Tree 12 := .split 0 0x0 5 11 (-93328210768595) box11985_13_gram20 box11985_13_gram25
private theorem box11985_13_gram19_checked : box11985_13_gram19.checkToFrom row11985Orientation.signs (fun _ => false) box11985_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box11985_13_gram19_run box11985_13_gram19_left_eq box11985_13_gram19_right_eq box11985_13_gram20_checked box11985_13_gram25_checked

def box11985_13_gram7 : Tree 12 := .split 1 0x53b8 5 9 (-66229902079463) box11985_13_gram8 box11985_13_gram19
private theorem box11985_13_gram7_checked : box11985_13_gram7.checkToFrom row11985Orientation.signs (fun _ => false) box11985_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box11985_13_gram7_run box11985_13_gram7_left_eq box11985_13_gram7_right_eq box11985_13_gram8_checked box11985_13_gram19_checked

private def box11985_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_13_gram6_right.bind (run row11985Orientation.signs 4 0xb5a7a7b5b5a7a7b5))).map Grid.toRows)
private def box11985_13_gram36_run0 : Option (Grid 12) := box11985_13_gram36_run0Rows.map Grid.ofRows
private theorem box11985_13_gram36_run0_eq : (box11985_13_gram6_right.bind (run row11985Orientation.signs 4 0xb5a7a7b5b5a7a7b5)) = box11985_13_gram36_run0 := by decide +kernel

private theorem box11985_13_gram36_run : box11985_13_gram6_right.bind (run row11985Orientation.signs 4 0xb5a7a7b5b5a7a7b5) = box11985_13_gram36_run0 :=
  box11985_13_gram36_run0_eq

def box11985_13_gram36 : Tree 12 := .close 4 0xb5a7a7b5b5a7a7b5
private theorem box11985_13_gram36_checked : box11985_13_gram36.checkToFrom row11985Orientation.signs (fun _ => false) box11985_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box11985_13_gram36_run (by decide +kernel)

def box11985_13_gram6 : Tree 12 := .split 0 0x0 5 11 (-71446237879839) box11985_13_gram7 box11985_13_gram36
private theorem box11985_13_gram6_checked : box11985_13_gram6.checkToFrom row11985Orientation.signs (fun _ => false) box11985_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box11985_13_gram6_run box11985_13_gram6_left_eq box11985_13_gram6_right_eq box11985_13_gram7_checked box11985_13_gram36_checked

def box11985_13_gram2 : Tree 12 := .split 0 0x0 5 9 (-104777512056598) box11985_13_gram3 box11985_13_gram6
private theorem box11985_13_gram2_checked : box11985_13_gram2.checkToFrom row11985Orientation.signs (fun _ => false) box11985_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box11985_13_gram2_run box11985_13_gram2_left_eq box11985_13_gram2_right_eq box11985_13_gram3_checked box11985_13_gram6_checked

def box11985_13_gram0 : Tree 12 := .split 6 0xa3b892b6b276a964b3726372 5 11 (-115210183657350) box11985_13_gram1 box11985_13_gram2
private theorem box11985_13_gram0_checked : box11985_13_gram0.checkToFrom row11985Orientation.signs (fun _ => false) box11985_13_start = true :=
  Tree.checkToFrom_split_eq box11985_13_gram0_run box11985_13_gram0_left_eq box11985_13_gram0_right_eq box11985_13_gram1_checked box11985_13_gram2_checked

def box11985_13 : CoherenceTree 12 := .box box11985_13_gram0

theorem box11985_13_checked : box11985_13.withAngles row11985Pattern row11985Orientation.signs row11985Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11985Pattern) (s := row11985Orientation.signs) (cuts := row11985Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box11985_13_gram0)
    box11985_13_start_eq box11985_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
