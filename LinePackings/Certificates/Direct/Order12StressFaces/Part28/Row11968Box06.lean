module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11968Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11968Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11968 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11968_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11968Pattern row11968Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box11968_6_start : Option (Grid 12) := box11968_6_startRows.map Grid.ofRows
private theorem box11968_6_start_eq : (some (angleStart row11968Pattern row11968Cuts (206004498580110, 206373934487043))) = box11968_6_start := by decide +kernel

private def box11968_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_6_start.bind (run row11968Orientation.signs 12 0x21303276b372763232766173b2636592b372976276323270))).map Grid.toRows)
private def box11968_6_gram0_run0 : Option (Grid 12) := box11968_6_gram0_run0Rows.map Grid.ofRows
private theorem box11968_6_gram0_run0_eq : (box11968_6_start.bind (run row11968Orientation.signs 12 0x21303276b372763232766173b2636592b372976276323270)) = box11968_6_gram0_run0 := by decide +kernel

private theorem box11968_6_gram0_run : box11968_6_start.bind (run row11968Orientation.signs 12 0x21303276b372763232766173b2636592b372976276323270) = box11968_6_gram0_run0 :=
  box11968_6_gram0_run0_eq

private def box11968_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_6_gram0_run0 0 0 5 11 (-110385440238541) false).map Grid.toRows)
private def box11968_6_gram0_left : Option (Grid 12) := box11968_6_gram0_leftRows.map Grid.ofRows
private theorem box11968_6_gram0_left_eq : splitChild? row11968Orientation.signs box11968_6_gram0_run0 0 0 5 11 (-110385440238541) false = box11968_6_gram0_left := by decide +kernel

private def box11968_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_6_gram0_run0 0 0 5 11 (-110385440238541) true).map Grid.toRows)
private def box11968_6_gram0_right : Option (Grid 12) := box11968_6_gram0_rightRows.map Grid.ofRows
private theorem box11968_6_gram0_right_eq : splitChild? row11968Orientation.signs box11968_6_gram0_run0 0 0 5 11 (-110385440238541) true = box11968_6_gram0_right := by decide +kernel

private def box11968_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_6_gram0_left.bind (run row11968Orientation.signs 4 0x53b7b59665b853b8))).map Grid.toRows)
private def box11968_6_gram1_run0 : Option (Grid 12) := box11968_6_gram1_run0Rows.map Grid.ofRows
private theorem box11968_6_gram1_run0_eq : (box11968_6_gram0_left.bind (run row11968Orientation.signs 4 0x53b7b59665b853b8)) = box11968_6_gram1_run0 := by decide +kernel

private theorem box11968_6_gram1_run : box11968_6_gram0_left.bind (run row11968Orientation.signs 4 0x53b7b59665b853b8) = box11968_6_gram1_run0 :=
  box11968_6_gram1_run0_eq

private def box11968_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_6_gram1_run0 0 0 5 6 (94155318573046) false).map Grid.toRows)
private def box11968_6_gram1_left : Option (Grid 12) := box11968_6_gram1_leftRows.map Grid.ofRows
private theorem box11968_6_gram1_left_eq : splitChild? row11968Orientation.signs box11968_6_gram1_run0 0 0 5 6 (94155318573046) false = box11968_6_gram1_left := by decide +kernel

private def box11968_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_6_gram1_run0 0 0 5 6 (94155318573046) true).map Grid.toRows)
private def box11968_6_gram1_right : Option (Grid 12) := box11968_6_gram1_rightRows.map Grid.ofRows
private theorem box11968_6_gram1_right_eq : splitChild? row11968Orientation.signs box11968_6_gram1_run0 0 0 5 6 (94155318573046) true = box11968_6_gram1_right := by decide +kernel

private def box11968_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_6_gram1_left.bind (run row11968Orientation.signs 32 0x6398936553628732b130639895865386b085b37593658265b0636398609890316170917261729365a1949783517365929082917253625062973287327632703260322130639853869286328593658265))).map Grid.toRows)
private def box11968_6_gram2_run0 : Option (Grid 12) := box11968_6_gram2_run0Rows.map Grid.ofRows
private theorem box11968_6_gram2_run0_eq : (box11968_6_gram1_left.bind (run row11968Orientation.signs 32 0x6398936553628732b130639895865386b085b37593658265b0636398609890316170917261729365a1949783517365929082917253625062973287327632703260322130639853869286328593658265)) = box11968_6_gram2_run0 := by decide +kernel

private def box11968_6_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_6_gram2_run0.bind (run row11968Orientation.signs 8 0x6398936553628732b130639895865386))).map Grid.toRows)
private def box11968_6_gram2_run32 : Option (Grid 12) := box11968_6_gram2_run32Rows.map Grid.ofRows
private theorem box11968_6_gram2_run32_eq : (box11968_6_gram2_run0.bind (run row11968Orientation.signs 8 0x6398936553628732b130639895865386)) = box11968_6_gram2_run32 := by decide +kernel

private theorem box11968_6_gram2_run : box11968_6_gram1_left.bind (run row11968Orientation.signs 40 0x6398936553628732b130639895865386b085b37593658265b0636398609890316170917261729365a1949783517365929082917253625062973287327632703260322130639853869286328593658265) = box11968_6_gram2_run32 :=
  run_from_eq row11968Orientation.signs 32 8 0x6398936553628732b130639895865386b085b37593658265b0636398609890316170917261729365a1949783517365929082917253625062973287327632703260322130639853869286328593658265 box11968_6_gram2_run0_eq (box11968_6_gram2_run32_eq)

private def box11968_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_6_gram2_run32 0 0 5 11 (-141002001404294) false).map Grid.toRows)
private def box11968_6_gram2_left : Option (Grid 12) := box11968_6_gram2_leftRows.map Grid.ofRows
private theorem box11968_6_gram2_left_eq : splitChild? row11968Orientation.signs box11968_6_gram2_run32 0 0 5 11 (-141002001404294) false = box11968_6_gram2_left := by decide +kernel

private def box11968_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_6_gram2_run32 0 0 5 11 (-141002001404294) true).map Grid.toRows)
private def box11968_6_gram2_right : Option (Grid 12) := box11968_6_gram2_rightRows.map Grid.ofRows
private theorem box11968_6_gram2_right_eq : splitChild? row11968Orientation.signs box11968_6_gram2_run32 0 0 5 11 (-141002001404294) true = box11968_6_gram2_right := by decide +kernel

private def box11968_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_6_gram2_left.bind (run row11968Orientation.signs 2 0x812082b5))).map Grid.toRows)
private def box11968_6_gram3_run0 : Option (Grid 12) := box11968_6_gram3_run0Rows.map Grid.ofRows
private theorem box11968_6_gram3_run0_eq : (box11968_6_gram2_left.bind (run row11968Orientation.signs 2 0x812082b5)) = box11968_6_gram3_run0 := by decide +kernel

private theorem box11968_6_gram3_run : box11968_6_gram2_left.bind (run row11968Orientation.signs 2 0x812082b5) = box11968_6_gram3_run0 :=
  box11968_6_gram3_run0_eq

def box11968_6_gram3 : Tree 12 := .close 2 0x812082b5
private theorem box11968_6_gram3_checked : box11968_6_gram3.checkToFrom row11968Orientation.signs (fun _ => false) box11968_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box11968_6_gram3_run (by decide +kernel)

private def box11968_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_6_gram2_right.bind (run row11968Orientation.signs 32 0xa1b7b1a5a19451635362b132a1325132a9412130a3b8639861982197b2763285a975b375a375936597838163a17291725362763261322130639821975386a7b5a2b5328593659783b2635362))).map Grid.toRows)
private def box11968_6_gram4_run0 : Option (Grid 12) := box11968_6_gram4_run0Rows.map Grid.ofRows
private theorem box11968_6_gram4_run0_eq : (box11968_6_gram2_right.bind (run row11968Orientation.signs 32 0xa1b7b1a5a19451635362b132a1325132a9412130a3b8639861982197b2763285a975b375a375936597838163a17291725362763261322130639821975386a7b5a2b5328593659783b2635362)) = box11968_6_gram4_run0 := by decide +kernel

private def box11968_6_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_6_gram4_run0.bind (run row11968Orientation.signs 6 0xa1b7b1a5a19451635362b132))).map Grid.toRows)
private def box11968_6_gram4_run32 : Option (Grid 12) := box11968_6_gram4_run32Rows.map Grid.ofRows
private theorem box11968_6_gram4_run32_eq : (box11968_6_gram4_run0.bind (run row11968Orientation.signs 6 0xa1b7b1a5a19451635362b132)) = box11968_6_gram4_run32 := by decide +kernel

private theorem box11968_6_gram4_run : box11968_6_gram2_right.bind (run row11968Orientation.signs 38 0xa1b7b1a5a19451635362b132a1325132a9412130a3b8639861982197b2763285a975b375a375936597838163a17291725362763261322130639821975386a7b5a2b5328593659783b2635362) = box11968_6_gram4_run32 :=
  run_from_eq row11968Orientation.signs 32 6 0xa1b7b1a5a19451635362b132a1325132a9412130a3b8639861982197b2763285a975b375a375936597838163a17291725362763261322130639821975386a7b5a2b5328593659783b2635362 box11968_6_gram4_run0_eq (box11968_6_gram4_run32_eq)

def box11968_6_gram4 : Tree 12 := .close 38 0xa1b7b1a5a19451635362b132a1325132a9412130a3b8639861982197b2763285a975b375a375936597838163a17291725362763261322130639821975386a7b5a2b5328593659783b2635362
private theorem box11968_6_gram4_checked : box11968_6_gram4.checkToFrom row11968Orientation.signs (fun _ => false) box11968_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box11968_6_gram4_run (by decide +kernel)

def box11968_6_gram2 : Tree 12 := .split 40 0x6398936553628732b130639895865386b085b37593658265b0636398609890316170917261729365a1949783517365929082917253625062973287327632703260322130639853869286328593658265 5 11 (-141002001404294) box11968_6_gram3 box11968_6_gram4
private theorem box11968_6_gram2_checked : box11968_6_gram2.checkToFrom row11968Orientation.signs (fun _ => false) box11968_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box11968_6_gram2_run box11968_6_gram2_left_eq box11968_6_gram2_right_eq box11968_6_gram3_checked box11968_6_gram4_checked

private def box11968_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_6_gram1_right.bind (run row11968Orientation.signs 11 0x53b8b896b596b375b965958665b8b896b965b5969586))).map Grid.toRows)
private def box11968_6_gram5_run0 : Option (Grid 12) := box11968_6_gram5_run0Rows.map Grid.ofRows
private theorem box11968_6_gram5_run0_eq : (box11968_6_gram1_right.bind (run row11968Orientation.signs 11 0x53b8b896b596b375b965958665b8b896b965b5969586)) = box11968_6_gram5_run0 := by decide +kernel

private theorem box11968_6_gram5_run : box11968_6_gram1_right.bind (run row11968Orientation.signs 11 0x53b8b896b596b375b965958665b8b896b965b5969586) = box11968_6_gram5_run0 :=
  box11968_6_gram5_run0_eq

private def box11968_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_6_gram5_run0 0 0 5 6 (115274295195500) false).map Grid.toRows)
private def box11968_6_gram5_left : Option (Grid 12) := box11968_6_gram5_leftRows.map Grid.ofRows
private theorem box11968_6_gram5_left_eq : splitChild? row11968Orientation.signs box11968_6_gram5_run0 0 0 5 6 (115274295195500) false = box11968_6_gram5_left := by decide +kernel

private def box11968_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_6_gram5_run0 0 0 5 6 (115274295195500) true).map Grid.toRows)
private def box11968_6_gram5_right : Option (Grid 12) := box11968_6_gram5_rightRows.map Grid.ofRows
private theorem box11968_6_gram5_right_eq : splitChild? row11968Orientation.signs box11968_6_gram5_run0 0 0 5 6 (115274295195500) true = box11968_6_gram5_right := by decide +kernel

private def box11968_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_6_gram5_left.bind (run row11968Orientation.signs 29 0x71baa1b7b1a7a7b5b1a4a194b172a1729172a95297322130a2b8b4a8a2b7b896b59695869286a7b572853285b96587659365b2658265b1738753))).map Grid.toRows)
private def box11968_6_gram6_run0 : Option (Grid 12) := box11968_6_gram6_run0Rows.map Grid.ofRows
private theorem box11968_6_gram6_run0_eq : (box11968_6_gram5_left.bind (run row11968Orientation.signs 29 0x71baa1b7b1a7a7b5b1a4a194b172a1729172a95297322130a2b8b4a8a2b7b896b59695869286a7b572853285b96587659365b2658265b1738753)) = box11968_6_gram6_run0 := by decide +kernel

private theorem box11968_6_gram6_run : box11968_6_gram5_left.bind (run row11968Orientation.signs 29 0x71baa1b7b1a7a7b5b1a4a194b172a1729172a95297322130a2b8b4a8a2b7b896b59695869286a7b572853285b96587659365b2658265b1738753) = box11968_6_gram6_run0 :=
  box11968_6_gram6_run0_eq

def box11968_6_gram6 : Tree 12 := .close 29 0x71baa1b7b1a7a7b5b1a4a194b172a1729172a95297322130a2b8b4a8a2b7b896b59695869286a7b572853285b96587659365b2658265b1738753
private theorem box11968_6_gram6_checked : box11968_6_gram6.checkToFrom row11968Orientation.signs (fun _ => false) box11968_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box11968_6_gram6_run (by decide +kernel)

private def box11968_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_6_gram5_right.bind (run row11968Orientation.signs 1 0xb065))).map Grid.toRows)
private def box11968_6_gram7_run0 : Option (Grid 12) := box11968_6_gram7_run0Rows.map Grid.ofRows
private theorem box11968_6_gram7_run0_eq : (box11968_6_gram5_right.bind (run row11968Orientation.signs 1 0xb065)) = box11968_6_gram7_run0 := by decide +kernel

private theorem box11968_6_gram7_run : box11968_6_gram5_right.bind (run row11968Orientation.signs 1 0xb065) = box11968_6_gram7_run0 :=
  box11968_6_gram7_run0_eq

def box11968_6_gram7 : Tree 12 := .close 1 0xb065
private theorem box11968_6_gram7_checked : box11968_6_gram7.checkToFrom row11968Orientation.signs (fun _ => false) box11968_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box11968_6_gram7_run (by decide +kernel)

def box11968_6_gram5 : Tree 12 := .split 11 0x53b8b896b596b375b965958665b8b896b965b5969586 5 6 (115274295195500) box11968_6_gram6 box11968_6_gram7
private theorem box11968_6_gram5_checked : box11968_6_gram5.checkToFrom row11968Orientation.signs (fun _ => false) box11968_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box11968_6_gram5_run box11968_6_gram5_left_eq box11968_6_gram5_right_eq box11968_6_gram6_checked box11968_6_gram7_checked

def box11968_6_gram1 : Tree 12 := .split 4 0x53b7b59665b853b8 5 6 (94155318573046) box11968_6_gram2 box11968_6_gram5
private theorem box11968_6_gram1_checked : box11968_6_gram1.checkToFrom row11968Orientation.signs (fun _ => false) box11968_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box11968_6_gram1_run box11968_6_gram1_left_eq box11968_6_gram1_right_eq box11968_6_gram2_checked box11968_6_gram5_checked

private theorem box11968_6_gram8_run : box11968_6_gram0_right.bind (run row11968Orientation.signs 0 0x0) = box11968_6_gram0_right :=
  run_from_zero row11968Orientation.signs 0 box11968_6_gram0_right

private def box11968_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_6_gram0_right 0 0 5 6 (128094201590957) false).map Grid.toRows)
private def box11968_6_gram8_left : Option (Grid 12) := box11968_6_gram8_leftRows.map Grid.ofRows
private theorem box11968_6_gram8_left_eq : splitChild? row11968Orientation.signs box11968_6_gram0_right 0 0 5 6 (128094201590957) false = box11968_6_gram8_left := by decide +kernel

private def box11968_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_6_gram0_right 0 0 5 6 (128094201590957) true).map Grid.toRows)
private def box11968_6_gram8_right : Option (Grid 12) := box11968_6_gram8_rightRows.map Grid.ofRows
private theorem box11968_6_gram8_right_eq : splitChild? row11968Orientation.signs box11968_6_gram0_right 0 0 5 6 (128094201590957) true = box11968_6_gram8_right := by decide +kernel

private def box11968_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_6_gram8_left.bind (run row11968Orientation.signs 1 0x5362))).map Grid.toRows)
private def box11968_6_gram9_run0 : Option (Grid 12) := box11968_6_gram9_run0Rows.map Grid.ofRows
private theorem box11968_6_gram9_run0_eq : (box11968_6_gram8_left.bind (run row11968Orientation.signs 1 0x5362)) = box11968_6_gram9_run0 := by decide +kernel

private theorem box11968_6_gram9_run : box11968_6_gram8_left.bind (run row11968Orientation.signs 1 0x5362) = box11968_6_gram9_run0 :=
  box11968_6_gram9_run0_eq

private def box11968_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_6_gram9_run0 0 0 5 11 (-65224774162260) false).map Grid.toRows)
private def box11968_6_gram9_left : Option (Grid 12) := box11968_6_gram9_leftRows.map Grid.ofRows
private theorem box11968_6_gram9_left_eq : splitChild? row11968Orientation.signs box11968_6_gram9_run0 0 0 5 11 (-65224774162260) false = box11968_6_gram9_left := by decide +kernel

private def box11968_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_6_gram9_run0 0 0 5 11 (-65224774162260) true).map Grid.toRows)
private def box11968_6_gram9_right : Option (Grid 12) := box11968_6_gram9_rightRows.map Grid.ofRows
private theorem box11968_6_gram9_right_eq : splitChild? row11968Orientation.signs box11968_6_gram9_run0 0 0 5 11 (-65224774162260) true = box11968_6_gram9_right := by decide +kernel

private theorem box11968_6_gram10_run : box11968_6_gram9_left.bind (run row11968Orientation.signs 0 0x0) = box11968_6_gram9_left :=
  run_from_zero row11968Orientation.signs 0 box11968_6_gram9_left

private def box11968_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_6_gram9_left 0 0 5 6 (88954335142914) false).map Grid.toRows)
private def box11968_6_gram10_left : Option (Grid 12) := box11968_6_gram10_leftRows.map Grid.ofRows
private theorem box11968_6_gram10_left_eq : splitChild? row11968Orientation.signs box11968_6_gram9_left 0 0 5 6 (88954335142914) false = box11968_6_gram10_left := by decide +kernel

private def box11968_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_6_gram9_left 0 0 5 6 (88954335142914) true).map Grid.toRows)
private def box11968_6_gram10_right : Option (Grid 12) := box11968_6_gram10_rightRows.map Grid.ofRows
private theorem box11968_6_gram10_right_eq : splitChild? row11968Orientation.signs box11968_6_gram9_left 0 0 5 6 (88954335142914) true = box11968_6_gram10_right := by decide +kernel

private def box11968_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_6_gram10_left.bind (run row11968Orientation.signs 32 0x602121306120321061972197769572956095608597655092617250627632713260329071903197212130321063982197958672959765936597836592917253629732873276327032213063989586538692863286936582655362))).map Grid.toRows)
private def box11968_6_gram11_run0 : Option (Grid 12) := box11968_6_gram11_run0Rows.map Grid.ofRows
private theorem box11968_6_gram11_run0_eq : (box11968_6_gram10_left.bind (run row11968Orientation.signs 32 0x602121306120321061972197769572956095608597655092617250627632713260329071903197212130321063982197958672959765936597836592917253629732873276327032213063989586538692863286936582655362)) = box11968_6_gram11_run0 := by decide +kernel

private def box11968_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_6_gram11_run0.bind (run row11968Orientation.signs 13 0x6021213061203210619721977695729560956085976550926172))).map Grid.toRows)
private def box11968_6_gram11_run32 : Option (Grid 12) := box11968_6_gram11_run32Rows.map Grid.ofRows
private theorem box11968_6_gram11_run32_eq : (box11968_6_gram11_run0.bind (run row11968Orientation.signs 13 0x6021213061203210619721977695729560956085976550926172)) = box11968_6_gram11_run32 := by decide +kernel

private theorem box11968_6_gram11_run : box11968_6_gram10_left.bind (run row11968Orientation.signs 45 0x602121306120321061972197769572956095608597655092617250627632713260329071903197212130321063982197958672959765936597836592917253629732873276327032213063989586538692863286936582655362) = box11968_6_gram11_run32 :=
  run_from_eq row11968Orientation.signs 32 13 0x602121306120321061972197769572956095608597655092617250627632713260329071903197212130321063982197958672959765936597836592917253629732873276327032213063989586538692863286936582655362 box11968_6_gram11_run0_eq (box11968_6_gram11_run32_eq)

def box11968_6_gram11 : Tree 12 := .close 45 0x602121306120321061972197769572956095608597655092617250627632713260329071903197212130321063982197958672959765936597836592917253629732873276327032213063989586538692863286936582655362
private theorem box11968_6_gram11_checked : box11968_6_gram11.checkToFrom row11968Orientation.signs (fun _ => false) box11968_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box11968_6_gram11_run (by decide +kernel)

private def box11968_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_6_gram10_right.bind (run row11968Orientation.signs 5 0x87329586928653768265))).map Grid.toRows)
private def box11968_6_gram12_run0 : Option (Grid 12) := box11968_6_gram12_run0Rows.map Grid.ofRows
private theorem box11968_6_gram12_run0_eq : (box11968_6_gram10_right.bind (run row11968Orientation.signs 5 0x87329586928653768265)) = box11968_6_gram12_run0 := by decide +kernel

private theorem box11968_6_gram12_run : box11968_6_gram10_right.bind (run row11968Orientation.signs 5 0x87329586928653768265) = box11968_6_gram12_run0 :=
  box11968_6_gram12_run0_eq

private def box11968_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_6_gram12_run0 0 0 5 11 (-87805107200401) false).map Grid.toRows)
private def box11968_6_gram12_left : Option (Grid 12) := box11968_6_gram12_leftRows.map Grid.ofRows
private theorem box11968_6_gram12_left_eq : splitChild? row11968Orientation.signs box11968_6_gram12_run0 0 0 5 11 (-87805107200401) false = box11968_6_gram12_left := by decide +kernel

private def box11968_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_6_gram12_run0 0 0 5 11 (-87805107200401) true).map Grid.toRows)
private def box11968_6_gram12_right : Option (Grid 12) := box11968_6_gram12_rightRows.map Grid.ofRows
private theorem box11968_6_gram12_right_eq : splitChild? row11968Orientation.signs box11968_6_gram12_run0 0 0 5 11 (-87805107200401) true = box11968_6_gram12_right := by decide +kernel

private def box11968_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_6_gram12_left.bind (run row11968Orientation.signs 10 0xa19491729783a9857285a8759365a7b587b5a2b5))).map Grid.toRows)
private def box11968_6_gram13_run0 : Option (Grid 12) := box11968_6_gram13_run0Rows.map Grid.ofRows
private theorem box11968_6_gram13_run0_eq : (box11968_6_gram12_left.bind (run row11968Orientation.signs 10 0xa19491729783a9857285a8759365a7b587b5a2b5)) = box11968_6_gram13_run0 := by decide +kernel

private theorem box11968_6_gram13_run : box11968_6_gram12_left.bind (run row11968Orientation.signs 10 0xa19491729783a9857285a8759365a7b587b5a2b5) = box11968_6_gram13_run0 :=
  box11968_6_gram13_run0_eq

private def box11968_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_6_gram13_run0 0 0 5 6 (108524268366935) false).map Grid.toRows)
private def box11968_6_gram13_left : Option (Grid 12) := box11968_6_gram13_leftRows.map Grid.ofRows
private theorem box11968_6_gram13_left_eq : splitChild? row11968Orientation.signs box11968_6_gram13_run0 0 0 5 6 (108524268366935) false = box11968_6_gram13_left := by decide +kernel

private def box11968_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_6_gram13_run0 0 0 5 6 (108524268366935) true).map Grid.toRows)
private def box11968_6_gram13_right : Option (Grid 12) := box11968_6_gram13_rightRows.map Grid.ofRows
private theorem box11968_6_gram13_right_eq : splitChild? row11968Orientation.signs box11968_6_gram13_run0 0 0 5 6 (108524268366935) true = box11968_6_gram13_right := by decide +kernel

private def box11968_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_6_gram13_left.bind (run row11968Orientation.signs 17 0x91a4a1729172a952a2712197a1949783a17291729732958672858765936582655362))).map Grid.toRows)
private def box11968_6_gram14_run0 : Option (Grid 12) := box11968_6_gram14_run0Rows.map Grid.ofRows
private theorem box11968_6_gram14_run0_eq : (box11968_6_gram13_left.bind (run row11968Orientation.signs 17 0x91a4a1729172a952a2712197a1949783a17291729732958672858765936582655362)) = box11968_6_gram14_run0 := by decide +kernel

private theorem box11968_6_gram14_run : box11968_6_gram13_left.bind (run row11968Orientation.signs 17 0x91a4a1729172a952a2712197a1949783a17291729732958672858765936582655362) = box11968_6_gram14_run0 :=
  box11968_6_gram14_run0_eq

def box11968_6_gram14 : Tree 12 := .close 17 0x91a4a1729172a952a2712197a1949783a17291729732958672858765936582655362
private theorem box11968_6_gram14_checked : box11968_6_gram14.checkToFrom row11968Orientation.signs (fun _ => false) box11968_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box11968_6_gram14_run (by decide +kernel)

private def box11968_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_6_gram13_right.bind (run row11968Orientation.signs 17 0x619881a761a791a4a194a172917281726172a952a27195869286a6b5a28572858265))).map Grid.toRows)
private def box11968_6_gram15_run0 : Option (Grid 12) := box11968_6_gram15_run0Rows.map Grid.ofRows
private theorem box11968_6_gram15_run0_eq : (box11968_6_gram13_right.bind (run row11968Orientation.signs 17 0x619881a761a791a4a194a172917281726172a952a27195869286a6b5a28572858265)) = box11968_6_gram15_run0 := by decide +kernel

private theorem box11968_6_gram15_run : box11968_6_gram13_right.bind (run row11968Orientation.signs 17 0x619881a761a791a4a194a172917281726172a952a27195869286a6b5a28572858265) = box11968_6_gram15_run0 :=
  box11968_6_gram15_run0_eq

def box11968_6_gram15 : Tree 12 := .close 17 0x619881a761a791a4a194a172917281726172a952a27195869286a6b5a28572858265
private theorem box11968_6_gram15_checked : box11968_6_gram15.checkToFrom row11968Orientation.signs (fun _ => false) box11968_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box11968_6_gram15_run (by decide +kernel)

def box11968_6_gram13 : Tree 12 := .split 10 0xa19491729783a9857285a8759365a7b587b5a2b5 5 6 (108524268366935) box11968_6_gram14 box11968_6_gram15
private theorem box11968_6_gram13_checked : box11968_6_gram13.checkToFrom row11968Orientation.signs (fun _ => false) box11968_6_gram12_left = true :=
  Tree.checkToFrom_split_eq box11968_6_gram13_run box11968_6_gram13_left_eq box11968_6_gram13_right_eq box11968_6_gram14_checked box11968_6_gram15_checked

private def box11968_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_6_gram12_right.bind (run row11968Orientation.signs 1 0xa7b5))).map Grid.toRows)
private def box11968_6_gram16_run0 : Option (Grid 12) := box11968_6_gram16_run0Rows.map Grid.ofRows
private theorem box11968_6_gram16_run0_eq : (box11968_6_gram12_right.bind (run row11968Orientation.signs 1 0xa7b5)) = box11968_6_gram16_run0 := by decide +kernel

private theorem box11968_6_gram16_run : box11968_6_gram12_right.bind (run row11968Orientation.signs 1 0xa7b5) = box11968_6_gram16_run0 :=
  box11968_6_gram16_run0_eq

private def box11968_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_6_gram16_run0 0 0 5 6 (108524268366935) false).map Grid.toRows)
private def box11968_6_gram16_left : Option (Grid 12) := box11968_6_gram16_leftRows.map Grid.ofRows
private theorem box11968_6_gram16_left_eq : splitChild? row11968Orientation.signs box11968_6_gram16_run0 0 0 5 6 (108524268366935) false = box11968_6_gram16_left := by decide +kernel

private def box11968_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_6_gram16_run0 0 0 5 6 (108524268366935) true).map Grid.toRows)
private def box11968_6_gram16_right : Option (Grid 12) := box11968_6_gram16_rightRows.map Grid.ofRows
private theorem box11968_6_gram16_right_eq : splitChild? row11968Orientation.signs box11968_6_gram16_run0 0 0 5 6 (108524268366935) true = box11968_6_gram16_right := by decide +kernel

private def box11968_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_6_gram16_left.bind (run row11968Orientation.signs 28 0x217371a2713272a1a2712130321021a721977285a1949783917287b5a9759765973287322130958692863286a2b5b2858765936582655362))).map Grid.toRows)
private def box11968_6_gram17_run0 : Option (Grid 12) := box11968_6_gram17_run0Rows.map Grid.ofRows
private theorem box11968_6_gram17_run0_eq : (box11968_6_gram16_left.bind (run row11968Orientation.signs 28 0x217371a2713272a1a2712130321021a721977285a1949783917287b5a9759765973287322130958692863286a2b5b2858765936582655362)) = box11968_6_gram17_run0 := by decide +kernel

private theorem box11968_6_gram17_run : box11968_6_gram16_left.bind (run row11968Orientation.signs 28 0x217371a2713272a1a2712130321021a721977285a1949783917287b5a9759765973287322130958692863286a2b5b2858765936582655362) = box11968_6_gram17_run0 :=
  box11968_6_gram17_run0_eq

def box11968_6_gram17 : Tree 12 := .close 28 0x217371a2713272a1a2712130321021a721977285a1949783917287b5a9759765973287322130958692863286a2b5b2858765936582655362
private theorem box11968_6_gram17_checked : box11968_6_gram17.checkToFrom row11968Orientation.signs (fun _ => false) box11968_6_gram16_left = true :=
  Tree.checkToFrom_close_eq box11968_6_gram17_run (by decide +kernel)

private def box11968_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_6_gram16_right.bind (run row11968Orientation.signs 32 0x619881a761a781a671a68796a87591a4a1949172817261728762a952a652a2719721213021973276978576857285a194917287b5a2b57285a9759732873297219586b2869286976593658265))).map Grid.toRows)
private def box11968_6_gram18_run0 : Option (Grid 12) := box11968_6_gram18_run0Rows.map Grid.ofRows
private theorem box11968_6_gram18_run0_eq : (box11968_6_gram16_right.bind (run row11968Orientation.signs 32 0x619881a761a781a671a68796a87591a4a1949172817261728762a952a652a2719721213021973276978576857285a194917287b5a2b57285a9759732873297219586b2869286976593658265)) = box11968_6_gram18_run0 := by decide +kernel

private def box11968_6_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_6_gram18_run0.bind (run row11968Orientation.signs 6 0x619881a761a781a671a68796))).map Grid.toRows)
private def box11968_6_gram18_run32 : Option (Grid 12) := box11968_6_gram18_run32Rows.map Grid.ofRows
private theorem box11968_6_gram18_run32_eq : (box11968_6_gram18_run0.bind (run row11968Orientation.signs 6 0x619881a761a781a671a68796)) = box11968_6_gram18_run32 := by decide +kernel

private theorem box11968_6_gram18_run : box11968_6_gram16_right.bind (run row11968Orientation.signs 38 0x619881a761a781a671a68796a87591a4a1949172817261728762a952a652a2719721213021973276978576857285a194917287b5a2b57285a9759732873297219586b2869286976593658265) = box11968_6_gram18_run32 :=
  run_from_eq row11968Orientation.signs 32 6 0x619881a761a781a671a68796a87591a4a1949172817261728762a952a652a2719721213021973276978576857285a194917287b5a2b57285a9759732873297219586b2869286976593658265 box11968_6_gram18_run0_eq (box11968_6_gram18_run32_eq)

def box11968_6_gram18 : Tree 12 := .close 38 0x619881a761a781a671a68796a87591a4a1949172817261728762a952a652a2719721213021973276978576857285a194917287b5a2b57285a9759732873297219586b2869286976593658265
private theorem box11968_6_gram18_checked : box11968_6_gram18.checkToFrom row11968Orientation.signs (fun _ => false) box11968_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box11968_6_gram18_run (by decide +kernel)

def box11968_6_gram16 : Tree 12 := .split 1 0xa7b5 5 6 (108524268366935) box11968_6_gram17 box11968_6_gram18
private theorem box11968_6_gram16_checked : box11968_6_gram16.checkToFrom row11968Orientation.signs (fun _ => false) box11968_6_gram12_right = true :=
  Tree.checkToFrom_split_eq box11968_6_gram16_run box11968_6_gram16_left_eq box11968_6_gram16_right_eq box11968_6_gram17_checked box11968_6_gram18_checked

def box11968_6_gram12 : Tree 12 := .split 5 0x87329586928653768265 5 11 (-87805107200401) box11968_6_gram13 box11968_6_gram16
private theorem box11968_6_gram12_checked : box11968_6_gram12.checkToFrom row11968Orientation.signs (fun _ => false) box11968_6_gram10_right = true :=
  Tree.checkToFrom_split_eq box11968_6_gram12_run box11968_6_gram12_left_eq box11968_6_gram12_right_eq box11968_6_gram13_checked box11968_6_gram16_checked

def box11968_6_gram10 : Tree 12 := .split 0 0x0 5 6 (88954335142914) box11968_6_gram11 box11968_6_gram12
private theorem box11968_6_gram10_checked : box11968_6_gram10.checkToFrom row11968Orientation.signs (fun _ => false) box11968_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box11968_6_gram10_run box11968_6_gram10_left_eq box11968_6_gram10_right_eq box11968_6_gram11_checked box11968_6_gram12_checked

private def box11968_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_6_gram9_right.bind (run row11968Orientation.signs 4 0xa5b7a7b5b5a7a7b5))).map Grid.toRows)
private def box11968_6_gram19_run0 : Option (Grid 12) := box11968_6_gram19_run0Rows.map Grid.ofRows
private theorem box11968_6_gram19_run0_eq : (box11968_6_gram9_right.bind (run row11968Orientation.signs 4 0xa5b7a7b5b5a7a7b5)) = box11968_6_gram19_run0 := by decide +kernel

private theorem box11968_6_gram19_run : box11968_6_gram9_right.bind (run row11968Orientation.signs 4 0xa5b7a7b5b5a7a7b5) = box11968_6_gram19_run0 :=
  box11968_6_gram19_run0_eq

def box11968_6_gram19 : Tree 12 := .close 4 0xa5b7a7b5b5a7a7b5
private theorem box11968_6_gram19_checked : box11968_6_gram19.checkToFrom row11968Orientation.signs (fun _ => false) box11968_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box11968_6_gram19_run (by decide +kernel)

def box11968_6_gram9 : Tree 12 := .split 1 0x5362 5 11 (-65224774162260) box11968_6_gram10 box11968_6_gram19
private theorem box11968_6_gram9_checked : box11968_6_gram9.checkToFrom row11968Orientation.signs (fun _ => false) box11968_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box11968_6_gram9_run box11968_6_gram9_left_eq box11968_6_gram9_right_eq box11968_6_gram10_checked box11968_6_gram19_checked

private def box11968_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_6_gram8_right.bind (run row11968Orientation.signs 1 0x5376))).map Grid.toRows)
private def box11968_6_gram20_run0 : Option (Grid 12) := box11968_6_gram20_run0Rows.map Grid.ofRows
private theorem box11968_6_gram20_run0_eq : (box11968_6_gram8_right.bind (run row11968Orientation.signs 1 0x5376)) = box11968_6_gram20_run0 := by decide +kernel

private theorem box11968_6_gram20_run : box11968_6_gram8_right.bind (run row11968Orientation.signs 1 0x5376) = box11968_6_gram20_run0 :=
  box11968_6_gram20_run0_eq

private def box11968_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_6_gram20_run0 0 0 5 11 (-65224774162260) false).map Grid.toRows)
private def box11968_6_gram20_left : Option (Grid 12) := box11968_6_gram20_leftRows.map Grid.ofRows
private theorem box11968_6_gram20_left_eq : splitChild? row11968Orientation.signs box11968_6_gram20_run0 0 0 5 11 (-65224774162260) false = box11968_6_gram20_left := by decide +kernel

private def box11968_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_6_gram20_run0 0 0 5 11 (-65224774162260) true).map Grid.toRows)
private def box11968_6_gram20_right : Option (Grid 12) := box11968_6_gram20_rightRows.map Grid.ofRows
private theorem box11968_6_gram20_right_eq : splitChild? row11968Orientation.signs box11968_6_gram20_run0 0 0 5 11 (-65224774162260) true = box11968_6_gram20_right := by decide +kernel

private theorem box11968_6_gram21_run : box11968_6_gram20_left.bind (run row11968Orientation.signs 0 0x0) = box11968_6_gram20_left :=
  run_from_zero row11968Orientation.signs 0 box11968_6_gram20_left

private def box11968_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_6_gram20_left 0 0 5 6 (152289968171520) false).map Grid.toRows)
private def box11968_6_gram21_left : Option (Grid 12) := box11968_6_gram21_leftRows.map Grid.ofRows
private theorem box11968_6_gram21_left_eq : splitChild? row11968Orientation.signs box11968_6_gram20_left 0 0 5 6 (152289968171520) false = box11968_6_gram21_left := by decide +kernel

private def box11968_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_6_gram20_left 0 0 5 6 (152289968171520) true).map Grid.toRows)
private def box11968_6_gram21_right : Option (Grid 12) := box11968_6_gram21_rightRows.map Grid.ofRows
private theorem box11968_6_gram21_right_eq : splitChild? row11968Orientation.signs box11968_6_gram20_left 0 0 5 6 (152289968171520) true = box11968_6_gram21_right := by decide +kernel

private def box11968_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_6_gram21_left.bind (run row11968Orientation.signs 2 0x92868265))).map Grid.toRows)
private def box11968_6_gram22_run0 : Option (Grid 12) := box11968_6_gram22_run0Rows.map Grid.ofRows
private theorem box11968_6_gram22_run0_eq : (box11968_6_gram21_left.bind (run row11968Orientation.signs 2 0x92868265)) = box11968_6_gram22_run0 := by decide +kernel

private theorem box11968_6_gram22_run : box11968_6_gram21_left.bind (run row11968Orientation.signs 2 0x92868265) = box11968_6_gram22_run0 :=
  box11968_6_gram22_run0_eq

private def box11968_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_6_gram22_run0 0 0 5 11 (-87373582328522) false).map Grid.toRows)
private def box11968_6_gram22_left : Option (Grid 12) := box11968_6_gram22_leftRows.map Grid.ofRows
private theorem box11968_6_gram22_left_eq : splitChild? row11968Orientation.signs box11968_6_gram22_run0 0 0 5 11 (-87373582328522) false = box11968_6_gram22_left := by decide +kernel

private def box11968_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_6_gram22_run0 0 0 5 11 (-87373582328522) true).map Grid.toRows)
private def box11968_6_gram22_right : Option (Grid 12) := box11968_6_gram22_rightRows.map Grid.ofRows
private theorem box11968_6_gram22_right_eq : splitChild? row11968Orientation.signs box11968_6_gram22_run0 0 0 5 11 (-87373582328522) true = box11968_6_gram22_right := by decide +kernel

private def box11968_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_6_gram22_left.bind (run row11968Orientation.signs 1 0xb065))).map Grid.toRows)
private def box11968_6_gram23_run0 : Option (Grid 12) := box11968_6_gram23_run0Rows.map Grid.ofRows
private theorem box11968_6_gram23_run0_eq : (box11968_6_gram22_left.bind (run row11968Orientation.signs 1 0xb065)) = box11968_6_gram23_run0 := by decide +kernel

private theorem box11968_6_gram23_run : box11968_6_gram22_left.bind (run row11968Orientation.signs 1 0xb065) = box11968_6_gram23_run0 :=
  box11968_6_gram23_run0_eq

def box11968_6_gram23 : Tree 12 := .close 1 0xb065
private theorem box11968_6_gram23_checked : box11968_6_gram23.checkToFrom row11968Orientation.signs (fun _ => false) box11968_6_gram22_left = true :=
  Tree.checkToFrom_close_eq box11968_6_gram23_run (by decide +kernel)

private def box11968_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_6_gram22_right.bind (run row11968Orientation.signs 7 0xa194917297b6a986a7b5a6b576b5))).map Grid.toRows)
private def box11968_6_gram24_run0 : Option (Grid 12) := box11968_6_gram24_run0Rows.map Grid.ofRows
private theorem box11968_6_gram24_run0_eq : (box11968_6_gram22_right.bind (run row11968Orientation.signs 7 0xa194917297b6a986a7b5a6b576b5)) = box11968_6_gram24_run0 := by decide +kernel

private theorem box11968_6_gram24_run : box11968_6_gram22_right.bind (run row11968Orientation.signs 7 0xa194917297b6a986a7b5a6b576b5) = box11968_6_gram24_run0 :=
  box11968_6_gram24_run0_eq

private def box11968_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_6_gram24_run0 0 0 5 6 (140192084881238) false).map Grid.toRows)
private def box11968_6_gram24_left : Option (Grid 12) := box11968_6_gram24_leftRows.map Grid.ofRows
private theorem box11968_6_gram24_left_eq : splitChild? row11968Orientation.signs box11968_6_gram24_run0 0 0 5 6 (140192084881238) false = box11968_6_gram24_left := by decide +kernel

private def box11968_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_6_gram24_run0 0 0 5 6 (140192084881238) true).map Grid.toRows)
private def box11968_6_gram24_right : Option (Grid 12) := box11968_6_gram24_rightRows.map Grid.ofRows
private theorem box11968_6_gram24_right_eq : splitChild? row11968Orientation.signs box11968_6_gram24_run0 0 0 5 6 (140192084881238) true = box11968_6_gram24_right := by decide +kernel

private def box11968_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_6_gram24_left.bind (run row11968Orientation.signs 14 0xa3212130321021a7a194a952a2719586a2869286a285a37582655362))).map Grid.toRows)
private def box11968_6_gram25_run0 : Option (Grid 12) := box11968_6_gram25_run0Rows.map Grid.ofRows
private theorem box11968_6_gram25_run0_eq : (box11968_6_gram24_left.bind (run row11968Orientation.signs 14 0xa3212130321021a7a194a952a2719586a2869286a285a37582655362)) = box11968_6_gram25_run0 := by decide +kernel

private theorem box11968_6_gram25_run : box11968_6_gram24_left.bind (run row11968Orientation.signs 14 0xa3212130321021a7a194a952a2719586a2869286a285a37582655362) = box11968_6_gram25_run0 :=
  box11968_6_gram25_run0_eq

def box11968_6_gram25 : Tree 12 := .close 14 0xa3212130321021a7a194a952a2719586a2869286a285a37582655362
private theorem box11968_6_gram25_checked : box11968_6_gram25.checkToFrom row11968Orientation.signs (fun _ => false) box11968_6_gram24_left = true :=
  Tree.checkToFrom_close_eq box11968_6_gram25_run (by decide +kernel)

private def box11968_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_6_gram24_right.bind (run row11968Orientation.signs 1 0xb065))).map Grid.toRows)
private def box11968_6_gram26_run0 : Option (Grid 12) := box11968_6_gram26_run0Rows.map Grid.ofRows
private theorem box11968_6_gram26_run0_eq : (box11968_6_gram24_right.bind (run row11968Orientation.signs 1 0xb065)) = box11968_6_gram26_run0 := by decide +kernel

private theorem box11968_6_gram26_run : box11968_6_gram24_right.bind (run row11968Orientation.signs 1 0xb065) = box11968_6_gram26_run0 :=
  box11968_6_gram26_run0_eq

def box11968_6_gram26 : Tree 12 := .close 1 0xb065
private theorem box11968_6_gram26_checked : box11968_6_gram26.checkToFrom row11968Orientation.signs (fun _ => false) box11968_6_gram24_right = true :=
  Tree.checkToFrom_close_eq box11968_6_gram26_run (by decide +kernel)

def box11968_6_gram24 : Tree 12 := .split 7 0xa194917297b6a986a7b5a6b576b5 5 6 (140192084881238) box11968_6_gram25 box11968_6_gram26
private theorem box11968_6_gram24_checked : box11968_6_gram24.checkToFrom row11968Orientation.signs (fun _ => false) box11968_6_gram22_right = true :=
  Tree.checkToFrom_split_eq box11968_6_gram24_run box11968_6_gram24_left_eq box11968_6_gram24_right_eq box11968_6_gram25_checked box11968_6_gram26_checked

def box11968_6_gram22 : Tree 12 := .split 2 0x92868265 5 11 (-87373582328522) box11968_6_gram23 box11968_6_gram24
private theorem box11968_6_gram22_checked : box11968_6_gram22.checkToFrom row11968Orientation.signs (fun _ => false) box11968_6_gram21_left = true :=
  Tree.checkToFrom_split_eq box11968_6_gram22_run box11968_6_gram22_left_eq box11968_6_gram22_right_eq box11968_6_gram23_checked box11968_6_gram24_checked

private def box11968_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_6_gram21_right.bind (run row11968Orientation.signs 1 0xb065))).map Grid.toRows)
private def box11968_6_gram27_run0 : Option (Grid 12) := box11968_6_gram27_run0Rows.map Grid.ofRows
private theorem box11968_6_gram27_run0_eq : (box11968_6_gram21_right.bind (run row11968Orientation.signs 1 0xb065)) = box11968_6_gram27_run0 := by decide +kernel

private theorem box11968_6_gram27_run : box11968_6_gram21_right.bind (run row11968Orientation.signs 1 0xb065) = box11968_6_gram27_run0 :=
  box11968_6_gram27_run0_eq

def box11968_6_gram27 : Tree 12 := .close 1 0xb065
private theorem box11968_6_gram27_checked : box11968_6_gram27.checkToFrom row11968Orientation.signs (fun _ => false) box11968_6_gram21_right = true :=
  Tree.checkToFrom_close_eq box11968_6_gram27_run (by decide +kernel)

def box11968_6_gram21 : Tree 12 := .split 0 0x0 5 6 (152289968171520) box11968_6_gram22 box11968_6_gram27
private theorem box11968_6_gram21_checked : box11968_6_gram21.checkToFrom row11968Orientation.signs (fun _ => false) box11968_6_gram20_left = true :=
  Tree.checkToFrom_split_eq box11968_6_gram21_run box11968_6_gram21_left_eq box11968_6_gram21_right_eq box11968_6_gram22_checked box11968_6_gram27_checked

private def box11968_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_6_gram20_right.bind (run row11968Orientation.signs 4 0xa5b7a7b5b5a7a7b5))).map Grid.toRows)
private def box11968_6_gram28_run0 : Option (Grid 12) := box11968_6_gram28_run0Rows.map Grid.ofRows
private theorem box11968_6_gram28_run0_eq : (box11968_6_gram20_right.bind (run row11968Orientation.signs 4 0xa5b7a7b5b5a7a7b5)) = box11968_6_gram28_run0 := by decide +kernel

private theorem box11968_6_gram28_run : box11968_6_gram20_right.bind (run row11968Orientation.signs 4 0xa5b7a7b5b5a7a7b5) = box11968_6_gram28_run0 :=
  box11968_6_gram28_run0_eq

def box11968_6_gram28 : Tree 12 := .close 4 0xa5b7a7b5b5a7a7b5
private theorem box11968_6_gram28_checked : box11968_6_gram28.checkToFrom row11968Orientation.signs (fun _ => false) box11968_6_gram20_right = true :=
  Tree.checkToFrom_close_eq box11968_6_gram28_run (by decide +kernel)

def box11968_6_gram20 : Tree 12 := .split 1 0x5376 5 11 (-65224774162260) box11968_6_gram21 box11968_6_gram28
private theorem box11968_6_gram20_checked : box11968_6_gram20.checkToFrom row11968Orientation.signs (fun _ => false) box11968_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box11968_6_gram20_run box11968_6_gram20_left_eq box11968_6_gram20_right_eq box11968_6_gram21_checked box11968_6_gram28_checked

def box11968_6_gram8 : Tree 12 := .split 0 0x0 5 6 (128094201590957) box11968_6_gram9 box11968_6_gram20
private theorem box11968_6_gram8_checked : box11968_6_gram8.checkToFrom row11968Orientation.signs (fun _ => false) box11968_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box11968_6_gram8_run box11968_6_gram8_left_eq box11968_6_gram8_right_eq box11968_6_gram9_checked box11968_6_gram20_checked

def box11968_6_gram0 : Tree 12 := .split 12 0x21303276b372763232766173b2636592b372976276323270 5 11 (-110385440238541) box11968_6_gram1 box11968_6_gram8
private theorem box11968_6_gram0_checked : box11968_6_gram0.checkToFrom row11968Orientation.signs (fun _ => false) box11968_6_start = true :=
  Tree.checkToFrom_split_eq box11968_6_gram0_run box11968_6_gram0_left_eq box11968_6_gram0_right_eq box11968_6_gram1_checked box11968_6_gram8_checked

def box11968_6 : CoherenceTree 12 := .box box11968_6_gram0

theorem box11968_6_checked : box11968_6.withAngles row11968Pattern row11968Orientation.signs row11968Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11968Pattern) (s := row11968Orientation.signs) (cuts := row11968Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box11968_6_gram0)
    box11968_6_start_eq box11968_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
