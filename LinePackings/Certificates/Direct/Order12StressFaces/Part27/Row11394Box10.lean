module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11394 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11394_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11394Pattern row11394Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box11394_10_start : Option (Grid 12) := box11394_10_startRows.map Grid.ofRows
private theorem box11394_10_start_eq : (some (angleStart row11394Pattern row11394Cuts (207482242207841, 207851678114774))) = box11394_10_start := by decide +kernel

private def box11394_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_10_start.bind (run row11394Orientation.signs 24 0x4031b580b4a951a7b084a17243812130a4b9b4a9a2b640313270a4b9b4a9b276b384a3849384a1848143b372b0724381))).map Grid.toRows)
private def box11394_10_gram0_run0 : Option (Grid 12) := box11394_10_gram0_run0Rows.map Grid.ofRows
private theorem box11394_10_gram0_run0_eq : (box11394_10_start.bind (run row11394Orientation.signs 24 0x4031b580b4a951a7b084a17243812130a4b9b4a9a2b640313270a4b9b4a9b276b384a3849384a1848143b372b0724381)) = box11394_10_gram0_run0 := by decide +kernel

private theorem box11394_10_gram0_run : box11394_10_start.bind (run row11394Orientation.signs 24 0x4031b580b4a951a7b084a17243812130a4b9b4a9a2b640313270a4b9b4a9b276b384a3849384a1848143b372b0724381) = box11394_10_gram0_run0 :=
  box11394_10_gram0_run0_eq

private def box11394_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_10_gram0_run0 0 0 5 11 (-98299299742184) false).map Grid.toRows)
private def box11394_10_gram0_left : Option (Grid 12) := box11394_10_gram0_leftRows.map Grid.ofRows
private theorem box11394_10_gram0_left_eq : splitChild? row11394Orientation.signs box11394_10_gram0_run0 0 0 5 11 (-98299299742184) false = box11394_10_gram0_left := by decide +kernel

private def box11394_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_10_gram0_run0 0 0 5 11 (-98299299742184) true).map Grid.toRows)
private def box11394_10_gram0_right : Option (Grid 12) := box11394_10_gram0_rightRows.map Grid.ofRows
private theorem box11394_10_gram0_right_eq : splitChild? row11394Orientation.signs box11394_10_gram0_run0 0 0 5 11 (-98299299742184) true = box11394_10_gram0_right := by decide +kernel

private def box11394_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_10_gram0_left.bind (run row11394Orientation.signs 6 0x4253a5b853b874b582b5b154))).map Grid.toRows)
private def box11394_10_gram1_run0 : Option (Grid 12) := box11394_10_gram1_run0Rows.map Grid.ofRows
private theorem box11394_10_gram1_run0_eq : (box11394_10_gram0_left.bind (run row11394Orientation.signs 6 0x4253a5b853b874b582b5b154)) = box11394_10_gram1_run0 := by decide +kernel

private theorem box11394_10_gram1_run : box11394_10_gram0_left.bind (run row11394Orientation.signs 6 0x4253a5b853b874b582b5b154) = box11394_10_gram1_run0 :=
  box11394_10_gram1_run0_eq

private def box11394_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_10_gram1_run0 0 0 5 10 (86138669971642) false).map Grid.toRows)
private def box11394_10_gram1_left : Option (Grid 12) := box11394_10_gram1_leftRows.map Grid.ofRows
private theorem box11394_10_gram1_left_eq : splitChild? row11394Orientation.signs box11394_10_gram1_run0 0 0 5 10 (86138669971642) false = box11394_10_gram1_left := by decide +kernel

private def box11394_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_10_gram1_run0 0 0 5 10 (86138669971642) true).map Grid.toRows)
private def box11394_10_gram1_right : Option (Grid 12) := box11394_10_gram1_rightRows.map Grid.ofRows
private theorem box11394_10_gram1_right_eq : splitChild? row11394Orientation.signs box11394_10_gram1_run0 0 0 5 10 (86138669971642) true = box11394_10_gram1_right := by decide +kernel

private theorem box11394_10_gram2_run : box11394_10_gram1_left.bind (run row11394Orientation.signs 0 0x0) = box11394_10_gram1_left :=
  run_from_zero row11394Orientation.signs 0 box11394_10_gram1_left

private def box11394_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_10_gram1_left 0 0 5 11 (-135246090181151) false).map Grid.toRows)
private def box11394_10_gram2_left : Option (Grid 12) := box11394_10_gram2_leftRows.map Grid.ofRows
private theorem box11394_10_gram2_left_eq : splitChild? row11394Orientation.signs box11394_10_gram1_left 0 0 5 11 (-135246090181151) false = box11394_10_gram2_left := by decide +kernel

private def box11394_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_10_gram1_left 0 0 5 11 (-135246090181151) true).map Grid.toRows)
private def box11394_10_gram2_right : Option (Grid 12) := box11394_10_gram2_rightRows.map Grid.ofRows
private theorem box11394_10_gram2_right_eq : splitChild? row11394Orientation.signs box11394_10_gram1_left 0 0 5 11 (-135246090181151) true = box11394_10_gram2_right := by decide +kernel

private def box11394_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_10_gram2_left.bind (run row11394Orientation.signs 16 0x43a2a372a742743232412130432042baa4b932a8a2b6b2a674b5a2b582b5b485))).map Grid.toRows)
private def box11394_10_gram3_run0 : Option (Grid 12) := box11394_10_gram3_run0Rows.map Grid.ofRows
private theorem box11394_10_gram3_run0_eq : (box11394_10_gram2_left.bind (run row11394Orientation.signs 16 0x43a2a372a742743232412130432042baa4b932a8a2b6b2a674b5a2b582b5b485)) = box11394_10_gram3_run0 := by decide +kernel

private theorem box11394_10_gram3_run : box11394_10_gram2_left.bind (run row11394Orientation.signs 16 0x43a2a372a742743232412130432042baa4b932a8a2b6b2a674b5a2b582b5b485) = box11394_10_gram3_run0 :=
  box11394_10_gram3_run0_eq

def box11394_10_gram3 : Tree 12 := .close 16 0x43a2a372a742743232412130432042baa4b932a8a2b6b2a674b5a2b582b5b485
private theorem box11394_10_gram3_checked : box11394_10_gram3.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box11394_10_gram3_run (by decide +kernel)

private def box11394_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_10_gram2_right.bind (run row11394Orientation.signs 1 0x74b5))).map Grid.toRows)
private def box11394_10_gram4_run0 : Option (Grid 12) := box11394_10_gram4_run0Rows.map Grid.ofRows
private theorem box11394_10_gram4_run0_eq : (box11394_10_gram2_right.bind (run row11394Orientation.signs 1 0x74b5)) = box11394_10_gram4_run0 := by decide +kernel

private theorem box11394_10_gram4_run : box11394_10_gram2_right.bind (run row11394Orientation.signs 1 0x74b5) = box11394_10_gram4_run0 :=
  box11394_10_gram4_run0_eq

private def box11394_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_10_gram4_run0 0 0 5 10 (55272194417946) false).map Grid.toRows)
private def box11394_10_gram4_left : Option (Grid 12) := box11394_10_gram4_leftRows.map Grid.ofRows
private theorem box11394_10_gram4_left_eq : splitChild? row11394Orientation.signs box11394_10_gram4_run0 0 0 5 10 (55272194417946) false = box11394_10_gram4_left := by decide +kernel

private def box11394_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_10_gram4_run0 0 0 5 10 (55272194417946) true).map Grid.toRows)
private def box11394_10_gram4_right : Option (Grid 12) := box11394_10_gram4_rightRows.map Grid.ofRows
private theorem box11394_10_gram4_right_eq : splitChild? row11394Orientation.signs box11394_10_gram4_run0 0 0 5 10 (55272194417946) true = box11394_10_gram4_right := by decide +kernel

private theorem box11394_10_gram5_run : box11394_10_gram4_left.bind (run row11394Orientation.signs 0 0x0) = box11394_10_gram4_left :=
  run_from_zero row11394Orientation.signs 0 box11394_10_gram4_left

private def box11394_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_10_gram4_left 0 0 5 11 (-116772694961668) false).map Grid.toRows)
private def box11394_10_gram5_left : Option (Grid 12) := box11394_10_gram5_leftRows.map Grid.ofRows
private theorem box11394_10_gram5_left_eq : splitChild? row11394Orientation.signs box11394_10_gram4_left 0 0 5 11 (-116772694961668) false = box11394_10_gram5_left := by decide +kernel

private def box11394_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_10_gram4_left 0 0 5 11 (-116772694961668) true).map Grid.toRows)
private def box11394_10_gram5_right : Option (Grid 12) := box11394_10_gram5_rightRows.map Grid.ofRows
private theorem box11394_10_gram5_right_eq : splitChild? row11394Orientation.signs box11394_10_gram4_left 0 0 5 11 (-116772694961668) true = box11394_10_gram5_right := by decide +kernel

private def box11394_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_10_gram5_left.bind (run row11394Orientation.signs 32 0x9042903232419041403140212130432092ba32a8a2b6b2a6a29693b542a5b37591a4a25492544253a372a17295ba92baa4b953b853b7a2b692b6b2a6a2b582b5b485))).map Grid.toRows)
private def box11394_10_gram6_run0 : Option (Grid 12) := box11394_10_gram6_run0Rows.map Grid.ofRows
private theorem box11394_10_gram6_run0_eq : (box11394_10_gram5_left.bind (run row11394Orientation.signs 32 0x9042903232419041403140212130432092ba32a8a2b6b2a6a29693b542a5b37591a4a25492544253a372a17295ba92baa4b953b853b7a2b692b6b2a6a2b582b5b485)) = box11394_10_gram6_run0 := by decide +kernel

private def box11394_10_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_10_gram6_run0.bind (run row11394Orientation.signs 1 0x9042))).map Grid.toRows)
private def box11394_10_gram6_run32 : Option (Grid 12) := box11394_10_gram6_run32Rows.map Grid.ofRows
private theorem box11394_10_gram6_run32_eq : (box11394_10_gram6_run0.bind (run row11394Orientation.signs 1 0x9042)) = box11394_10_gram6_run32 := by decide +kernel

private theorem box11394_10_gram6_run : box11394_10_gram5_left.bind (run row11394Orientation.signs 33 0x9042903232419041403140212130432092ba32a8a2b6b2a6a29693b542a5b37591a4a25492544253a372a17295ba92baa4b953b853b7a2b692b6b2a6a2b582b5b485) = box11394_10_gram6_run32 :=
  run_from_eq row11394Orientation.signs 32 1 0x9042903232419041403140212130432092ba32a8a2b6b2a6a29693b542a5b37591a4a25492544253a372a17295ba92baa4b953b853b7a2b692b6b2a6a2b582b5b485 box11394_10_gram6_run0_eq (box11394_10_gram6_run32_eq)

def box11394_10_gram6 : Tree 12 := .close 33 0x9042903232419041403140212130432092ba32a8a2b6b2a6a29693b542a5b37591a4a25492544253a372a17295ba92baa4b953b853b7a2b692b6b2a6a2b582b5b485
private theorem box11394_10_gram6_checked : box11394_10_gram6.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box11394_10_gram6_run (by decide +kernel)

private theorem box11394_10_gram7_run : box11394_10_gram5_right.bind (run row11394Orientation.signs 0 0x0) = box11394_10_gram5_right :=
  run_from_zero row11394Orientation.signs 0 box11394_10_gram5_right

private def box11394_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_10_gram5_right 0 0 5 10 (39838956641098) false).map Grid.toRows)
private def box11394_10_gram7_left : Option (Grid 12) := box11394_10_gram7_leftRows.map Grid.ofRows
private theorem box11394_10_gram7_left_eq : splitChild? row11394Orientation.signs box11394_10_gram5_right 0 0 5 10 (39838956641098) false = box11394_10_gram7_left := by decide +kernel

private def box11394_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_10_gram5_right 0 0 5 10 (39838956641098) true).map Grid.toRows)
private def box11394_10_gram7_right : Option (Grid 12) := box11394_10_gram7_rightRows.map Grid.ofRows
private theorem box11394_10_gram7_right_eq : splitChild? row11394Orientation.signs box11394_10_gram5_right 0 0 5 10 (39838956641098) true = box11394_10_gram7_right := by decide +kernel

private def box11394_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_10_gram7_left.bind (run row11394Orientation.signs 11 0x908598649564645295ba65ba64baa4b964b9b4a9a485))).map Grid.toRows)
private def box11394_10_gram8_run0 : Option (Grid 12) := box11394_10_gram8_run0Rows.map Grid.ofRows
private theorem box11394_10_gram8_run0_eq : (box11394_10_gram7_left.bind (run row11394Orientation.signs 11 0x908598649564645295ba65ba64baa4b964b9b4a9a485)) = box11394_10_gram8_run0 := by decide +kernel

private theorem box11394_10_gram8_run : box11394_10_gram7_left.bind (run row11394Orientation.signs 11 0x908598649564645295ba65ba64baa4b964b9b4a9a485) = box11394_10_gram8_run0 :=
  box11394_10_gram8_run0_eq

def box11394_10_gram8 : Tree 12 := .close 11 0x908598649564645295ba65ba64baa4b964b9b4a9a485
private theorem box11394_10_gram8_checked : box11394_10_gram8.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box11394_10_gram8_run (by decide +kernel)

private def box11394_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_10_gram7_right.bind (run row11394Orientation.signs 21 0x926592546592956292baa2b992a742a7a2b6b29697b574b5925495ba65ba92baa2b692b6b2a6a7b5a2b5))).map Grid.toRows)
private def box11394_10_gram9_run0 : Option (Grid 12) := box11394_10_gram9_run0Rows.map Grid.ofRows
private theorem box11394_10_gram9_run0_eq : (box11394_10_gram7_right.bind (run row11394Orientation.signs 21 0x926592546592956292baa2b992a742a7a2b6b29697b574b5925495ba65ba92baa2b692b6b2a6a7b5a2b5)) = box11394_10_gram9_run0 := by decide +kernel

private theorem box11394_10_gram9_run : box11394_10_gram7_right.bind (run row11394Orientation.signs 21 0x926592546592956292baa2b992a742a7a2b6b29697b574b5925495ba65ba92baa2b692b6b2a6a7b5a2b5) = box11394_10_gram9_run0 :=
  box11394_10_gram9_run0_eq

def box11394_10_gram9 : Tree 12 := .close 21 0x926592546592956292baa2b992a742a7a2b6b29697b574b5925495ba65ba92baa2b692b6b2a6a7b5a2b5
private theorem box11394_10_gram9_checked : box11394_10_gram9.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box11394_10_gram9_run (by decide +kernel)

def box11394_10_gram7 : Tree 12 := .split 0 0x0 5 10 (39838956641098) box11394_10_gram8 box11394_10_gram9
private theorem box11394_10_gram7_checked : box11394_10_gram7.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box11394_10_gram7_run box11394_10_gram7_left_eq box11394_10_gram7_right_eq box11394_10_gram8_checked box11394_10_gram9_checked

def box11394_10_gram5 : Tree 12 := .split 0 0x0 5 11 (-116772694961668) box11394_10_gram6 box11394_10_gram7
private theorem box11394_10_gram5_checked : box11394_10_gram5.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box11394_10_gram5_run box11394_10_gram5_left_eq box11394_10_gram5_right_eq box11394_10_gram6_checked box11394_10_gram7_checked

private def box11394_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_10_gram4_right.bind (run row11394Orientation.signs 32 0x20a6a29660a550a49274a074a254a0437432a032703232414031402121304320321092baa4b9b4a921b850b8a2b6b2a692a697b574b582a542a5b1548143a372b1724031432095ba65baa4b9b4a942a751a7a2b6b2a6a2b5b4a574a5b1a5a475))).map Grid.toRows)
private def box11394_10_gram10_run0 : Option (Grid 12) := box11394_10_gram10_run0Rows.map Grid.ofRows
private theorem box11394_10_gram10_run0_eq : (box11394_10_gram4_right.bind (run row11394Orientation.signs 32 0x20a6a29660a550a49274a074a254a0437432a032703232414031402121304320321092baa4b9b4a921b850b8a2b6b2a692a697b574b582a542a5b1548143a372b1724031432095ba65baa4b9b4a942a751a7a2b6b2a6a2b5b4a574a5b1a5a475)) = box11394_10_gram10_run0 := by decide +kernel

private def box11394_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_10_gram10_run0.bind (run row11394Orientation.signs 16 0x20a6a29660a550a49274a074a254a0437432a032703232414031402121304320))).map Grid.toRows)
private def box11394_10_gram10_run32 : Option (Grid 12) := box11394_10_gram10_run32Rows.map Grid.ofRows
private theorem box11394_10_gram10_run32_eq : (box11394_10_gram10_run0.bind (run row11394Orientation.signs 16 0x20a6a29660a550a49274a074a254a0437432a032703232414031402121304320)) = box11394_10_gram10_run32 := by decide +kernel

private theorem box11394_10_gram10_run : box11394_10_gram4_right.bind (run row11394Orientation.signs 48 0x20a6a29660a550a49274a074a254a0437432a032703232414031402121304320321092baa4b9b4a921b850b8a2b6b2a692a697b574b582a542a5b1548143a372b1724031432095ba65baa4b9b4a942a751a7a2b6b2a6a2b5b4a574a5b1a5a475) = box11394_10_gram10_run32 :=
  run_from_eq row11394Orientation.signs 32 16 0x20a6a29660a550a49274a074a254a0437432a032703232414031402121304320321092baa4b9b4a921b850b8a2b6b2a692a697b574b582a542a5b1548143a372b1724031432095ba65baa4b9b4a942a751a7a2b6b2a6a2b5b4a574a5b1a5a475 box11394_10_gram10_run0_eq (box11394_10_gram10_run32_eq)

def box11394_10_gram10 : Tree 12 := .close 48 0x20a6a29660a550a49274a074a254a0437432a032703232414031402121304320321092baa4b9b4a921b850b8a2b6b2a692a697b574b582a542a5b1548143a372b1724031432095ba65baa4b9b4a942a751a7a2b6b2a6a2b5b4a574a5b1a5a475
private theorem box11394_10_gram10_checked : box11394_10_gram10.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box11394_10_gram10_run (by decide +kernel)

def box11394_10_gram4 : Tree 12 := .split 1 0x74b5 5 10 (55272194417946) box11394_10_gram5 box11394_10_gram10
private theorem box11394_10_gram4_checked : box11394_10_gram4.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box11394_10_gram4_run box11394_10_gram4_left_eq box11394_10_gram4_right_eq box11394_10_gram5_checked box11394_10_gram10_checked

def box11394_10_gram2 : Tree 12 := .split 0 0x0 5 11 (-135246090181151) box11394_10_gram3 box11394_10_gram4
private theorem box11394_10_gram2_checked : box11394_10_gram2.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box11394_10_gram2_run box11394_10_gram2_left_eq box11394_10_gram2_right_eq box11394_10_gram3_checked box11394_10_gram4_checked

private def box11394_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_10_gram1_right.bind (run row11394Orientation.signs 16 0x2041403121304320321042baa4b9b4a921b8a2b6b2a6a2b5b4a582a5b1a5a475))).map Grid.toRows)
private def box11394_10_gram11_run0 : Option (Grid 12) := box11394_10_gram11_run0Rows.map Grid.ofRows
private theorem box11394_10_gram11_run0_eq : (box11394_10_gram1_right.bind (run row11394Orientation.signs 16 0x2041403121304320321042baa4b9b4a921b8a2b6b2a6a2b5b4a582a5b1a5a475)) = box11394_10_gram11_run0 := by decide +kernel

private theorem box11394_10_gram11_run : box11394_10_gram1_right.bind (run row11394Orientation.signs 16 0x2041403121304320321042baa4b9b4a921b8a2b6b2a6a2b5b4a582a5b1a5a475) = box11394_10_gram11_run0 :=
  box11394_10_gram11_run0_eq

def box11394_10_gram11 : Tree 12 := .close 16 0x2041403121304320321042baa4b9b4a921b8a2b6b2a6a2b5b4a582a5b1a5a475
private theorem box11394_10_gram11_checked : box11394_10_gram11.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box11394_10_gram11_run (by decide +kernel)

def box11394_10_gram1 : Tree 12 := .split 6 0x4253a5b853b874b582b5b154 5 10 (86138669971642) box11394_10_gram2 box11394_10_gram11
private theorem box11394_10_gram1_checked : box11394_10_gram1.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box11394_10_gram1_run box11394_10_gram1_left_eq box11394_10_gram1_right_eq box11394_10_gram2_checked box11394_10_gram11_checked

private theorem box11394_10_gram12_run : box11394_10_gram0_right.bind (run row11394Orientation.signs 0 0x0) = box11394_10_gram0_right :=
  run_from_zero row11394Orientation.signs 0 box11394_10_gram0_right

private def box11394_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_10_gram0_right 0 0 5 10 (98115005393903) false).map Grid.toRows)
private def box11394_10_gram12_left : Option (Grid 12) := box11394_10_gram12_leftRows.map Grid.ofRows
private theorem box11394_10_gram12_left_eq : splitChild? row11394Orientation.signs box11394_10_gram0_right 0 0 5 10 (98115005393903) false = box11394_10_gram12_left := by decide +kernel

private def box11394_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_10_gram0_right 0 0 5 10 (98115005393903) true).map Grid.toRows)
private def box11394_10_gram12_right : Option (Grid 12) := box11394_10_gram12_rightRows.map Grid.ofRows
private theorem box11394_10_gram12_right_eq : splitChild? row11394Orientation.signs box11394_10_gram0_right 0 0 5 10 (98115005393903) true = box11394_10_gram12_right := by decide +kernel

private theorem box11394_10_gram13_run : box11394_10_gram12_left.bind (run row11394Orientation.signs 0 0x0) = box11394_10_gram12_left :=
  run_from_zero row11394Orientation.signs 0 box11394_10_gram12_left

private def box11394_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_10_gram12_left 0 0 5 11 (-61352509303217) false).map Grid.toRows)
private def box11394_10_gram13_left : Option (Grid 12) := box11394_10_gram13_leftRows.map Grid.ofRows
private theorem box11394_10_gram13_left_eq : splitChild? row11394Orientation.signs box11394_10_gram12_left 0 0 5 11 (-61352509303217) false = box11394_10_gram13_left := by decide +kernel

private def box11394_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_10_gram12_left 0 0 5 11 (-61352509303217) true).map Grid.toRows)
private def box11394_10_gram13_right : Option (Grid 12) := box11394_10_gram13_rightRows.map Grid.ofRows
private theorem box11394_10_gram13_right_eq : splitChild? row11394Orientation.signs box11394_10_gram12_left 0 0 5 11 (-61352509303217) true = box11394_10_gram13_right := by decide +kernel

private theorem box11394_10_gram14_run : box11394_10_gram13_left.bind (run row11394Orientation.signs 0 0x0) = box11394_10_gram13_left :=
  run_from_zero row11394Orientation.signs 0 box11394_10_gram13_left

private def box11394_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_10_gram13_left 0 0 5 10 (61260362129076) false).map Grid.toRows)
private def box11394_10_gram14_left : Option (Grid 12) := box11394_10_gram14_leftRows.map Grid.ofRows
private theorem box11394_10_gram14_left_eq : splitChild? row11394Orientation.signs box11394_10_gram13_left 0 0 5 10 (61260362129076) false = box11394_10_gram14_left := by decide +kernel

private def box11394_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_10_gram13_left 0 0 5 10 (61260362129076) true).map Grid.toRows)
private def box11394_10_gram14_right : Option (Grid 12) := box11394_10_gram14_rightRows.map Grid.ofRows
private theorem box11394_10_gram14_right_eq : splitChild? row11394Orientation.signs box11394_10_gram13_left 0 0 5 10 (61260362129076) true = box11394_10_gram14_right := by decide +kernel

private theorem box11394_10_gram15_run : box11394_10_gram14_left.bind (run row11394Orientation.signs 0 0x0) = box11394_10_gram14_left :=
  run_from_zero row11394Orientation.signs 0 box11394_10_gram14_left

private def box11394_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_10_gram14_left 0 0 5 11 (-79825904522701) false).map Grid.toRows)
private def box11394_10_gram15_left : Option (Grid 12) := box11394_10_gram15_leftRows.map Grid.ofRows
private theorem box11394_10_gram15_left_eq : splitChild? row11394Orientation.signs box11394_10_gram14_left 0 0 5 11 (-79825904522701) false = box11394_10_gram15_left := by decide +kernel

private def box11394_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_10_gram14_left 0 0 5 11 (-79825904522701) true).map Grid.toRows)
private def box11394_10_gram15_right : Option (Grid 12) := box11394_10_gram15_rightRows.map Grid.ofRows
private theorem box11394_10_gram15_right_eq : splitChild? row11394Orientation.signs box11394_10_gram14_left 0 0 5 11 (-79825904522701) true = box11394_10_gram15_right := by decide +kernel

private theorem box11394_10_gram16_run : box11394_10_gram15_left.bind (run row11394Orientation.signs 0 0x0) = box11394_10_gram15_left :=
  run_from_zero row11394Orientation.signs 0 box11394_10_gram15_left

private def box11394_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_10_gram15_left 0 0 5 10 (42833040496663) false).map Grid.toRows)
private def box11394_10_gram16_left : Option (Grid 12) := box11394_10_gram16_leftRows.map Grid.ofRows
private theorem box11394_10_gram16_left_eq : splitChild? row11394Orientation.signs box11394_10_gram15_left 0 0 5 10 (42833040496663) false = box11394_10_gram16_left := by decide +kernel

private def box11394_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_10_gram15_left 0 0 5 10 (42833040496663) true).map Grid.toRows)
private def box11394_10_gram16_right : Option (Grid 12) := box11394_10_gram16_rightRows.map Grid.ofRows
private theorem box11394_10_gram16_right_eq : splitChild? row11394Orientation.signs box11394_10_gram15_left 0 0 5 10 (42833040496663) true = box11394_10_gram16_right := by decide +kernel

private def box11394_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_10_gram16_left.bind (run row11394Orientation.signs 18 0x908598649564645264baa4b9b49842a774b564b598a586a572a5b495a26595ba65baa7b5))).map Grid.toRows)
private def box11394_10_gram17_run0 : Option (Grid 12) := box11394_10_gram17_run0Rows.map Grid.ofRows
private theorem box11394_10_gram17_run0_eq : (box11394_10_gram16_left.bind (run row11394Orientation.signs 18 0x908598649564645264baa4b9b49842a774b564b598a586a572a5b495a26595ba65baa7b5)) = box11394_10_gram17_run0 := by decide +kernel

private theorem box11394_10_gram17_run : box11394_10_gram16_left.bind (run row11394Orientation.signs 18 0x908598649564645264baa4b9b49842a774b564b598a586a572a5b495a26595ba65baa7b5) = box11394_10_gram17_run0 :=
  box11394_10_gram17_run0_eq

def box11394_10_gram17 : Tree 12 := .close 18 0x908598649564645264baa4b9b49842a774b564b598a586a572a5b495a26595ba65baa7b5
private theorem box11394_10_gram17_checked : box11394_10_gram17.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box11394_10_gram17_run (by decide +kernel)

private def box11394_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_10_gram16_right.bind (run row11394Orientation.signs 24 0x659292a7a29797b6a265769465949254645264ba64a742a7a475647597b574b576a592a5b495a26595ba65baa7b574a5))).map Grid.toRows)
private def box11394_10_gram18_run0 : Option (Grid 12) := box11394_10_gram18_run0Rows.map Grid.ofRows
private theorem box11394_10_gram18_run0_eq : (box11394_10_gram16_right.bind (run row11394Orientation.signs 24 0x659292a7a29797b6a265769465949254645264ba64a742a7a475647597b574b576a592a5b495a26595ba65baa7b574a5)) = box11394_10_gram18_run0 := by decide +kernel

private theorem box11394_10_gram18_run : box11394_10_gram16_right.bind (run row11394Orientation.signs 24 0x659292a7a29797b6a265769465949254645264ba64a742a7a475647597b574b576a592a5b495a26595ba65baa7b574a5) = box11394_10_gram18_run0 :=
  box11394_10_gram18_run0_eq

def box11394_10_gram18 : Tree 12 := .close 24 0x659292a7a29797b6a265769465949254645264ba64a742a7a475647597b574b576a592a5b495a26595ba65baa7b574a5
private theorem box11394_10_gram18_checked : box11394_10_gram18.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box11394_10_gram18_run (by decide +kernel)

def box11394_10_gram16 : Tree 12 := .split 0 0x0 5 10 (42833040496663) box11394_10_gram17 box11394_10_gram18
private theorem box11394_10_gram16_checked : box11394_10_gram16.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_gram15_left = true :=
  Tree.checkToFrom_split_eq box11394_10_gram16_run box11394_10_gram16_left_eq box11394_10_gram16_right_eq box11394_10_gram17_checked box11394_10_gram18_checked

private def box11394_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_10_gram15_right.bind (run row11394Orientation.signs 8 0x9054506290856072708195ba65ba87b5))).map Grid.toRows)
private def box11394_10_gram19_run0 : Option (Grid 12) := box11394_10_gram19_run0Rows.map Grid.ofRows
private theorem box11394_10_gram19_run0_eq : (box11394_10_gram15_right.bind (run row11394Orientation.signs 8 0x9054506290856072708195ba65ba87b5)) = box11394_10_gram19_run0 := by decide +kernel

private theorem box11394_10_gram19_run : box11394_10_gram15_right.bind (run row11394Orientation.signs 8 0x9054506290856072708195ba65ba87b5) = box11394_10_gram19_run0 :=
  box11394_10_gram19_run0_eq

private def box11394_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_10_gram19_run0 0 0 5 10 (42833040496663) false).map Grid.toRows)
private def box11394_10_gram19_left : Option (Grid 12) := box11394_10_gram19_leftRows.map Grid.ofRows
private theorem box11394_10_gram19_left_eq : splitChild? row11394Orientation.signs box11394_10_gram19_run0 0 0 5 10 (42833040496663) false = box11394_10_gram19_left := by decide +kernel

private def box11394_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_10_gram19_run0 0 0 5 10 (42833040496663) true).map Grid.toRows)
private def box11394_10_gram19_right : Option (Grid 12) := box11394_10_gram19_rightRows.map Grid.ofRows
private theorem box11394_10_gram19_right_eq : splitChild? row11394Orientation.signs box11394_10_gram19_run0 0 0 5 10 (42833040496663) true = box11394_10_gram19_right := by decide +kernel

private def box11394_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_10_gram19_left.bind (run row11394Orientation.signs 28 0x98646452985064baa4b950b8b498b09842a798a6a4b574b564b586a572a5b4959085a2659054506295ba65baa4b9609898a6b8a598a586a5))).map Grid.toRows)
private def box11394_10_gram20_run0 : Option (Grid 12) := box11394_10_gram20_run0Rows.map Grid.ofRows
private theorem box11394_10_gram20_run0_eq : (box11394_10_gram19_left.bind (run row11394Orientation.signs 28 0x98646452985064baa4b950b8b498b09842a798a6a4b574b564b586a572a5b4959085a2659054506295ba65baa4b9609898a6b8a598a586a5)) = box11394_10_gram20_run0 := by decide +kernel

private theorem box11394_10_gram20_run : box11394_10_gram19_left.bind (run row11394Orientation.signs 28 0x98646452985064baa4b950b8b498b09842a798a6a4b574b564b586a572a5b4959085a2659054506295ba65baa4b9609898a6b8a598a586a5) = box11394_10_gram20_run0 :=
  box11394_10_gram20_run0_eq

def box11394_10_gram20 : Tree 12 := .close 28 0x98646452985064baa4b950b8b498b09842a798a6a4b574b564b586a572a5b4959085a2659054506295ba65baa4b9609898a6b8a598a586a5
private theorem box11394_10_gram20_checked : box11394_10_gram20.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box11394_10_gram20_run (by decide +kernel)

private def box11394_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_10_gram19_right.bind (run row11394Orientation.signs 25 0xb2a9b296a296928698a586a5b2a582a5a265659495649254645264baa4b942a7a4b574b564b592a5b495a26595ba65baa7b5))).map Grid.toRows)
private def box11394_10_gram21_run0 : Option (Grid 12) := box11394_10_gram21_run0Rows.map Grid.ofRows
private theorem box11394_10_gram21_run0_eq : (box11394_10_gram19_right.bind (run row11394Orientation.signs 25 0xb2a9b296a296928698a586a5b2a582a5a265659495649254645264baa4b942a7a4b574b564b592a5b495a26595ba65baa7b5)) = box11394_10_gram21_run0 := by decide +kernel

private theorem box11394_10_gram21_run : box11394_10_gram19_right.bind (run row11394Orientation.signs 25 0xb2a9b296a296928698a586a5b2a582a5a265659495649254645264baa4b942a7a4b574b564b592a5b495a26595ba65baa7b5) = box11394_10_gram21_run0 :=
  box11394_10_gram21_run0_eq

def box11394_10_gram21 : Tree 12 := .close 25 0xb2a9b296a296928698a586a5b2a582a5a265659495649254645264baa4b942a7a4b574b564b592a5b495a26595ba65baa7b5
private theorem box11394_10_gram21_checked : box11394_10_gram21.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_gram19_right = true :=
  Tree.checkToFrom_close_eq box11394_10_gram21_run (by decide +kernel)

def box11394_10_gram19 : Tree 12 := .split 8 0x9054506290856072708195ba65ba87b5 5 10 (42833040496663) box11394_10_gram20 box11394_10_gram21
private theorem box11394_10_gram19_checked : box11394_10_gram19.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_gram15_right = true :=
  Tree.checkToFrom_split_eq box11394_10_gram19_run box11394_10_gram19_left_eq box11394_10_gram19_right_eq box11394_10_gram20_checked box11394_10_gram21_checked

def box11394_10_gram15 : Tree 12 := .split 0 0x0 5 11 (-79825904522701) box11394_10_gram16 box11394_10_gram19
private theorem box11394_10_gram15_checked : box11394_10_gram15.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box11394_10_gram15_run box11394_10_gram15_left_eq box11394_10_gram15_right_eq box11394_10_gram16_checked box11394_10_gram19_checked

private theorem box11394_10_gram22_run : box11394_10_gram14_right.bind (run row11394Orientation.signs 0 0x0) = box11394_10_gram14_right :=
  run_from_zero row11394Orientation.signs 0 box11394_10_gram14_right

private def box11394_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_10_gram14_right 0 0 5 11 (-79825904522701) false).map Grid.toRows)
private def box11394_10_gram22_left : Option (Grid 12) := box11394_10_gram22_leftRows.map Grid.ofRows
private theorem box11394_10_gram22_left_eq : splitChild? row11394Orientation.signs box11394_10_gram14_right 0 0 5 11 (-79825904522701) false = box11394_10_gram22_left := by decide +kernel

private def box11394_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_10_gram14_right 0 0 5 11 (-79825904522701) true).map Grid.toRows)
private def box11394_10_gram22_right : Option (Grid 12) := box11394_10_gram22_rightRows.map Grid.ofRows
private theorem box11394_10_gram22_right_eq : splitChild? row11394Orientation.signs box11394_10_gram14_right 0 0 5 11 (-79825904522701) true = box11394_10_gram22_right := by decide +kernel

private def box11394_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_10_gram22_left.bind (run row11394Orientation.signs 32 0xb4a942a7a475324140312130432042a774b5324140312130432092bab4a942a7a4754031432042a7a2b6b2a674b53241403121304320b4a942a7a47532414031432042a7a2b6b2a674b5b4a9a2b692b6b2a6a47574b5a2b582b5b4a5))).map Grid.toRows)
private def box11394_10_gram23_run0 : Option (Grid 12) := box11394_10_gram23_run0Rows.map Grid.ofRows
private theorem box11394_10_gram23_run0_eq : (box11394_10_gram22_left.bind (run row11394Orientation.signs 32 0xb4a942a7a475324140312130432042a774b5324140312130432092bab4a942a7a4754031432042a7a2b6b2a674b53241403121304320b4a942a7a47532414031432042a7a2b6b2a674b5b4a9a2b692b6b2a6a47574b5a2b582b5b4a5)) = box11394_10_gram23_run0 := by decide +kernel

private def box11394_10_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_10_gram23_run0.bind (run row11394Orientation.signs 14 0xb4a942a7a475324140312130432042a774b5324140312130432092ba))).map Grid.toRows)
private def box11394_10_gram23_run32 : Option (Grid 12) := box11394_10_gram23_run32Rows.map Grid.ofRows
private theorem box11394_10_gram23_run32_eq : (box11394_10_gram23_run0.bind (run row11394Orientation.signs 14 0xb4a942a7a475324140312130432042a774b5324140312130432092ba)) = box11394_10_gram23_run32 := by decide +kernel

private theorem box11394_10_gram23_run : box11394_10_gram22_left.bind (run row11394Orientation.signs 46 0xb4a942a7a475324140312130432042a774b5324140312130432092bab4a942a7a4754031432042a7a2b6b2a674b53241403121304320b4a942a7a47532414031432042a7a2b6b2a674b5b4a9a2b692b6b2a6a47574b5a2b582b5b4a5) = box11394_10_gram23_run32 :=
  run_from_eq row11394Orientation.signs 32 14 0xb4a942a7a475324140312130432042a774b5324140312130432092bab4a942a7a4754031432042a7a2b6b2a674b53241403121304320b4a942a7a47532414031432042a7a2b6b2a674b5b4a9a2b692b6b2a6a47574b5a2b582b5b4a5 box11394_10_gram23_run0_eq (box11394_10_gram23_run32_eq)

private def box11394_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_10_gram23_run32 0 0 5 10 (79687683761489) false).map Grid.toRows)
private def box11394_10_gram23_left : Option (Grid 12) := box11394_10_gram23_leftRows.map Grid.ofRows
private theorem box11394_10_gram23_left_eq : splitChild? row11394Orientation.signs box11394_10_gram23_run32 0 0 5 10 (79687683761489) false = box11394_10_gram23_left := by decide +kernel

private def box11394_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_10_gram23_run32 0 0 5 10 (79687683761489) true).map Grid.toRows)
private def box11394_10_gram23_right : Option (Grid 12) := box11394_10_gram23_rightRows.map Grid.ofRows
private theorem box11394_10_gram23_right_eq : splitChild? row11394Orientation.signs box11394_10_gram23_run32 0 0 5 10 (79687683761489) true = box11394_10_gram23_right := by decide +kernel

private def box11394_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_10_gram23_left.bind (run row11394Orientation.signs 5 0x72a9a29697b5925495ba))).map Grid.toRows)
private def box11394_10_gram24_run0 : Option (Grid 12) := box11394_10_gram24_run0Rows.map Grid.ofRows
private theorem box11394_10_gram24_run0_eq : (box11394_10_gram23_left.bind (run row11394Orientation.signs 5 0x72a9a29697b5925495ba)) = box11394_10_gram24_run0 := by decide +kernel

private theorem box11394_10_gram24_run : box11394_10_gram23_left.bind (run row11394Orientation.signs 5 0x72a9a29697b5925495ba) = box11394_10_gram24_run0 :=
  box11394_10_gram24_run0_eq

def box11394_10_gram24 : Tree 12 := .close 5 0x72a9a29697b5925495ba
private theorem box11394_10_gram24_checked : box11394_10_gram24.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_gram23_left = true :=
  Tree.checkToFrom_close_eq box11394_10_gram24_run (by decide +kernel)

private def box11394_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_10_gram23_right.bind (run row11394Orientation.signs 24 0x8172873281327132728182713241872121304320321042b821b8b2a6a2b587a582a5b1a5b1548143a172403121304320))).map Grid.toRows)
private def box11394_10_gram25_run0 : Option (Grid 12) := box11394_10_gram25_run0Rows.map Grid.ofRows
private theorem box11394_10_gram25_run0_eq : (box11394_10_gram23_right.bind (run row11394Orientation.signs 24 0x8172873281327132728182713241872121304320321042b821b8b2a6a2b587a582a5b1a5b1548143a172403121304320)) = box11394_10_gram25_run0 := by decide +kernel

private theorem box11394_10_gram25_run : box11394_10_gram23_right.bind (run row11394Orientation.signs 24 0x8172873281327132728182713241872121304320321042b821b8b2a6a2b587a582a5b1a5b1548143a172403121304320) = box11394_10_gram25_run0 :=
  box11394_10_gram25_run0_eq

def box11394_10_gram25 : Tree 12 := .close 24 0x8172873281327132728182713241872121304320321042b821b8b2a6a2b587a582a5b1a5b1548143a172403121304320
private theorem box11394_10_gram25_checked : box11394_10_gram25.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_gram23_right = true :=
  Tree.checkToFrom_close_eq box11394_10_gram25_run (by decide +kernel)

def box11394_10_gram23 : Tree 12 := .split 46 0xb4a942a7a475324140312130432042a774b5324140312130432092bab4a942a7a4754031432042a7a2b6b2a674b53241403121304320b4a942a7a47532414031432042a7a2b6b2a674b5b4a9a2b692b6b2a6a47574b5a2b582b5b4a5 5 10 (79687683761489) box11394_10_gram24 box11394_10_gram25
private theorem box11394_10_gram23_checked : box11394_10_gram23.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_gram22_left = true :=
  Tree.checkToFrom_split_eq box11394_10_gram23_run box11394_10_gram23_left_eq box11394_10_gram23_right_eq box11394_10_gram24_checked box11394_10_gram25_checked

private def box11394_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_10_gram22_right.bind (run row11394Orientation.signs 2 0x74b582b5))).map Grid.toRows)
private def box11394_10_gram26_run0 : Option (Grid 12) := box11394_10_gram26_run0Rows.map Grid.ofRows
private theorem box11394_10_gram26_run0_eq : (box11394_10_gram22_right.bind (run row11394Orientation.signs 2 0x74b582b5)) = box11394_10_gram26_run0 := by decide +kernel

private theorem box11394_10_gram26_run : box11394_10_gram22_right.bind (run row11394Orientation.signs 2 0x74b582b5) = box11394_10_gram26_run0 :=
  box11394_10_gram26_run0_eq

private def box11394_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_10_gram26_run0 0 0 5 10 (79687683761489) false).map Grid.toRows)
private def box11394_10_gram26_left : Option (Grid 12) := box11394_10_gram26_leftRows.map Grid.ofRows
private theorem box11394_10_gram26_left_eq : splitChild? row11394Orientation.signs box11394_10_gram26_run0 0 0 5 10 (79687683761489) false = box11394_10_gram26_left := by decide +kernel

private def box11394_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_10_gram26_run0 0 0 5 10 (79687683761489) true).map Grid.toRows)
private def box11394_10_gram26_right : Option (Grid 12) := box11394_10_gram26_rightRows.map Grid.ofRows
private theorem box11394_10_gram26_right_eq : splitChild? row11394Orientation.signs box11394_10_gram26_run0 0 0 5 10 (79687683761489) true = box11394_10_gram26_right := by decide +kernel

private def box11394_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_10_gram26_left.bind (run row11394Orientation.signs 24 0x72a997b6a29692547692956292ba42b8b296a296b2859285925442b8b27698b597b576a582a5b495a26595ba65bab8a5))).map Grid.toRows)
private def box11394_10_gram27_run0 : Option (Grid 12) := box11394_10_gram27_run0Rows.map Grid.ofRows
private theorem box11394_10_gram27_run0_eq : (box11394_10_gram26_left.bind (run row11394Orientation.signs 24 0x72a997b6a29692547692956292ba42b8b296a296b2859285925442b8b27698b597b576a582a5b495a26595ba65bab8a5)) = box11394_10_gram27_run0 := by decide +kernel

private theorem box11394_10_gram27_run : box11394_10_gram26_left.bind (run row11394Orientation.signs 24 0x72a997b6a29692547692956292ba42b8b296a296b2859285925442b8b27698b597b576a582a5b495a26595ba65bab8a5) = box11394_10_gram27_run0 :=
  box11394_10_gram27_run0_eq

def box11394_10_gram27 : Tree 12 := .close 24 0x72a997b6a29692547692956292ba42b8b296a296b2859285925442b8b27698b597b576a582a5b495a26595ba65bab8a5
private theorem box11394_10_gram27_checked : box11394_10_gram27.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_gram26_left = true :=
  Tree.checkToFrom_close_eq box11394_10_gram27_run (by decide +kernel)

private def box11394_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_10_gram26_right.bind (run row11394Orientation.signs 28 0x928698b59285926582656594986495649254645264baa4b9b4a964a942b8b28686a582a595ba65baa4b9b4a9a2b6b2a6a2b5b8a5b4a5a475))).map Grid.toRows)
private def box11394_10_gram28_run0 : Option (Grid 12) := box11394_10_gram28_run0Rows.map Grid.ofRows
private theorem box11394_10_gram28_run0_eq : (box11394_10_gram26_right.bind (run row11394Orientation.signs 28 0x928698b59285926582656594986495649254645264baa4b9b4a964a942b8b28686a582a595ba65baa4b9b4a9a2b6b2a6a2b5b8a5b4a5a475)) = box11394_10_gram28_run0 := by decide +kernel

private theorem box11394_10_gram28_run : box11394_10_gram26_right.bind (run row11394Orientation.signs 28 0x928698b59285926582656594986495649254645264baa4b9b4a964a942b8b28686a582a595ba65baa4b9b4a9a2b6b2a6a2b5b8a5b4a5a475) = box11394_10_gram28_run0 :=
  box11394_10_gram28_run0_eq

def box11394_10_gram28 : Tree 12 := .close 28 0x928698b59285926582656594986495649254645264baa4b9b4a964a942b8b28686a582a595ba65baa4b9b4a9a2b6b2a6a2b5b8a5b4a5a475
private theorem box11394_10_gram28_checked : box11394_10_gram28.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_gram26_right = true :=
  Tree.checkToFrom_close_eq box11394_10_gram28_run (by decide +kernel)

def box11394_10_gram26 : Tree 12 := .split 2 0x74b582b5 5 10 (79687683761489) box11394_10_gram27 box11394_10_gram28
private theorem box11394_10_gram26_checked : box11394_10_gram26.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_gram22_right = true :=
  Tree.checkToFrom_split_eq box11394_10_gram26_run box11394_10_gram26_left_eq box11394_10_gram26_right_eq box11394_10_gram27_checked box11394_10_gram28_checked

def box11394_10_gram22 : Tree 12 := .split 0 0x0 5 11 (-79825904522701) box11394_10_gram23 box11394_10_gram26
private theorem box11394_10_gram22_checked : box11394_10_gram22.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box11394_10_gram22_run box11394_10_gram22_left_eq box11394_10_gram22_right_eq box11394_10_gram23_checked box11394_10_gram26_checked

def box11394_10_gram14 : Tree 12 := .split 0 0x0 5 10 (61260362129076) box11394_10_gram15 box11394_10_gram22
private theorem box11394_10_gram14_checked : box11394_10_gram14.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_gram13_left = true :=
  Tree.checkToFrom_split_eq box11394_10_gram14_run box11394_10_gram14_left_eq box11394_10_gram14_right_eq box11394_10_gram15_checked box11394_10_gram22_checked

private theorem box11394_10_gram29_run : box11394_10_gram13_right.bind (run row11394Orientation.signs 0 0x0) = box11394_10_gram13_right :=
  run_from_zero row11394Orientation.signs 0 box11394_10_gram13_right

private def box11394_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_10_gram13_right 0 0 5 10 (61260362129076) false).map Grid.toRows)
private def box11394_10_gram29_left : Option (Grid 12) := box11394_10_gram29_leftRows.map Grid.ofRows
private theorem box11394_10_gram29_left_eq : splitChild? row11394Orientation.signs box11394_10_gram13_right 0 0 5 10 (61260362129076) false = box11394_10_gram29_left := by decide +kernel

private def box11394_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_10_gram13_right 0 0 5 10 (61260362129076) true).map Grid.toRows)
private def box11394_10_gram29_right : Option (Grid 12) := box11394_10_gram29_rightRows.map Grid.ofRows
private theorem box11394_10_gram29_right_eq : splitChild? row11394Orientation.signs box11394_10_gram13_right 0 0 5 10 (61260362129076) true = box11394_10_gram29_right := by decide +kernel

private def box11394_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_10_gram29_left.bind (run row11394Orientation.signs 9 0xb276506276a56072708195ba65ba87a582a5))).map Grid.toRows)
private def box11394_10_gram30_run0 : Option (Grid 12) := box11394_10_gram30_run0Rows.map Grid.ofRows
private theorem box11394_10_gram30_run0_eq : (box11394_10_gram29_left.bind (run row11394Orientation.signs 9 0xb276506276a56072708195ba65ba87a582a5)) = box11394_10_gram30_run0 := by decide +kernel

private theorem box11394_10_gram30_run : box11394_10_gram29_left.bind (run row11394Orientation.signs 9 0xb276506276a56072708195ba65ba87a582a5) = box11394_10_gram30_run0 :=
  box11394_10_gram30_run0_eq

private def box11394_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_10_gram30_run0 0 0 5 11 (-42879114083734) false).map Grid.toRows)
private def box11394_10_gram30_left : Option (Grid 12) := box11394_10_gram30_leftRows.map Grid.ofRows
private theorem box11394_10_gram30_left_eq : splitChild? row11394Orientation.signs box11394_10_gram30_run0 0 0 5 11 (-42879114083734) false = box11394_10_gram30_left := by decide +kernel

private def box11394_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_10_gram30_run0 0 0 5 11 (-42879114083734) true).map Grid.toRows)
private def box11394_10_gram30_right : Option (Grid 12) := box11394_10_gram30_rightRows.map Grid.ofRows
private theorem box11394_10_gram30_right_eq : splitChild? row11394Orientation.signs box11394_10_gram30_run0 0 0 5 11 (-42879114083734) true = box11394_10_gram30_right := by decide +kernel

private def box11394_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_10_gram30_left.bind (run row11394Orientation.signs 32 0x905450626098a2769580985076b997b59054506295806098905450629850609890549580985090549580905495809054958090545062609898b586a59085905495ba65ba))).map Grid.toRows)
private def box11394_10_gram31_run0 : Option (Grid 12) := box11394_10_gram31_run0Rows.map Grid.ofRows
private theorem box11394_10_gram31_run0_eq : (box11394_10_gram30_left.bind (run row11394Orientation.signs 32 0x905450626098a2769580985076b997b59054506295806098905450629850609890549580985090549580905495809054958090545062609898b586a59085905495ba65ba)) = box11394_10_gram31_run0 := by decide +kernel

private def box11394_10_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_10_gram31_run0.bind (run row11394Orientation.signs 2 0x90545062))).map Grid.toRows)
private def box11394_10_gram31_run32 : Option (Grid 12) := box11394_10_gram31_run32Rows.map Grid.ofRows
private theorem box11394_10_gram31_run32_eq : (box11394_10_gram31_run0.bind (run row11394Orientation.signs 2 0x90545062)) = box11394_10_gram31_run32 := by decide +kernel

private theorem box11394_10_gram31_run : box11394_10_gram30_left.bind (run row11394Orientation.signs 34 0x905450626098a2769580985076b997b59054506295806098905450629850609890549580985090549580905495809054958090545062609898b586a59085905495ba65ba) = box11394_10_gram31_run32 :=
  run_from_eq row11394Orientation.signs 32 2 0x905450626098a2769580985076b997b59054506295806098905450629850609890549580985090549580905495809054958090545062609898b586a59085905495ba65ba box11394_10_gram31_run0_eq (box11394_10_gram31_run32_eq)

private def box11394_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_10_gram31_run32 0 0 5 10 (42833040496663) false).map Grid.toRows)
private def box11394_10_gram31_left : Option (Grid 12) := box11394_10_gram31_leftRows.map Grid.ofRows
private theorem box11394_10_gram31_left_eq : splitChild? row11394Orientation.signs box11394_10_gram31_run32 0 0 5 10 (42833040496663) false = box11394_10_gram31_left := by decide +kernel

private def box11394_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_10_gram31_run32 0 0 5 10 (42833040496663) true).map Grid.toRows)
private def box11394_10_gram31_right : Option (Grid 12) := box11394_10_gram31_rightRows.map Grid.ofRows
private theorem box11394_10_gram31_right_eq : splitChild? row11394Orientation.signs box11394_10_gram31_run32 0 0 5 10 (42833040496663) true = box11394_10_gram31_right := by decide +kernel

private def box11394_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_10_gram31_left.bind (run row11394Orientation.signs 16 0x9864645298ba86ba65ba64ba42baa4b964b9b498a2b698a6a4b5b8a586a5b2a5))).map Grid.toRows)
private def box11394_10_gram32_run0 : Option (Grid 12) := box11394_10_gram32_run0Rows.map Grid.ofRows
private theorem box11394_10_gram32_run0_eq : (box11394_10_gram31_left.bind (run row11394Orientation.signs 16 0x9864645298ba86ba65ba64ba42baa4b964b9b498a2b698a6a4b5b8a586a5b2a5)) = box11394_10_gram32_run0 := by decide +kernel

private theorem box11394_10_gram32_run : box11394_10_gram31_left.bind (run row11394Orientation.signs 16 0x9864645298ba86ba65ba64ba42baa4b964b9b498a2b698a6a4b5b8a586a5b2a5) = box11394_10_gram32_run0 :=
  box11394_10_gram32_run0_eq

def box11394_10_gram32 : Tree 12 := .close 16 0x9864645298ba86ba65ba64ba42baa4b964b9b498a2b698a6a4b5b8a586a5b2a5
private theorem box11394_10_gram32_checked : box11394_10_gram32.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_gram31_left = true :=
  Tree.checkToFrom_close_eq box11394_10_gram32_run (by decide +kernel)

private def box11394_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_10_gram31_right.bind (run row11394Orientation.signs 32 0x9684986486926452985064ba92baa4b942a7b2a6a2969286a4b574b586a582a5b495a2659254905450626452985095ba65baa4b942b86098b27692a582a5b49595809850))).map Grid.toRows)
private def box11394_10_gram33_run0 : Option (Grid 12) := box11394_10_gram33_run0Rows.map Grid.ofRows
private theorem box11394_10_gram33_run0_eq : (box11394_10_gram31_right.bind (run row11394Orientation.signs 32 0x9684986486926452985064ba92baa4b942a7b2a6a2969286a4b574b586a582a5b495a2659254905450626452985095ba65baa4b942b86098b27692a582a5b49595809850)) = box11394_10_gram33_run0 := by decide +kernel

private def box11394_10_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_10_gram33_run0.bind (run row11394Orientation.signs 2 0x96849864))).map Grid.toRows)
private def box11394_10_gram33_run32 : Option (Grid 12) := box11394_10_gram33_run32Rows.map Grid.ofRows
private theorem box11394_10_gram33_run32_eq : (box11394_10_gram33_run0.bind (run row11394Orientation.signs 2 0x96849864)) = box11394_10_gram33_run32 := by decide +kernel

private theorem box11394_10_gram33_run : box11394_10_gram31_right.bind (run row11394Orientation.signs 34 0x9684986486926452985064ba92baa4b942a7b2a6a2969286a4b574b586a582a5b495a2659254905450626452985095ba65baa4b942b86098b27692a582a5b49595809850) = box11394_10_gram33_run32 :=
  run_from_eq row11394Orientation.signs 32 2 0x9684986486926452985064ba92baa4b942a7b2a6a2969286a4b574b586a582a5b495a2659254905450626452985095ba65baa4b942b86098b27692a582a5b49595809850 box11394_10_gram33_run0_eq (box11394_10_gram33_run32_eq)

def box11394_10_gram33 : Tree 12 := .close 34 0x9684986486926452985064ba92baa4b942a7b2a6a2969286a4b574b586a582a5b495a2659254905450626452985095ba65baa4b942b86098b27692a582a5b49595809850
private theorem box11394_10_gram33_checked : box11394_10_gram33.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_gram31_right = true :=
  Tree.checkToFrom_close_eq box11394_10_gram33_run (by decide +kernel)

def box11394_10_gram31 : Tree 12 := .split 34 0x905450626098a2769580985076b997b59054506295806098905450629850609890549580985090549580905495809054958090545062609898b586a59085905495ba65ba 5 10 (42833040496663) box11394_10_gram32 box11394_10_gram33
private theorem box11394_10_gram31_checked : box11394_10_gram31.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_gram30_left = true :=
  Tree.checkToFrom_split_eq box11394_10_gram31_run box11394_10_gram31_left_eq box11394_10_gram31_right_eq box11394_10_gram32_checked box11394_10_gram33_checked

private def box11394_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_10_gram30_right.bind (run row11394Orientation.signs 25 0x7692976292ba76b972969286b276a27698b5a7b597b586a59285925476ba95ba42b8a5b795b7a7b582b5b8a5b2a5b49595b4))).map Grid.toRows)
private def box11394_10_gram34_run0 : Option (Grid 12) := box11394_10_gram34_run0Rows.map Grid.ofRows
private theorem box11394_10_gram34_run0_eq : (box11394_10_gram30_right.bind (run row11394Orientation.signs 25 0x7692976292ba76b972969286b276a27698b5a7b597b586a59285925476ba95ba42b8a5b795b7a7b582b5b8a5b2a5b49595b4)) = box11394_10_gram34_run0 := by decide +kernel

private theorem box11394_10_gram34_run : box11394_10_gram30_right.bind (run row11394Orientation.signs 25 0x7692976292ba76b972969286b276a27698b5a7b597b586a59285925476ba95ba42b8a5b795b7a7b582b5b8a5b2a5b49595b4) = box11394_10_gram34_run0 :=
  box11394_10_gram34_run0_eq

def box11394_10_gram34 : Tree 12 := .close 25 0x7692976292ba76b972969286b276a27698b5a7b597b586a59285925476ba95ba42b8a5b795b7a7b582b5b8a5b2a5b49595b4
private theorem box11394_10_gram34_checked : box11394_10_gram34.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_gram30_right = true :=
  Tree.checkToFrom_close_eq box11394_10_gram34_run (by decide +kernel)

def box11394_10_gram30 : Tree 12 := .split 9 0xb276506276a56072708195ba65ba87a582a5 5 11 (-42879114083734) box11394_10_gram31 box11394_10_gram34
private theorem box11394_10_gram30_checked : box11394_10_gram30.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_gram29_left = true :=
  Tree.checkToFrom_split_eq box11394_10_gram30_run box11394_10_gram30_left_eq box11394_10_gram30_right_eq box11394_10_gram31_checked box11394_10_gram34_checked

private def box11394_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_10_gram29_right.bind (run row11394Orientation.signs 2 0x425353a7))).map Grid.toRows)
private def box11394_10_gram35_run0 : Option (Grid 12) := box11394_10_gram35_run0Rows.map Grid.ofRows
private theorem box11394_10_gram35_run0_eq : (box11394_10_gram29_right.bind (run row11394Orientation.signs 2 0x425353a7)) = box11394_10_gram35_run0 := by decide +kernel

private theorem box11394_10_gram35_run : box11394_10_gram29_right.bind (run row11394Orientation.signs 2 0x425353a7) = box11394_10_gram35_run0 :=
  box11394_10_gram35_run0_eq

private def box11394_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_10_gram35_run0 0 0 5 11 (-42879114083734) false).map Grid.toRows)
private def box11394_10_gram35_left : Option (Grid 12) := box11394_10_gram35_leftRows.map Grid.ofRows
private theorem box11394_10_gram35_left_eq : splitChild? row11394Orientation.signs box11394_10_gram35_run0 0 0 5 11 (-42879114083734) false = box11394_10_gram35_left := by decide +kernel

private def box11394_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_10_gram35_run0 0 0 5 11 (-42879114083734) true).map Grid.toRows)
private def box11394_10_gram35_right : Option (Grid 12) := box11394_10_gram35_rightRows.map Grid.ofRows
private theorem box11394_10_gram35_right_eq : splitChild? row11394Orientation.signs box11394_10_gram35_run0 0 0 5 11 (-42879114083734) true = box11394_10_gram35_right := by decide +kernel

private def box11394_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_10_gram35_left.bind (run row11394Orientation.signs 3 0x8750708187b5))).map Grid.toRows)
private def box11394_10_gram36_run0 : Option (Grid 12) := box11394_10_gram36_run0Rows.map Grid.ofRows
private theorem box11394_10_gram36_run0_eq : (box11394_10_gram35_left.bind (run row11394Orientation.signs 3 0x8750708187b5)) = box11394_10_gram36_run0 := by decide +kernel

private theorem box11394_10_gram36_run : box11394_10_gram35_left.bind (run row11394Orientation.signs 3 0x8750708187b5) = box11394_10_gram36_run0 :=
  box11394_10_gram36_run0_eq

private def box11394_10_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_10_gram36_run0 0 0 5 10 (79687683761489) false).map Grid.toRows)
private def box11394_10_gram36_left : Option (Grid 12) := box11394_10_gram36_leftRows.map Grid.ofRows
private theorem box11394_10_gram36_left_eq : splitChild? row11394Orientation.signs box11394_10_gram36_run0 0 0 5 10 (79687683761489) false = box11394_10_gram36_left := by decide +kernel

private def box11394_10_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_10_gram36_run0 0 0 5 10 (79687683761489) true).map Grid.toRows)
private def box11394_10_gram36_right : Option (Grid 12) := box11394_10_gram36_rightRows.map Grid.ofRows
private theorem box11394_10_gram36_right_eq : splitChild? row11394Orientation.signs box11394_10_gram36_run0 0 0 5 10 (79687683761489) true = box11394_10_gram36_right := by decide +kernel

private def box11394_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_10_gram36_left.bind (run row11394Orientation.signs 27 0x70657694976476926592645264ba92ba42b8b2a6a296928698b597b576b5a4b574b564b586a592a582a5b495a265925495ba65bab8a5))).map Grid.toRows)
private def box11394_10_gram37_run0 : Option (Grid 12) := box11394_10_gram37_run0Rows.map Grid.ofRows
private theorem box11394_10_gram37_run0_eq : (box11394_10_gram36_left.bind (run row11394Orientation.signs 27 0x70657694976476926592645264ba92ba42b8b2a6a296928698b597b576b5a4b574b564b586a592a582a5b495a265925495ba65bab8a5)) = box11394_10_gram37_run0 := by decide +kernel

private theorem box11394_10_gram37_run : box11394_10_gram36_left.bind (run row11394Orientation.signs 27 0x70657694976476926592645264ba92ba42b8b2a6a296928698b597b576b5a4b574b564b586a592a582a5b495a265925495ba65bab8a5) = box11394_10_gram37_run0 :=
  box11394_10_gram37_run0_eq

def box11394_10_gram37 : Tree 12 := .close 27 0x70657694976476926592645264ba92ba42b8b2a6a296928698b597b576b5a4b574b564b586a592a582a5b495a265925495ba65bab8a5
private theorem box11394_10_gram37_checked : box11394_10_gram37.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_gram36_left = true :=
  Tree.checkToFrom_close_eq box11394_10_gram37_run (by decide +kernel)

private def box11394_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_10_gram36_right.bind (run row11394Orientation.signs 21 0xb2a9b296a29692869285925482712130321042b82187b27698b576b586a582a5b495a26595ba65bab8a5))).map Grid.toRows)
private def box11394_10_gram38_run0 : Option (Grid 12) := box11394_10_gram38_run0Rows.map Grid.ofRows
private theorem box11394_10_gram38_run0_eq : (box11394_10_gram36_right.bind (run row11394Orientation.signs 21 0xb2a9b296a29692869285925482712130321042b82187b27698b576b586a582a5b495a26595ba65bab8a5)) = box11394_10_gram38_run0 := by decide +kernel

private theorem box11394_10_gram38_run : box11394_10_gram36_right.bind (run row11394Orientation.signs 21 0xb2a9b296a29692869285925482712130321042b82187b27698b576b586a582a5b495a26595ba65bab8a5) = box11394_10_gram38_run0 :=
  box11394_10_gram38_run0_eq

def box11394_10_gram38 : Tree 12 := .close 21 0xb2a9b296a29692869285925482712130321042b82187b27698b576b586a582a5b495a26595ba65bab8a5
private theorem box11394_10_gram38_checked : box11394_10_gram38.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_gram36_right = true :=
  Tree.checkToFrom_close_eq box11394_10_gram38_run (by decide +kernel)

def box11394_10_gram36 : Tree 12 := .split 3 0x8750708187b5 5 10 (79687683761489) box11394_10_gram37 box11394_10_gram38
private theorem box11394_10_gram36_checked : box11394_10_gram36.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_gram35_left = true :=
  Tree.checkToFrom_split_eq box11394_10_gram36_run box11394_10_gram36_left_eq box11394_10_gram36_right_eq box11394_10_gram37_checked box11394_10_gram38_checked

private def box11394_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_10_gram35_right.bind (run row11394Orientation.signs 25 0xb17551a7a1728271213032708750a2b6b276708581435062438197b576b59254817342536072708195ba65ba53b787b5b275))).map Grid.toRows)
private def box11394_10_gram39_run0 : Option (Grid 12) := box11394_10_gram39_run0Rows.map Grid.ofRows
private theorem box11394_10_gram39_run0_eq : (box11394_10_gram35_right.bind (run row11394Orientation.signs 25 0xb17551a7a1728271213032708750a2b6b276708581435062438197b576b59254817342536072708195ba65ba53b787b5b275)) = box11394_10_gram39_run0 := by decide +kernel

private theorem box11394_10_gram39_run : box11394_10_gram35_right.bind (run row11394Orientation.signs 25 0xb17551a7a1728271213032708750a2b6b276708581435062438197b576b59254817342536072708195ba65ba53b787b5b275) = box11394_10_gram39_run0 :=
  box11394_10_gram39_run0_eq

private def box11394_10_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_10_gram39_run0 0 0 5 10 (79687683761489) false).map Grid.toRows)
private def box11394_10_gram39_left : Option (Grid 12) := box11394_10_gram39_leftRows.map Grid.ofRows
private theorem box11394_10_gram39_left_eq : splitChild? row11394Orientation.signs box11394_10_gram39_run0 0 0 5 10 (79687683761489) false = box11394_10_gram39_left := by decide +kernel

private def box11394_10_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_10_gram39_run0 0 0 5 10 (79687683761489) true).map Grid.toRows)
private def box11394_10_gram39_right : Option (Grid 12) := box11394_10_gram39_rightRows.map Grid.ofRows
private theorem box11394_10_gram39_right_eq : splitChild? row11394Orientation.signs box11394_10_gram39_run0 0 0 5 10 (79687683761489) true = box11394_10_gram39_right := by decide +kernel

private def box11394_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_10_gram39_left.bind (run row11394Orientation.signs 12 0x7296927697b576b59254769295ba65ba92baa2b692a6b2a5))).map Grid.toRows)
private def box11394_10_gram40_run0 : Option (Grid 12) := box11394_10_gram40_run0Rows.map Grid.ofRows
private theorem box11394_10_gram40_run0_eq : (box11394_10_gram39_left.bind (run row11394Orientation.signs 12 0x7296927697b576b59254769295ba65ba92baa2b692a6b2a5)) = box11394_10_gram40_run0 := by decide +kernel

private theorem box11394_10_gram40_run : box11394_10_gram39_left.bind (run row11394Orientation.signs 12 0x7296927697b576b59254769295ba65ba92baa2b692a6b2a5) = box11394_10_gram40_run0 :=
  box11394_10_gram40_run0_eq

def box11394_10_gram40 : Tree 12 := .close 12 0x7296927697b576b59254769295ba65ba92baa2b692a6b2a5
private theorem box11394_10_gram40_checked : box11394_10_gram40.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_gram39_left = true :=
  Tree.checkToFrom_close_eq box11394_10_gram40_run (by decide +kernel)

private def box11394_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_10_gram39_right.bind (run row11394Orientation.signs 16 0x7165769261527281827187212130321065ba92ba21b851a7b8a592a582a5b1a5))).map Grid.toRows)
private def box11394_10_gram41_run0 : Option (Grid 12) := box11394_10_gram41_run0Rows.map Grid.ofRows
private theorem box11394_10_gram41_run0_eq : (box11394_10_gram39_right.bind (run row11394Orientation.signs 16 0x7165769261527281827187212130321065ba92ba21b851a7b8a592a582a5b1a5)) = box11394_10_gram41_run0 := by decide +kernel

private theorem box11394_10_gram41_run : box11394_10_gram39_right.bind (run row11394Orientation.signs 16 0x7165769261527281827187212130321065ba92ba21b851a7b8a592a582a5b1a5) = box11394_10_gram41_run0 :=
  box11394_10_gram41_run0_eq

def box11394_10_gram41 : Tree 12 := .close 16 0x7165769261527281827187212130321065ba92ba21b851a7b8a592a582a5b1a5
private theorem box11394_10_gram41_checked : box11394_10_gram41.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_gram39_right = true :=
  Tree.checkToFrom_close_eq box11394_10_gram41_run (by decide +kernel)

def box11394_10_gram39 : Tree 12 := .split 25 0xb17551a7a1728271213032708750a2b6b276708581435062438197b576b59254817342536072708195ba65ba53b787b5b275 5 10 (79687683761489) box11394_10_gram40 box11394_10_gram41
private theorem box11394_10_gram39_checked : box11394_10_gram39.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_gram35_right = true :=
  Tree.checkToFrom_split_eq box11394_10_gram39_run box11394_10_gram39_left_eq box11394_10_gram39_right_eq box11394_10_gram40_checked box11394_10_gram41_checked

def box11394_10_gram35 : Tree 12 := .split 2 0x425353a7 5 11 (-42879114083734) box11394_10_gram36 box11394_10_gram39
private theorem box11394_10_gram35_checked : box11394_10_gram35.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_gram29_right = true :=
  Tree.checkToFrom_split_eq box11394_10_gram35_run box11394_10_gram35_left_eq box11394_10_gram35_right_eq box11394_10_gram36_checked box11394_10_gram39_checked

def box11394_10_gram29 : Tree 12 := .split 0 0x0 5 10 (61260362129076) box11394_10_gram30 box11394_10_gram35
private theorem box11394_10_gram29_checked : box11394_10_gram29.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_gram13_right = true :=
  Tree.checkToFrom_split_eq box11394_10_gram29_run box11394_10_gram29_left_eq box11394_10_gram29_right_eq box11394_10_gram30_checked box11394_10_gram35_checked

def box11394_10_gram13 : Tree 12 := .split 0 0x0 5 11 (-61352509303217) box11394_10_gram14 box11394_10_gram29
private theorem box11394_10_gram13_checked : box11394_10_gram13.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_gram12_left = true :=
  Tree.checkToFrom_split_eq box11394_10_gram13_run box11394_10_gram13_left_eq box11394_10_gram13_right_eq box11394_10_gram14_checked box11394_10_gram29_checked

private def box11394_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_10_gram12_right.bind (run row11394Orientation.signs 3 0x875353a853a7))).map Grid.toRows)
private def box11394_10_gram42_run0 : Option (Grid 12) := box11394_10_gram42_run0Rows.map Grid.ofRows
private theorem box11394_10_gram42_run0_eq : (box11394_10_gram12_right.bind (run row11394Orientation.signs 3 0x875353a853a7)) = box11394_10_gram42_run0 := by decide +kernel

private theorem box11394_10_gram42_run : box11394_10_gram12_right.bind (run row11394Orientation.signs 3 0x875353a853a7) = box11394_10_gram42_run0 :=
  box11394_10_gram42_run0_eq

private def box11394_10_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_10_gram42_run0 0 0 5 11 (-61352509303217) false).map Grid.toRows)
private def box11394_10_gram42_left : Option (Grid 12) := box11394_10_gram42_leftRows.map Grid.ofRows
private theorem box11394_10_gram42_left_eq : splitChild? row11394Orientation.signs box11394_10_gram42_run0 0 0 5 11 (-61352509303217) false = box11394_10_gram42_left := by decide +kernel

private def box11394_10_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_10_gram42_run0 0 0 5 11 (-61352509303217) true).map Grid.toRows)
private def box11394_10_gram42_right : Option (Grid 12) := box11394_10_gram42_rightRows.map Grid.ofRows
private theorem box11394_10_gram42_right_eq : splitChild? row11394Orientation.signs box11394_10_gram42_run0 0 0 5 11 (-61352509303217) true = box11394_10_gram42_right := by decide +kernel

private def box11394_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_10_gram42_left.bind (run row11394Orientation.signs 17 0xb2a6a28582b4b254b45242bab4a9a2b6b2a6a4b9b4a9a2b6b2a6a4b5a2b582b5b4a5))).map Grid.toRows)
private def box11394_10_gram43_run0 : Option (Grid 12) := box11394_10_gram43_run0Rows.map Grid.ofRows
private theorem box11394_10_gram43_run0_eq : (box11394_10_gram42_left.bind (run row11394Orientation.signs 17 0xb2a6a28582b4b254b45242bab4a9a2b6b2a6a4b9b4a9a2b6b2a6a4b5a2b582b5b4a5)) = box11394_10_gram43_run0 := by decide +kernel

private theorem box11394_10_gram43_run : box11394_10_gram42_left.bind (run row11394Orientation.signs 17 0xb2a6a28582b4b254b45242bab4a9a2b6b2a6a4b9b4a9a2b6b2a6a4b5a2b582b5b4a5) = box11394_10_gram43_run0 :=
  box11394_10_gram43_run0_eq

def box11394_10_gram43 : Tree 12 := .close 17 0xb2a6a28582b4b254b45242bab4a9a2b6b2a6a4b9b4a9a2b6b2a6a4b5a2b582b5b4a5
private theorem box11394_10_gram43_checked : box11394_10_gram43.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_gram42_left = true :=
  Tree.checkToFrom_close_eq box11394_10_gram43_run (by decide +kernel)

private def box11394_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_10_gram42_right.bind (run row11394Orientation.signs 1 0x87b5))).map Grid.toRows)
private def box11394_10_gram44_run0 : Option (Grid 12) := box11394_10_gram44_run0Rows.map Grid.ofRows
private theorem box11394_10_gram44_run0_eq : (box11394_10_gram42_right.bind (run row11394Orientation.signs 1 0x87b5)) = box11394_10_gram44_run0 := by decide +kernel

private theorem box11394_10_gram44_run : box11394_10_gram42_right.bind (run row11394Orientation.signs 1 0x87b5) = box11394_10_gram44_run0 :=
  box11394_10_gram44_run0_eq

private def box11394_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_10_gram44_run0 0 0 5 10 (134827406411646) false).map Grid.toRows)
private def box11394_10_gram44_left : Option (Grid 12) := box11394_10_gram44_leftRows.map Grid.ofRows
private theorem box11394_10_gram44_left_eq : splitChild? row11394Orientation.signs box11394_10_gram44_run0 0 0 5 10 (134827406411646) false = box11394_10_gram44_left := by decide +kernel

private def box11394_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_10_gram44_run0 0 0 5 10 (134827406411646) true).map Grid.toRows)
private def box11394_10_gram44_right : Option (Grid 12) := box11394_10_gram44_rightRows.map Grid.ofRows
private theorem box11394_10_gram44_right_eq : splitChild? row11394Orientation.signs box11394_10_gram44_run0 0 0 5 10 (134827406411646) true = box11394_10_gram44_right := by decide +kernel

private def box11394_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_10_gram44_left.bind (run row11394Orientation.signs 7 0x51a73270814343817081817282a5))).map Grid.toRows)
private def box11394_10_gram45_run0 : Option (Grid 12) := box11394_10_gram45_run0Rows.map Grid.ofRows
private theorem box11394_10_gram45_run0_eq : (box11394_10_gram44_left.bind (run row11394Orientation.signs 7 0x51a73270814343817081817282a5)) = box11394_10_gram45_run0 := by decide +kernel

private theorem box11394_10_gram45_run : box11394_10_gram44_left.bind (run row11394Orientation.signs 7 0x51a73270814343817081817282a5) = box11394_10_gram45_run0 :=
  box11394_10_gram45_run0_eq

private def box11394_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_10_gram45_run0 0 0 5 11 (-42879114083734) false).map Grid.toRows)
private def box11394_10_gram45_left : Option (Grid 12) := box11394_10_gram45_leftRows.map Grid.ofRows
private theorem box11394_10_gram45_left_eq : splitChild? row11394Orientation.signs box11394_10_gram45_run0 0 0 5 11 (-42879114083734) false = box11394_10_gram45_left := by decide +kernel

private def box11394_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_10_gram45_run0 0 0 5 11 (-42879114083734) true).map Grid.toRows)
private def box11394_10_gram45_right : Option (Grid 12) := box11394_10_gram45_rightRows.map Grid.ofRows
private theorem box11394_10_gram45_right_eq : splitChild? row11394Orientation.signs box11394_10_gram45_run0 0 0 5 11 (-42879114083734) true = box11394_10_gram45_right := by decide +kernel

private def box11394_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_10_gram45_left.bind (run row11394Orientation.signs 32 0x92b6b2a692a6a285b254b452827187212130321092bab4a942b821b8a2b692b6b2a682a5b1a5a285a1728172827121303210a4b9b4a92187a2b6b2a687b5a4b5a2b5b4a5b1752130))).map Grid.toRows)
private def box11394_10_gram46_run0 : Option (Grid 12) := box11394_10_gram46_run0Rows.map Grid.ofRows
private theorem box11394_10_gram46_run0_eq : (box11394_10_gram45_left.bind (run row11394Orientation.signs 32 0x92b6b2a692a6a285b254b452827187212130321092bab4a942b821b8a2b692b6b2a682a5b1a5a285a1728172827121303210a4b9b4a92187a2b6b2a687b5a4b5a2b5b4a5b1752130)) = box11394_10_gram46_run0 := by decide +kernel

private def box11394_10_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_10_gram46_run0.bind (run row11394Orientation.signs 4 0x92b6b2a692a6a285))).map Grid.toRows)
private def box11394_10_gram46_run32 : Option (Grid 12) := box11394_10_gram46_run32Rows.map Grid.ofRows
private theorem box11394_10_gram46_run32_eq : (box11394_10_gram46_run0.bind (run row11394Orientation.signs 4 0x92b6b2a692a6a285)) = box11394_10_gram46_run32 := by decide +kernel

private theorem box11394_10_gram46_run : box11394_10_gram45_left.bind (run row11394Orientation.signs 36 0x92b6b2a692a6a285b254b452827187212130321092bab4a942b821b8a2b692b6b2a682a5b1a5a285a1728172827121303210a4b9b4a92187a2b6b2a687b5a4b5a2b5b4a5b1752130) = box11394_10_gram46_run32 :=
  run_from_eq row11394Orientation.signs 32 4 0x92b6b2a692a6a285b254b452827187212130321092bab4a942b821b8a2b692b6b2a682a5b1a5a285a1728172827121303210a4b9b4a92187a2b6b2a687b5a4b5a2b5b4a5b1752130 box11394_10_gram46_run0_eq (box11394_10_gram46_run32_eq)

def box11394_10_gram46 : Tree 12 := .close 36 0x92b6b2a692a6a285b254b452827187212130321092bab4a942b821b8a2b692b6b2a682a5b1a5a285a1728172827121303210a4b9b4a92187a2b6b2a687b5a4b5a2b5b4a5b1752130
private theorem box11394_10_gram46_checked : box11394_10_gram46.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_gram45_left = true :=
  Tree.checkToFrom_close_eq box11394_10_gram46_run (by decide +kernel)

private def box11394_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_10_gram45_right.bind (run row11394Orientation.signs 15 0x312021b8b2a682a5b1a5a285a1728271213032102187a2b687b5b275b175))).map Grid.toRows)
private def box11394_10_gram47_run0 : Option (Grid 12) := box11394_10_gram47_run0Rows.map Grid.ofRows
private theorem box11394_10_gram47_run0_eq : (box11394_10_gram45_right.bind (run row11394Orientation.signs 15 0x312021b8b2a682a5b1a5a285a1728271213032102187a2b687b5b275b175)) = box11394_10_gram47_run0 := by decide +kernel

private theorem box11394_10_gram47_run : box11394_10_gram45_right.bind (run row11394Orientation.signs 15 0x312021b8b2a682a5b1a5a285a1728271213032102187a2b687b5b275b175) = box11394_10_gram47_run0 :=
  box11394_10_gram47_run0_eq

def box11394_10_gram47 : Tree 12 := .close 15 0x312021b8b2a682a5b1a5a285a1728271213032102187a2b687b5b275b175
private theorem box11394_10_gram47_checked : box11394_10_gram47.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_gram45_right = true :=
  Tree.checkToFrom_close_eq box11394_10_gram47_run (by decide +kernel)

def box11394_10_gram45 : Tree 12 := .split 7 0x51a73270814343817081817282a5 5 11 (-42879114083734) box11394_10_gram46 box11394_10_gram47
private theorem box11394_10_gram45_checked : box11394_10_gram45.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_gram44_left = true :=
  Tree.checkToFrom_split_eq box11394_10_gram45_run box11394_10_gram45_left_eq box11394_10_gram45_right_eq box11394_10_gram46_checked box11394_10_gram47_checked

private def box11394_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_10_gram44_right.bind (run row11394Orientation.signs 6 0x312021a7a2b6b2a6a275a175))).map Grid.toRows)
private def box11394_10_gram48_run0 : Option (Grid 12) := box11394_10_gram48_run0Rows.map Grid.ofRows
private theorem box11394_10_gram48_run0_eq : (box11394_10_gram44_right.bind (run row11394Orientation.signs 6 0x312021a7a2b6b2a6a275a175)) = box11394_10_gram48_run0 := by decide +kernel

private theorem box11394_10_gram48_run : box11394_10_gram44_right.bind (run row11394Orientation.signs 6 0x312021a7a2b6b2a6a275a175) = box11394_10_gram48_run0 :=
  box11394_10_gram48_run0_eq

def box11394_10_gram48 : Tree 12 := .close 6 0x312021a7a2b6b2a6a275a175
private theorem box11394_10_gram48_checked : box11394_10_gram48.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_gram44_right = true :=
  Tree.checkToFrom_close_eq box11394_10_gram48_run (by decide +kernel)

def box11394_10_gram44 : Tree 12 := .split 1 0x87b5 5 10 (134827406411646) box11394_10_gram45 box11394_10_gram48
private theorem box11394_10_gram44_checked : box11394_10_gram44.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_gram42_right = true :=
  Tree.checkToFrom_split_eq box11394_10_gram44_run box11394_10_gram44_left_eq box11394_10_gram44_right_eq box11394_10_gram45_checked box11394_10_gram48_checked

def box11394_10_gram42 : Tree 12 := .split 3 0x875353a853a7 5 11 (-61352509303217) box11394_10_gram43 box11394_10_gram44
private theorem box11394_10_gram42_checked : box11394_10_gram42.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box11394_10_gram42_run box11394_10_gram42_left_eq box11394_10_gram42_right_eq box11394_10_gram43_checked box11394_10_gram44_checked

def box11394_10_gram12 : Tree 12 := .split 0 0x0 5 10 (98115005393903) box11394_10_gram13 box11394_10_gram42
private theorem box11394_10_gram12_checked : box11394_10_gram12.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box11394_10_gram12_run box11394_10_gram12_left_eq box11394_10_gram12_right_eq box11394_10_gram13_checked box11394_10_gram42_checked

def box11394_10_gram0 : Tree 12 := .split 24 0x4031b580b4a951a7b084a17243812130a4b9b4a9a2b640313270a4b9b4a9b276b384a3849384a1848143b372b0724381 5 11 (-98299299742184) box11394_10_gram1 box11394_10_gram12
private theorem box11394_10_gram0_checked : box11394_10_gram0.checkToFrom row11394Orientation.signs (fun _ => false) box11394_10_start = true :=
  Tree.checkToFrom_split_eq box11394_10_gram0_run box11394_10_gram0_left_eq box11394_10_gram0_right_eq box11394_10_gram1_checked box11394_10_gram12_checked

def box11394_10 : CoherenceTree 12 := .box box11394_10_gram0

theorem box11394_10_checked : box11394_10.withAngles row11394Pattern row11394Orientation.signs row11394Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11394Pattern) (s := row11394Orientation.signs) (cuts := row11394Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box11394_10_gram0)
    box11394_10_start_eq box11394_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
