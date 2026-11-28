module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10672Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10672Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10672 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10672_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10672Pattern row10672Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box10672_9_start : Option (Grid 12) := box10672_9_startRows.map Grid.ofRows
private theorem box10672_9_start_eq : (some (angleStart row10672Pattern row10672Cuts (207112806300908, 207482242207841))) = box10672_9_start := by decide +kernel

private def box10672_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_9_start.bind (run row10672Orientation.signs 10 0x21303210213032102130321064a5908343912130))).map Grid.toRows)
private def box10672_9_gram0_run0 : Option (Grid 12) := box10672_9_gram0_run0Rows.map Grid.ofRows
private theorem box10672_9_gram0_run0_eq : (box10672_9_start.bind (run row10672Orientation.signs 10 0x21303210213032102130321064a5908343912130)) = box10672_9_gram0_run0 := by decide +kernel

private theorem box10672_9_gram0_run : box10672_9_start.bind (run row10672Orientation.signs 10 0x21303210213032102130321064a5908343912130) = box10672_9_gram0_run0 :=
  box10672_9_gram0_run0_eq

private def box10672_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_9_gram0_run0 0 0 1 10 (117528569079968) false).map Grid.toRows)
private def box10672_9_gram0_left : Option (Grid 12) := box10672_9_gram0_leftRows.map Grid.ofRows
private theorem box10672_9_gram0_left_eq : splitChild? row10672Orientation.signs box10672_9_gram0_run0 0 0 1 10 (117528569079968) false = box10672_9_gram0_left := by decide +kernel

private def box10672_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_9_gram0_run0 0 0 1 10 (117528569079968) true).map Grid.toRows)
private def box10672_9_gram0_right : Option (Grid 12) := box10672_9_gram0_rightRows.map Grid.ofRows
private theorem box10672_9_gram0_right_eq : splitChild? row10672Orientation.signs box10672_9_gram0_run0 0 0 1 10 (117528569079968) true = box10672_9_gram0_right := by decide +kernel

private def box10672_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_9_gram0_left.bind (run row10672Orientation.signs 7 0x8143431040314310403143104031))).map Grid.toRows)
private def box10672_9_gram1_run0 : Option (Grid 12) := box10672_9_gram1_run0Rows.map Grid.ofRows
private theorem box10672_9_gram1_run0_eq : (box10672_9_gram0_left.bind (run row10672Orientation.signs 7 0x8143431040314310403143104031)) = box10672_9_gram1_run0 := by decide +kernel

private theorem box10672_9_gram1_run : box10672_9_gram0_left.bind (run row10672Orientation.signs 7 0x8143431040314310403143104031) = box10672_9_gram1_run0 :=
  box10672_9_gram1_run0_eq

private def box10672_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_9_gram1_run0 0 0 1 8 (151579045612738) false).map Grid.toRows)
private def box10672_9_gram1_left : Option (Grid 12) := box10672_9_gram1_leftRows.map Grid.ofRows
private theorem box10672_9_gram1_left_eq : splitChild? row10672Orientation.signs box10672_9_gram1_run0 0 0 1 8 (151579045612738) false = box10672_9_gram1_left := by decide +kernel

private def box10672_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_9_gram1_run0 0 0 1 8 (151579045612738) true).map Grid.toRows)
private def box10672_9_gram1_right : Option (Grid 12) := box10672_9_gram1_rightRows.map Grid.ofRows
private theorem box10672_9_gram1_right_eq : splitChild? row10672Orientation.signs box10672_9_gram1_run0 0 0 1 8 (151579045612738) true = box10672_9_gram1_right := by decide +kernel

private def box10672_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_9_gram1_left.bind (run row10672Orientation.signs 5 0x30414380804140314381))).map Grid.toRows)
private def box10672_9_gram2_run0 : Option (Grid 12) := box10672_9_gram2_run0Rows.map Grid.ofRows
private theorem box10672_9_gram2_run0_eq : (box10672_9_gram1_left.bind (run row10672Orientation.signs 5 0x30414380804140314381)) = box10672_9_gram2_run0 := by decide +kernel

private theorem box10672_9_gram2_run : box10672_9_gram1_left.bind (run row10672Orientation.signs 5 0x30414380804140314381) = box10672_9_gram2_run0 :=
  box10672_9_gram2_run0_eq

def box10672_9_gram2 : Tree 12 := .close 5 0x30414380804140314381
private theorem box10672_9_gram2_checked : box10672_9_gram2.checkToFrom row10672Orientation.signs (fun _ => false) box10672_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box10672_9_gram2_run (by decide +kernel)

private theorem box10672_9_gram3_run : box10672_9_gram1_right.bind (run row10672Orientation.signs 0 0x0) = box10672_9_gram1_right :=
  run_from_zero row10672Orientation.signs 0 box10672_9_gram1_right

private def box10672_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_9_gram1_right 0 0 1 10 (72551732516032) false).map Grid.toRows)
private def box10672_9_gram3_left : Option (Grid 12) := box10672_9_gram3_leftRows.map Grid.ofRows
private theorem box10672_9_gram3_left_eq : splitChild? row10672Orientation.signs box10672_9_gram1_right 0 0 1 10 (72551732516032) false = box10672_9_gram3_left := by decide +kernel

private def box10672_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_9_gram1_right 0 0 1 10 (72551732516032) true).map Grid.toRows)
private def box10672_9_gram3_right : Option (Grid 12) := box10672_9_gram3_rightRows.map Grid.ofRows
private theorem box10672_9_gram3_right_eq : splitChild? row10672Orientation.signs box10672_9_gram1_right 0 0 1 10 (72551732516032) true = box10672_9_gram3_right := by decide +kernel

private def box10672_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_9_gram3_left.bind (run row10672Orientation.signs 1 0xa041))).map Grid.toRows)
private def box10672_9_gram4_run0 : Option (Grid 12) := box10672_9_gram4_run0Rows.map Grid.ofRows
private theorem box10672_9_gram4_run0_eq : (box10672_9_gram3_left.bind (run row10672Orientation.signs 1 0xa041)) = box10672_9_gram4_run0 := by decide +kernel

private theorem box10672_9_gram4_run : box10672_9_gram3_left.bind (run row10672Orientation.signs 1 0xa041) = box10672_9_gram4_run0 :=
  box10672_9_gram4_run0_eq

private def box10672_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_9_gram4_run0 0 0 1 8 (179530643910289) false).map Grid.toRows)
private def box10672_9_gram4_left : Option (Grid 12) := box10672_9_gram4_leftRows.map Grid.ofRows
private theorem box10672_9_gram4_left_eq : splitChild? row10672Orientation.signs box10672_9_gram4_run0 0 0 1 8 (179530643910289) false = box10672_9_gram4_left := by decide +kernel

private def box10672_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_9_gram4_run0 0 0 1 8 (179530643910289) true).map Grid.toRows)
private def box10672_9_gram4_right : Option (Grid 12) := box10672_9_gram4_rightRows.map Grid.ofRows
private theorem box10672_9_gram4_right_eq : splitChild? row10672Orientation.signs box10672_9_gram4_run0 0 0 1 8 (179530643910289) true = box10672_9_gram4_right := by decide +kernel

private def box10672_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_9_gram4_left.bind (run row10672Orientation.signs 12 0x918393109384906292a14391a9419031918460a2a0818031))).map Grid.toRows)
private def box10672_9_gram5_run0 : Option (Grid 12) := box10672_9_gram5_run0Rows.map Grid.ofRows
private theorem box10672_9_gram5_run0_eq : (box10672_9_gram4_left.bind (run row10672Orientation.signs 12 0x918393109384906292a14391a9419031918460a2a0818031)) = box10672_9_gram5_run0 := by decide +kernel

private theorem box10672_9_gram5_run : box10672_9_gram4_left.bind (run row10672Orientation.signs 12 0x918393109384906292a14391a9419031918460a2a0818031) = box10672_9_gram5_run0 :=
  box10672_9_gram5_run0_eq

def box10672_9_gram5 : Tree 12 := .close 12 0x918393109384906292a14391a9419031918460a2a0818031
private theorem box10672_9_gram5_checked : box10672_9_gram5.checkToFrom row10672Orientation.signs (fun _ => false) box10672_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box10672_9_gram5_run (by decide +kernel)

private def box10672_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_9_gram4_right.bind (run row10672Orientation.signs 21 0x7261723121306120321061a7217660a272a161a961a4a97164a9a791a081a97161977193a79191848031))).map Grid.toRows)
private def box10672_9_gram6_run0 : Option (Grid 12) := box10672_9_gram6_run0Rows.map Grid.ofRows
private theorem box10672_9_gram6_run0_eq : (box10672_9_gram4_right.bind (run row10672Orientation.signs 21 0x7261723121306120321061a7217660a272a161a961a4a97164a9a791a081a97161977193a79191848031)) = box10672_9_gram6_run0 := by decide +kernel

private theorem box10672_9_gram6_run : box10672_9_gram4_right.bind (run row10672Orientation.signs 21 0x7261723121306120321061a7217660a272a161a961a4a97164a9a791a081a97161977193a79191848031) = box10672_9_gram6_run0 :=
  box10672_9_gram6_run0_eq

def box10672_9_gram6 : Tree 12 := .close 21 0x7261723121306120321061a7217660a272a161a961a4a97164a9a791a081a97161977193a79191848031
private theorem box10672_9_gram6_checked : box10672_9_gram6.checkToFrom row10672Orientation.signs (fun _ => false) box10672_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box10672_9_gram6_run (by decide +kernel)

def box10672_9_gram4 : Tree 12 := .split 1 0xa041 1 8 (179530643910289) box10672_9_gram5 box10672_9_gram6
private theorem box10672_9_gram4_checked : box10672_9_gram4.checkToFrom row10672Orientation.signs (fun _ => false) box10672_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box10672_9_gram4_run box10672_9_gram4_left_eq box10672_9_gram4_right_eq box10672_9_gram5_checked box10672_9_gram6_checked

private def box10672_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_9_gram3_right.bind (run row10672Orientation.signs 2 0xa041a791))).map Grid.toRows)
private def box10672_9_gram7_run0 : Option (Grid 12) := box10672_9_gram7_run0Rows.map Grid.ofRows
private theorem box10672_9_gram7_run0_eq : (box10672_9_gram3_right.bind (run row10672Orientation.signs 2 0xa041a791)) = box10672_9_gram7_run0 := by decide +kernel

private theorem box10672_9_gram7_run : box10672_9_gram3_right.bind (run row10672Orientation.signs 2 0xa041a791) = box10672_9_gram7_run0 :=
  box10672_9_gram7_run0_eq

private def box10672_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_9_gram7_run0 0 0 1 8 (179530643910289) false).map Grid.toRows)
private def box10672_9_gram7_left : Option (Grid 12) := box10672_9_gram7_leftRows.map Grid.ofRows
private theorem box10672_9_gram7_left_eq : splitChild? row10672Orientation.signs box10672_9_gram7_run0 0 0 1 8 (179530643910289) false = box10672_9_gram7_left := by decide +kernel

private def box10672_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_9_gram7_run0 0 0 1 8 (179530643910289) true).map Grid.toRows)
private def box10672_9_gram7_right : Option (Grid 12) := box10672_9_gram7_rightRows.map Grid.ofRows
private theorem box10672_9_gram7_right_eq : splitChild? row10672Orientation.signs box10672_9_gram7_run0 0 0 1 8 (179530643910289) true = box10672_9_gram7_right := by decide +kernel

private def box10672_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_9_gram7_left.bind (run row10672Orientation.signs 32 0x906292a060a8a096a0949062a97192319031403132a0214060a8869464979384749371937491a39143109384403142a07430431040314310709374834391a941a3419031403191844381a0818031))).map Grid.toRows)
private def box10672_9_gram8_run0 : Option (Grid 12) := box10672_9_gram8_run0Rows.map Grid.ofRows
private theorem box10672_9_gram8_run0_eq : (box10672_9_gram7_left.bind (run row10672Orientation.signs 32 0x906292a060a8a096a0949062a97192319031403132a0214060a8869464979384749371937491a39143109384403142a07430431040314310709374834391a941a3419031403191844381a0818031)) = box10672_9_gram8_run0 := by decide +kernel

private def box10672_9_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_9_gram8_run0.bind (run row10672Orientation.signs 7 0x906292a060a8a096a0949062a971))).map Grid.toRows)
private def box10672_9_gram8_run32 : Option (Grid 12) := box10672_9_gram8_run32Rows.map Grid.ofRows
private theorem box10672_9_gram8_run32_eq : (box10672_9_gram8_run0.bind (run row10672Orientation.signs 7 0x906292a060a8a096a0949062a971)) = box10672_9_gram8_run32 := by decide +kernel

private theorem box10672_9_gram8_run : box10672_9_gram7_left.bind (run row10672Orientation.signs 39 0x906292a060a8a096a0949062a97192319031403132a0214060a8869464979384749371937491a39143109384403142a07430431040314310709374834391a941a3419031403191844381a0818031) = box10672_9_gram8_run32 :=
  run_from_eq row10672Orientation.signs 32 7 0x906292a060a8a096a0949062a97192319031403132a0214060a8869464979384749371937491a39143109384403142a07430431040314310709374834391a941a3419031403191844381a0818031 box10672_9_gram8_run0_eq (box10672_9_gram8_run32_eq)

def box10672_9_gram8 : Tree 12 := .close 39 0x906292a060a8a096a0949062a97192319031403132a0214060a8869464979384749371937491a39143109384403142a07430431040314310709374834391a941a3419031403191844381a0818031
private theorem box10672_9_gram8_checked : box10672_9_gram8.checkToFrom row10672Orientation.signs (fun _ => false) box10672_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box10672_9_gram8_run (by decide +kernel)

private def box10672_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_9_gram7_right.bind (run row10672Orientation.signs 32 0x9062923121a03240321021a9a2964296a096a1946084906292a1a971a94142a064a860a86498a296a8948694a1947193a97164a8649897a6a8948694719392a1a791a97164a8649897a6a89486947193a97164a897a6a89486947193a791a081a971a041403164a897a6a8947193a7914391a971a9419031918443818031))).map Grid.toRows)
private def box10672_9_gram9_run0 : Option (Grid 12) := box10672_9_gram9_run0Rows.map Grid.ofRows
private theorem box10672_9_gram9_run0_eq : (box10672_9_gram7_right.bind (run row10672Orientation.signs 32 0x9062923121a03240321021a9a2964296a096a1946084906292a1a971a94142a064a860a86498a296a8948694a1947193a97164a8649897a6a8948694719392a1a791a97164a8649897a6a89486947193a97164a897a6a89486947193a791a081a971a041403164a897a6a8947193a7914391a971a9419031918443818031)) = box10672_9_gram9_run0 := by decide +kernel

private def box10672_9_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_9_gram9_run0.bind (run row10672Orientation.signs 31 0x9062923121a03240321021a9a2964296a096a1946084906292a1a971a94142a064a860a86498a296a8948694a1947193a97164a8649897a6a89486947193))).map Grid.toRows)
private def box10672_9_gram9_run32 : Option (Grid 12) := box10672_9_gram9_run32Rows.map Grid.ofRows
private theorem box10672_9_gram9_run32_eq : (box10672_9_gram9_run0.bind (run row10672Orientation.signs 31 0x9062923121a03240321021a9a2964296a096a1946084906292a1a971a94142a064a860a86498a296a8948694a1947193a97164a8649897a6a89486947193)) = box10672_9_gram9_run32 := by decide +kernel

private theorem box10672_9_gram9_run : box10672_9_gram7_right.bind (run row10672Orientation.signs 63 0x9062923121a03240321021a9a2964296a096a1946084906292a1a971a94142a064a860a86498a296a8948694a1947193a97164a8649897a6a8948694719392a1a791a97164a8649897a6a89486947193a97164a897a6a89486947193a791a081a971a041403164a897a6a8947193a7914391a971a9419031918443818031) = box10672_9_gram9_run32 :=
  run_from_eq row10672Orientation.signs 32 31 0x9062923121a03240321021a9a2964296a096a1946084906292a1a971a94142a064a860a86498a296a8948694a1947193a97164a8649897a6a8948694719392a1a791a97164a8649897a6a89486947193a97164a897a6a89486947193a791a081a971a041403164a897a6a8947193a7914391a971a9419031918443818031 box10672_9_gram9_run0_eq (box10672_9_gram9_run32_eq)

def box10672_9_gram9 : Tree 12 := .close 63 0x9062923121a03240321021a9a2964296a096a1946084906292a1a971a94142a064a860a86498a296a8948694a1947193a97164a8649897a6a8948694719392a1a791a97164a8649897a6a89486947193a97164a897a6a89486947193a791a081a971a041403164a897a6a8947193a7914391a971a9419031918443818031
private theorem box10672_9_gram9_checked : box10672_9_gram9.checkToFrom row10672Orientation.signs (fun _ => false) box10672_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box10672_9_gram9_run (by decide +kernel)

def box10672_9_gram7 : Tree 12 := .split 2 0xa041a791 1 8 (179530643910289) box10672_9_gram8 box10672_9_gram9
private theorem box10672_9_gram7_checked : box10672_9_gram7.checkToFrom row10672Orientation.signs (fun _ => false) box10672_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box10672_9_gram7_run box10672_9_gram7_left_eq box10672_9_gram7_right_eq box10672_9_gram8_checked box10672_9_gram9_checked

def box10672_9_gram3 : Tree 12 := .split 0 0x0 1 10 (72551732516032) box10672_9_gram4 box10672_9_gram7
private theorem box10672_9_gram3_checked : box10672_9_gram3.checkToFrom row10672Orientation.signs (fun _ => false) box10672_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box10672_9_gram3_run box10672_9_gram3_left_eq box10672_9_gram3_right_eq box10672_9_gram4_checked box10672_9_gram7_checked

def box10672_9_gram1 : Tree 12 := .split 7 0x8143431040314310403143104031 1 8 (151579045612738) box10672_9_gram2 box10672_9_gram3
private theorem box10672_9_gram1_checked : box10672_9_gram1.checkToFrom row10672Orientation.signs (fun _ => false) box10672_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box10672_9_gram1_run box10672_9_gram1_left_eq box10672_9_gram1_right_eq box10672_9_gram2_checked box10672_9_gram3_checked

private def box10672_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_9_gram0_right.bind (run row10672Orientation.signs 7 0x8143431040314310403143104031))).map Grid.toRows)
private def box10672_9_gram10_run0 : Option (Grid 12) := box10672_9_gram10_run0Rows.map Grid.ofRows
private theorem box10672_9_gram10_run0_eq : (box10672_9_gram0_right.bind (run row10672Orientation.signs 7 0x8143431040314310403143104031)) = box10672_9_gram10_run0 := by decide +kernel

private theorem box10672_9_gram10_run : box10672_9_gram0_right.bind (run row10672Orientation.signs 7 0x8143431040314310403143104031) = box10672_9_gram10_run0 :=
  box10672_9_gram10_run0_eq

private def box10672_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_9_gram10_run0 0 0 1 8 (151579045612738) false).map Grid.toRows)
private def box10672_9_gram10_left : Option (Grid 12) := box10672_9_gram10_leftRows.map Grid.ofRows
private theorem box10672_9_gram10_left_eq : splitChild? row10672Orientation.signs box10672_9_gram10_run0 0 0 1 8 (151579045612738) false = box10672_9_gram10_left := by decide +kernel

private def box10672_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_9_gram10_run0 0 0 1 8 (151579045612738) true).map Grid.toRows)
private def box10672_9_gram10_right : Option (Grid 12) := box10672_9_gram10_rightRows.map Grid.ofRows
private theorem box10672_9_gram10_right_eq : splitChild? row10672Orientation.signs box10672_9_gram10_run0 0 0 1 8 (151579045612738) true = box10672_9_gram10_right := by decide +kernel

private def box10672_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_9_gram10_left.bind (run row10672Orientation.signs 5 0x30414380804140314381))).map Grid.toRows)
private def box10672_9_gram11_run0 : Option (Grid 12) := box10672_9_gram11_run0Rows.map Grid.ofRows
private theorem box10672_9_gram11_run0_eq : (box10672_9_gram10_left.bind (run row10672Orientation.signs 5 0x30414380804140314381)) = box10672_9_gram11_run0 := by decide +kernel

private theorem box10672_9_gram11_run : box10672_9_gram10_left.bind (run row10672Orientation.signs 5 0x30414380804140314381) = box10672_9_gram11_run0 :=
  box10672_9_gram11_run0_eq

def box10672_9_gram11 : Tree 12 := .close 5 0x30414380804140314381
private theorem box10672_9_gram11_checked : box10672_9_gram11.checkToFrom row10672Orientation.signs (fun _ => false) box10672_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box10672_9_gram11_run (by decide +kernel)

private theorem box10672_9_gram12_run : box10672_9_gram10_right.bind (run row10672Orientation.signs 0 0x0) = box10672_9_gram10_right :=
  run_from_zero row10672Orientation.signs 0 box10672_9_gram10_right

private def box10672_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_9_gram10_right 0 0 1 10 (162505405643904) false).map Grid.toRows)
private def box10672_9_gram12_left : Option (Grid 12) := box10672_9_gram12_leftRows.map Grid.ofRows
private theorem box10672_9_gram12_left_eq : splitChild? row10672Orientation.signs box10672_9_gram10_right 0 0 1 10 (162505405643904) false = box10672_9_gram12_left := by decide +kernel

private def box10672_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_9_gram10_right 0 0 1 10 (162505405643904) true).map Grid.toRows)
private def box10672_9_gram12_right : Option (Grid 12) := box10672_9_gram12_rightRows.map Grid.ofRows
private theorem box10672_9_gram12_right_eq : splitChild? row10672Orientation.signs box10672_9_gram10_right 0 0 1 10 (162505405643904) true = box10672_9_gram12_right := by decide +kernel

private theorem box10672_9_gram13_run : box10672_9_gram12_left.bind (run row10672Orientation.signs 0 0x0) = box10672_9_gram12_left :=
  run_from_zero row10672Orientation.signs 0 box10672_9_gram12_left

private def box10672_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_9_gram12_left 0 0 1 8 (179530643910289) false).map Grid.toRows)
private def box10672_9_gram13_left : Option (Grid 12) := box10672_9_gram13_leftRows.map Grid.ofRows
private theorem box10672_9_gram13_left_eq : splitChild? row10672Orientation.signs box10672_9_gram12_left 0 0 1 8 (179530643910289) false = box10672_9_gram13_left := by decide +kernel

private def box10672_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_9_gram12_left 0 0 1 8 (179530643910289) true).map Grid.toRows)
private def box10672_9_gram13_right : Option (Grid 12) := box10672_9_gram13_rightRows.map Grid.ofRows
private theorem box10672_9_gram13_right_eq : splitChild? row10672Orientation.signs box10672_9_gram12_left 0 0 1 8 (179530643910289) true = box10672_9_gram13_right := by decide +kernel

private def box10672_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_9_gram13_left.bind (run row10672Orientation.signs 32 0x932121303210217661a4329471937291923142a021404310321064a861a864984296869493849231403142a0a8402140431064a88694403142a0a8404310403143104391a081a0414031918443818031))).map Grid.toRows)
private def box10672_9_gram14_run0 : Option (Grid 12) := box10672_9_gram14_run0Rows.map Grid.ofRows
private theorem box10672_9_gram14_run0_eq : (box10672_9_gram13_left.bind (run row10672Orientation.signs 32 0x932121303210217661a4329471937291923142a021404310321064a861a864984296869493849231403142a0a8402140431064a88694403142a0a8404310403143104391a081a0414031918443818031)) = box10672_9_gram14_run0 := by decide +kernel

private def box10672_9_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_9_gram14_run0.bind (run row10672Orientation.signs 8 0x932121303210217661a4329471937291))).map Grid.toRows)
private def box10672_9_gram14_run32 : Option (Grid 12) := box10672_9_gram14_run32Rows.map Grid.ofRows
private theorem box10672_9_gram14_run32_eq : (box10672_9_gram14_run0.bind (run row10672Orientation.signs 8 0x932121303210217661a4329471937291)) = box10672_9_gram14_run32 := by decide +kernel

private theorem box10672_9_gram14_run : box10672_9_gram13_left.bind (run row10672Orientation.signs 40 0x932121303210217661a4329471937291923142a021404310321064a861a864984296869493849231403142a0a8402140431064a88694403142a0a8404310403143104391a081a0414031918443818031) = box10672_9_gram14_run32 :=
  run_from_eq row10672Orientation.signs 32 8 0x932121303210217661a4329471937291923142a021404310321064a861a864984296869493849231403142a0a8402140431064a88694403142a0a8404310403143104391a081a0414031918443818031 box10672_9_gram14_run0_eq (box10672_9_gram14_run32_eq)

def box10672_9_gram14 : Tree 12 := .close 40 0x932121303210217661a4329471937291923142a021404310321064a861a864984296869493849231403142a0a8402140431064a88694403142a0a8404310403143104391a081a0414031918443818031
private theorem box10672_9_gram14_checked : box10672_9_gram14.checkToFrom row10672Orientation.signs (fun _ => false) box10672_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box10672_9_gram14_run (by decide +kernel)

private def box10672_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_9_gram13_right.bind (run row10672Orientation.signs 2 0x43919184))).map Grid.toRows)
private def box10672_9_gram15_run0 : Option (Grid 12) := box10672_9_gram15_run0Rows.map Grid.ofRows
private theorem box10672_9_gram15_run0_eq : (box10672_9_gram13_right.bind (run row10672Orientation.signs 2 0x43919184)) = box10672_9_gram15_run0 := by decide +kernel

private theorem box10672_9_gram15_run : box10672_9_gram13_right.bind (run row10672Orientation.signs 2 0x43919184) = box10672_9_gram15_run0 :=
  box10672_9_gram15_run0_eq

private def box10672_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_9_gram15_run0 0 0 1 10 (140016987361936) false).map Grid.toRows)
private def box10672_9_gram15_left : Option (Grid 12) := box10672_9_gram15_leftRows.map Grid.ofRows
private theorem box10672_9_gram15_left_eq : splitChild? row10672Orientation.signs box10672_9_gram15_run0 0 0 1 10 (140016987361936) false = box10672_9_gram15_left := by decide +kernel

private def box10672_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_9_gram15_run0 0 0 1 10 (140016987361936) true).map Grid.toRows)
private def box10672_9_gram15_right : Option (Grid 12) := box10672_9_gram15_rightRows.map Grid.ofRows
private theorem box10672_9_gram15_right_eq : splitChild? row10672Orientation.signs box10672_9_gram15_run0 0 0 1 10 (140016987361936) true = box10672_9_gram15_right := by decide +kernel

private def box10672_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_9_gram15_left.bind (run row10672Orientation.signs 9 0xa9212130321032a921a9a397a791a391a941))).map Grid.toRows)
private def box10672_9_gram16_run0 : Option (Grid 12) := box10672_9_gram16_run0Rows.map Grid.ofRows
private theorem box10672_9_gram16_run0_eq : (box10672_9_gram15_left.bind (run row10672Orientation.signs 9 0xa9212130321032a921a9a397a791a391a941)) = box10672_9_gram16_run0 := by decide +kernel

private theorem box10672_9_gram16_run : box10672_9_gram15_left.bind (run row10672Orientation.signs 9 0xa9212130321032a921a9a397a791a391a941) = box10672_9_gram16_run0 :=
  box10672_9_gram16_run0_eq

def box10672_9_gram16 : Tree 12 := .close 9 0xa9212130321032a921a9a397a791a391a941
private theorem box10672_9_gram16_checked : box10672_9_gram16.checkToFrom row10672Orientation.signs (fun _ => false) box10672_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box10672_9_gram16_run (by decide +kernel)

private def box10672_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_9_gram15_right.bind (run row10672Orientation.signs 1 0xa041))).map Grid.toRows)
private def box10672_9_gram17_run0 : Option (Grid 12) := box10672_9_gram17_run0Rows.map Grid.ofRows
private theorem box10672_9_gram17_run0_eq : (box10672_9_gram15_right.bind (run row10672Orientation.signs 1 0xa041)) = box10672_9_gram17_run0 := by decide +kernel

private theorem box10672_9_gram17_run : box10672_9_gram15_right.bind (run row10672Orientation.signs 1 0xa041) = box10672_9_gram17_run0 :=
  box10672_9_gram17_run0_eq

private def box10672_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_9_gram17_run0 0 0 1 8 (193506443059065) false).map Grid.toRows)
private def box10672_9_gram17_left : Option (Grid 12) := box10672_9_gram17_leftRows.map Grid.ofRows
private theorem box10672_9_gram17_left_eq : splitChild? row10672Orientation.signs box10672_9_gram17_run0 0 0 1 8 (193506443059065) false = box10672_9_gram17_left := by decide +kernel

private def box10672_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_9_gram17_run0 0 0 1 8 (193506443059065) true).map Grid.toRows)
private def box10672_9_gram17_right : Option (Grid 12) := box10672_9_gram17_rightRows.map Grid.ofRows
private theorem box10672_9_gram17_right_eq : splitChild? row10672Orientation.signs box10672_9_gram17_run0 0 0 1 8 (193506443059065) true = box10672_9_gram17_right := by decide +kernel

private def box10672_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_9_gram17_left.bind (run row10672Orientation.signs 11 0x82a992a8a29892a3a391a94182a09184a081a8418031))).map Grid.toRows)
private def box10672_9_gram18_run0 : Option (Grid 12) := box10672_9_gram18_run0Rows.map Grid.ofRows
private theorem box10672_9_gram18_run0_eq : (box10672_9_gram17_left.bind (run row10672Orientation.signs 11 0x82a992a8a29892a3a391a94182a09184a081a8418031)) = box10672_9_gram18_run0 := by decide +kernel

private theorem box10672_9_gram18_run : box10672_9_gram17_left.bind (run row10672Orientation.signs 11 0x82a992a8a29892a3a391a94182a09184a081a8418031) = box10672_9_gram18_run0 :=
  box10672_9_gram18_run0_eq

def box10672_9_gram18 : Tree 12 := .close 11 0x82a992a8a29892a3a391a94182a09184a081a8418031
private theorem box10672_9_gram18_checked : box10672_9_gram18.checkToFrom row10672Orientation.signs (fun _ => false) box10672_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box10672_9_gram18_run (by decide +kernel)

private def box10672_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_9_gram17_right.bind (run row10672Orientation.signs 10 0xa8968694a94164a99184a943a391a9814381a841))).map Grid.toRows)
private def box10672_9_gram19_run0 : Option (Grid 12) := box10672_9_gram19_run0Rows.map Grid.ofRows
private theorem box10672_9_gram19_run0_eq : (box10672_9_gram17_right.bind (run row10672Orientation.signs 10 0xa8968694a94164a99184a943a391a9814381a841)) = box10672_9_gram19_run0 := by decide +kernel

private theorem box10672_9_gram19_run : box10672_9_gram17_right.bind (run row10672Orientation.signs 10 0xa8968694a94164a99184a943a391a9814381a841) = box10672_9_gram19_run0 :=
  box10672_9_gram19_run0_eq

def box10672_9_gram19 : Tree 12 := .close 10 0xa8968694a94164a99184a943a391a9814381a841
private theorem box10672_9_gram19_checked : box10672_9_gram19.checkToFrom row10672Orientation.signs (fun _ => false) box10672_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box10672_9_gram19_run (by decide +kernel)

def box10672_9_gram17 : Tree 12 := .split 1 0xa041 1 8 (193506443059065) box10672_9_gram18 box10672_9_gram19
private theorem box10672_9_gram17_checked : box10672_9_gram17.checkToFrom row10672Orientation.signs (fun _ => false) box10672_9_gram15_right = true :=
  Tree.checkToFrom_split_eq box10672_9_gram17_run box10672_9_gram17_left_eq box10672_9_gram17_right_eq box10672_9_gram18_checked box10672_9_gram19_checked

def box10672_9_gram15 : Tree 12 := .split 2 0x43919184 1 10 (140016987361936) box10672_9_gram16 box10672_9_gram17
private theorem box10672_9_gram15_checked : box10672_9_gram15.checkToFrom row10672Orientation.signs (fun _ => false) box10672_9_gram13_right = true :=
  Tree.checkToFrom_split_eq box10672_9_gram15_run box10672_9_gram15_left_eq box10672_9_gram15_right_eq box10672_9_gram16_checked box10672_9_gram17_checked

def box10672_9_gram13 : Tree 12 := .split 0 0x0 1 8 (179530643910289) box10672_9_gram14 box10672_9_gram15
private theorem box10672_9_gram13_checked : box10672_9_gram13.checkToFrom row10672Orientation.signs (fun _ => false) box10672_9_gram12_left = true :=
  Tree.checkToFrom_split_eq box10672_9_gram13_run box10672_9_gram13_left_eq box10672_9_gram13_right_eq box10672_9_gram14_checked box10672_9_gram15_checked

private def box10672_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_9_gram12_right.bind (run row10672Orientation.signs 2 0x51a4a041))).map Grid.toRows)
private def box10672_9_gram20_run0 : Option (Grid 12) := box10672_9_gram20_run0Rows.map Grid.ofRows
private theorem box10672_9_gram20_run0_eq : (box10672_9_gram12_right.bind (run row10672Orientation.signs 2 0x51a4a041)) = box10672_9_gram20_run0 := by decide +kernel

private theorem box10672_9_gram20_run : box10672_9_gram12_right.bind (run row10672Orientation.signs 2 0x51a4a041) = box10672_9_gram20_run0 :=
  box10672_9_gram20_run0_eq

private def box10672_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_9_gram20_run0 0 0 1 8 (179530643910289) false).map Grid.toRows)
private def box10672_9_gram20_left : Option (Grid 12) := box10672_9_gram20_leftRows.map Grid.ofRows
private theorem box10672_9_gram20_left_eq : splitChild? row10672Orientation.signs box10672_9_gram20_run0 0 0 1 8 (179530643910289) false = box10672_9_gram20_left := by decide +kernel

private def box10672_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_9_gram20_run0 0 0 1 8 (179530643910289) true).map Grid.toRows)
private def box10672_9_gram20_right : Option (Grid 12) := box10672_9_gram20_rightRows.map Grid.ofRows
private theorem box10672_9_gram20_right_eq : splitChild? row10672Orientation.signs box10672_9_gram20_run0 0 0 1 8 (179530643910289) true = box10672_9_gram20_right := by decide +kernel

private def box10672_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_9_gram20_left.bind (run row10672Orientation.signs 20 0x70527291213032a99384a9437591a39143109384a341403143104391a98192714031519891844381))).map Grid.toRows)
private def box10672_9_gram21_run0 : Option (Grid 12) := box10672_9_gram21_run0Rows.map Grid.ofRows
private theorem box10672_9_gram21_run0_eq : (box10672_9_gram20_left.bind (run row10672Orientation.signs 20 0x70527291213032a99384a9437591a39143109384a341403143104391a98192714031519891844381)) = box10672_9_gram21_run0 := by decide +kernel

private theorem box10672_9_gram21_run : box10672_9_gram20_left.bind (run row10672Orientation.signs 20 0x70527291213032a99384a9437591a39143109384a341403143104391a98192714031519891844381) = box10672_9_gram21_run0 :=
  box10672_9_gram21_run0_eq

def box10672_9_gram21 : Tree 12 := .close 20 0x70527291213032a99384a9437591a39143109384a341403143104391a98192714031519891844381
private theorem box10672_9_gram21_checked : box10672_9_gram21.checkToFrom row10672Orientation.signs (fun _ => false) box10672_9_gram20_left = true :=
  Tree.checkToFrom_close_eq box10672_9_gram21_run (by decide +kernel)

private def box10672_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_9_gram20_right.bind (run row10672Orientation.signs 6 0x439190319184518443818031))).map Grid.toRows)
private def box10672_9_gram22_run0 : Option (Grid 12) := box10672_9_gram22_run0Rows.map Grid.ofRows
private theorem box10672_9_gram22_run0_eq : (box10672_9_gram20_right.bind (run row10672Orientation.signs 6 0x439190319184518443818031)) = box10672_9_gram22_run0 := by decide +kernel

private theorem box10672_9_gram22_run : box10672_9_gram20_right.bind (run row10672Orientation.signs 6 0x439190319184518443818031) = box10672_9_gram22_run0 :=
  box10672_9_gram22_run0_eq

private def box10672_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_9_gram22_run0 0 0 1 10 (184993823925872) false).map Grid.toRows)
private def box10672_9_gram22_left : Option (Grid 12) := box10672_9_gram22_leftRows.map Grid.ofRows
private theorem box10672_9_gram22_left_eq : splitChild? row10672Orientation.signs box10672_9_gram22_run0 0 0 1 10 (184993823925872) false = box10672_9_gram22_left := by decide +kernel

private def box10672_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_9_gram22_run0 0 0 1 10 (184993823925872) true).map Grid.toRows)
private def box10672_9_gram22_right : Option (Grid 12) := box10672_9_gram22_rightRows.map Grid.ofRows
private theorem box10672_9_gram22_right_eq : splitChild? row10672Orientation.signs box10672_9_gram22_run0 0 0 1 10 (184993823925872) true = box10672_9_gram22_right := by decide +kernel

private def box10672_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_9_gram22_left.bind (run row10672Orientation.signs 4 0x51a450a2a54121a0))).map Grid.toRows)
private def box10672_9_gram23_run0 : Option (Grid 12) := box10672_9_gram23_run0Rows.map Grid.ofRows
private theorem box10672_9_gram23_run0_eq : (box10672_9_gram22_left.bind (run row10672Orientation.signs 4 0x51a450a2a54121a0)) = box10672_9_gram23_run0 := by decide +kernel

private theorem box10672_9_gram23_run : box10672_9_gram22_left.bind (run row10672Orientation.signs 4 0x51a450a2a54121a0) = box10672_9_gram23_run0 :=
  box10672_9_gram23_run0_eq

private def box10672_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_9_gram23_run0 0 0 1 8 (193506443059065) false).map Grid.toRows)
private def box10672_9_gram23_left : Option (Grid 12) := box10672_9_gram23_leftRows.map Grid.ofRows
private theorem box10672_9_gram23_left_eq : splitChild? row10672Orientation.signs box10672_9_gram23_run0 0 0 1 8 (193506443059065) false = box10672_9_gram23_left := by decide +kernel

private def box10672_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_9_gram23_run0 0 0 1 8 (193506443059065) true).map Grid.toRows)
private def box10672_9_gram23_right : Option (Grid 12) := box10672_9_gram23_rightRows.map Grid.ofRows
private theorem box10672_9_gram23_right_eq : splitChild? row10672Orientation.signs box10672_9_gram23_run0 0 0 1 8 (193506443059065) true = box10672_9_gram23_right := by decide +kernel

private def box10672_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_9_gram23_left.bind (run row10672Orientation.signs 13 0x7052759172919271213032a95198a943a391a98193814381a841))).map Grid.toRows)
private def box10672_9_gram24_run0 : Option (Grid 12) := box10672_9_gram24_run0Rows.map Grid.ofRows
private theorem box10672_9_gram24_run0_eq : (box10672_9_gram23_left.bind (run row10672Orientation.signs 13 0x7052759172919271213032a95198a943a391a98193814381a841)) = box10672_9_gram24_run0 := by decide +kernel

private theorem box10672_9_gram24_run : box10672_9_gram23_left.bind (run row10672Orientation.signs 13 0x7052759172919271213032a95198a943a391a98193814381a841) = box10672_9_gram24_run0 :=
  box10672_9_gram24_run0_eq

def box10672_9_gram24 : Tree 12 := .close 13 0x7052759172919271213032a95198a943a391a98193814381a841
private theorem box10672_9_gram24_checked : box10672_9_gram24.checkToFrom row10672Orientation.signs (fun _ => false) box10672_9_gram23_left = true :=
  Tree.checkToFrom_close_eq box10672_9_gram24_run (by decide +kernel)

private def box10672_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_9_gram23_right.bind (run row10672Orientation.signs 16 0x925195219580213032a951989384918492a3a943a391a9814381a84180313210))).map Grid.toRows)
private def box10672_9_gram25_run0 : Option (Grid 12) := box10672_9_gram25_run0Rows.map Grid.ofRows
private theorem box10672_9_gram25_run0_eq : (box10672_9_gram23_right.bind (run row10672Orientation.signs 16 0x925195219580213032a951989384918492a3a943a391a9814381a84180313210)) = box10672_9_gram25_run0 := by decide +kernel

private theorem box10672_9_gram25_run : box10672_9_gram23_right.bind (run row10672Orientation.signs 16 0x925195219580213032a951989384918492a3a943a391a9814381a84180313210) = box10672_9_gram25_run0 :=
  box10672_9_gram25_run0_eq

def box10672_9_gram25 : Tree 12 := .close 16 0x925195219580213032a951989384918492a3a943a391a9814381a84180313210
private theorem box10672_9_gram25_checked : box10672_9_gram25.checkToFrom row10672Orientation.signs (fun _ => false) box10672_9_gram23_right = true :=
  Tree.checkToFrom_close_eq box10672_9_gram25_run (by decide +kernel)

def box10672_9_gram23 : Tree 12 := .split 4 0x51a450a2a54121a0 1 8 (193506443059065) box10672_9_gram24 box10672_9_gram25
private theorem box10672_9_gram23_checked : box10672_9_gram23.checkToFrom row10672Orientation.signs (fun _ => false) box10672_9_gram22_left = true :=
  Tree.checkToFrom_split_eq box10672_9_gram23_run box10672_9_gram23_left_eq box10672_9_gram23_right_eq box10672_9_gram24_checked box10672_9_gram25_checked

private def box10672_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_9_gram22_right.bind (run row10672Orientation.signs 18 0x705275917291925195802130321032a951a492a3a94350a2a391a981a541a341a04121a0))).map Grid.toRows)
private def box10672_9_gram26_run0 : Option (Grid 12) := box10672_9_gram26_run0Rows.map Grid.ofRows
private theorem box10672_9_gram26_run0_eq : (box10672_9_gram22_right.bind (run row10672Orientation.signs 18 0x705275917291925195802130321032a951a492a3a94350a2a391a981a541a341a04121a0)) = box10672_9_gram26_run0 := by decide +kernel

private theorem box10672_9_gram26_run : box10672_9_gram22_right.bind (run row10672Orientation.signs 18 0x705275917291925195802130321032a951a492a3a94350a2a391a981a541a341a04121a0) = box10672_9_gram26_run0 :=
  box10672_9_gram26_run0_eq

def box10672_9_gram26 : Tree 12 := .close 18 0x705275917291925195802130321032a951a492a3a94350a2a391a981a541a341a04121a0
private theorem box10672_9_gram26_checked : box10672_9_gram26.checkToFrom row10672Orientation.signs (fun _ => false) box10672_9_gram22_right = true :=
  Tree.checkToFrom_close_eq box10672_9_gram26_run (by decide +kernel)

def box10672_9_gram22 : Tree 12 := .split 6 0x439190319184518443818031 1 10 (184993823925872) box10672_9_gram23 box10672_9_gram26
private theorem box10672_9_gram22_checked : box10672_9_gram22.checkToFrom row10672Orientation.signs (fun _ => false) box10672_9_gram20_right = true :=
  Tree.checkToFrom_split_eq box10672_9_gram22_run box10672_9_gram22_left_eq box10672_9_gram22_right_eq box10672_9_gram23_checked box10672_9_gram26_checked

def box10672_9_gram20 : Tree 12 := .split 2 0x51a4a041 1 8 (179530643910289) box10672_9_gram21 box10672_9_gram22
private theorem box10672_9_gram20_checked : box10672_9_gram20.checkToFrom row10672Orientation.signs (fun _ => false) box10672_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box10672_9_gram20_run box10672_9_gram20_left_eq box10672_9_gram20_right_eq box10672_9_gram21_checked box10672_9_gram22_checked

def box10672_9_gram12 : Tree 12 := .split 0 0x0 1 10 (162505405643904) box10672_9_gram13 box10672_9_gram20
private theorem box10672_9_gram12_checked : box10672_9_gram12.checkToFrom row10672Orientation.signs (fun _ => false) box10672_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box10672_9_gram12_run box10672_9_gram12_left_eq box10672_9_gram12_right_eq box10672_9_gram13_checked box10672_9_gram20_checked

def box10672_9_gram10 : Tree 12 := .split 7 0x8143431040314310403143104031 1 8 (151579045612738) box10672_9_gram11 box10672_9_gram12
private theorem box10672_9_gram10_checked : box10672_9_gram10.checkToFrom row10672Orientation.signs (fun _ => false) box10672_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box10672_9_gram10_run box10672_9_gram10_left_eq box10672_9_gram10_right_eq box10672_9_gram11_checked box10672_9_gram12_checked

def box10672_9_gram0 : Tree 12 := .split 10 0x21303210213032102130321064a5908343912130 1 10 (117528569079968) box10672_9_gram1 box10672_9_gram10
private theorem box10672_9_gram0_checked : box10672_9_gram0.checkToFrom row10672Orientation.signs (fun _ => false) box10672_9_start = true :=
  Tree.checkToFrom_split_eq box10672_9_gram0_run box10672_9_gram0_left_eq box10672_9_gram0_right_eq box10672_9_gram1_checked box10672_9_gram10_checked

def box10672_9 : CoherenceTree 12 := .box box10672_9_gram0

theorem box10672_9_checked : box10672_9.withAngles row10672Pattern row10672Orientation.signs row10672Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10672Pattern) (s := row10672Orientation.signs) (cuts := row10672Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box10672_9_gram0)
    box10672_9_start_eq box10672_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
