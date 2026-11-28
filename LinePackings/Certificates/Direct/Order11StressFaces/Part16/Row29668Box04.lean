module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part16.Row29668Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part16.Row29668Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29668 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29668_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29668Pattern row29668Cuts (197656654458315, 198086519524310)))).map Grid.toRows)
private def box29668_4_start : Option (Grid 11) := box29668_4_startRows.map Grid.ofRows
private theorem box29668_4_start_eq : (some (angleStart row29668Pattern row29668Cuts (197656654458315, 198086519524310))) = box29668_4_start := by decide +kernel

private def box29668_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_4_start.bind (run row29668Orientation.signs 8 0x213032102130321021539143954021303210215354712130321071532153735143909460))).map Grid.toRows)
private def box29668_4_gram0_run0 : Option (Grid 11) := box29668_4_gram0_run0Rows.map Grid.ofRows
private theorem box29668_4_gram0_run0_eq : (box29668_4_start.bind (run row29668Orientation.signs 8 0x213032102130321021539143954021303210215354712130321071532153735143909460)) = box29668_4_gram0_run0 := by decide +kernel

private def box29668_4_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_4_gram0_run0.bind (run row29668Orientation.signs 8 0x2130321021303210215391439540213032102153))).map Grid.toRows)
private def box29668_4_gram0_run8 : Option (Grid 11) := box29668_4_gram0_run8Rows.map Grid.ofRows
private theorem box29668_4_gram0_run8_eq : (box29668_4_gram0_run0.bind (run row29668Orientation.signs 8 0x2130321021303210215391439540213032102153)) = box29668_4_gram0_run8 := by decide +kernel

private def box29668_4_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_4_gram0_run8.bind (run row29668Orientation.signs 2 0x21303210))).map Grid.toRows)
private def box29668_4_gram0_run16 : Option (Grid 11) := box29668_4_gram0_run16Rows.map Grid.ofRows
private theorem box29668_4_gram0_run16_eq : (box29668_4_gram0_run8.bind (run row29668Orientation.signs 2 0x21303210)) = box29668_4_gram0_run16 := by decide +kernel

private theorem box29668_4_gram0_run : box29668_4_start.bind (run row29668Orientation.signs 18 0x213032102130321021539143954021303210215354712130321071532153735143909460) = box29668_4_gram0_run16 :=
  run_from_eq row29668Orientation.signs 8 10 0x213032102130321021539143954021303210215354712130321071532153735143909460 box29668_4_gram0_run0_eq (run_from_eq row29668Orientation.signs 8 2 0x2130321021303210215391439540213032102153 box29668_4_gram0_run8_eq (box29668_4_gram0_run16_eq))

private def box29668_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29668Orientation.signs box29668_4_gram0_run16 0 0 0 7 (115804933021494) false).map Grid.toRows)
private def box29668_4_gram0_left : Option (Grid 11) := box29668_4_gram0_leftRows.map Grid.ofRows
private theorem box29668_4_gram0_left_eq : splitChild? row29668Orientation.signs box29668_4_gram0_run16 0 0 0 7 (115804933021494) false = box29668_4_gram0_left := by decide +kernel

private def box29668_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29668Orientation.signs box29668_4_gram0_run16 0 0 0 7 (115804933021494) true).map Grid.toRows)
private def box29668_4_gram0_right : Option (Grid 11) := box29668_4_gram0_rightRows.map Grid.ofRows
private theorem box29668_4_gram0_right_eq : splitChild? row29668Orientation.signs box29668_4_gram0_run16 0 0 0 7 (115804933021494) true = box29668_4_gram0_right := by decide +kernel

private def box29668_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_4_gram0_left.bind (run row29668Orientation.signs 8 0x90544093435195415470754040755462706250626052657042765076657460727640))).map Grid.toRows)
private def box29668_4_gram1_run0 : Option (Grid 11) := box29668_4_gram1_run0Rows.map Grid.ofRows
private theorem box29668_4_gram1_run0_eq : (box29668_4_gram0_left.bind (run row29668Orientation.signs 8 0x90544093435195415470754040755462706250626052657042765076657460727640)) = box29668_4_gram1_run0 := by decide +kernel

private def box29668_4_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_4_gram1_run0.bind (run row29668Orientation.signs 8 0x905440934351954154707540407554627062))).map Grid.toRows)
private def box29668_4_gram1_run8 : Option (Grid 11) := box29668_4_gram1_run8Rows.map Grid.ofRows
private theorem box29668_4_gram1_run8_eq : (box29668_4_gram1_run0.bind (run row29668Orientation.signs 8 0x905440934351954154707540407554627062)) = box29668_4_gram1_run8 := by decide +kernel

private def box29668_4_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_4_gram1_run8.bind (run row29668Orientation.signs 1 0x9054))).map Grid.toRows)
private def box29668_4_gram1_run16 : Option (Grid 11) := box29668_4_gram1_run16Rows.map Grid.ofRows
private theorem box29668_4_gram1_run16_eq : (box29668_4_gram1_run8.bind (run row29668Orientation.signs 1 0x9054)) = box29668_4_gram1_run16 := by decide +kernel

private theorem box29668_4_gram1_run : box29668_4_gram0_left.bind (run row29668Orientation.signs 17 0x90544093435195415470754040755462706250626052657042765076657460727640) = box29668_4_gram1_run16 :=
  run_from_eq row29668Orientation.signs 8 9 0x90544093435195415470754040755462706250626052657042765076657460727640 box29668_4_gram1_run0_eq (run_from_eq row29668Orientation.signs 8 1 0x905440934351954154707540407554627062 box29668_4_gram1_run8_eq (box29668_4_gram1_run16_eq))

def box29668_4_gram1 : Tree 11 := .close 17 0x90544093435195415470754040755462706250626052657042765076657460727640
private theorem box29668_4_gram1_checked : box29668_4_gram1.checkToFrom row29668Orientation.signs (fun _ => false) box29668_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box29668_4_gram1_run (by decide +kernel)

private def box29668_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_4_gram0_right.bind (run row29668Orientation.signs 6 0x502121303210215321303210))).map Grid.toRows)
private def box29668_4_gram2_run0 : Option (Grid 11) := box29668_4_gram2_run0Rows.map Grid.ofRows
private theorem box29668_4_gram2_run0_eq : (box29668_4_gram0_right.bind (run row29668Orientation.signs 6 0x502121303210215321303210)) = box29668_4_gram2_run0 := by decide +kernel

private theorem box29668_4_gram2_run : box29668_4_gram0_right.bind (run row29668Orientation.signs 6 0x502121303210215321303210) = box29668_4_gram2_run0 :=
  box29668_4_gram2_run0_eq

private def box29668_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29668Orientation.signs box29668_4_gram2_run0 0 0 1 7 (-68609999126884) false).map Grid.toRows)
private def box29668_4_gram2_left : Option (Grid 11) := box29668_4_gram2_leftRows.map Grid.ofRows
private theorem box29668_4_gram2_left_eq : splitChild? row29668Orientation.signs box29668_4_gram2_run0 0 0 1 7 (-68609999126884) false = box29668_4_gram2_left := by decide +kernel

private def box29668_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29668Orientation.signs box29668_4_gram2_run0 0 0 1 7 (-68609999126884) true).map Grid.toRows)
private def box29668_4_gram2_right : Option (Grid 11) := box29668_4_gram2_rightRows.map Grid.ofRows
private theorem box29668_4_gram2_right_eq : splitChild? row29668Orientation.signs box29668_4_gram2_run0 0 0 1 7 (-68609999126884) true = box29668_4_gram2_right := by decide +kernel

private def box29668_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_4_gram2_left.bind (run row29668Orientation.signs 8 0x419797a5a7858594719491749854975491548571847154717190954091759754978375327032547173519741))).map Grid.toRows)
private def box29668_4_gram3_run0 : Option (Grid 11) := box29668_4_gram3_run0Rows.map Grid.ofRows
private theorem box29668_4_gram3_run0_eq : (box29668_4_gram2_left.bind (run row29668Orientation.signs 8 0x419797a5a7858594719491749854975491548571847154717190954091759754978375327032547173519741)) = box29668_4_gram3_run0 := by decide +kernel

private def box29668_4_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_4_gram3_run0.bind (run row29668Orientation.signs 8 0x419797a5a78585947194917498549754915485718471547171909540))).map Grid.toRows)
private def box29668_4_gram3_run8 : Option (Grid 11) := box29668_4_gram3_run8Rows.map Grid.ofRows
private theorem box29668_4_gram3_run8_eq : (box29668_4_gram3_run0.bind (run row29668Orientation.signs 8 0x419797a5a78585947194917498549754915485718471547171909540)) = box29668_4_gram3_run8 := by decide +kernel

private def box29668_4_gram3_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_4_gram3_run8.bind (run row29668Orientation.signs 6 0x419797a5a785859471949174))).map Grid.toRows)
private def box29668_4_gram3_run16 : Option (Grid 11) := box29668_4_gram3_run16Rows.map Grid.ofRows
private theorem box29668_4_gram3_run16_eq : (box29668_4_gram3_run8.bind (run row29668Orientation.signs 6 0x419797a5a785859471949174)) = box29668_4_gram3_run16 := by decide +kernel

private theorem box29668_4_gram3_run : box29668_4_gram2_left.bind (run row29668Orientation.signs 22 0x419797a5a7858594719491749854975491548571847154717190954091759754978375327032547173519741) = box29668_4_gram3_run16 :=
  run_from_eq row29668Orientation.signs 8 14 0x419797a5a7858594719491749854975491548571847154717190954091759754978375327032547173519741 box29668_4_gram3_run0_eq (run_from_eq row29668Orientation.signs 8 6 0x419797a5a78585947194917498549754915485718471547171909540 box29668_4_gram3_run8_eq (box29668_4_gram3_run16_eq))

def box29668_4_gram3 : Tree 11 := .close 22 0x419797a5a7858594719491749854975491548571847154717190954091759754978375327032547173519741
private theorem box29668_4_gram3_checked : box29668_4_gram3.checkToFrom row29668Orientation.signs (fun _ => false) box29668_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box29668_4_gram3_run (by decide +kernel)

private def box29668_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_4_gram2_right.bind (run row29668Orientation.signs 3 0xa781a1858571))).map Grid.toRows)
private def box29668_4_gram4_run0 : Option (Grid 11) := box29668_4_gram4_run0Rows.map Grid.ofRows
private theorem box29668_4_gram4_run0_eq : (box29668_4_gram2_right.bind (run row29668Orientation.signs 3 0xa781a1858571)) = box29668_4_gram4_run0 := by decide +kernel

private theorem box29668_4_gram4_run : box29668_4_gram2_right.bind (run row29668Orientation.signs 3 0xa781a1858571) = box29668_4_gram4_run0 :=
  box29668_4_gram4_run0_eq

private def box29668_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29668Orientation.signs box29668_4_gram4_run0 0 0 0 7 (156945726272902) false).map Grid.toRows)
private def box29668_4_gram4_left : Option (Grid 11) := box29668_4_gram4_leftRows.map Grid.ofRows
private theorem box29668_4_gram4_left_eq : splitChild? row29668Orientation.signs box29668_4_gram4_run0 0 0 0 7 (156945726272902) false = box29668_4_gram4_left := by decide +kernel

private def box29668_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29668Orientation.signs box29668_4_gram4_run0 0 0 0 7 (156945726272902) true).map Grid.toRows)
private def box29668_4_gram4_right : Option (Grid 11) := box29668_4_gram4_rightRows.map Grid.ofRows
private theorem box29668_4_gram4_right_eq : splitChild? row29668Orientation.signs box29668_4_gram4_run0 0 0 0 7 (156945726272902) true = box29668_4_gram4_right := by decide +kernel

private def box29668_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_4_gram4_left.bind (run row29668Orientation.signs 1 0x7120))).map Grid.toRows)
private def box29668_4_gram5_run0 : Option (Grid 11) := box29668_4_gram5_run0Rows.map Grid.ofRows
private theorem box29668_4_gram5_run0_eq : (box29668_4_gram4_left.bind (run row29668Orientation.signs 1 0x7120)) = box29668_4_gram5_run0 := by decide +kernel

private theorem box29668_4_gram5_run : box29668_4_gram4_left.bind (run row29668Orientation.signs 1 0x7120) = box29668_4_gram5_run0 :=
  box29668_4_gram5_run0_eq

private def box29668_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29668Orientation.signs box29668_4_gram5_run0 0 0 1 7 (-34613724159803) false).map Grid.toRows)
private def box29668_4_gram5_left : Option (Grid 11) := box29668_4_gram5_leftRows.map Grid.ofRows
private theorem box29668_4_gram5_left_eq : splitChild? row29668Orientation.signs box29668_4_gram5_run0 0 0 1 7 (-34613724159803) false = box29668_4_gram5_left := by decide +kernel

private def box29668_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29668Orientation.signs box29668_4_gram5_run0 0 0 1 7 (-34613724159803) true).map Grid.toRows)
private def box29668_4_gram5_right : Option (Grid 11) := box29668_4_gram5_rightRows.map Grid.ofRows
private theorem box29668_4_gram5_right_eq : splitChild? row29668Orientation.signs box29668_4_gram5_run0 0 0 1 7 (-34613724159803) true = box29668_4_gram5_right := by decide +kernel

private def box29668_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_4_gram5_left.bind (run row29668Orientation.signs 8 0x91749143978143519841974197a5915484715471))).map Grid.toRows)
private def box29668_4_gram6_run0 : Option (Grid 11) := box29668_4_gram6_run0Rows.map Grid.ofRows
private theorem box29668_4_gram6_run0_eq : (box29668_4_gram5_left.bind (run row29668Orientation.signs 8 0x91749143978143519841974197a5915484715471)) = box29668_4_gram6_run0 := by decide +kernel

private def box29668_4_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_4_gram6_run0.bind (run row29668Orientation.signs 2 0x91749143))).map Grid.toRows)
private def box29668_4_gram6_run8 : Option (Grid 11) := box29668_4_gram6_run8Rows.map Grid.ofRows
private theorem box29668_4_gram6_run8_eq : (box29668_4_gram6_run0.bind (run row29668Orientation.signs 2 0x91749143)) = box29668_4_gram6_run8 := by decide +kernel

private theorem box29668_4_gram6_run : box29668_4_gram5_left.bind (run row29668Orientation.signs 10 0x91749143978143519841974197a5915484715471) = box29668_4_gram6_run8 :=
  run_from_eq row29668Orientation.signs 8 2 0x91749143978143519841974197a5915484715471 box29668_4_gram6_run0_eq (box29668_4_gram6_run8_eq)

def box29668_4_gram6 : Tree 11 := .close 10 0x91749143978143519841974197a5915484715471
private theorem box29668_4_gram6_checked : box29668_4_gram6.checkToFrom row29668Orientation.signs (fun _ => false) box29668_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box29668_4_gram6_run (by decide +kernel)

private def box29668_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_4_gram5_right.bind (run row29668Orientation.signs 4 0x7210705150212170))).map Grid.toRows)
private def box29668_4_gram7_run0 : Option (Grid 11) := box29668_4_gram7_run0Rows.map Grid.ofRows
private theorem box29668_4_gram7_run0_eq : (box29668_4_gram5_right.bind (run row29668Orientation.signs 4 0x7210705150212170)) = box29668_4_gram7_run0 := by decide +kernel

private theorem box29668_4_gram7_run : box29668_4_gram5_right.bind (run row29668Orientation.signs 4 0x7210705150212170) = box29668_4_gram7_run0 :=
  box29668_4_gram7_run0_eq

def box29668_4_gram7 : Tree 11 := .close 4 0x7210705150212170
private theorem box29668_4_gram7_checked : box29668_4_gram7.checkToFrom row29668Orientation.signs (fun _ => false) box29668_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box29668_4_gram7_run (by decide +kernel)

def box29668_4_gram5 : Tree 11 := .split 1 0x7120 1 7 (-34613724159803) box29668_4_gram6 box29668_4_gram7
private theorem box29668_4_gram5_checked : box29668_4_gram5.checkToFrom row29668Orientation.signs (fun _ => false) box29668_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box29668_4_gram5_run box29668_4_gram5_left_eq box29668_4_gram5_right_eq box29668_4_gram6_checked box29668_4_gram7_checked

private theorem box29668_4_gram8_run : box29668_4_gram4_right.bind (run row29668Orientation.signs 0 0x0) = box29668_4_gram4_right :=
  run_from_zero row29668Orientation.signs 0 box29668_4_gram4_right

private def box29668_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29668Orientation.signs box29668_4_gram4_right 0 0 1 7 (-32365472960195) false).map Grid.toRows)
private def box29668_4_gram8_left : Option (Grid 11) := box29668_4_gram8_leftRows.map Grid.ofRows
private theorem box29668_4_gram8_left_eq : splitChild? row29668Orientation.signs box29668_4_gram4_right 0 0 1 7 (-32365472960195) false = box29668_4_gram8_left := by decide +kernel

private def box29668_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29668Orientation.signs box29668_4_gram4_right 0 0 1 7 (-32365472960195) true).map Grid.toRows)
private def box29668_4_gram8_right : Option (Grid 11) := box29668_4_gram8_rightRows.map Grid.ofRows
private theorem box29668_4_gram8_right_eq : splitChild? row29668Orientation.signs box29668_4_gram4_right 0 0 1 7 (-32365472960195) true = box29668_4_gram8_right := by decide +kernel

private def box29668_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_4_gram8_left.bind (run row29668Orientation.signs 8 0x91749154978197419840954097a5915484715471))).map Grid.toRows)
private def box29668_4_gram9_run0 : Option (Grid 11) := box29668_4_gram9_run0Rows.map Grid.ofRows
private theorem box29668_4_gram9_run0_eq : (box29668_4_gram8_left.bind (run row29668Orientation.signs 8 0x91749154978197419840954097a5915484715471)) = box29668_4_gram9_run0 := by decide +kernel

private def box29668_4_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_4_gram9_run0.bind (run row29668Orientation.signs 2 0x91749154))).map Grid.toRows)
private def box29668_4_gram9_run8 : Option (Grid 11) := box29668_4_gram9_run8Rows.map Grid.ofRows
private theorem box29668_4_gram9_run8_eq : (box29668_4_gram9_run0.bind (run row29668Orientation.signs 2 0x91749154)) = box29668_4_gram9_run8 := by decide +kernel

private theorem box29668_4_gram9_run : box29668_4_gram8_left.bind (run row29668Orientation.signs 10 0x91749154978197419840954097a5915484715471) = box29668_4_gram9_run8 :=
  run_from_eq row29668Orientation.signs 8 2 0x91749154978197419840954097a5915484715471 box29668_4_gram9_run0_eq (box29668_4_gram9_run8_eq)

def box29668_4_gram9 : Tree 11 := .close 10 0x91749154978197419840954097a5915484715471
private theorem box29668_4_gram9_checked : box29668_4_gram9.checkToFrom row29668Orientation.signs (fun _ => false) box29668_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box29668_4_gram9_run (by decide +kernel)

private def box29668_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_4_gram8_right.bind (run row29668Orientation.signs 8 0x40a9a09797a5a475a493a083a352a052a781a281a1758094a781847182719741))).map Grid.toRows)
private def box29668_4_gram10_run0 : Option (Grid 11) := box29668_4_gram10_run0Rows.map Grid.ofRows
private theorem box29668_4_gram10_run0_eq : (box29668_4_gram8_right.bind (run row29668Orientation.signs 8 0x40a9a09797a5a475a493a083a352a052a781a281a1758094a781847182719741)) = box29668_4_gram10_run0 := by decide +kernel

private def box29668_4_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_4_gram10_run0.bind (run row29668Orientation.signs 8 0x40a9a09797a5a475a493a083a352a052))).map Grid.toRows)
private def box29668_4_gram10_run8 : Option (Grid 11) := box29668_4_gram10_run8Rows.map Grid.ofRows
private theorem box29668_4_gram10_run8_eq : (box29668_4_gram10_run0.bind (run row29668Orientation.signs 8 0x40a9a09797a5a475a493a083a352a052)) = box29668_4_gram10_run8 := by decide +kernel

private theorem box29668_4_gram10_run : box29668_4_gram8_right.bind (run row29668Orientation.signs 16 0x40a9a09797a5a475a493a083a352a052a781a281a1758094a781847182719741) = box29668_4_gram10_run8 :=
  run_from_eq row29668Orientation.signs 8 8 0x40a9a09797a5a475a493a083a352a052a781a281a1758094a781847182719741 box29668_4_gram10_run0_eq (box29668_4_gram10_run8_eq)

def box29668_4_gram10 : Tree 11 := .close 16 0x40a9a09797a5a475a493a083a352a052a781a281a1758094a781847182719741
private theorem box29668_4_gram10_checked : box29668_4_gram10.checkToFrom row29668Orientation.signs (fun _ => false) box29668_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box29668_4_gram10_run (by decide +kernel)

def box29668_4_gram8 : Tree 11 := .split 0 0x0 1 7 (-32365472960195) box29668_4_gram9 box29668_4_gram10
private theorem box29668_4_gram8_checked : box29668_4_gram8.checkToFrom row29668Orientation.signs (fun _ => false) box29668_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box29668_4_gram8_run box29668_4_gram8_left_eq box29668_4_gram8_right_eq box29668_4_gram9_checked box29668_4_gram10_checked

def box29668_4_gram4 : Tree 11 := .split 3 0xa781a1858571 0 7 (156945726272902) box29668_4_gram5 box29668_4_gram8
private theorem box29668_4_gram4_checked : box29668_4_gram4.checkToFrom row29668Orientation.signs (fun _ => false) box29668_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box29668_4_gram4_run box29668_4_gram4_left_eq box29668_4_gram4_right_eq box29668_4_gram5_checked box29668_4_gram8_checked

def box29668_4_gram2 : Tree 11 := .split 6 0x502121303210215321303210 1 7 (-68609999126884) box29668_4_gram3 box29668_4_gram4
private theorem box29668_4_gram2_checked : box29668_4_gram2.checkToFrom row29668Orientation.signs (fun _ => false) box29668_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box29668_4_gram2_run box29668_4_gram2_left_eq box29668_4_gram2_right_eq box29668_4_gram3_checked box29668_4_gram4_checked

def box29668_4_gram0 : Tree 11 := .split 18 0x213032102130321021539143954021303210215354712130321071532153735143909460 0 7 (115804933021494) box29668_4_gram1 box29668_4_gram2
private theorem box29668_4_gram0_checked : box29668_4_gram0.checkToFrom row29668Orientation.signs (fun _ => false) box29668_4_start = true :=
  Tree.checkToFrom_split_eq box29668_4_gram0_run box29668_4_gram0_left_eq box29668_4_gram0_right_eq box29668_4_gram1_checked box29668_4_gram2_checked

def box29668_4 : CoherenceTree 11 := .box box29668_4_gram0

theorem box29668_4_checked : box29668_4.withAngles row29668Pattern row29668Orientation.signs row29668Cuts
    (fun _ _ => false) (197656654458315, 198086519524310) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29668Pattern) (s := row29668Orientation.signs) (cuts := row29668Cuts)
    (finish := (fun _ _ => false)) (b := (197656654458315, 198086519524310)) (t := box29668_4_gram0)
    box29668_4_start_eq box29668_4_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
