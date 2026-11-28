module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11986 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11986_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11986Pattern row11986Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box11986_1_start : Option (Grid 12) := box11986_1_startRows.map Grid.ofRows
private theorem box11986_1_start_eq : (some (angleStart row11986Pattern row11986Cuts (204157319045446, 204526754952379))) = box11986_1_start := by decide +kernel

private def box11986_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_1_start.bind (run row11986Orientation.signs 8 0x2130b5a8a38551737053b07240313270))).map Grid.toRows)
private def box11986_1_gram0_run0 : Option (Grid 12) := box11986_1_gram0_run0Rows.map Grid.ofRows
private theorem box11986_1_gram0_run0_eq : (box11986_1_start.bind (run row11986Orientation.signs 8 0x2130b5a8a38551737053b07240313270)) = box11986_1_gram0_run0 := by decide +kernel

private theorem box11986_1_gram0_run : box11986_1_start.bind (run row11986Orientation.signs 8 0x2130b5a8a38551737053b07240313270) = box11986_1_gram0_run0 :=
  box11986_1_gram0_run0_eq

private def box11986_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_1_gram0_run0 0 0 0 10 (52978220620881) false).map Grid.toRows)
private def box11986_1_gram0_left : Option (Grid 12) := box11986_1_gram0_leftRows.map Grid.ofRows
private theorem box11986_1_gram0_left_eq : splitChild? row11986Orientation.signs box11986_1_gram0_run0 0 0 0 10 (52978220620881) false = box11986_1_gram0_left := by decide +kernel

private def box11986_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_1_gram0_run0 0 0 0 10 (52978220620881) true).map Grid.toRows)
private def box11986_1_gram0_right : Option (Grid 12) := box11986_1_gram0_rightRows.map Grid.ofRows
private theorem box11986_1_gram0_right_eq : splitChild? row11986Orientation.signs box11986_1_gram0_run0 0 0 0 10 (52978220620881) true = box11986_1_gram0_right := by decide +kernel

private def box11986_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_1_gram0_left.bind (run row11986Orientation.signs 5 0xa053a37550a3a783a320))).map Grid.toRows)
private def box11986_1_gram1_run0 : Option (Grid 12) := box11986_1_gram1_run0Rows.map Grid.ofRows
private theorem box11986_1_gram1_run0_eq : (box11986_1_gram0_left.bind (run row11986Orientation.signs 5 0xa053a37550a3a783a320)) = box11986_1_gram1_run0 := by decide +kernel

private theorem box11986_1_gram1_run : box11986_1_gram0_left.bind (run row11986Orientation.signs 5 0xa053a37550a3a783a320) = box11986_1_gram1_run0 :=
  box11986_1_gram1_run0_eq

private def box11986_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_1_gram1_run0 0 0 0 10 (-22491697051919) false).map Grid.toRows)
private def box11986_1_gram1_left : Option (Grid 12) := box11986_1_gram1_leftRows.map Grid.ofRows
private theorem box11986_1_gram1_left_eq : splitChild? row11986Orientation.signs box11986_1_gram1_run0 0 0 0 10 (-22491697051919) false = box11986_1_gram1_left := by decide +kernel

private def box11986_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_1_gram1_run0 0 0 0 10 (-22491697051919) true).map Grid.toRows)
private def box11986_1_gram1_right : Option (Grid 12) := box11986_1_gram1_rightRows.map Grid.ofRows
private theorem box11986_1_gram1_right_eq : splitChild? row11986Orientation.signs box11986_1_gram1_run0 0 0 0 10 (-22491697051919) true = box11986_1_gram1_right := by decide +kernel

private def box11986_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_1_gram1_left.bind (run row11986Orientation.signs 5 0xa320321021a0a130a320))).map Grid.toRows)
private def box11986_1_gram2_run0 : Option (Grid 12) := box11986_1_gram2_run0Rows.map Grid.ofRows
private theorem box11986_1_gram2_run0_eq : (box11986_1_gram1_left.bind (run row11986Orientation.signs 5 0xa320321021a0a130a320)) = box11986_1_gram2_run0 := by decide +kernel

private theorem box11986_1_gram2_run : box11986_1_gram1_left.bind (run row11986Orientation.signs 5 0xa320321021a0a130a320) = box11986_1_gram2_run0 :=
  box11986_1_gram2_run0_eq

def box11986_1_gram2 : Tree 12 := .close 5 0xa320321021a0a130a320
private theorem box11986_1_gram2_checked : box11986_1_gram2.checkToFrom row11986Orientation.signs (fun _ => false) box11986_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box11986_1_gram2_run (by decide +kernel)

private theorem box11986_1_gram3_run : box11986_1_gram1_right.bind (run row11986Orientation.signs 0 0x0) = box11986_1_gram1_right :=
  run_from_zero row11986Orientation.signs 0 box11986_1_gram1_right

private def box11986_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_1_gram1_right 0 0 0 5 (80539524570257) false).map Grid.toRows)
private def box11986_1_gram3_left : Option (Grid 12) := box11986_1_gram3_leftRows.map Grid.ofRows
private theorem box11986_1_gram3_left_eq : splitChild? row11986Orientation.signs box11986_1_gram1_right 0 0 0 5 (80539524570257) false = box11986_1_gram3_left := by decide +kernel

private def box11986_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_1_gram1_right 0 0 0 5 (80539524570257) true).map Grid.toRows)
private def box11986_1_gram3_right : Option (Grid 12) := box11986_1_gram3_rightRows.map Grid.ofRows
private theorem box11986_1_gram3_right_eq : splitChild? row11986Orientation.signs box11986_1_gram1_right 0 0 0 5 (80539524570257) true = box11986_1_gram3_right := by decide +kernel

private def box11986_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_1_gram3_left.bind (run row11986Orientation.signs 6 0x532032102130321021505130))).map Grid.toRows)
private def box11986_1_gram4_run0 : Option (Grid 12) := box11986_1_gram4_run0Rows.map Grid.ofRows
private theorem box11986_1_gram4_run0_eq : (box11986_1_gram3_left.bind (run row11986Orientation.signs 6 0x532032102130321021505130)) = box11986_1_gram4_run0 := by decide +kernel

private theorem box11986_1_gram4_run : box11986_1_gram3_left.bind (run row11986Orientation.signs 6 0x532032102130321021505130) = box11986_1_gram4_run0 :=
  box11986_1_gram4_run0_eq

def box11986_1_gram4 : Tree 12 := .close 6 0x532032102130321021505130
private theorem box11986_1_gram4_checked : box11986_1_gram4.checkToFrom row11986Orientation.signs (fun _ => false) box11986_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box11986_1_gram4_run (by decide +kernel)

private theorem box11986_1_gram5_run : box11986_1_gram3_right.bind (run row11986Orientation.signs 0 0x0) = box11986_1_gram3_right :=
  run_from_zero row11986Orientation.signs 0 box11986_1_gram3_right

private def box11986_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_1_gram3_right 0 0 0 10 (15343728512100) false).map Grid.toRows)
private def box11986_1_gram5_left : Option (Grid 12) := box11986_1_gram5_leftRows.map Grid.ofRows
private theorem box11986_1_gram5_left_eq : splitChild? row11986Orientation.signs box11986_1_gram3_right 0 0 0 10 (15343728512100) false = box11986_1_gram5_left := by decide +kernel

private def box11986_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_1_gram3_right 0 0 0 10 (15343728512100) true).map Grid.toRows)
private def box11986_1_gram5_right : Option (Grid 12) := box11986_1_gram5_rightRows.map Grid.ofRows
private theorem box11986_1_gram5_right_eq : splitChild? row11986Orientation.signs box11986_1_gram3_right 0 0 0 10 (15343728512100) true = box11986_1_gram5_right := by decide +kernel

private def box11986_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_1_gram5_left.bind (run row11986Orientation.signs 5 0xa041a130a041a130a320))).map Grid.toRows)
private def box11986_1_gram6_run0 : Option (Grid 12) := box11986_1_gram6_run0Rows.map Grid.ofRows
private theorem box11986_1_gram6_run0_eq : (box11986_1_gram5_left.bind (run row11986Orientation.signs 5 0xa041a130a041a130a320)) = box11986_1_gram6_run0 := by decide +kernel

private theorem box11986_1_gram6_run : box11986_1_gram5_left.bind (run row11986Orientation.signs 5 0xa041a130a041a130a320) = box11986_1_gram6_run0 :=
  box11986_1_gram6_run0_eq

def box11986_1_gram6 : Tree 12 := .close 5 0xa041a130a041a130a320
private theorem box11986_1_gram6_checked : box11986_1_gram6.checkToFrom row11986Orientation.signs (fun _ => false) box11986_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box11986_1_gram6_run (by decide +kernel)

private def box11986_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_1_gram5_right.bind (run row11986Orientation.signs 32 0xa194a98391727132a341934143a032a0a340a14021304310917271329271403143a032a02130a32043987285a25382539372927184a032a021a07285a253825332a02130a320431091a480a3a25340a182a032a0a250a130))).map Grid.toRows)
private def box11986_1_gram7_run0 : Option (Grid 12) := box11986_1_gram7_run0Rows.map Grid.ofRows
private theorem box11986_1_gram7_run0_eq : (box11986_1_gram5_right.bind (run row11986Orientation.signs 32 0xa194a98391727132a341934143a032a0a340a14021304310917271329271403143a032a02130a32043987285a25382539372927184a032a021a07285a253825332a02130a320431091a480a3a25340a182a032a0a250a130)) = box11986_1_gram7_run0 := by decide +kernel

private def box11986_1_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_1_gram7_run0.bind (run row11986Orientation.signs 12 0xa194a98391727132a341934143a032a0a340a14021304310))).map Grid.toRows)
private def box11986_1_gram7_run32 : Option (Grid 12) := box11986_1_gram7_run32Rows.map Grid.ofRows
private theorem box11986_1_gram7_run32_eq : (box11986_1_gram7_run0.bind (run row11986Orientation.signs 12 0xa194a98391727132a341934143a032a0a340a14021304310)) = box11986_1_gram7_run32 := by decide +kernel

private theorem box11986_1_gram7_run : box11986_1_gram5_right.bind (run row11986Orientation.signs 44 0xa194a98391727132a341934143a032a0a340a14021304310917271329271403143a032a02130a32043987285a25382539372927184a032a021a07285a253825332a02130a320431091a480a3a25340a182a032a0a250a130) = box11986_1_gram7_run32 :=
  run_from_eq row11986Orientation.signs 32 12 0xa194a98391727132a341934143a032a0a340a14021304310917271329271403143a032a02130a32043987285a25382539372927184a032a021a07285a253825332a02130a320431091a480a3a25340a182a032a0a250a130 box11986_1_gram7_run0_eq (box11986_1_gram7_run32_eq)

def box11986_1_gram7 : Tree 12 := .close 44 0xa194a98391727132a341934143a032a0a340a14021304310917271329271403143a032a02130a32043987285a25382539372927184a032a021a07285a253825332a02130a320431091a480a3a25340a182a032a0a250a130
private theorem box11986_1_gram7_checked : box11986_1_gram7.checkToFrom row11986Orientation.signs (fun _ => false) box11986_1_gram5_right = true :=
  Tree.checkToFrom_close_eq box11986_1_gram7_run (by decide +kernel)

def box11986_1_gram5 : Tree 12 := .split 0 0x0 0 10 (15343728512100) box11986_1_gram6 box11986_1_gram7
private theorem box11986_1_gram5_checked : box11986_1_gram5.checkToFrom row11986Orientation.signs (fun _ => false) box11986_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box11986_1_gram5_run box11986_1_gram5_left_eq box11986_1_gram5_right_eq box11986_1_gram6_checked box11986_1_gram7_checked

def box11986_1_gram3 : Tree 12 := .split 0 0x0 0 5 (80539524570257) box11986_1_gram4 box11986_1_gram5
private theorem box11986_1_gram3_checked : box11986_1_gram3.checkToFrom row11986Orientation.signs (fun _ => false) box11986_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box11986_1_gram3_run box11986_1_gram3_left_eq box11986_1_gram3_right_eq box11986_1_gram4_checked box11986_1_gram5_checked

def box11986_1_gram1 : Tree 12 := .split 5 0xa053a37550a3a783a320 0 10 (-22491697051919) box11986_1_gram2 box11986_1_gram3
private theorem box11986_1_gram1_checked : box11986_1_gram1.checkToFrom row11986Orientation.signs (fun _ => false) box11986_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box11986_1_gram1_run box11986_1_gram1_left_eq box11986_1_gram1_right_eq box11986_1_gram2_checked box11986_1_gram3_checked

private theorem box11986_1_gram8_run : box11986_1_gram0_right.bind (run row11986Orientation.signs 0 0x0) = box11986_1_gram0_right :=
  run_from_zero row11986Orientation.signs 0 box11986_1_gram0_right

private def box11986_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_1_gram0_right 0 0 0 5 (105009358350744) false).map Grid.toRows)
private def box11986_1_gram8_left : Option (Grid 12) := box11986_1_gram8_leftRows.map Grid.ofRows
private theorem box11986_1_gram8_left_eq : splitChild? row11986Orientation.signs box11986_1_gram0_right 0 0 0 5 (105009358350744) false = box11986_1_gram8_left := by decide +kernel

private def box11986_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_1_gram0_right 0 0 0 5 (105009358350744) true).map Grid.toRows)
private def box11986_1_gram8_right : Option (Grid 12) := box11986_1_gram8_rightRows.map Grid.ofRows
private theorem box11986_1_gram8_right_eq : splitChild? row11986Orientation.signs box11986_1_gram0_right 0 0 0 5 (105009358350744) true = box11986_1_gram8_right := by decide +kernel

private def box11986_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_1_gram8_left.bind (run row11986Orientation.signs 3 0x213032707085))).map Grid.toRows)
private def box11986_1_gram9_run0 : Option (Grid 12) := box11986_1_gram9_run0Rows.map Grid.ofRows
private theorem box11986_1_gram9_run0_eq : (box11986_1_gram8_left.bind (run row11986Orientation.signs 3 0x213032707085)) = box11986_1_gram9_run0 := by decide +kernel

private theorem box11986_1_gram9_run : box11986_1_gram8_left.bind (run row11986Orientation.signs 3 0x213032707085) = box11986_1_gram9_run0 :=
  box11986_1_gram9_run0_eq

private def box11986_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_1_gram9_run0 0 0 0 10 (128752487786630) false).map Grid.toRows)
private def box11986_1_gram9_left : Option (Grid 12) := box11986_1_gram9_leftRows.map Grid.ofRows
private theorem box11986_1_gram9_left_eq : splitChild? row11986Orientation.signs box11986_1_gram9_run0 0 0 0 10 (128752487786630) false = box11986_1_gram9_left := by decide +kernel

private def box11986_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_1_gram9_run0 0 0 0 10 (128752487786630) true).map Grid.toRows)
private def box11986_1_gram9_right : Option (Grid 12) := box11986_1_gram9_rightRows.map Grid.ofRows
private theorem box11986_1_gram9_right_eq : splitChild? row11986Orientation.signs box11986_1_gram9_run0 0 0 0 10 (128752487786630) true = box11986_1_gram9_right := by decide +kernel

private def box11986_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_1_gram9_left.bind (run row11986Orientation.signs 3 0xa310a130a310))).map Grid.toRows)
private def box11986_1_gram10_run0 : Option (Grid 12) := box11986_1_gram10_run0Rows.map Grid.ofRows
private theorem box11986_1_gram10_run0_eq : (box11986_1_gram9_left.bind (run row11986Orientation.signs 3 0xa310a130a310)) = box11986_1_gram10_run0 := by decide +kernel

private theorem box11986_1_gram10_run : box11986_1_gram9_left.bind (run row11986Orientation.signs 3 0xa310a130a310) = box11986_1_gram10_run0 :=
  box11986_1_gram10_run0_eq

private def box11986_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_1_gram10_run0 0 0 0 5 (59845046290192) false).map Grid.toRows)
private def box11986_1_gram10_left : Option (Grid 12) := box11986_1_gram10_leftRows.map Grid.ofRows
private theorem box11986_1_gram10_left_eq : splitChild? row11986Orientation.signs box11986_1_gram10_run0 0 0 0 5 (59845046290192) false = box11986_1_gram10_left := by decide +kernel

private def box11986_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_1_gram10_run0 0 0 0 5 (59845046290192) true).map Grid.toRows)
private def box11986_1_gram10_right : Option (Grid 12) := box11986_1_gram10_rightRows.map Grid.ofRows
private theorem box11986_1_gram10_right_eq : splitChild? row11986Orientation.signs box11986_1_gram10_run0 0 0 0 5 (59845046290192) true = box11986_1_gram10_right := by decide +kernel

private def box11986_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_1_gram10_left.bind (run row11986Orientation.signs 4 0x105350a151305120))).map Grid.toRows)
private def box11986_1_gram11_run0 : Option (Grid 12) := box11986_1_gram11_run0Rows.map Grid.ofRows
private theorem box11986_1_gram11_run0_eq : (box11986_1_gram10_left.bind (run row11986Orientation.signs 4 0x105350a151305120)) = box11986_1_gram11_run0 := by decide +kernel

private theorem box11986_1_gram11_run : box11986_1_gram10_left.bind (run row11986Orientation.signs 4 0x105350a151305120) = box11986_1_gram11_run0 :=
  box11986_1_gram11_run0_eq

def box11986_1_gram11 : Tree 12 := .close 4 0x105350a151305120
private theorem box11986_1_gram11_checked : box11986_1_gram11.checkToFrom row11986Orientation.signs (fun _ => false) box11986_1_gram10_left = true :=
  Tree.checkToFrom_close_eq box11986_1_gram11_run (by decide +kernel)

private def box11986_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_1_gram10_right.bind (run row11986Orientation.signs 32 0x954393b2b392b972b372b962953293814381b271927154a0849043505430213043103210b1a82197b296a87591a4a194819454a350a371838073a753a0539172906270328491b9719271a941a341403184a0a980b1804350a1307130213043103210b1a87285a87591a481948073a7538253a05391726072906270329271a9414031a32184a054a043a0b180a350a1307130213043103210b0a87285a87591a481948073a753a2538253a05391726072a73270324051a941a32184a0a180a350713021303210728591a48073a2538253a05370539172513292718271a180a35032502130a3103210708591a48153a053405154a0a350a15021505130))).map Grid.toRows)
private def box11986_1_gram12_run0 : Option (Grid 12) := box11986_1_gram12_run0Rows.map Grid.ofRows
private theorem box11986_1_gram12_run0_eq : (box11986_1_gram10_right.bind (run row11986Orientation.signs 32 0x954393b2b392b972b372b962953293814381b271927154a0849043505430213043103210b1a82197b296a87591a4a194819454a350a371838073a753a0539172906270328491b9719271a941a341403184a0a980b1804350a1307130213043103210b1a87285a87591a481948073a7538253a05391726072906270329271a9414031a32184a054a043a0b180a350a1307130213043103210b0a87285a87591a481948073a753a2538253a05391726072a73270324051a941a32184a0a180a350713021303210728591a48073a2538253a05370539172513292718271a180a35032502130a3103210708591a48153a053405154a0a350a15021505130)) = box11986_1_gram12_run0 := by decide +kernel

private def box11986_1_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_1_gram12_run0.bind (run row11986Orientation.signs 32 0x954393b2b392b972b372b962953293814381b271927154a0849043505430213043103210b1a82197b296a87591a4a194819454a350a371838073a753a0539172906270328491b9719271a941a341403184a0a980b1804350a1307130213043103210b1a87285a87591a481948073a7538253a05391726072906270329271a9414031a32184a054a043a0b180a350a1307130213043103210b0a87285a87591a481948073a753a2538253a05391726072a73270324051a941a32184a0))).map Grid.toRows)
private def box11986_1_gram12_run32 : Option (Grid 12) := box11986_1_gram12_run32Rows.map Grid.ofRows
private theorem box11986_1_gram12_run32_eq : (box11986_1_gram12_run0.bind (run row11986Orientation.signs 32 0x954393b2b392b972b372b962953293814381b271927154a0849043505430213043103210b1a82197b296a87591a4a194819454a350a371838073a753a0539172906270328491b9719271a941a341403184a0a980b1804350a1307130213043103210b1a87285a87591a481948073a7538253a05391726072906270329271a9414031a32184a054a043a0b180a350a1307130213043103210b0a87285a87591a481948073a753a2538253a05391726072a73270324051a941a32184a0)) = box11986_1_gram12_run32 := by decide +kernel

private def box11986_1_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_1_gram12_run32.bind (run row11986Orientation.signs 32 0x954393b2b392b972b372b962953293814381b271927154a0849043505430213043103210b1a82197b296a87591a4a194819454a350a371838073a753a0539172906270328491b9719271a941a341403184a0a980b1804350a1307130213043103210b1a87285a87591a481948073a7538253a0539172607290627032))).map Grid.toRows)
private def box11986_1_gram12_run64 : Option (Grid 12) := box11986_1_gram12_run64Rows.map Grid.ofRows
private theorem box11986_1_gram12_run64_eq : (box11986_1_gram12_run32.bind (run row11986Orientation.signs 32 0x954393b2b392b972b372b962953293814381b271927154a0849043505430213043103210b1a82197b296a87591a4a194819454a350a371838073a753a0539172906270328491b9719271a941a341403184a0a980b1804350a1307130213043103210b1a87285a87591a481948073a7538253a0539172607290627032)) = box11986_1_gram12_run64 := by decide +kernel

private def box11986_1_gram12_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_1_gram12_run64.bind (run row11986Orientation.signs 30 0x954393b2b392b972b372b962953293814381b271927154a0849043505430213043103210b1a82197b296a87591a4a194819454a350a371838073a753))).map Grid.toRows)
private def box11986_1_gram12_run96 : Option (Grid 12) := box11986_1_gram12_run96Rows.map Grid.ofRows
private theorem box11986_1_gram12_run96_eq : (box11986_1_gram12_run64.bind (run row11986Orientation.signs 30 0x954393b2b392b972b372b962953293814381b271927154a0849043505430213043103210b1a82197b296a87591a4a194819454a350a371838073a753)) = box11986_1_gram12_run96 := by decide +kernel

private theorem box11986_1_gram12_run : box11986_1_gram10_right.bind (run row11986Orientation.signs 126 0x954393b2b392b972b372b962953293814381b271927154a0849043505430213043103210b1a82197b296a87591a4a194819454a350a371838073a753a0539172906270328491b9719271a941a341403184a0a980b1804350a1307130213043103210b1a87285a87591a481948073a7538253a05391726072906270329271a9414031a32184a054a043a0b180a350a1307130213043103210b0a87285a87591a481948073a753a2538253a05391726072a73270324051a941a32184a0a180a350713021303210728591a48073a2538253a05370539172513292718271a180a35032502130a3103210708591a48153a053405154a0a350a15021505130) = box11986_1_gram12_run96 :=
  run_from_eq row11986Orientation.signs 32 94 0x954393b2b392b972b372b962953293814381b271927154a0849043505430213043103210b1a82197b296a87591a4a194819454a350a371838073a753a0539172906270328491b9719271a941a341403184a0a980b1804350a1307130213043103210b1a87285a87591a481948073a7538253a05391726072906270329271a9414031a32184a054a043a0b180a350a1307130213043103210b0a87285a87591a481948073a753a2538253a05391726072a73270324051a941a32184a0a180a350713021303210728591a48073a2538253a05370539172513292718271a180a35032502130a3103210708591a48153a053405154a0a350a15021505130 box11986_1_gram12_run0_eq (run_from_eq row11986Orientation.signs 32 62 0x954393b2b392b972b372b962953293814381b271927154a0849043505430213043103210b1a82197b296a87591a4a194819454a350a371838073a753a0539172906270328491b9719271a941a341403184a0a980b1804350a1307130213043103210b1a87285a87591a481948073a7538253a05391726072906270329271a9414031a32184a054a043a0b180a350a1307130213043103210b0a87285a87591a481948073a753a2538253a05391726072a73270324051a941a32184a0 box11986_1_gram12_run32_eq (run_from_eq row11986Orientation.signs 32 30 0x954393b2b392b972b372b962953293814381b271927154a0849043505430213043103210b1a82197b296a87591a4a194819454a350a371838073a753a0539172906270328491b9719271a941a341403184a0a980b1804350a1307130213043103210b1a87285a87591a481948073a7538253a0539172607290627032 box11986_1_gram12_run64_eq (box11986_1_gram12_run96_eq)))

def box11986_1_gram12 : Tree 12 := .close 126 0x954393b2b392b972b372b962953293814381b271927154a0849043505430213043103210b1a82197b296a87591a4a194819454a350a371838073a753a0539172906270328491b9719271a941a341403184a0a980b1804350a1307130213043103210b1a87285a87591a481948073a7538253a05391726072906270329271a9414031a32184a054a043a0b180a350a1307130213043103210b0a87285a87591a481948073a753a2538253a05391726072a73270324051a941a32184a0a180a350713021303210728591a48073a2538253a05370539172513292718271a180a35032502130a3103210708591a48153a053405154a0a350a15021505130
private theorem box11986_1_gram12_checked : box11986_1_gram12.checkToFrom row11986Orientation.signs (fun _ => false) box11986_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box11986_1_gram12_run (by decide +kernel)

def box11986_1_gram10 : Tree 12 := .split 3 0xa310a130a310 0 5 (59845046290192) box11986_1_gram11 box11986_1_gram12
private theorem box11986_1_gram10_checked : box11986_1_gram10.checkToFrom row11986Orientation.signs (fun _ => false) box11986_1_gram9_left = true :=
  Tree.checkToFrom_split_eq box11986_1_gram10_run box11986_1_gram10_left_eq box11986_1_gram10_right_eq box11986_1_gram11_checked box11986_1_gram12_checked

private theorem box11986_1_gram13_run : box11986_1_gram9_right.bind (run row11986Orientation.signs 0 0x0) = box11986_1_gram9_right :=
  run_from_zero row11986Orientation.signs 0 box11986_1_gram9_right

private def box11986_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_1_gram9_right 0 0 0 5 (59845046290192) false).map Grid.toRows)
private def box11986_1_gram13_left : Option (Grid 12) := box11986_1_gram13_leftRows.map Grid.ofRows
private theorem box11986_1_gram13_left_eq : splitChild? row11986Orientation.signs box11986_1_gram9_right 0 0 0 5 (59845046290192) false = box11986_1_gram13_left := by decide +kernel

private def box11986_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_1_gram9_right 0 0 0 5 (59845046290192) true).map Grid.toRows)
private def box11986_1_gram13_right : Option (Grid 12) := box11986_1_gram13_rightRows.map Grid.ofRows
private theorem box11986_1_gram13_right_eq : splitChild? row11986Orientation.signs box11986_1_gram9_right 0 0 0 5 (59845046290192) true = box11986_1_gram13_right := by decide +kernel

private def box11986_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_1_gram13_left.bind (run row11986Orientation.signs 2 0xa0515130))).map Grid.toRows)
private def box11986_1_gram14_run0 : Option (Grid 12) := box11986_1_gram14_run0Rows.map Grid.ofRows
private theorem box11986_1_gram14_run0_eq : (box11986_1_gram13_left.bind (run row11986Orientation.signs 2 0xa0515130)) = box11986_1_gram14_run0 := by decide +kernel

private theorem box11986_1_gram14_run : box11986_1_gram13_left.bind (run row11986Orientation.signs 2 0xa0515130) = box11986_1_gram14_run0 :=
  box11986_1_gram14_run0_eq

def box11986_1_gram14 : Tree 12 := .close 2 0xa0515130
private theorem box11986_1_gram14_checked : box11986_1_gram14.checkToFrom row11986Orientation.signs (fun _ => false) box11986_1_gram13_left = true :=
  Tree.checkToFrom_close_eq box11986_1_gram14_run (by decide +kernel)

private def box11986_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_1_gram13_right.bind (run row11986Orientation.signs 4 0x50a1a051a1505130))).map Grid.toRows)
private def box11986_1_gram15_run0 : Option (Grid 12) := box11986_1_gram15_run0Rows.map Grid.ofRows
private theorem box11986_1_gram15_run0_eq : (box11986_1_gram13_right.bind (run row11986Orientation.signs 4 0x50a1a051a1505130)) = box11986_1_gram15_run0 := by decide +kernel

private theorem box11986_1_gram15_run : box11986_1_gram13_right.bind (run row11986Orientation.signs 4 0x50a1a051a1505130) = box11986_1_gram15_run0 :=
  box11986_1_gram15_run0_eq

def box11986_1_gram15 : Tree 12 := .close 4 0x50a1a051a1505130
private theorem box11986_1_gram15_checked : box11986_1_gram15.checkToFrom row11986Orientation.signs (fun _ => false) box11986_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box11986_1_gram15_run (by decide +kernel)

def box11986_1_gram13 : Tree 12 := .split 0 0x0 0 5 (59845046290192) box11986_1_gram14 box11986_1_gram15
private theorem box11986_1_gram13_checked : box11986_1_gram13.checkToFrom row11986Orientation.signs (fun _ => false) box11986_1_gram9_right = true :=
  Tree.checkToFrom_split_eq box11986_1_gram13_run box11986_1_gram13_left_eq box11986_1_gram13_right_eq box11986_1_gram14_checked box11986_1_gram15_checked

def box11986_1_gram9 : Tree 12 := .split 3 0x213032707085 0 10 (128752487786630) box11986_1_gram10 box11986_1_gram13
private theorem box11986_1_gram9_checked : box11986_1_gram9.checkToFrom row11986Orientation.signs (fun _ => false) box11986_1_gram8_left = true :=
  Tree.checkToFrom_split_eq box11986_1_gram9_run box11986_1_gram9_left_eq box11986_1_gram9_right_eq box11986_1_gram10_checked box11986_1_gram13_checked

private def box11986_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_1_gram8_right.bind (run row11986Orientation.signs 2 0x21707053))).map Grid.toRows)
private def box11986_1_gram16_run0 : Option (Grid 12) := box11986_1_gram16_run0Rows.map Grid.ofRows
private theorem box11986_1_gram16_run0_eq : (box11986_1_gram8_right.bind (run row11986Orientation.signs 2 0x21707053)) = box11986_1_gram16_run0 := by decide +kernel

private theorem box11986_1_gram16_run : box11986_1_gram8_right.bind (run row11986Orientation.signs 2 0x21707053) = box11986_1_gram16_run0 :=
  box11986_1_gram16_run0_eq

private def box11986_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_1_gram16_run0 0 0 0 10 (128752487786630) false).map Grid.toRows)
private def box11986_1_gram16_left : Option (Grid 12) := box11986_1_gram16_leftRows.map Grid.ofRows
private theorem box11986_1_gram16_left_eq : splitChild? row11986Orientation.signs box11986_1_gram16_run0 0 0 0 10 (128752487786630) false = box11986_1_gram16_left := by decide +kernel

private def box11986_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_1_gram16_run0 0 0 0 10 (128752487786630) true).map Grid.toRows)
private def box11986_1_gram16_right : Option (Grid 12) := box11986_1_gram16_rightRows.map Grid.ofRows
private theorem box11986_1_gram16_right_eq : splitChild? row11986Orientation.signs box11986_1_gram16_run0 0 0 0 10 (128752487786630) true = box11986_1_gram16_right := by decide +kernel

private def box11986_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_1_gram16_left.bind (run row11986Orientation.signs 3 0x9172a130a310))).map Grid.toRows)
private def box11986_1_gram17_run0 : Option (Grid 12) := box11986_1_gram17_run0Rows.map Grid.ofRows
private theorem box11986_1_gram17_run0_eq : (box11986_1_gram16_left.bind (run row11986Orientation.signs 3 0x9172a130a310)) = box11986_1_gram17_run0 := by decide +kernel

private theorem box11986_1_gram17_run : box11986_1_gram16_left.bind (run row11986Orientation.signs 3 0x9172a130a310) = box11986_1_gram17_run0 :=
  box11986_1_gram17_run0_eq

private def box11986_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_1_gram17_run0 0 0 0 5 (146643993306575) false).map Grid.toRows)
private def box11986_1_gram17_left : Option (Grid 12) := box11986_1_gram17_leftRows.map Grid.ofRows
private theorem box11986_1_gram17_left_eq : splitChild? row11986Orientation.signs box11986_1_gram17_run0 0 0 0 5 (146643993306575) false = box11986_1_gram17_left := by decide +kernel

private def box11986_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_1_gram17_run0 0 0 0 5 (146643993306575) true).map Grid.toRows)
private def box11986_1_gram17_right : Option (Grid 12) := box11986_1_gram17_rightRows.map Grid.ofRows
private theorem box11986_1_gram17_right_eq : splitChild? row11986Orientation.signs box11986_1_gram17_run0 0 0 0 5 (146643993306575) true = box11986_1_gram17_right := by decide +kernel

private theorem box11986_1_gram18_run : box11986_1_gram17_left.bind (run row11986Orientation.signs 0 0x0) = box11986_1_gram17_left :=
  run_from_zero row11986Orientation.signs 0 box11986_1_gram17_left

private def box11986_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_1_gram17_left 0 0 0 10 (90865354203755) false).map Grid.toRows)
private def box11986_1_gram18_left : Option (Grid 12) := box11986_1_gram18_leftRows.map Grid.ofRows
private theorem box11986_1_gram18_left_eq : splitChild? row11986Orientation.signs box11986_1_gram17_left 0 0 0 10 (90865354203755) false = box11986_1_gram18_left := by decide +kernel

private def box11986_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_1_gram17_left 0 0 0 10 (90865354203755) true).map Grid.toRows)
private def box11986_1_gram18_right : Option (Grid 12) := box11986_1_gram18_rightRows.map Grid.ofRows
private theorem box11986_1_gram18_right_eq : splitChild? row11986Orientation.signs box11986_1_gram17_left 0 0 0 10 (90865354203755) true = box11986_1_gram18_right := by decide +kernel

private def box11986_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_1_gram18_left.bind (run row11986Orientation.signs 32 0x8094804390729271403184a043a0849043104098728571838453825381539072927190719031403184a043a032a04310728591a4819480a3a25382539172a941403184a043a032a0217043107285a87591a4a753a2538253513240a182a032a0a780a250a130a310))).map Grid.toRows)
private def box11986_1_gram19_run0 : Option (Grid 12) := box11986_1_gram19_run0Rows.map Grid.ofRows
private theorem box11986_1_gram19_run0_eq : (box11986_1_gram18_left.bind (run row11986Orientation.signs 32 0x8094804390729271403184a043a0849043104098728571838453825381539072927190719031403184a043a032a04310728591a4819480a3a25382539172a941403184a043a032a0217043107285a87591a4a753a2538253513240a182a032a0a780a250a130a310)) = box11986_1_gram19_run0 := by decide +kernel

private def box11986_1_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_1_gram19_run0.bind (run row11986Orientation.signs 20 0x8094804390729271403184a043a08490431040987285718384538253815390729271907190314031))).map Grid.toRows)
private def box11986_1_gram19_run32 : Option (Grid 12) := box11986_1_gram19_run32Rows.map Grid.ofRows
private theorem box11986_1_gram19_run32_eq : (box11986_1_gram19_run0.bind (run row11986Orientation.signs 20 0x8094804390729271403184a043a08490431040987285718384538253815390729271907190314031)) = box11986_1_gram19_run32 := by decide +kernel

private theorem box11986_1_gram19_run : box11986_1_gram18_left.bind (run row11986Orientation.signs 52 0x8094804390729271403184a043a0849043104098728571838453825381539072927190719031403184a043a032a04310728591a4819480a3a25382539172a941403184a043a032a0217043107285a87591a4a753a2538253513240a182a032a0a780a250a130a310) = box11986_1_gram19_run32 :=
  run_from_eq row11986Orientation.signs 32 20 0x8094804390729271403184a043a0849043104098728571838453825381539072927190719031403184a043a032a04310728591a4819480a3a25382539172a941403184a043a032a0217043107285a87591a4a753a2538253513240a182a032a0a780a250a130a310 box11986_1_gram19_run0_eq (box11986_1_gram19_run32_eq)

def box11986_1_gram19 : Tree 12 := .close 52 0x8094804390729271403184a043a0849043104098728571838453825381539072927190719031403184a043a032a04310728591a4819480a3a25382539172a941403184a043a032a0217043107285a87591a4a753a2538253513240a182a032a0a780a250a130a310
private theorem box11986_1_gram19_checked : box11986_1_gram19.checkToFrom row11986Orientation.signs (fun _ => false) box11986_1_gram18_left = true :=
  Tree.checkToFrom_close_eq box11986_1_gram19_run (by decide +kernel)

private def box11986_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_1_gram18_right.bind (run row11986Orientation.signs 13 0x90719041b0a8a87591a4a7538253a94132a0a780a250a130a310))).map Grid.toRows)
private def box11986_1_gram20_run0 : Option (Grid 12) := box11986_1_gram20_run0Rows.map Grid.ofRows
private theorem box11986_1_gram20_run0_eq : (box11986_1_gram18_right.bind (run row11986Orientation.signs 13 0x90719041b0a8a87591a4a7538253a94132a0a780a250a130a310)) = box11986_1_gram20_run0 := by decide +kernel

private theorem box11986_1_gram20_run : box11986_1_gram18_right.bind (run row11986Orientation.signs 13 0x90719041b0a8a87591a4a7538253a94132a0a780a250a130a310) = box11986_1_gram20_run0 :=
  box11986_1_gram20_run0_eq

private def box11986_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_1_gram20_run0 0 0 0 5 (125826675828659) false).map Grid.toRows)
private def box11986_1_gram20_left : Option (Grid 12) := box11986_1_gram20_leftRows.map Grid.ofRows
private theorem box11986_1_gram20_left_eq : splitChild? row11986Orientation.signs box11986_1_gram20_run0 0 0 0 5 (125826675828659) false = box11986_1_gram20_left := by decide +kernel

private def box11986_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_1_gram20_run0 0 0 0 5 (125826675828659) true).map Grid.toRows)
private def box11986_1_gram20_right : Option (Grid 12) := box11986_1_gram20_rightRows.map Grid.ofRows
private theorem box11986_1_gram20_right_eq : splitChild? row11986Orientation.signs box11986_1_gram20_run0 0 0 0 5 (125826675828659) true = box11986_1_gram20_right := by decide +kernel

private def box11986_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_1_gram20_left.bind (run row11986Orientation.signs 20 0xa194a983937291723250a1502150a3107285a875a75382537153a05382a032a051a0a350a2505130))).map Grid.toRows)
private def box11986_1_gram21_run0 : Option (Grid 12) := box11986_1_gram21_run0Rows.map Grid.ofRows
private theorem box11986_1_gram21_run0_eq : (box11986_1_gram20_left.bind (run row11986Orientation.signs 20 0xa194a983937291723250a1502150a3107285a875a75382537153a05382a032a051a0a350a2505130)) = box11986_1_gram21_run0 := by decide +kernel

private theorem box11986_1_gram21_run : box11986_1_gram20_left.bind (run row11986Orientation.signs 20 0xa194a983937291723250a1502150a3107285a875a75382537153a05382a032a051a0a350a2505130) = box11986_1_gram21_run0 :=
  box11986_1_gram21_run0_eq

def box11986_1_gram21 : Tree 12 := .close 20 0xa194a983937291723250a1502150a3107285a875a75382537153a05382a032a051a0a350a2505130
private theorem box11986_1_gram21_checked : box11986_1_gram21.checkToFrom row11986Orientation.signs (fun _ => false) box11986_1_gram20_left = true :=
  Tree.checkToFrom_close_eq box11986_1_gram21_run (by decide +kernel)

private def box11986_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_1_gram20_right.bind (run row11986Orientation.signs 27 0x72baa2b7b296a753b9629271b980b2702170a310b2967285a194917290729071b980217082a570a5705390729052927121a09580a250))).map Grid.toRows)
private def box11986_1_gram22_run0 : Option (Grid 12) := box11986_1_gram22_run0Rows.map Grid.ofRows
private theorem box11986_1_gram22_run0_eq : (box11986_1_gram20_right.bind (run row11986Orientation.signs 27 0x72baa2b7b296a753b9629271b980b2702170a310b2967285a194917290729071b980217082a570a5705390729052927121a09580a250)) = box11986_1_gram22_run0 := by decide +kernel

private theorem box11986_1_gram22_run : box11986_1_gram20_right.bind (run row11986Orientation.signs 27 0x72baa2b7b296a753b9629271b980b2702170a310b2967285a194917290729071b980217082a570a5705390729052927121a09580a250) = box11986_1_gram22_run0 :=
  box11986_1_gram22_run0_eq

def box11986_1_gram22 : Tree 12 := .close 27 0x72baa2b7b296a753b9629271b980b2702170a310b2967285a194917290729071b980217082a570a5705390729052927121a09580a250
private theorem box11986_1_gram22_checked : box11986_1_gram22.checkToFrom row11986Orientation.signs (fun _ => false) box11986_1_gram20_right = true :=
  Tree.checkToFrom_close_eq box11986_1_gram22_run (by decide +kernel)

def box11986_1_gram20 : Tree 12 := .split 13 0x90719041b0a8a87591a4a7538253a94132a0a780a250a130a310 0 5 (125826675828659) box11986_1_gram21 box11986_1_gram22
private theorem box11986_1_gram20_checked : box11986_1_gram20.checkToFrom row11986Orientation.signs (fun _ => false) box11986_1_gram18_right = true :=
  Tree.checkToFrom_split_eq box11986_1_gram20_run box11986_1_gram20_left_eq box11986_1_gram20_right_eq box11986_1_gram21_checked box11986_1_gram22_checked

def box11986_1_gram18 : Tree 12 := .split 0 0x0 0 10 (90865354203755) box11986_1_gram19 box11986_1_gram20
private theorem box11986_1_gram18_checked : box11986_1_gram18.checkToFrom row11986Orientation.signs (fun _ => false) box11986_1_gram17_left = true :=
  Tree.checkToFrom_split_eq box11986_1_gram18_run box11986_1_gram18_left_eq box11986_1_gram18_right_eq box11986_1_gram19_checked box11986_1_gram20_checked

private def box11986_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_1_gram17_right.bind (run row11986Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11986_1_gram23_run0 : Option (Grid 12) := box11986_1_gram23_run0Rows.map Grid.ofRows
private theorem box11986_1_gram23_run0_eq : (box11986_1_gram17_right.bind (run row11986Orientation.signs 1 0x5130)) = box11986_1_gram23_run0 := by decide +kernel

private theorem box11986_1_gram23_run : box11986_1_gram17_right.bind (run row11986Orientation.signs 1 0x5130) = box11986_1_gram23_run0 :=
  box11986_1_gram23_run0_eq

def box11986_1_gram23 : Tree 12 := .close 1 0x5130
private theorem box11986_1_gram23_checked : box11986_1_gram23.checkToFrom row11986Orientation.signs (fun _ => false) box11986_1_gram17_right = true :=
  Tree.checkToFrom_close_eq box11986_1_gram23_run (by decide +kernel)

def box11986_1_gram17 : Tree 12 := .split 3 0x9172a130a310 0 5 (146643993306575) box11986_1_gram18 box11986_1_gram23
private theorem box11986_1_gram17_checked : box11986_1_gram17.checkToFrom row11986Orientation.signs (fun _ => false) box11986_1_gram16_left = true :=
  Tree.checkToFrom_split_eq box11986_1_gram17_run box11986_1_gram17_left_eq box11986_1_gram17_right_eq box11986_1_gram18_checked box11986_1_gram23_checked

private theorem box11986_1_gram24_run : box11986_1_gram16_right.bind (run row11986Orientation.signs 0 0x0) = box11986_1_gram16_right :=
  run_from_zero row11986Orientation.signs 0 box11986_1_gram16_right

private def box11986_1_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_1_gram16_right 0 0 0 5 (146643993306575) false).map Grid.toRows)
private def box11986_1_gram24_left : Option (Grid 12) := box11986_1_gram24_leftRows.map Grid.ofRows
private theorem box11986_1_gram24_left_eq : splitChild? row11986Orientation.signs box11986_1_gram16_right 0 0 0 5 (146643993306575) false = box11986_1_gram24_left := by decide +kernel

private def box11986_1_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_1_gram16_right 0 0 0 5 (146643993306575) true).map Grid.toRows)
private def box11986_1_gram24_right : Option (Grid 12) := box11986_1_gram24_rightRows.map Grid.ofRows
private theorem box11986_1_gram24_right_eq : splitChild? row11986Orientation.signs box11986_1_gram16_right 0 0 0 5 (146643993306575) true = box11986_1_gram24_right := by decide +kernel

private theorem box11986_1_gram25_run : box11986_1_gram24_left.bind (run row11986Orientation.signs 0 0x0) = box11986_1_gram24_left :=
  run_from_zero row11986Orientation.signs 0 box11986_1_gram24_left

private def box11986_1_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_1_gram24_left 0 0 0 10 (166639621369504) false).map Grid.toRows)
private def box11986_1_gram25_left : Option (Grid 12) := box11986_1_gram25_leftRows.map Grid.ofRows
private theorem box11986_1_gram25_left_eq : splitChild? row11986Orientation.signs box11986_1_gram24_left 0 0 0 10 (166639621369504) false = box11986_1_gram25_left := by decide +kernel

private def box11986_1_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_1_gram24_left 0 0 0 10 (166639621369504) true).map Grid.toRows)
private def box11986_1_gram25_right : Option (Grid 12) := box11986_1_gram25_rightRows.map Grid.ofRows
private theorem box11986_1_gram25_right_eq : splitChild? row11986Orientation.signs box11986_1_gram24_left 0 0 0 10 (166639621369504) true = box11986_1_gram25_right := by decide +kernel

private def box11986_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_1_gram25_left.bind (run row11986Orientation.signs 12 0x4031431040a5403154a0431090414031431040a554a0a150))).map Grid.toRows)
private def box11986_1_gram26_run0 : Option (Grid 12) := box11986_1_gram26_run0Rows.map Grid.ofRows
private theorem box11986_1_gram26_run0_eq : (box11986_1_gram25_left.bind (run row11986Orientation.signs 12 0x4031431040a5403154a0431090414031431040a554a0a150)) = box11986_1_gram26_run0 := by decide +kernel

private theorem box11986_1_gram26_run : box11986_1_gram25_left.bind (run row11986Orientation.signs 12 0x4031431040a5403154a0431090414031431040a554a0a150) = box11986_1_gram26_run0 :=
  box11986_1_gram26_run0_eq

private def box11986_1_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_1_gram26_run0 0 0 0 5 (125826675828659) false).map Grid.toRows)
private def box11986_1_gram26_left : Option (Grid 12) := box11986_1_gram26_leftRows.map Grid.ofRows
private theorem box11986_1_gram26_left_eq : splitChild? row11986Orientation.signs box11986_1_gram26_run0 0 0 0 5 (125826675828659) false = box11986_1_gram26_left := by decide +kernel

private def box11986_1_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_1_gram26_run0 0 0 0 5 (125826675828659) true).map Grid.toRows)
private def box11986_1_gram26_right : Option (Grid 12) := box11986_1_gram26_rightRows.map Grid.ofRows
private theorem box11986_1_gram26_right_eq : splitChild? row11986Orientation.signs box11986_1_gram26_run0 0 0 0 5 (125826675828659) true = box11986_1_gram26_right := by decide +kernel

private def box11986_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_1_gram26_left.bind (run row11986Orientation.signs 3 0xa05151a05130))).map Grid.toRows)
private def box11986_1_gram27_run0 : Option (Grid 12) := box11986_1_gram27_run0Rows.map Grid.ofRows
private theorem box11986_1_gram27_run0_eq : (box11986_1_gram26_left.bind (run row11986Orientation.signs 3 0xa05151a05130)) = box11986_1_gram27_run0 := by decide +kernel

private theorem box11986_1_gram27_run : box11986_1_gram26_left.bind (run row11986Orientation.signs 3 0xa05151a05130) = box11986_1_gram27_run0 :=
  box11986_1_gram27_run0_eq

def box11986_1_gram27 : Tree 12 := .close 3 0xa05151a05130
private theorem box11986_1_gram27_checked : box11986_1_gram27.checkToFrom row11986Orientation.signs (fun _ => false) box11986_1_gram26_left = true :=
  Tree.checkToFrom_close_eq box11986_1_gram27_run (by decide +kernel)

private def box11986_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_1_gram26_right.bind (run row11986Orientation.signs 32 0x219792b691b4b1729172b962b2719271b970b47074bab29640a5b1a49174907454a3745340717490b480b970431084ba74ba40a554a38453b0724071b4807480431084ba74bab29640a554a3845340714351b4807480b97084ba74ba40a554a37483b0724031b480b29684534351403184a0b970431040a554a3b07240314310b0a8b29640a5a87554a3a753403151a0b970a1304310b0a840a5a875a37554a3a753907292719071403154a0a310431040a5a375a194518391729271403154a0a78081702170431040a570539172403154a04310))).map Grid.toRows)
private def box11986_1_gram28_run0 : Option (Grid 12) := box11986_1_gram28_run0Rows.map Grid.ofRows
private theorem box11986_1_gram28_run0_eq : (box11986_1_gram26_right.bind (run row11986Orientation.signs 32 0x219792b691b4b1729172b962b2719271b970b47074bab29640a5b1a49174907454a3745340717490b480b970431084ba74ba40a554a38453b0724071b4807480431084ba74bab29640a554a3845340714351b4807480b97084ba74ba40a554a37483b0724031b480b29684534351403184a0b970431040a554a3b07240314310b0a8b29640a5a87554a3a753403151a0b970a1304310b0a840a5a875a37554a3a753907292719071403154a0a310431040a5a375a194518391729271403154a0a78081702170431040a570539172403154a04310)) = box11986_1_gram28_run0 := by decide +kernel

private def box11986_1_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_1_gram28_run0.bind (run row11986Orientation.signs 32 0x219792b691b4b1729172b962b2719271b970b47074bab29640a5b1a49174907454a3745340717490b480b970431084ba74ba40a554a38453b0724071b4807480431084ba74bab29640a554a3845340714351b4807480b97084ba74ba40a554a37483b0724031b480b29684534351403184a0b970431040a554a3b07240314310b0a8b29640a5a87554a3a753403151a0b970a130))).map Grid.toRows)
private def box11986_1_gram28_run32 : Option (Grid 12) := box11986_1_gram28_run32Rows.map Grid.ofRows
private theorem box11986_1_gram28_run32_eq : (box11986_1_gram28_run0.bind (run row11986Orientation.signs 32 0x219792b691b4b1729172b962b2719271b970b47074bab29640a5b1a49174907454a3745340717490b480b970431084ba74ba40a554a38453b0724071b4807480431084ba74bab29640a554a3845340714351b4807480b97084ba74ba40a554a37483b0724031b480b29684534351403184a0b970431040a554a3b07240314310b0a8b29640a5a87554a3a753403151a0b970a130)) = box11986_1_gram28_run32 := by decide +kernel

private def box11986_1_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_1_gram28_run32.bind (run row11986Orientation.signs 32 0x219792b691b4b1729172b962b2719271b970b47074bab29640a5b1a49174907454a3745340717490b480b970431084ba74ba40a554a38453b0724071b4807480431084ba74bab29640a554a3845340714351b480))).map Grid.toRows)
private def box11986_1_gram28_run64 : Option (Grid 12) := box11986_1_gram28_run64Rows.map Grid.ofRows
private theorem box11986_1_gram28_run64_eq : (box11986_1_gram28_run32.bind (run row11986Orientation.signs 32 0x219792b691b4b1729172b962b2719271b970b47074bab29640a5b1a49174907454a3745340717490b480b970431084ba74ba40a554a38453b0724071b4807480431084ba74bab29640a554a3845340714351b480)) = box11986_1_gram28_run64 := by decide +kernel

private def box11986_1_gram28_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_1_gram28_run64.bind (run row11986Orientation.signs 10 0x219792b691b4b1729172b962b2719271b970b470))).map Grid.toRows)
private def box11986_1_gram28_run96 : Option (Grid 12) := box11986_1_gram28_run96Rows.map Grid.ofRows
private theorem box11986_1_gram28_run96_eq : (box11986_1_gram28_run64.bind (run row11986Orientation.signs 10 0x219792b691b4b1729172b962b2719271b970b470)) = box11986_1_gram28_run96 := by decide +kernel

private theorem box11986_1_gram28_run : box11986_1_gram26_right.bind (run row11986Orientation.signs 106 0x219792b691b4b1729172b962b2719271b970b47074bab29640a5b1a49174907454a3745340717490b480b970431084ba74ba40a554a38453b0724071b4807480431084ba74bab29640a554a3845340714351b4807480b97084ba74ba40a554a37483b0724031b480b29684534351403184a0b970431040a554a3b07240314310b0a8b29640a5a87554a3a753403151a0b970a1304310b0a840a5a875a37554a3a753907292719071403154a0a310431040a5a375a194518391729271403154a0a78081702170431040a570539172403154a04310) = box11986_1_gram28_run96 :=
  run_from_eq row11986Orientation.signs 32 74 0x219792b691b4b1729172b962b2719271b970b47074bab29640a5b1a49174907454a3745340717490b480b970431084ba74ba40a554a38453b0724071b4807480431084ba74bab29640a554a3845340714351b4807480b97084ba74ba40a554a37483b0724031b480b29684534351403184a0b970431040a554a3b07240314310b0a8b29640a5a87554a3a753403151a0b970a1304310b0a840a5a875a37554a3a753907292719071403154a0a310431040a5a375a194518391729271403154a0a78081702170431040a570539172403154a04310 box11986_1_gram28_run0_eq (run_from_eq row11986Orientation.signs 32 42 0x219792b691b4b1729172b962b2719271b970b47074bab29640a5b1a49174907454a3745340717490b480b970431084ba74ba40a554a38453b0724071b4807480431084ba74bab29640a554a3845340714351b4807480b97084ba74ba40a554a37483b0724031b480b29684534351403184a0b970431040a554a3b07240314310b0a8b29640a5a87554a3a753403151a0b970a130 box11986_1_gram28_run32_eq (run_from_eq row11986Orientation.signs 32 10 0x219792b691b4b1729172b962b2719271b970b47074bab29640a5b1a49174907454a3745340717490b480b970431084ba74ba40a554a38453b0724071b4807480431084ba74bab29640a554a3845340714351b480 box11986_1_gram28_run64_eq (box11986_1_gram28_run96_eq)))

def box11986_1_gram28 : Tree 12 := .close 106 0x219792b691b4b1729172b962b2719271b970b47074bab29640a5b1a49174907454a3745340717490b480b970431084ba74ba40a554a38453b0724071b4807480431084ba74bab29640a554a3845340714351b4807480b97084ba74ba40a554a37483b0724031b480b29684534351403184a0b970431040a554a3b07240314310b0a8b29640a5a87554a3a753403151a0b970a1304310b0a840a5a875a37554a3a753907292719071403154a0a310431040a5a375a194518391729271403154a0a78081702170431040a570539172403154a04310
private theorem box11986_1_gram28_checked : box11986_1_gram28.checkToFrom row11986Orientation.signs (fun _ => false) box11986_1_gram26_right = true :=
  Tree.checkToFrom_close_eq box11986_1_gram28_run (by decide +kernel)

def box11986_1_gram26 : Tree 12 := .split 12 0x4031431040a5403154a0431090414031431040a554a0a150 0 5 (125826675828659) box11986_1_gram27 box11986_1_gram28
private theorem box11986_1_gram26_checked : box11986_1_gram26.checkToFrom row11986Orientation.signs (fun _ => false) box11986_1_gram25_left = true :=
  Tree.checkToFrom_split_eq box11986_1_gram26_run box11986_1_gram26_left_eq box11986_1_gram26_right_eq box11986_1_gram27_checked box11986_1_gram28_checked

private def box11986_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_1_gram25_right.bind (run row11986Orientation.signs 32 0x704174b0b470b0a840a5b084748354837083845380434031431040a554834031431084ba40a554a34031b480431040a554a3548384534031431084ba40a54031b480431084ba54bab4808453403143104031a3104310b0a840a5a150))).map Grid.toRows)
private def box11986_1_gram29_run0 : Option (Grid 12) := box11986_1_gram29_run0Rows.map Grid.ofRows
private theorem box11986_1_gram29_run0_eq : (box11986_1_gram25_right.bind (run row11986Orientation.signs 32 0x704174b0b470b0a840a5b084748354837083845380434031431040a554834031431084ba40a554a34031b480431040a554a3548384534031431084ba40a54031b480431084ba54bab4808453403143104031a3104310b0a840a5a150)) = box11986_1_gram29_run0 := by decide +kernel

private def box11986_1_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_1_gram29_run0.bind (run row11986Orientation.signs 14 0x704174b0b470b0a840a5b084748354837083845380434031431040a5))).map Grid.toRows)
private def box11986_1_gram29_run32 : Option (Grid 12) := box11986_1_gram29_run32Rows.map Grid.ofRows
private theorem box11986_1_gram29_run32_eq : (box11986_1_gram29_run0.bind (run row11986Orientation.signs 14 0x704174b0b470b0a840a5b084748354837083845380434031431040a5)) = box11986_1_gram29_run32 := by decide +kernel

private theorem box11986_1_gram29_run : box11986_1_gram25_right.bind (run row11986Orientation.signs 46 0x704174b0b470b0a840a5b084748354837083845380434031431040a554834031431084ba40a554a34031b480431040a554a3548384534031431084ba40a54031b480431084ba54bab4808453403143104031a3104310b0a840a5a150) = box11986_1_gram29_run32 :=
  run_from_eq row11986Orientation.signs 32 14 0x704174b0b470b0a840a5b084748354837083845380434031431040a554834031431084ba40a554a34031b480431040a554a3548384534031431084ba40a54031b480431084ba54bab4808453403143104031a3104310b0a840a5a150 box11986_1_gram29_run0_eq (box11986_1_gram29_run32_eq)

def box11986_1_gram29 : Tree 12 := .close 46 0x704174b0b470b0a840a5b084748354837083845380434031431040a554834031431084ba40a554a34031b480431040a554a3548384534031431084ba40a54031b480431084ba54bab4808453403143104031a3104310b0a840a5a150
private theorem box11986_1_gram29_checked : box11986_1_gram29.checkToFrom row11986Orientation.signs (fun _ => false) box11986_1_gram25_right = true :=
  Tree.checkToFrom_close_eq box11986_1_gram29_run (by decide +kernel)

def box11986_1_gram25 : Tree 12 := .split 0 0x0 0 10 (166639621369504) box11986_1_gram26 box11986_1_gram29
private theorem box11986_1_gram25_checked : box11986_1_gram25.checkToFrom row11986Orientation.signs (fun _ => false) box11986_1_gram24_left = true :=
  Tree.checkToFrom_split_eq box11986_1_gram25_run box11986_1_gram25_left_eq box11986_1_gram25_right_eq box11986_1_gram26_checked box11986_1_gram29_checked

private def box11986_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_1_gram24_right.bind (run row11986Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11986_1_gram30_run0 : Option (Grid 12) := box11986_1_gram30_run0Rows.map Grid.ofRows
private theorem box11986_1_gram30_run0_eq : (box11986_1_gram24_right.bind (run row11986Orientation.signs 1 0x5130)) = box11986_1_gram30_run0 := by decide +kernel

private theorem box11986_1_gram30_run : box11986_1_gram24_right.bind (run row11986Orientation.signs 1 0x5130) = box11986_1_gram30_run0 :=
  box11986_1_gram30_run0_eq

def box11986_1_gram30 : Tree 12 := .close 1 0x5130
private theorem box11986_1_gram30_checked : box11986_1_gram30.checkToFrom row11986Orientation.signs (fun _ => false) box11986_1_gram24_right = true :=
  Tree.checkToFrom_close_eq box11986_1_gram30_run (by decide +kernel)

def box11986_1_gram24 : Tree 12 := .split 0 0x0 0 5 (146643993306575) box11986_1_gram25 box11986_1_gram30
private theorem box11986_1_gram24_checked : box11986_1_gram24.checkToFrom row11986Orientation.signs (fun _ => false) box11986_1_gram16_right = true :=
  Tree.checkToFrom_split_eq box11986_1_gram24_run box11986_1_gram24_left_eq box11986_1_gram24_right_eq box11986_1_gram25_checked box11986_1_gram30_checked

def box11986_1_gram16 : Tree 12 := .split 2 0x21707053 0 10 (128752487786630) box11986_1_gram17 box11986_1_gram24
private theorem box11986_1_gram16_checked : box11986_1_gram16.checkToFrom row11986Orientation.signs (fun _ => false) box11986_1_gram8_right = true :=
  Tree.checkToFrom_split_eq box11986_1_gram16_run box11986_1_gram16_left_eq box11986_1_gram16_right_eq box11986_1_gram17_checked box11986_1_gram24_checked

def box11986_1_gram8 : Tree 12 := .split 0 0x0 0 5 (105009358350744) box11986_1_gram9 box11986_1_gram16
private theorem box11986_1_gram8_checked : box11986_1_gram8.checkToFrom row11986Orientation.signs (fun _ => false) box11986_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box11986_1_gram8_run box11986_1_gram8_left_eq box11986_1_gram8_right_eq box11986_1_gram9_checked box11986_1_gram16_checked

def box11986_1_gram0 : Tree 12 := .split 8 0x2130b5a8a38551737053b07240313270 0 10 (52978220620881) box11986_1_gram1 box11986_1_gram8
private theorem box11986_1_gram0_checked : box11986_1_gram0.checkToFrom row11986Orientation.signs (fun _ => false) box11986_1_start = true :=
  Tree.checkToFrom_split_eq box11986_1_gram0_run box11986_1_gram0_left_eq box11986_1_gram0_right_eq box11986_1_gram1_checked box11986_1_gram8_checked

def box11986_1 : CoherenceTree 12 := .box box11986_1_gram0

theorem box11986_1_checked : box11986_1.withAngles row11986Pattern row11986Orientation.signs row11986Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11986Pattern) (s := row11986Orientation.signs) (cuts := row11986Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box11986_1_gram0)
    box11986_1_start_eq box11986_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
