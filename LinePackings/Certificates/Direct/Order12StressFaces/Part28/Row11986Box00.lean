module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11986 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11986_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11986Pattern row11986Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box11986_0_start : Option (Grid 12) := box11986_0_startRows.map Grid.ofRows
private theorem box11986_0_start_eq : (some (angleStart row11986Pattern row11986Cuts (203787883138514, 204157319045446))) = box11986_0_start := by decide +kernel

private def box11986_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_0_start.bind (run row11986Orientation.signs 7 0x32702130b5a8a3855173b0624031))).map Grid.toRows)
private def box11986_0_gram0_run0 : Option (Grid 12) := box11986_0_gram0_run0Rows.map Grid.ofRows
private theorem box11986_0_gram0_run0_eq : (box11986_0_start.bind (run row11986Orientation.signs 7 0x32702130b5a8a3855173b0624031)) = box11986_0_gram0_run0 := by decide +kernel

private theorem box11986_0_gram0_run : box11986_0_start.bind (run row11986Orientation.signs 7 0x32702130b5a8a3855173b0624031) = box11986_0_gram0_run0 :=
  box11986_0_gram0_run0_eq

private def box11986_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_0_gram0_run0 0 0 0 10 (51961633378036) false).map Grid.toRows)
private def box11986_0_gram0_left : Option (Grid 12) := box11986_0_gram0_leftRows.map Grid.ofRows
private theorem box11986_0_gram0_left_eq : splitChild? row11986Orientation.signs box11986_0_gram0_run0 0 0 0 10 (51961633378036) false = box11986_0_gram0_left := by decide +kernel

private def box11986_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_0_gram0_run0 0 0 0 10 (51961633378036) true).map Grid.toRows)
private def box11986_0_gram0_right : Option (Grid 12) := box11986_0_gram0_rightRows.map Grid.ofRows
private theorem box11986_0_gram0_right_eq : splitChild? row11986Orientation.signs box11986_0_gram0_run0 0 0 0 10 (51961633378036) true = box11986_0_gram0_right := by decide +kernel

private def box11986_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_0_gram0_left.bind (run row11986Orientation.signs 5 0xa053a37550a3a783a320))).map Grid.toRows)
private def box11986_0_gram1_run0 : Option (Grid 12) := box11986_0_gram1_run0Rows.map Grid.ofRows
private theorem box11986_0_gram1_run0_eq : (box11986_0_gram0_left.bind (run row11986Orientation.signs 5 0xa053a37550a3a783a320)) = box11986_0_gram1_run0 := by decide +kernel

private theorem box11986_0_gram1_run : box11986_0_gram0_left.bind (run row11986Orientation.signs 5 0xa053a37550a3a783a320) = box11986_0_gram1_run0 :=
  box11986_0_gram1_run0_eq

private def box11986_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_0_gram1_run0 0 0 0 10 (-23833146429519) false).map Grid.toRows)
private def box11986_0_gram1_left : Option (Grid 12) := box11986_0_gram1_leftRows.map Grid.ofRows
private theorem box11986_0_gram1_left_eq : splitChild? row11986Orientation.signs box11986_0_gram1_run0 0 0 0 10 (-23833146429519) false = box11986_0_gram1_left := by decide +kernel

private def box11986_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_0_gram1_run0 0 0 0 10 (-23833146429519) true).map Grid.toRows)
private def box11986_0_gram1_right : Option (Grid 12) := box11986_0_gram1_rightRows.map Grid.ofRows
private theorem box11986_0_gram1_right_eq : splitChild? row11986Orientation.signs box11986_0_gram1_run0 0 0 0 10 (-23833146429519) true = box11986_0_gram1_right := by decide +kernel

private def box11986_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_0_gram1_left.bind (run row11986Orientation.signs 5 0xa320321021a0a130a320))).map Grid.toRows)
private def box11986_0_gram2_run0 : Option (Grid 12) := box11986_0_gram2_run0Rows.map Grid.ofRows
private theorem box11986_0_gram2_run0_eq : (box11986_0_gram1_left.bind (run row11986Orientation.signs 5 0xa320321021a0a130a320)) = box11986_0_gram2_run0 := by decide +kernel

private theorem box11986_0_gram2_run : box11986_0_gram1_left.bind (run row11986Orientation.signs 5 0xa320321021a0a130a320) = box11986_0_gram2_run0 :=
  box11986_0_gram2_run0_eq

def box11986_0_gram2 : Tree 12 := .close 5 0xa320321021a0a130a320
private theorem box11986_0_gram2_checked : box11986_0_gram2.checkToFrom row11986Orientation.signs (fun _ => false) box11986_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box11986_0_gram2_run (by decide +kernel)

private theorem box11986_0_gram3_run : box11986_0_gram1_right.bind (run row11986Orientation.signs 0 0x0) = box11986_0_gram1_right :=
  run_from_zero row11986Orientation.signs 0 box11986_0_gram1_right

private def box11986_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_0_gram1_right 0 0 0 5 (79806497823615) false).map Grid.toRows)
private def box11986_0_gram3_left : Option (Grid 12) := box11986_0_gram3_leftRows.map Grid.ofRows
private theorem box11986_0_gram3_left_eq : splitChild? row11986Orientation.signs box11986_0_gram1_right 0 0 0 5 (79806497823615) false = box11986_0_gram3_left := by decide +kernel

private def box11986_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_0_gram1_right 0 0 0 5 (79806497823615) true).map Grid.toRows)
private def box11986_0_gram3_right : Option (Grid 12) := box11986_0_gram3_rightRows.map Grid.ofRows
private theorem box11986_0_gram3_right_eq : splitChild? row11986Orientation.signs box11986_0_gram1_right 0 0 0 5 (79806497823615) true = box11986_0_gram3_right := by decide +kernel

private def box11986_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_0_gram3_left.bind (run row11986Orientation.signs 6 0x532032102130321021505130))).map Grid.toRows)
private def box11986_0_gram4_run0 : Option (Grid 12) := box11986_0_gram4_run0Rows.map Grid.ofRows
private theorem box11986_0_gram4_run0_eq : (box11986_0_gram3_left.bind (run row11986Orientation.signs 6 0x532032102130321021505130)) = box11986_0_gram4_run0 := by decide +kernel

private theorem box11986_0_gram4_run : box11986_0_gram3_left.bind (run row11986Orientation.signs 6 0x532032102130321021505130) = box11986_0_gram4_run0 :=
  box11986_0_gram4_run0_eq

def box11986_0_gram4 : Tree 12 := .close 6 0x532032102130321021505130
private theorem box11986_0_gram4_checked : box11986_0_gram4.checkToFrom row11986Orientation.signs (fun _ => false) box11986_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box11986_0_gram4_run (by decide +kernel)

private theorem box11986_0_gram5_run : box11986_0_gram3_right.bind (run row11986Orientation.signs 0 0x0) = box11986_0_gram3_right :=
  run_from_zero row11986Orientation.signs 0 box11986_0_gram3_right

private def box11986_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_0_gram3_right 0 0 0 10 (14064243474258) false).map Grid.toRows)
private def box11986_0_gram5_left : Option (Grid 12) := box11986_0_gram5_leftRows.map Grid.ofRows
private theorem box11986_0_gram5_left_eq : splitChild? row11986Orientation.signs box11986_0_gram3_right 0 0 0 10 (14064243474258) false = box11986_0_gram5_left := by decide +kernel

private def box11986_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_0_gram3_right 0 0 0 10 (14064243474258) true).map Grid.toRows)
private def box11986_0_gram5_right : Option (Grid 12) := box11986_0_gram5_rightRows.map Grid.ofRows
private theorem box11986_0_gram5_right_eq : splitChild? row11986Orientation.signs box11986_0_gram3_right 0 0 0 10 (14064243474258) true = box11986_0_gram5_right := by decide +kernel

private def box11986_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_0_gram5_left.bind (run row11986Orientation.signs 5 0xa041a130a041a130a320))).map Grid.toRows)
private def box11986_0_gram6_run0 : Option (Grid 12) := box11986_0_gram6_run0Rows.map Grid.ofRows
private theorem box11986_0_gram6_run0_eq : (box11986_0_gram5_left.bind (run row11986Orientation.signs 5 0xa041a130a041a130a320)) = box11986_0_gram6_run0 := by decide +kernel

private theorem box11986_0_gram6_run : box11986_0_gram5_left.bind (run row11986Orientation.signs 5 0xa041a130a041a130a320) = box11986_0_gram6_run0 :=
  box11986_0_gram6_run0_eq

def box11986_0_gram6 : Tree 12 := .close 5 0xa041a130a041a130a320
private theorem box11986_0_gram6_checked : box11986_0_gram6.checkToFrom row11986Orientation.signs (fun _ => false) box11986_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box11986_0_gram6_run (by decide +kernel)

private def box11986_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_0_gram5_right.bind (run row11986Orientation.signs 32 0xa9329381a941a341321043982197728591a4a19481948453a25382538153a97293729172713251329271a94184a043a032a02130a32043102197728591a480a3a753a25382537132a941403132a02130a3204398a25393729172927184a032a02130a3204310728591a480a3a253825340a182a032a0a250a130))).map Grid.toRows)
private def box11986_0_gram7_run0 : Option (Grid 12) := box11986_0_gram7_run0Rows.map Grid.ofRows
private theorem box11986_0_gram7_run0_eq : (box11986_0_gram5_right.bind (run row11986Orientation.signs 32 0xa9329381a941a341321043982197728591a4a19481948453a25382538153a97293729172713251329271a94184a043a032a02130a32043102197728591a480a3a753a25382537132a941403132a02130a3204398a25393729172927184a032a02130a3204310728591a480a3a253825340a182a032a0a250a130)) = box11986_0_gram7_run0 := by decide +kernel

private def box11986_0_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_0_gram7_run0.bind (run row11986Orientation.signs 29 0xa9329381a941a341321043982197728591a4a19481948453a25382538153a97293729172713251329271a94184a043a032a02130a32043102197))).map Grid.toRows)
private def box11986_0_gram7_run32 : Option (Grid 12) := box11986_0_gram7_run32Rows.map Grid.ofRows
private theorem box11986_0_gram7_run32_eq : (box11986_0_gram7_run0.bind (run row11986Orientation.signs 29 0xa9329381a941a341321043982197728591a4a19481948453a25382538153a97293729172713251329271a94184a043a032a02130a32043102197)) = box11986_0_gram7_run32 := by decide +kernel

private theorem box11986_0_gram7_run : box11986_0_gram5_right.bind (run row11986Orientation.signs 61 0xa9329381a941a341321043982197728591a4a19481948453a25382538153a97293729172713251329271a94184a043a032a02130a32043102197728591a480a3a753a25382537132a941403132a02130a3204398a25393729172927184a032a02130a3204310728591a480a3a253825340a182a032a0a250a130) = box11986_0_gram7_run32 :=
  run_from_eq row11986Orientation.signs 32 29 0xa9329381a941a341321043982197728591a4a19481948453a25382538153a97293729172713251329271a94184a043a032a02130a32043102197728591a480a3a753a25382537132a941403132a02130a3204398a25393729172927184a032a02130a3204310728591a480a3a253825340a182a032a0a250a130 box11986_0_gram7_run0_eq (box11986_0_gram7_run32_eq)

def box11986_0_gram7 : Tree 12 := .close 61 0xa9329381a941a341321043982197728591a4a19481948453a25382538153a97293729172713251329271a94184a043a032a02130a32043102197728591a480a3a753a25382537132a941403132a02130a3204398a25393729172927184a032a02130a3204310728591a480a3a253825340a182a032a0a250a130
private theorem box11986_0_gram7_checked : box11986_0_gram7.checkToFrom row11986Orientation.signs (fun _ => false) box11986_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box11986_0_gram7_run (by decide +kernel)

def box11986_0_gram5 : Tree 12 := .split 0 0x0 0 10 (14064243474258) box11986_0_gram6 box11986_0_gram7
private theorem box11986_0_gram5_checked : box11986_0_gram5.checkToFrom row11986Orientation.signs (fun _ => false) box11986_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box11986_0_gram5_run box11986_0_gram5_left_eq box11986_0_gram5_right_eq box11986_0_gram6_checked box11986_0_gram7_checked

def box11986_0_gram3 : Tree 12 := .split 0 0x0 0 5 (79806497823615) box11986_0_gram4 box11986_0_gram5
private theorem box11986_0_gram3_checked : box11986_0_gram3.checkToFrom row11986Orientation.signs (fun _ => false) box11986_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box11986_0_gram3_run box11986_0_gram3_left_eq box11986_0_gram3_right_eq box11986_0_gram4_checked box11986_0_gram5_checked

def box11986_0_gram1 : Tree 12 := .split 5 0xa053a37550a3a783a320 0 10 (-23833146429519) box11986_0_gram2 box11986_0_gram3
private theorem box11986_0_gram1_checked : box11986_0_gram1.checkToFrom row11986Orientation.signs (fun _ => false) box11986_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box11986_0_gram1_run box11986_0_gram1_left_eq box11986_0_gram1_right_eq box11986_0_gram2_checked box11986_0_gram3_checked

private theorem box11986_0_gram8_run : box11986_0_gram0_right.bind (run row11986Orientation.signs 0 0x0) = box11986_0_gram0_right :=
  run_from_zero row11986Orientation.signs 0 box11986_0_gram0_right

private def box11986_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_0_gram0_right 0 0 0 5 (105169751532480) false).map Grid.toRows)
private def box11986_0_gram8_left : Option (Grid 12) := box11986_0_gram8_leftRows.map Grid.ofRows
private theorem box11986_0_gram8_left_eq : splitChild? row11986Orientation.signs box11986_0_gram0_right 0 0 0 5 (105169751532480) false = box11986_0_gram8_left := by decide +kernel

private def box11986_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_0_gram0_right 0 0 0 5 (105169751532480) true).map Grid.toRows)
private def box11986_0_gram8_right : Option (Grid 12) := box11986_0_gram8_rightRows.map Grid.ofRows
private theorem box11986_0_gram8_right_eq : splitChild? row11986Orientation.signs box11986_0_gram0_right 0 0 0 5 (105169751532480) true = box11986_0_gram8_right := by decide +kernel

private def box11986_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_0_gram8_left.bind (run row11986Orientation.signs 1 0x2130))).map Grid.toRows)
private def box11986_0_gram9_run0 : Option (Grid 12) := box11986_0_gram9_run0Rows.map Grid.ofRows
private theorem box11986_0_gram9_run0_eq : (box11986_0_gram8_left.bind (run row11986Orientation.signs 1 0x2130)) = box11986_0_gram9_run0 := by decide +kernel

private theorem box11986_0_gram9_run : box11986_0_gram8_left.bind (run row11986Orientation.signs 1 0x2130) = box11986_0_gram9_run0 :=
  box11986_0_gram9_run0_eq

private def box11986_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_0_gram9_run0 0 0 0 10 (128059476211741) false).map Grid.toRows)
private def box11986_0_gram9_left : Option (Grid 12) := box11986_0_gram9_leftRows.map Grid.ofRows
private theorem box11986_0_gram9_left_eq : splitChild? row11986Orientation.signs box11986_0_gram9_run0 0 0 0 10 (128059476211741) false = box11986_0_gram9_left := by decide +kernel

private def box11986_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_0_gram9_run0 0 0 0 10 (128059476211741) true).map Grid.toRows)
private def box11986_0_gram9_right : Option (Grid 12) := box11986_0_gram9_rightRows.map Grid.ofRows
private theorem box11986_0_gram9_right_eq : splitChild? row11986Orientation.signs box11986_0_gram9_run0 0 0 0 10 (128059476211741) true = box11986_0_gram9_right := by decide +kernel

private def box11986_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_0_gram9_left.bind (run row11986Orientation.signs 3 0xa310a130a310))).map Grid.toRows)
private def box11986_0_gram10_run0 : Option (Grid 12) := box11986_0_gram10_run0Rows.map Grid.ofRows
private theorem box11986_0_gram10_run0_eq : (box11986_0_gram9_left.bind (run row11986Orientation.signs 3 0xa310a130a310)) = box11986_0_gram10_run0 := by decide +kernel

private theorem box11986_0_gram10_run : box11986_0_gram9_left.bind (run row11986Orientation.signs 3 0xa310a130a310) = box11986_0_gram10_run0 :=
  box11986_0_gram10_run0_eq

private def box11986_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_0_gram10_run0 0 0 0 5 (59389814803195) false).map Grid.toRows)
private def box11986_0_gram10_left : Option (Grid 12) := box11986_0_gram10_leftRows.map Grid.ofRows
private theorem box11986_0_gram10_left_eq : splitChild? row11986Orientation.signs box11986_0_gram10_run0 0 0 0 5 (59389814803195) false = box11986_0_gram10_left := by decide +kernel

private def box11986_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_0_gram10_run0 0 0 0 5 (59389814803195) true).map Grid.toRows)
private def box11986_0_gram10_right : Option (Grid 12) := box11986_0_gram10_rightRows.map Grid.ofRows
private theorem box11986_0_gram10_right_eq : splitChild? row11986Orientation.signs box11986_0_gram10_run0 0 0 0 5 (59389814803195) true = box11986_0_gram10_right := by decide +kernel

private def box11986_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_0_gram10_left.bind (run row11986Orientation.signs 4 0x50a1a15051305120))).map Grid.toRows)
private def box11986_0_gram11_run0 : Option (Grid 12) := box11986_0_gram11_run0Rows.map Grid.ofRows
private theorem box11986_0_gram11_run0_eq : (box11986_0_gram10_left.bind (run row11986Orientation.signs 4 0x50a1a15051305120)) = box11986_0_gram11_run0 := by decide +kernel

private theorem box11986_0_gram11_run : box11986_0_gram10_left.bind (run row11986Orientation.signs 4 0x50a1a15051305120) = box11986_0_gram11_run0 :=
  box11986_0_gram11_run0_eq

def box11986_0_gram11 : Tree 12 := .close 4 0x50a1a15051305120
private theorem box11986_0_gram11_checked : box11986_0_gram11.checkToFrom row11986Orientation.signs (fun _ => false) box11986_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box11986_0_gram11_run (by decide +kernel)

private def box11986_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_0_gram10_right.bind (run row11986Orientation.signs 32 0x105351878194718391728491927184a07130213032107285a87591a481948073a7538253a053917270324051a941a32184a054a0a350a1307130213032107285a87591a48073a753a2538253a05370539172513240a1927182713250a1302130a3103210708591a4a7838153a053a35021505130))).map Grid.toRows)
private def box11986_0_gram12_run0 : Option (Grid 12) := box11986_0_gram12_run0Rows.map Grid.ofRows
private theorem box11986_0_gram12_run0_eq : (box11986_0_gram10_right.bind (run row11986Orientation.signs 32 0x105351878194718391728491927184a07130213032107285a87591a481948073a7538253a053917270324051a941a32184a054a0a350a1307130213032107285a87591a48073a753a2538253a05370539172513240a1927182713250a1302130a3103210708591a4a7838153a053a35021505130)) = box11986_0_gram12_run0 := by decide +kernel

private def box11986_0_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_0_gram12_run0.bind (run row11986Orientation.signs 26 0x105351878194718391728491927184a07130213032107285a87591a481948073a7538253a053917270324051a941a32184a054a0))).map Grid.toRows)
private def box11986_0_gram12_run32 : Option (Grid 12) := box11986_0_gram12_run32Rows.map Grid.ofRows
private theorem box11986_0_gram12_run32_eq : (box11986_0_gram12_run0.bind (run row11986Orientation.signs 26 0x105351878194718391728491927184a07130213032107285a87591a481948073a7538253a053917270324051a941a32184a054a0)) = box11986_0_gram12_run32 := by decide +kernel

private theorem box11986_0_gram12_run : box11986_0_gram10_right.bind (run row11986Orientation.signs 58 0x105351878194718391728491927184a07130213032107285a87591a481948073a7538253a053917270324051a941a32184a054a0a350a1307130213032107285a87591a48073a753a2538253a05370539172513240a1927182713250a1302130a3103210708591a4a7838153a053a35021505130) = box11986_0_gram12_run32 :=
  run_from_eq row11986Orientation.signs 32 26 0x105351878194718391728491927184a07130213032107285a87591a481948073a7538253a053917270324051a941a32184a054a0a350a1307130213032107285a87591a48073a753a2538253a05370539172513240a1927182713250a1302130a3103210708591a4a7838153a053a35021505130 box11986_0_gram12_run0_eq (box11986_0_gram12_run32_eq)

def box11986_0_gram12 : Tree 12 := .close 58 0x105351878194718391728491927184a07130213032107285a87591a481948073a7538253a053917270324051a941a32184a054a0a350a1307130213032107285a87591a48073a753a2538253a05370539172513240a1927182713250a1302130a3103210708591a4a7838153a053a35021505130
private theorem box11986_0_gram12_checked : box11986_0_gram12.checkToFrom row11986Orientation.signs (fun _ => false) box11986_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box11986_0_gram12_run (by decide +kernel)

def box11986_0_gram10 : Tree 12 := .split 3 0xa310a130a310 0 5 (59389814803195) box11986_0_gram11 box11986_0_gram12
private theorem box11986_0_gram10_checked : box11986_0_gram10.checkToFrom row11986Orientation.signs (fun _ => false) box11986_0_gram9_left = true :=
  Tree.checkToFrom_split_eq box11986_0_gram10_run box11986_0_gram10_left_eq box11986_0_gram10_right_eq box11986_0_gram11_checked box11986_0_gram12_checked

private theorem box11986_0_gram13_run : box11986_0_gram9_right.bind (run row11986Orientation.signs 0 0x0) = box11986_0_gram9_right :=
  run_from_zero row11986Orientation.signs 0 box11986_0_gram9_right

private def box11986_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_0_gram9_right 0 0 0 5 (59389814803195) false).map Grid.toRows)
private def box11986_0_gram13_left : Option (Grid 12) := box11986_0_gram13_leftRows.map Grid.ofRows
private theorem box11986_0_gram13_left_eq : splitChild? row11986Orientation.signs box11986_0_gram9_right 0 0 0 5 (59389814803195) false = box11986_0_gram13_left := by decide +kernel

private def box11986_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_0_gram9_right 0 0 0 5 (59389814803195) true).map Grid.toRows)
private def box11986_0_gram13_right : Option (Grid 12) := box11986_0_gram13_rightRows.map Grid.ofRows
private theorem box11986_0_gram13_right_eq : splitChild? row11986Orientation.signs box11986_0_gram9_right 0 0 0 5 (59389814803195) true = box11986_0_gram13_right := by decide +kernel

private def box11986_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_0_gram13_left.bind (run row11986Orientation.signs 2 0xa0515130))).map Grid.toRows)
private def box11986_0_gram14_run0 : Option (Grid 12) := box11986_0_gram14_run0Rows.map Grid.ofRows
private theorem box11986_0_gram14_run0_eq : (box11986_0_gram13_left.bind (run row11986Orientation.signs 2 0xa0515130)) = box11986_0_gram14_run0 := by decide +kernel

private theorem box11986_0_gram14_run : box11986_0_gram13_left.bind (run row11986Orientation.signs 2 0xa0515130) = box11986_0_gram14_run0 :=
  box11986_0_gram14_run0_eq

def box11986_0_gram14 : Tree 12 := .close 2 0xa0515130
private theorem box11986_0_gram14_checked : box11986_0_gram14.checkToFrom row11986Orientation.signs (fun _ => false) box11986_0_gram13_left = true :=
  Tree.checkToFrom_close_eq box11986_0_gram14_run (by decide +kernel)

private def box11986_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_0_gram13_right.bind (run row11986Orientation.signs 4 0x50a1a051a1505130))).map Grid.toRows)
private def box11986_0_gram15_run0 : Option (Grid 12) := box11986_0_gram15_run0Rows.map Grid.ofRows
private theorem box11986_0_gram15_run0_eq : (box11986_0_gram13_right.bind (run row11986Orientation.signs 4 0x50a1a051a1505130)) = box11986_0_gram15_run0 := by decide +kernel

private theorem box11986_0_gram15_run : box11986_0_gram13_right.bind (run row11986Orientation.signs 4 0x50a1a051a1505130) = box11986_0_gram15_run0 :=
  box11986_0_gram15_run0_eq

def box11986_0_gram15 : Tree 12 := .close 4 0x50a1a051a1505130
private theorem box11986_0_gram15_checked : box11986_0_gram15.checkToFrom row11986Orientation.signs (fun _ => false) box11986_0_gram13_right = true :=
  Tree.checkToFrom_close_eq box11986_0_gram15_run (by decide +kernel)

def box11986_0_gram13 : Tree 12 := .split 0 0x0 0 5 (59389814803195) box11986_0_gram14 box11986_0_gram15
private theorem box11986_0_gram13_checked : box11986_0_gram13.checkToFrom row11986Orientation.signs (fun _ => false) box11986_0_gram9_right = true :=
  Tree.checkToFrom_split_eq box11986_0_gram13_run box11986_0_gram13_left_eq box11986_0_gram13_right_eq box11986_0_gram14_checked box11986_0_gram15_checked

def box11986_0_gram9 : Tree 12 := .split 1 0x2130 0 10 (128059476211741) box11986_0_gram10 box11986_0_gram13
private theorem box11986_0_gram9_checked : box11986_0_gram9.checkToFrom row11986Orientation.signs (fun _ => false) box11986_0_gram8_left = true :=
  Tree.checkToFrom_split_eq box11986_0_gram9_run box11986_0_gram9_left_eq box11986_0_gram9_right_eq box11986_0_gram10_checked box11986_0_gram13_checked

private def box11986_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_0_gram8_right.bind (run row11986Orientation.signs 2 0x21707053))).map Grid.toRows)
private def box11986_0_gram16_run0 : Option (Grid 12) := box11986_0_gram16_run0Rows.map Grid.ofRows
private theorem box11986_0_gram16_run0_eq : (box11986_0_gram8_right.bind (run row11986Orientation.signs 2 0x21707053)) = box11986_0_gram16_run0 := by decide +kernel

private theorem box11986_0_gram16_run : box11986_0_gram8_right.bind (run row11986Orientation.signs 2 0x21707053) = box11986_0_gram16_run0 :=
  box11986_0_gram16_run0_eq

private def box11986_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_0_gram16_run0 0 0 0 10 (128059476211741) false).map Grid.toRows)
private def box11986_0_gram16_left : Option (Grid 12) := box11986_0_gram16_leftRows.map Grid.ofRows
private theorem box11986_0_gram16_left_eq : splitChild? row11986Orientation.signs box11986_0_gram16_run0 0 0 0 10 (128059476211741) false = box11986_0_gram16_left := by decide +kernel

private def box11986_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_0_gram16_run0 0 0 0 10 (128059476211741) true).map Grid.toRows)
private def box11986_0_gram16_right : Option (Grid 12) := box11986_0_gram16_rightRows.map Grid.ofRows
private theorem box11986_0_gram16_right_eq : splitChild? row11986Orientation.signs box11986_0_gram16_run0 0 0 0 10 (128059476211741) true = box11986_0_gram16_right := by decide +kernel

private def box11986_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_0_gram16_left.bind (run row11986Orientation.signs 5 0x9172a375a780a130a310))).map Grid.toRows)
private def box11986_0_gram17_run0 : Option (Grid 12) := box11986_0_gram17_run0Rows.map Grid.ofRows
private theorem box11986_0_gram17_run0_eq : (box11986_0_gram16_left.bind (run row11986Orientation.signs 5 0x9172a375a780a130a310)) = box11986_0_gram17_run0 := by decide +kernel

private theorem box11986_0_gram17_run : box11986_0_gram16_left.bind (run row11986Orientation.signs 5 0x9172a375a780a130a310) = box11986_0_gram17_run0 :=
  box11986_0_gram17_run0_eq

private def box11986_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_0_gram17_run0 0 0 0 5 (147567321363236) false).map Grid.toRows)
private def box11986_0_gram17_left : Option (Grid 12) := box11986_0_gram17_leftRows.map Grid.ofRows
private theorem box11986_0_gram17_left_eq : splitChild? row11986Orientation.signs box11986_0_gram17_run0 0 0 0 5 (147567321363236) false = box11986_0_gram17_left := by decide +kernel

private def box11986_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_0_gram17_run0 0 0 0 5 (147567321363236) true).map Grid.toRows)
private def box11986_0_gram17_right : Option (Grid 12) := box11986_0_gram17_rightRows.map Grid.ofRows
private theorem box11986_0_gram17_right_eq : splitChild? row11986Orientation.signs box11986_0_gram17_run0 0 0 0 5 (147567321363236) true = box11986_0_gram17_right := by decide +kernel

private theorem box11986_0_gram18_run : box11986_0_gram17_left.bind (run row11986Orientation.signs 0 0x0) = box11986_0_gram17_left :=
  run_from_zero row11986Orientation.signs 0 box11986_0_gram17_left

private def box11986_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_0_gram17_left 0 0 0 10 (90010554794888) false).map Grid.toRows)
private def box11986_0_gram18_left : Option (Grid 12) := box11986_0_gram18_leftRows.map Grid.ofRows
private theorem box11986_0_gram18_left_eq : splitChild? row11986Orientation.signs box11986_0_gram17_left 0 0 0 10 (90010554794888) false = box11986_0_gram18_left := by decide +kernel

private def box11986_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_0_gram17_left 0 0 0 10 (90010554794888) true).map Grid.toRows)
private def box11986_0_gram18_right : Option (Grid 12) := box11986_0_gram18_rightRows.map Grid.ofRows
private theorem box11986_0_gram18_right_eq : splitChild? row11986Orientation.signs box11986_0_gram17_left 0 0 0 10 (90010554794888) true = box11986_0_gram18_right := by decide +kernel

private def box11986_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_0_gram18_left.bind (run row11986Orientation.signs 32 0x43104398409880948453937290729052403184a032a095804310439880a38453a2539372927190719031403184a043a032a043107285a87591a480a3a753a253825340a1a94182a032a0a250a130a310))).map Grid.toRows)
private def box11986_0_gram19_run0 : Option (Grid 12) := box11986_0_gram19_run0Rows.map Grid.ofRows
private theorem box11986_0_gram19_run0_eq : (box11986_0_gram18_left.bind (run row11986Orientation.signs 32 0x43104398409880948453937290729052403184a032a095804310439880a38453a2539372927190719031403184a043a032a043107285a87591a480a3a753a253825340a1a94182a032a0a250a130a310)) = box11986_0_gram19_run0 := by decide +kernel

private def box11986_0_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_0_gram19_run0.bind (run row11986Orientation.signs 8 0x43104398409880948453937290729052))).map Grid.toRows)
private def box11986_0_gram19_run32 : Option (Grid 12) := box11986_0_gram19_run32Rows.map Grid.ofRows
private theorem box11986_0_gram19_run32_eq : (box11986_0_gram19_run0.bind (run row11986Orientation.signs 8 0x43104398409880948453937290729052)) = box11986_0_gram19_run32 := by decide +kernel

private theorem box11986_0_gram19_run : box11986_0_gram18_left.bind (run row11986Orientation.signs 40 0x43104398409880948453937290729052403184a032a095804310439880a38453a2539372927190719031403184a043a032a043107285a87591a480a3a753a253825340a1a94182a032a0a250a130a310) = box11986_0_gram19_run32 :=
  run_from_eq row11986Orientation.signs 32 8 0x43104398409880948453937290729052403184a032a095804310439880a38453a2539372927190719031403184a043a032a043107285a87591a480a3a753a253825340a1a94182a032a0a250a130a310 box11986_0_gram19_run0_eq (box11986_0_gram19_run32_eq)

def box11986_0_gram19 : Tree 12 := .close 40 0x43104398409880948453937290729052403184a032a095804310439880a38453a2539372927190719031403184a043a032a043107285a87591a480a3a753a253825340a1a94182a032a0a250a130a310
private theorem box11986_0_gram19_checked : box11986_0_gram19.checkToFrom row11986Orientation.signs (fun _ => false) box11986_0_gram18_left = true :=
  Tree.checkToFrom_close_eq box11986_0_gram19_run (by decide +kernel)

private def box11986_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_0_gram18_right.bind (run row11986Orientation.signs 10 0x90719041b0a8a87591a4a75340a1a941a130a310))).map Grid.toRows)
private def box11986_0_gram20_run0 : Option (Grid 12) := box11986_0_gram20_run0Rows.map Grid.ofRows
private theorem box11986_0_gram20_run0_eq : (box11986_0_gram18_right.bind (run row11986Orientation.signs 10 0x90719041b0a8a87591a4a75340a1a941a130a310)) = box11986_0_gram20_run0 := by decide +kernel

private theorem box11986_0_gram20_run : box11986_0_gram18_right.bind (run row11986Orientation.signs 10 0x90719041b0a8a87591a4a75340a1a941a130a310) = box11986_0_gram20_run0 :=
  box11986_0_gram20_run0_eq

private def box11986_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_0_gram20_run0 0 0 0 5 (126368536447858) false).map Grid.toRows)
private def box11986_0_gram20_left : Option (Grid 12) := box11986_0_gram20_leftRows.map Grid.ofRows
private theorem box11986_0_gram20_left_eq : splitChild? row11986Orientation.signs box11986_0_gram20_run0 0 0 0 5 (126368536447858) false = box11986_0_gram20_left := by decide +kernel

private def box11986_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_0_gram20_run0 0 0 0 5 (126368536447858) true).map Grid.toRows)
private def box11986_0_gram20_right : Option (Grid 12) := box11986_0_gram20_rightRows.map Grid.ofRows
private theorem box11986_0_gram20_right_eq : splitChild? row11986Orientation.signs box11986_0_gram20_run0 0 0 0 5 (126368536447858) true = box11986_0_gram20_right := by decide +kernel

private def box11986_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_0_gram20_left.bind (run row11986Orientation.signs 24 0x908490524051954184a054a051a08490958091a4a053805391729072905292714051a94154a051a09580a15021505130))).map Grid.toRows)
private def box11986_0_gram21_run0 : Option (Grid 12) := box11986_0_gram21_run0Rows.map Grid.ofRows
private theorem box11986_0_gram21_run0_eq : (box11986_0_gram20_left.bind (run row11986Orientation.signs 24 0x908490524051954184a054a051a08490958091a4a053805391729072905292714051a94154a051a09580a15021505130)) = box11986_0_gram21_run0 := by decide +kernel

private theorem box11986_0_gram21_run : box11986_0_gram20_left.bind (run row11986Orientation.signs 24 0x908490524051954184a054a051a08490958091a4a053805391729072905292714051a94154a051a09580a15021505130) = box11986_0_gram21_run0 :=
  box11986_0_gram21_run0_eq

def box11986_0_gram21 : Tree 12 := .close 24 0x908490524051954184a054a051a08490958091a4a053805391729072905292714051a94154a051a09580a15021505130
private theorem box11986_0_gram21_checked : box11986_0_gram21.checkToFrom row11986Orientation.signs (fun _ => false) box11986_0_gram20_left = true :=
  Tree.checkToFrom_close_eq box11986_0_gram21_run (by decide +kernel)

private def box11986_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_0_gram20_right.bind (run row11986Orientation.signs 20 0xa375a7b2b270a310a2b7b2967285a19482539172b980217082a570a570539072905292719580a250))).map Grid.toRows)
private def box11986_0_gram22_run0 : Option (Grid 12) := box11986_0_gram22_run0Rows.map Grid.ofRows
private theorem box11986_0_gram22_run0_eq : (box11986_0_gram20_right.bind (run row11986Orientation.signs 20 0xa375a7b2b270a310a2b7b2967285a19482539172b980217082a570a570539072905292719580a250)) = box11986_0_gram22_run0 := by decide +kernel

private theorem box11986_0_gram22_run : box11986_0_gram20_right.bind (run row11986Orientation.signs 20 0xa375a7b2b270a310a2b7b2967285a19482539172b980217082a570a570539072905292719580a250) = box11986_0_gram22_run0 :=
  box11986_0_gram22_run0_eq

def box11986_0_gram22 : Tree 12 := .close 20 0xa375a7b2b270a310a2b7b2967285a19482539172b980217082a570a570539072905292719580a250
private theorem box11986_0_gram22_checked : box11986_0_gram22.checkToFrom row11986Orientation.signs (fun _ => false) box11986_0_gram20_right = true :=
  Tree.checkToFrom_close_eq box11986_0_gram22_run (by decide +kernel)

def box11986_0_gram20 : Tree 12 := .split 10 0x90719041b0a8a87591a4a75340a1a941a130a310 0 5 (126368536447858) box11986_0_gram21 box11986_0_gram22
private theorem box11986_0_gram20_checked : box11986_0_gram20.checkToFrom row11986Orientation.signs (fun _ => false) box11986_0_gram18_right = true :=
  Tree.checkToFrom_split_eq box11986_0_gram20_run box11986_0_gram20_left_eq box11986_0_gram20_right_eq box11986_0_gram21_checked box11986_0_gram22_checked

def box11986_0_gram18 : Tree 12 := .split 0 0x0 0 10 (90010554794888) box11986_0_gram19 box11986_0_gram20
private theorem box11986_0_gram18_checked : box11986_0_gram18.checkToFrom row11986Orientation.signs (fun _ => false) box11986_0_gram17_left = true :=
  Tree.checkToFrom_split_eq box11986_0_gram18_run box11986_0_gram18_left_eq box11986_0_gram18_right_eq box11986_0_gram19_checked box11986_0_gram20_checked

private def box11986_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_0_gram17_right.bind (run row11986Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11986_0_gram23_run0 : Option (Grid 12) := box11986_0_gram23_run0Rows.map Grid.ofRows
private theorem box11986_0_gram23_run0_eq : (box11986_0_gram17_right.bind (run row11986Orientation.signs 1 0x5130)) = box11986_0_gram23_run0 := by decide +kernel

private theorem box11986_0_gram23_run : box11986_0_gram17_right.bind (run row11986Orientation.signs 1 0x5130) = box11986_0_gram23_run0 :=
  box11986_0_gram23_run0_eq

def box11986_0_gram23 : Tree 12 := .close 1 0x5130
private theorem box11986_0_gram23_checked : box11986_0_gram23.checkToFrom row11986Orientation.signs (fun _ => false) box11986_0_gram17_right = true :=
  Tree.checkToFrom_close_eq box11986_0_gram23_run (by decide +kernel)

def box11986_0_gram17 : Tree 12 := .split 5 0x9172a375a780a130a310 0 5 (147567321363236) box11986_0_gram18 box11986_0_gram23
private theorem box11986_0_gram17_checked : box11986_0_gram17.checkToFrom row11986Orientation.signs (fun _ => false) box11986_0_gram16_left = true :=
  Tree.checkToFrom_split_eq box11986_0_gram17_run box11986_0_gram17_left_eq box11986_0_gram17_right_eq box11986_0_gram18_checked box11986_0_gram23_checked

private theorem box11986_0_gram24_run : box11986_0_gram16_right.bind (run row11986Orientation.signs 0 0x0) = box11986_0_gram16_right :=
  run_from_zero row11986Orientation.signs 0 box11986_0_gram16_right

private def box11986_0_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_0_gram16_right 0 0 0 5 (147567321363236) false).map Grid.toRows)
private def box11986_0_gram24_left : Option (Grid 12) := box11986_0_gram24_leftRows.map Grid.ofRows
private theorem box11986_0_gram24_left_eq : splitChild? row11986Orientation.signs box11986_0_gram16_right 0 0 0 5 (147567321363236) false = box11986_0_gram24_left := by decide +kernel

private def box11986_0_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_0_gram16_right 0 0 0 5 (147567321363236) true).map Grid.toRows)
private def box11986_0_gram24_right : Option (Grid 12) := box11986_0_gram24_rightRows.map Grid.ofRows
private theorem box11986_0_gram24_right_eq : splitChild? row11986Orientation.signs box11986_0_gram16_right 0 0 0 5 (147567321363236) true = box11986_0_gram24_right := by decide +kernel

private theorem box11986_0_gram25_run : box11986_0_gram24_left.bind (run row11986Orientation.signs 0 0x0) = box11986_0_gram24_left :=
  run_from_zero row11986Orientation.signs 0 box11986_0_gram24_left

private def box11986_0_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_0_gram24_left 0 0 0 10 (166108397628593) false).map Grid.toRows)
private def box11986_0_gram25_left : Option (Grid 12) := box11986_0_gram25_leftRows.map Grid.ofRows
private theorem box11986_0_gram25_left_eq : splitChild? row11986Orientation.signs box11986_0_gram24_left 0 0 0 10 (166108397628593) false = box11986_0_gram25_left := by decide +kernel

private def box11986_0_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_0_gram24_left 0 0 0 10 (166108397628593) true).map Grid.toRows)
private def box11986_0_gram25_right : Option (Grid 12) := box11986_0_gram25_rightRows.map Grid.ofRows
private theorem box11986_0_gram25_right_eq : splitChild? row11986Orientation.signs box11986_0_gram24_left 0 0 0 10 (166108397628593) true = box11986_0_gram25_right := by decide +kernel

private def box11986_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_0_gram25_left.bind (run row11986Orientation.signs 6 0x90414031431040a554a0a150))).map Grid.toRows)
private def box11986_0_gram26_run0 : Option (Grid 12) := box11986_0_gram26_run0Rows.map Grid.ofRows
private theorem box11986_0_gram26_run0_eq : (box11986_0_gram25_left.bind (run row11986Orientation.signs 6 0x90414031431040a554a0a150)) = box11986_0_gram26_run0 := by decide +kernel

private theorem box11986_0_gram26_run : box11986_0_gram25_left.bind (run row11986Orientation.signs 6 0x90414031431040a554a0a150) = box11986_0_gram26_run0 :=
  box11986_0_gram26_run0_eq

private def box11986_0_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_0_gram26_run0 0 0 0 5 (126368536447858) false).map Grid.toRows)
private def box11986_0_gram26_left : Option (Grid 12) := box11986_0_gram26_leftRows.map Grid.ofRows
private theorem box11986_0_gram26_left_eq : splitChild? row11986Orientation.signs box11986_0_gram26_run0 0 0 0 5 (126368536447858) false = box11986_0_gram26_left := by decide +kernel

private def box11986_0_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_0_gram26_run0 0 0 0 5 (126368536447858) true).map Grid.toRows)
private def box11986_0_gram26_right : Option (Grid 12) := box11986_0_gram26_rightRows.map Grid.ofRows
private theorem box11986_0_gram26_right_eq : splitChild? row11986Orientation.signs box11986_0_gram26_run0 0 0 0 5 (126368536447858) true = box11986_0_gram26_right := by decide +kernel

private def box11986_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_0_gram26_left.bind (run row11986Orientation.signs 3 0xa05151a05130))).map Grid.toRows)
private def box11986_0_gram27_run0 : Option (Grid 12) := box11986_0_gram27_run0Rows.map Grid.ofRows
private theorem box11986_0_gram27_run0_eq : (box11986_0_gram26_left.bind (run row11986Orientation.signs 3 0xa05151a05130)) = box11986_0_gram27_run0 := by decide +kernel

private theorem box11986_0_gram27_run : box11986_0_gram26_left.bind (run row11986Orientation.signs 3 0xa05151a05130) = box11986_0_gram27_run0 :=
  box11986_0_gram27_run0_eq

def box11986_0_gram27 : Tree 12 := .close 3 0xa05151a05130
private theorem box11986_0_gram27_checked : box11986_0_gram27.checkToFrom row11986Orientation.signs (fun _ => false) box11986_0_gram26_left = true :=
  Tree.checkToFrom_close_eq box11986_0_gram27_run (by decide +kernel)

private def box11986_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_0_gram26_right.bind (run row11986Orientation.signs 32 0x512021b7b2967285b1a4a194a1b2b1729172927182b0b480b970b8707285b1a490748453b0724071435182b0748084ba74bab0a8b296b480b970b87054a38453b0724351403184a04310b29640a554a34031b970b120a3104310b0a840a5a875a19454a3a7538253917290729271907154a051a0a130a3104310321040a5a375a19491729271403154a0a7802170431040a57053403154a0a2504310))).map Grid.toRows)
private def box11986_0_gram28_run0 : Option (Grid 12) := box11986_0_gram28_run0Rows.map Grid.ofRows
private theorem box11986_0_gram28_run0_eq : (box11986_0_gram26_right.bind (run row11986Orientation.signs 32 0x512021b7b2967285b1a4a194a1b2b1729172927182b0b480b970b8707285b1a490748453b0724071435182b0748084ba74bab0a8b296b480b970b87054a38453b0724351403184a04310b29640a554a34031b970b120a3104310b0a840a5a875a19454a3a7538253917290729271907154a051a0a130a3104310321040a5a375a19491729271403154a0a7802170431040a57053403154a0a2504310)) = box11986_0_gram28_run0 := by decide +kernel

private def box11986_0_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_0_gram28_run0.bind (run row11986Orientation.signs 32 0x512021b7b2967285b1a4a194a1b2b1729172927182b0b480b970b8707285b1a490748453b0724071435182b0748084ba74bab0a8b296b480b970b87054a38453b0724351403184a04310b29640a554a34031b970b120a3104310b0a8))).map Grid.toRows)
private def box11986_0_gram28_run32 : Option (Grid 12) := box11986_0_gram28_run32Rows.map Grid.ofRows
private theorem box11986_0_gram28_run32_eq : (box11986_0_gram28_run0.bind (run row11986Orientation.signs 32 0x512021b7b2967285b1a4a194a1b2b1729172927182b0b480b970b8707285b1a490748453b0724071435182b0748084ba74bab0a8b296b480b970b87054a38453b0724351403184a04310b29640a554a34031b970b120a3104310b0a8)) = box11986_0_gram28_run32 := by decide +kernel

private def box11986_0_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_0_gram28_run32.bind (run row11986Orientation.signs 14 0x512021b7b2967285b1a4a194a1b2b1729172927182b0b480b970b870))).map Grid.toRows)
private def box11986_0_gram28_run64 : Option (Grid 12) := box11986_0_gram28_run64Rows.map Grid.ofRows
private theorem box11986_0_gram28_run64_eq : (box11986_0_gram28_run32.bind (run row11986Orientation.signs 14 0x512021b7b2967285b1a4a194a1b2b1729172927182b0b480b970b870)) = box11986_0_gram28_run64 := by decide +kernel

private theorem box11986_0_gram28_run : box11986_0_gram26_right.bind (run row11986Orientation.signs 78 0x512021b7b2967285b1a4a194a1b2b1729172927182b0b480b970b8707285b1a490748453b0724071435182b0748084ba74bab0a8b296b480b970b87054a38453b0724351403184a04310b29640a554a34031b970b120a3104310b0a840a5a875a19454a3a7538253917290729271907154a051a0a130a3104310321040a5a375a19491729271403154a0a7802170431040a57053403154a0a2504310) = box11986_0_gram28_run64 :=
  run_from_eq row11986Orientation.signs 32 46 0x512021b7b2967285b1a4a194a1b2b1729172927182b0b480b970b8707285b1a490748453b0724071435182b0748084ba74bab0a8b296b480b970b87054a38453b0724351403184a04310b29640a554a34031b970b120a3104310b0a840a5a875a19454a3a7538253917290729271907154a051a0a130a3104310321040a5a375a19491729271403154a0a7802170431040a57053403154a0a2504310 box11986_0_gram28_run0_eq (run_from_eq row11986Orientation.signs 32 14 0x512021b7b2967285b1a4a194a1b2b1729172927182b0b480b970b8707285b1a490748453b0724071435182b0748084ba74bab0a8b296b480b970b87054a38453b0724351403184a04310b29640a554a34031b970b120a3104310b0a8 box11986_0_gram28_run32_eq (box11986_0_gram28_run64_eq))

def box11986_0_gram28 : Tree 12 := .close 78 0x512021b7b2967285b1a4a194a1b2b1729172927182b0b480b970b8707285b1a490748453b0724071435182b0748084ba74bab0a8b296b480b970b87054a38453b0724351403184a04310b29640a554a34031b970b120a3104310b0a840a5a875a19454a3a7538253917290729271907154a051a0a130a3104310321040a5a375a19491729271403154a0a7802170431040a57053403154a0a2504310
private theorem box11986_0_gram28_checked : box11986_0_gram28.checkToFrom row11986Orientation.signs (fun _ => false) box11986_0_gram26_right = true :=
  Tree.checkToFrom_close_eq box11986_0_gram28_run (by decide +kernel)

def box11986_0_gram26 : Tree 12 := .split 6 0x90414031431040a554a0a150 0 5 (126368536447858) box11986_0_gram27 box11986_0_gram28
private theorem box11986_0_gram26_checked : box11986_0_gram26.checkToFrom row11986Orientation.signs (fun _ => false) box11986_0_gram25_left = true :=
  Tree.checkToFrom_split_eq box11986_0_gram26_run box11986_0_gram26_left_eq box11986_0_gram26_right_eq box11986_0_gram27_checked box11986_0_gram28_checked

private def box11986_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_0_gram25_right.bind (run row11986Orientation.signs 32 0x704174b0b470b0a840a5b084748354837083845380434031431040a554834031431084ba4031b480431040a554a3548384534031431084ba40a554bab4808453403143104031a3104310b0a840a5a150))).map Grid.toRows)
private def box11986_0_gram29_run0 : Option (Grid 12) := box11986_0_gram29_run0Rows.map Grid.ofRows
private theorem box11986_0_gram29_run0_eq : (box11986_0_gram25_right.bind (run row11986Orientation.signs 32 0x704174b0b470b0a840a5b084748354837083845380434031431040a554834031431084ba4031b480431040a554a3548384534031431084ba40a554bab4808453403143104031a3104310b0a840a5a150)) = box11986_0_gram29_run0 := by decide +kernel

private def box11986_0_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_0_gram29_run0.bind (run row11986Orientation.signs 8 0x704174b0b470b0a840a5b08474835483))).map Grid.toRows)
private def box11986_0_gram29_run32 : Option (Grid 12) := box11986_0_gram29_run32Rows.map Grid.ofRows
private theorem box11986_0_gram29_run32_eq : (box11986_0_gram29_run0.bind (run row11986Orientation.signs 8 0x704174b0b470b0a840a5b08474835483)) = box11986_0_gram29_run32 := by decide +kernel

private theorem box11986_0_gram29_run : box11986_0_gram25_right.bind (run row11986Orientation.signs 40 0x704174b0b470b0a840a5b084748354837083845380434031431040a554834031431084ba4031b480431040a554a3548384534031431084ba40a554bab4808453403143104031a3104310b0a840a5a150) = box11986_0_gram29_run32 :=
  run_from_eq row11986Orientation.signs 32 8 0x704174b0b470b0a840a5b084748354837083845380434031431040a554834031431084ba4031b480431040a554a3548384534031431084ba40a554bab4808453403143104031a3104310b0a840a5a150 box11986_0_gram29_run0_eq (box11986_0_gram29_run32_eq)

def box11986_0_gram29 : Tree 12 := .close 40 0x704174b0b470b0a840a5b084748354837083845380434031431040a554834031431084ba4031b480431040a554a3548384534031431084ba40a554bab4808453403143104031a3104310b0a840a5a150
private theorem box11986_0_gram29_checked : box11986_0_gram29.checkToFrom row11986Orientation.signs (fun _ => false) box11986_0_gram25_right = true :=
  Tree.checkToFrom_close_eq box11986_0_gram29_run (by decide +kernel)

def box11986_0_gram25 : Tree 12 := .split 0 0x0 0 10 (166108397628593) box11986_0_gram26 box11986_0_gram29
private theorem box11986_0_gram25_checked : box11986_0_gram25.checkToFrom row11986Orientation.signs (fun _ => false) box11986_0_gram24_left = true :=
  Tree.checkToFrom_split_eq box11986_0_gram25_run box11986_0_gram25_left_eq box11986_0_gram25_right_eq box11986_0_gram26_checked box11986_0_gram29_checked

private def box11986_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_0_gram24_right.bind (run row11986Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11986_0_gram30_run0 : Option (Grid 12) := box11986_0_gram30_run0Rows.map Grid.ofRows
private theorem box11986_0_gram30_run0_eq : (box11986_0_gram24_right.bind (run row11986Orientation.signs 1 0x5130)) = box11986_0_gram30_run0 := by decide +kernel

private theorem box11986_0_gram30_run : box11986_0_gram24_right.bind (run row11986Orientation.signs 1 0x5130) = box11986_0_gram30_run0 :=
  box11986_0_gram30_run0_eq

def box11986_0_gram30 : Tree 12 := .close 1 0x5130
private theorem box11986_0_gram30_checked : box11986_0_gram30.checkToFrom row11986Orientation.signs (fun _ => false) box11986_0_gram24_right = true :=
  Tree.checkToFrom_close_eq box11986_0_gram30_run (by decide +kernel)

def box11986_0_gram24 : Tree 12 := .split 0 0x0 0 5 (147567321363236) box11986_0_gram25 box11986_0_gram30
private theorem box11986_0_gram24_checked : box11986_0_gram24.checkToFrom row11986Orientation.signs (fun _ => false) box11986_0_gram16_right = true :=
  Tree.checkToFrom_split_eq box11986_0_gram24_run box11986_0_gram24_left_eq box11986_0_gram24_right_eq box11986_0_gram25_checked box11986_0_gram30_checked

def box11986_0_gram16 : Tree 12 := .split 2 0x21707053 0 10 (128059476211741) box11986_0_gram17 box11986_0_gram24
private theorem box11986_0_gram16_checked : box11986_0_gram16.checkToFrom row11986Orientation.signs (fun _ => false) box11986_0_gram8_right = true :=
  Tree.checkToFrom_split_eq box11986_0_gram16_run box11986_0_gram16_left_eq box11986_0_gram16_right_eq box11986_0_gram17_checked box11986_0_gram24_checked

def box11986_0_gram8 : Tree 12 := .split 0 0x0 0 5 (105169751532480) box11986_0_gram9 box11986_0_gram16
private theorem box11986_0_gram8_checked : box11986_0_gram8.checkToFrom row11986Orientation.signs (fun _ => false) box11986_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box11986_0_gram8_run box11986_0_gram8_left_eq box11986_0_gram8_right_eq box11986_0_gram9_checked box11986_0_gram16_checked

def box11986_0_gram0 : Tree 12 := .split 7 0x32702130b5a8a3855173b0624031 0 10 (51961633378036) box11986_0_gram1 box11986_0_gram8
private theorem box11986_0_gram0_checked : box11986_0_gram0.checkToFrom row11986Orientation.signs (fun _ => false) box11986_0_start = true :=
  Tree.checkToFrom_split_eq box11986_0_gram0_run box11986_0_gram0_left_eq box11986_0_gram0_right_eq box11986_0_gram1_checked box11986_0_gram8_checked

def box11986_0 : CoherenceTree 12 := .box box11986_0_gram0

theorem box11986_0_checked : box11986_0.withAngles row11986Pattern row11986Orientation.signs row11986Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11986Pattern) (s := row11986Orientation.signs) (cuts := row11986Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box11986_0_gram0)
    box11986_0_start_eq box11986_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
