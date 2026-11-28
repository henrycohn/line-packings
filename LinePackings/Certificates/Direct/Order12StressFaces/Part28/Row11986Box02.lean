module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11986 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11986_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11986Pattern row11986Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box11986_2_start : Option (Grid 12) := box11986_2_startRows.map Grid.ofRows
private theorem box11986_2_start_eq : (some (angleStart row11986Pattern row11986Cuts (204526754952379, 204896190859312))) = box11986_2_start := by decide +kernel

private def box11986_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_2_start.bind (run row11986Orientation.signs 7 0x2130b5a8a3855173b06240313270))).map Grid.toRows)
private def box11986_2_gram0_run0 : Option (Grid 12) := box11986_2_gram0_run0Rows.map Grid.ofRows
private theorem box11986_2_gram0_run0_eq : (box11986_2_start.bind (run row11986Orientation.signs 7 0x2130b5a8a3855173b06240313270)) = box11986_2_gram0_run0 := by decide +kernel

private theorem box11986_2_gram0_run : box11986_2_start.bind (run row11986Orientation.signs 7 0x2130b5a8a3855173b06240313270) = box11986_2_gram0_run0 :=
  box11986_2_gram0_run0_eq

private def box11986_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_2_gram0_run0 0 0 0 10 (54006733381381) false).map Grid.toRows)
private def box11986_2_gram0_left : Option (Grid 12) := box11986_2_gram0_leftRows.map Grid.ofRows
private theorem box11986_2_gram0_left_eq : splitChild? row11986Orientation.signs box11986_2_gram0_run0 0 0 0 10 (54006733381381) false = box11986_2_gram0_left := by decide +kernel

private def box11986_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_2_gram0_run0 0 0 0 10 (54006733381381) true).map Grid.toRows)
private def box11986_2_gram0_right : Option (Grid 12) := box11986_2_gram0_rightRows.map Grid.ofRows
private theorem box11986_2_gram0_right_eq : splitChild? row11986Orientation.signs box11986_2_gram0_run0 0 0 0 10 (54006733381381) true = box11986_2_gram0_right := by decide +kernel

private def box11986_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_2_gram0_left.bind (run row11986Orientation.signs 5 0x50a3a053a375a783a320))).map Grid.toRows)
private def box11986_2_gram1_run0 : Option (Grid 12) := box11986_2_gram1_run0Rows.map Grid.ofRows
private theorem box11986_2_gram1_run0_eq : (box11986_2_gram0_left.bind (run row11986Orientation.signs 5 0x50a3a053a375a783a320)) = box11986_2_gram1_run0 := by decide +kernel

private theorem box11986_2_gram1_run : box11986_2_gram0_left.bind (run row11986Orientation.signs 5 0x50a3a053a375a783a320) = box11986_2_gram1_run0 :=
  box11986_2_gram1_run0_eq

private def box11986_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_2_gram1_run0 0 0 0 10 (-21132341282612) false).map Grid.toRows)
private def box11986_2_gram1_left : Option (Grid 12) := box11986_2_gram1_leftRows.map Grid.ofRows
private theorem box11986_2_gram1_left_eq : splitChild? row11986Orientation.signs box11986_2_gram1_run0 0 0 0 10 (-21132341282612) false = box11986_2_gram1_left := by decide +kernel

private def box11986_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_2_gram1_run0 0 0 0 10 (-21132341282612) true).map Grid.toRows)
private def box11986_2_gram1_right : Option (Grid 12) := box11986_2_gram1_rightRows.map Grid.ofRows
private theorem box11986_2_gram1_right_eq : splitChild? row11986Orientation.signs box11986_2_gram1_run0 0 0 0 10 (-21132341282612) true = box11986_2_gram1_right := by decide +kernel

private def box11986_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_2_gram1_left.bind (run row11986Orientation.signs 5 0xa320321021a0a130a320))).map Grid.toRows)
private def box11986_2_gram2_run0 : Option (Grid 12) := box11986_2_gram2_run0Rows.map Grid.ofRows
private theorem box11986_2_gram2_run0_eq : (box11986_2_gram1_left.bind (run row11986Orientation.signs 5 0xa320321021a0a130a320)) = box11986_2_gram2_run0 := by decide +kernel

private theorem box11986_2_gram2_run : box11986_2_gram1_left.bind (run row11986Orientation.signs 5 0xa320321021a0a130a320) = box11986_2_gram2_run0 :=
  box11986_2_gram2_run0_eq

def box11986_2_gram2 : Tree 12 := .close 5 0xa320321021a0a130a320
private theorem box11986_2_gram2_checked : box11986_2_gram2.checkToFrom row11986Orientation.signs (fun _ => false) box11986_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box11986_2_gram2_run (by decide +kernel)

private theorem box11986_2_gram3_run : box11986_2_gram1_right.bind (run row11986Orientation.signs 0 0x0) = box11986_2_gram1_right :=
  run_from_zero row11986Orientation.signs 0 box11986_2_gram1_right

private def box11986_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_2_gram1_right 0 0 0 5 (81289224823022) false).map Grid.toRows)
private def box11986_2_gram3_left : Option (Grid 12) := box11986_2_gram3_leftRows.map Grid.ofRows
private theorem box11986_2_gram3_left_eq : splitChild? row11986Orientation.signs box11986_2_gram1_right 0 0 0 5 (81289224823022) false = box11986_2_gram3_left := by decide +kernel

private def box11986_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_2_gram1_right 0 0 0 5 (81289224823022) true).map Grid.toRows)
private def box11986_2_gram3_right : Option (Grid 12) := box11986_2_gram3_rightRows.map Grid.ofRows
private theorem box11986_2_gram3_right_eq : splitChild? row11986Orientation.signs box11986_2_gram1_right 0 0 0 5 (81289224823022) true = box11986_2_gram3_right := by decide +kernel

private def box11986_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_2_gram3_left.bind (run row11986Orientation.signs 11 0x50315130512050737053703221303210708521505130))).map Grid.toRows)
private def box11986_2_gram4_run0 : Option (Grid 12) := box11986_2_gram4_run0Rows.map Grid.ofRows
private theorem box11986_2_gram4_run0_eq : (box11986_2_gram3_left.bind (run row11986Orientation.signs 11 0x50315130512050737053703221303210708521505130)) = box11986_2_gram4_run0 := by decide +kernel

private theorem box11986_2_gram4_run : box11986_2_gram3_left.bind (run row11986Orientation.signs 11 0x50315130512050737053703221303210708521505130) = box11986_2_gram4_run0 :=
  box11986_2_gram4_run0_eq

def box11986_2_gram4 : Tree 12 := .close 11 0x50315130512050737053703221303210708521505130
private theorem box11986_2_gram4_checked : box11986_2_gram4.checkToFrom row11986Orientation.signs (fun _ => false) box11986_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box11986_2_gram4_run (by decide +kernel)

private theorem box11986_2_gram5_run : box11986_2_gram3_right.bind (run row11986Orientation.signs 0 0x0) = box11986_2_gram3_right :=
  run_from_zero row11986Orientation.signs 0 box11986_2_gram3_right

private def box11986_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_2_gram3_right 0 0 0 10 (16935524468140) false).map Grid.toRows)
private def box11986_2_gram5_left : Option (Grid 12) := box11986_2_gram5_leftRows.map Grid.ofRows
private theorem box11986_2_gram5_left_eq : splitChild? row11986Orientation.signs box11986_2_gram3_right 0 0 0 10 (16935524468140) false = box11986_2_gram5_left := by decide +kernel

private def box11986_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_2_gram3_right 0 0 0 10 (16935524468140) true).map Grid.toRows)
private def box11986_2_gram5_right : Option (Grid 12) := box11986_2_gram5_rightRows.map Grid.ofRows
private theorem box11986_2_gram5_right_eq : splitChild? row11986Orientation.signs box11986_2_gram3_right 0 0 0 10 (16935524468140) true = box11986_2_gram5_right := by decide +kernel

private def box11986_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_2_gram5_left.bind (run row11986Orientation.signs 5 0xa041a130a041a130a320))).map Grid.toRows)
private def box11986_2_gram6_run0 : Option (Grid 12) := box11986_2_gram6_run0Rows.map Grid.ofRows
private theorem box11986_2_gram6_run0_eq : (box11986_2_gram5_left.bind (run row11986Orientation.signs 5 0xa041a130a041a130a320)) = box11986_2_gram6_run0 := by decide +kernel

private theorem box11986_2_gram6_run : box11986_2_gram5_left.bind (run row11986Orientation.signs 5 0xa041a130a041a130a320) = box11986_2_gram6_run0 :=
  box11986_2_gram6_run0_eq

def box11986_2_gram6 : Tree 12 := .close 5 0xa041a130a041a130a320
private theorem box11986_2_gram6_checked : box11986_2_gram6.checkToFrom row11986Orientation.signs (fun _ => false) box11986_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box11986_2_gram6_run (by decide +kernel)

private def box11986_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_2_gram5_right.bind (run row11986Orientation.signs 32 0xa194a98391839381a341934143a0a1404310819481539172713251329271403184a043a032a021304310728591a480a3a2538253a941403132a021a0a3204398a25393729172927184a032a02130a320728580a3a253825332a0a320431091a4a25340a182a032a0a250a130))).map Grid.toRows)
private def box11986_2_gram7_run0 : Option (Grid 12) := box11986_2_gram7_run0Rows.map Grid.ofRows
private theorem box11986_2_gram7_run0_eq : (box11986_2_gram5_right.bind (run row11986Orientation.signs 32 0xa194a98391839381a341934143a0a1404310819481539172713251329271403184a043a032a021304310728591a480a3a2538253a941403132a021a0a3204398a25393729172927184a032a02130a320728580a3a253825332a0a320431091a4a25340a182a032a0a250a130)) = box11986_2_gram7_run0 := by decide +kernel

private def box11986_2_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_2_gram7_run0.bind (run row11986Orientation.signs 22 0xa194a98391839381a341934143a0a1404310819481539172713251329271403184a043a032a0213043107285))).map Grid.toRows)
private def box11986_2_gram7_run32 : Option (Grid 12) := box11986_2_gram7_run32Rows.map Grid.ofRows
private theorem box11986_2_gram7_run32_eq : (box11986_2_gram7_run0.bind (run row11986Orientation.signs 22 0xa194a98391839381a341934143a0a1404310819481539172713251329271403184a043a032a0213043107285)) = box11986_2_gram7_run32 := by decide +kernel

private theorem box11986_2_gram7_run : box11986_2_gram5_right.bind (run row11986Orientation.signs 54 0xa194a98391839381a341934143a0a1404310819481539172713251329271403184a043a032a021304310728591a480a3a2538253a941403132a021a0a3204398a25393729172927184a032a02130a320728580a3a253825332a0a320431091a4a25340a182a032a0a250a130) = box11986_2_gram7_run32 :=
  run_from_eq row11986Orientation.signs 32 22 0xa194a98391839381a341934143a0a1404310819481539172713251329271403184a043a032a021304310728591a480a3a2538253a941403132a021a0a3204398a25393729172927184a032a02130a320728580a3a253825332a0a320431091a4a25340a182a032a0a250a130 box11986_2_gram7_run0_eq (box11986_2_gram7_run32_eq)

def box11986_2_gram7 : Tree 12 := .close 54 0xa194a98391839381a341934143a0a1404310819481539172713251329271403184a043a032a021304310728591a480a3a2538253a941403132a021a0a3204398a25393729172927184a032a02130a320728580a3a253825332a0a320431091a4a25340a182a032a0a250a130
private theorem box11986_2_gram7_checked : box11986_2_gram7.checkToFrom row11986Orientation.signs (fun _ => false) box11986_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box11986_2_gram7_run (by decide +kernel)

def box11986_2_gram5 : Tree 12 := .split 0 0x0 0 10 (16935524468140) box11986_2_gram6 box11986_2_gram7
private theorem box11986_2_gram5_checked : box11986_2_gram5.checkToFrom row11986Orientation.signs (fun _ => false) box11986_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box11986_2_gram5_run box11986_2_gram5_left_eq box11986_2_gram5_right_eq box11986_2_gram6_checked box11986_2_gram7_checked

def box11986_2_gram3 : Tree 12 := .split 0 0x0 0 5 (81289224823022) box11986_2_gram4 box11986_2_gram5
private theorem box11986_2_gram3_checked : box11986_2_gram3.checkToFrom row11986Orientation.signs (fun _ => false) box11986_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box11986_2_gram3_run box11986_2_gram3_left_eq box11986_2_gram3_right_eq box11986_2_gram4_checked box11986_2_gram5_checked

def box11986_2_gram1 : Tree 12 := .split 5 0x50a3a053a375a783a320 0 10 (-21132341282612) box11986_2_gram2 box11986_2_gram3
private theorem box11986_2_gram1_checked : box11986_2_gram1.checkToFrom row11986Orientation.signs (fun _ => false) box11986_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box11986_2_gram1_run box11986_2_gram1_left_eq box11986_2_gram1_right_eq box11986_2_gram2_checked box11986_2_gram3_checked

private theorem box11986_2_gram8_run : box11986_2_gram0_right.bind (run row11986Orientation.signs 0 0x0) = box11986_2_gram0_right :=
  run_from_zero row11986Orientation.signs 0 box11986_2_gram0_right

private def box11986_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_2_gram0_right 0 0 0 5 (104845912805828) false).map Grid.toRows)
private def box11986_2_gram8_left : Option (Grid 12) := box11986_2_gram8_leftRows.map Grid.ofRows
private theorem box11986_2_gram8_left_eq : splitChild? row11986Orientation.signs box11986_2_gram0_right 0 0 0 5 (104845912805828) false = box11986_2_gram8_left := by decide +kernel

private def box11986_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_2_gram0_right 0 0 0 5 (104845912805828) true).map Grid.toRows)
private def box11986_2_gram8_right : Option (Grid 12) := box11986_2_gram8_rightRows.map Grid.ofRows
private theorem box11986_2_gram8_right_eq : splitChild? row11986Orientation.signs box11986_2_gram0_right 0 0 0 5 (104845912805828) true = box11986_2_gram8_right := by decide +kernel

private theorem box11986_2_gram9_run : box11986_2_gram8_left.bind (run row11986Orientation.signs 0 0x0) = box11986_2_gram8_left :=
  run_from_zero row11986Orientation.signs 0 box11986_2_gram8_left

private def box11986_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_2_gram8_left 0 0 0 10 (129451462120346) false).map Grid.toRows)
private def box11986_2_gram9_left : Option (Grid 12) := box11986_2_gram9_leftRows.map Grid.ofRows
private theorem box11986_2_gram9_left_eq : splitChild? row11986Orientation.signs box11986_2_gram8_left 0 0 0 10 (129451462120346) false = box11986_2_gram9_left := by decide +kernel

private def box11986_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_2_gram8_left 0 0 0 10 (129451462120346) true).map Grid.toRows)
private def box11986_2_gram9_right : Option (Grid 12) := box11986_2_gram9_rightRows.map Grid.ofRows
private theorem box11986_2_gram9_right_eq : splitChild? row11986Orientation.signs box11986_2_gram8_left 0 0 0 10 (129451462120346) true = box11986_2_gram9_right := by decide +kernel

private def box11986_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_2_gram9_left.bind (run row11986Orientation.signs 3 0xa310a130a310))).map Grid.toRows)
private def box11986_2_gram10_run0 : Option (Grid 12) := box11986_2_gram10_run0Rows.map Grid.ofRows
private theorem box11986_2_gram10_run0_eq : (box11986_2_gram9_left.bind (run row11986Orientation.signs 3 0xa310a130a310)) = box11986_2_gram10_run0 := by decide +kernel

private theorem box11986_2_gram10_run : box11986_2_gram9_left.bind (run row11986Orientation.signs 3 0xa310a130a310) = box11986_2_gram10_run0 :=
  box11986_2_gram10_run0_eq

private def box11986_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_2_gram10_run0 0 0 0 5 (60299721364857) false).map Grid.toRows)
private def box11986_2_gram10_left : Option (Grid 12) := box11986_2_gram10_leftRows.map Grid.ofRows
private theorem box11986_2_gram10_left_eq : splitChild? row11986Orientation.signs box11986_2_gram10_run0 0 0 0 5 (60299721364857) false = box11986_2_gram10_left := by decide +kernel

private def box11986_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_2_gram10_run0 0 0 0 5 (60299721364857) true).map Grid.toRows)
private def box11986_2_gram10_right : Option (Grid 12) := box11986_2_gram10_rightRows.map Grid.ofRows
private theorem box11986_2_gram10_right_eq : splitChild? row11986Orientation.signs box11986_2_gram10_run0 0 0 0 5 (60299721364857) true = box11986_2_gram10_right := by decide +kernel

private def box11986_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_2_gram10_left.bind (run row11986Orientation.signs 6 0xa310a031a350a15051305120))).map Grid.toRows)
private def box11986_2_gram11_run0 : Option (Grid 12) := box11986_2_gram11_run0Rows.map Grid.ofRows
private theorem box11986_2_gram11_run0_eq : (box11986_2_gram10_left.bind (run row11986Orientation.signs 6 0xa310a031a350a15051305120)) = box11986_2_gram11_run0 := by decide +kernel

private theorem box11986_2_gram11_run : box11986_2_gram10_left.bind (run row11986Orientation.signs 6 0xa310a031a350a15051305120) = box11986_2_gram11_run0 :=
  box11986_2_gram11_run0_eq

def box11986_2_gram11 : Tree 12 := .close 6 0xa310a031a350a15051305120
private theorem box11986_2_gram11_checked : box11986_2_gram11.checkToFrom row11986Orientation.signs (fun _ => false) box11986_2_gram10_left = true :=
  Tree.checkToFrom_close_eq box11986_2_gram11_run (by decide +kernel)

private def box11986_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_2_gram10_right.bind (run row11986Orientation.signs 32 0x439293529532938192714251954154a032a0a3504350543051302130431032102197518772858194918454a350a37183a2538253a053a341403184a032a08490a35043504310a875819454a38073a7538453a253a053917290627032908192719071a341403184a0a350435071302130431032107285a87591a481948073a7538253a053917260727032a9414031a32184a054a0a180a350435071302130431032107285a87591a48073a753a2538253a053a73270324051a941a32154a0a180213032107285a2538253a0537053917251329271827132502130a3103210708591a490a48153a0538053405154a0a350a15021505130))).map Grid.toRows)
private def box11986_2_gram12_run0 : Option (Grid 12) := box11986_2_gram12_run0Rows.map Grid.ofRows
private theorem box11986_2_gram12_run0_eq : (box11986_2_gram10_right.bind (run row11986Orientation.signs 32 0x439293529532938192714251954154a032a0a3504350543051302130431032102197518772858194918454a350a37183a2538253a053a341403184a032a08490a35043504310a875819454a38073a7538453a253a053917290627032908192719071a341403184a0a350435071302130431032107285a87591a481948073a7538253a053917260727032a9414031a32184a054a0a180a350435071302130431032107285a87591a48073a753a2538253a053a73270324051a941a32154a0a180213032107285a2538253a0537053917251329271827132502130a3103210708591a490a48153a0538053405154a0a350a15021505130)) = box11986_2_gram12_run0 := by decide +kernel

private def box11986_2_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_2_gram12_run0.bind (run row11986Orientation.signs 32 0x439293529532938192714251954154a032a0a3504350543051302130431032102197518772858194918454a350a37183a2538253a053a341403184a032a08490a35043504310a875819454a38073a7538453a253a053917290627032908192719071a341403184a0a350435071302130431032107285a87591a481948073a7538253a053917260727032a9414031a32184a054a0a180a350435071302130431032107285a87591a48073a753a2538253a053a7327032))).map Grid.toRows)
private def box11986_2_gram12_run32 : Option (Grid 12) := box11986_2_gram12_run32Rows.map Grid.ofRows
private theorem box11986_2_gram12_run32_eq : (box11986_2_gram12_run0.bind (run row11986Orientation.signs 32 0x439293529532938192714251954154a032a0a3504350543051302130431032102197518772858194918454a350a37183a2538253a053a341403184a032a08490a35043504310a875819454a38073a7538453a253a053917290627032908192719071a341403184a0a350435071302130431032107285a87591a481948073a7538253a053917260727032a9414031a32184a054a0a180a350435071302130431032107285a87591a48073a753a2538253a053a7327032)) = box11986_2_gram12_run32 := by decide +kernel

private def box11986_2_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_2_gram12_run32.bind (run row11986Orientation.signs 32 0x439293529532938192714251954154a032a0a3504350543051302130431032102197518772858194918454a350a37183a2538253a053a341403184a032a08490a35043504310a875819454a38073a7538453a253a053917290627032908192719071a341403184a0a350435071302130431032107285))).map Grid.toRows)
private def box11986_2_gram12_run64 : Option (Grid 12) := box11986_2_gram12_run64Rows.map Grid.ofRows
private theorem box11986_2_gram12_run64_eq : (box11986_2_gram12_run32.bind (run row11986Orientation.signs 32 0x439293529532938192714251954154a032a0a3504350543051302130431032102197518772858194918454a350a37183a2538253a053a341403184a032a08490a35043504310a875819454a38073a7538453a253a053917290627032908192719071a341403184a0a350435071302130431032107285)) = box11986_2_gram12_run64 := by decide +kernel

private def box11986_2_gram12_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_2_gram12_run64.bind (run row11986Orientation.signs 27 0x439293529532938192714251954154a032a0a3504350543051302130431032102197518772858194918454a350a37183a2538253a053))).map Grid.toRows)
private def box11986_2_gram12_run96 : Option (Grid 12) := box11986_2_gram12_run96Rows.map Grid.ofRows
private theorem box11986_2_gram12_run96_eq : (box11986_2_gram12_run64.bind (run row11986Orientation.signs 27 0x439293529532938192714251954154a032a0a3504350543051302130431032102197518772858194918454a350a37183a2538253a053)) = box11986_2_gram12_run96 := by decide +kernel

private theorem box11986_2_gram12_run : box11986_2_gram10_right.bind (run row11986Orientation.signs 123 0x439293529532938192714251954154a032a0a3504350543051302130431032102197518772858194918454a350a37183a2538253a053a341403184a032a08490a35043504310a875819454a38073a7538453a253a053917290627032908192719071a341403184a0a350435071302130431032107285a87591a481948073a7538253a053917260727032a9414031a32184a054a0a180a350435071302130431032107285a87591a48073a753a2538253a053a73270324051a941a32154a0a180213032107285a2538253a0537053917251329271827132502130a3103210708591a490a48153a0538053405154a0a350a15021505130) = box11986_2_gram12_run96 :=
  run_from_eq row11986Orientation.signs 32 91 0x439293529532938192714251954154a032a0a3504350543051302130431032102197518772858194918454a350a37183a2538253a053a341403184a032a08490a35043504310a875819454a38073a7538453a253a053917290627032908192719071a341403184a0a350435071302130431032107285a87591a481948073a7538253a053917260727032a9414031a32184a054a0a180a350435071302130431032107285a87591a48073a753a2538253a053a73270324051a941a32154a0a180213032107285a2538253a0537053917251329271827132502130a3103210708591a490a48153a0538053405154a0a350a15021505130 box11986_2_gram12_run0_eq (run_from_eq row11986Orientation.signs 32 59 0x439293529532938192714251954154a032a0a3504350543051302130431032102197518772858194918454a350a37183a2538253a053a341403184a032a08490a35043504310a875819454a38073a7538453a253a053917290627032908192719071a341403184a0a350435071302130431032107285a87591a481948073a7538253a053917260727032a9414031a32184a054a0a180a350435071302130431032107285a87591a48073a753a2538253a053a7327032 box11986_2_gram12_run32_eq (run_from_eq row11986Orientation.signs 32 27 0x439293529532938192714251954154a032a0a3504350543051302130431032102197518772858194918454a350a37183a2538253a053a341403184a032a08490a35043504310a875819454a38073a7538453a253a053917290627032908192719071a341403184a0a350435071302130431032107285 box11986_2_gram12_run64_eq (box11986_2_gram12_run96_eq)))

def box11986_2_gram12 : Tree 12 := .close 123 0x439293529532938192714251954154a032a0a3504350543051302130431032102197518772858194918454a350a37183a2538253a053a341403184a032a08490a35043504310a875819454a38073a7538453a253a053917290627032908192719071a341403184a0a350435071302130431032107285a87591a481948073a7538253a053917260727032a9414031a32184a054a0a180a350435071302130431032107285a87591a48073a753a2538253a053a73270324051a941a32154a0a180213032107285a2538253a0537053917251329271827132502130a3103210708591a490a48153a0538053405154a0a350a15021505130
private theorem box11986_2_gram12_checked : box11986_2_gram12.checkToFrom row11986Orientation.signs (fun _ => false) box11986_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box11986_2_gram12_run (by decide +kernel)

def box11986_2_gram10 : Tree 12 := .split 3 0xa310a130a310 0 5 (60299721364857) box11986_2_gram11 box11986_2_gram12
private theorem box11986_2_gram10_checked : box11986_2_gram10.checkToFrom row11986Orientation.signs (fun _ => false) box11986_2_gram9_left = true :=
  Tree.checkToFrom_split_eq box11986_2_gram10_run box11986_2_gram10_left_eq box11986_2_gram10_right_eq box11986_2_gram11_checked box11986_2_gram12_checked

private theorem box11986_2_gram13_run : box11986_2_gram9_right.bind (run row11986Orientation.signs 0 0x0) = box11986_2_gram9_right :=
  run_from_zero row11986Orientation.signs 0 box11986_2_gram9_right

private def box11986_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_2_gram9_right 0 0 0 5 (60299721364857) false).map Grid.toRows)
private def box11986_2_gram13_left : Option (Grid 12) := box11986_2_gram13_leftRows.map Grid.ofRows
private theorem box11986_2_gram13_left_eq : splitChild? row11986Orientation.signs box11986_2_gram9_right 0 0 0 5 (60299721364857) false = box11986_2_gram13_left := by decide +kernel

private def box11986_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_2_gram9_right 0 0 0 5 (60299721364857) true).map Grid.toRows)
private def box11986_2_gram13_right : Option (Grid 12) := box11986_2_gram13_rightRows.map Grid.ofRows
private theorem box11986_2_gram13_right_eq : splitChild? row11986Orientation.signs box11986_2_gram9_right 0 0 0 5 (60299721364857) true = box11986_2_gram13_right := by decide +kernel

private def box11986_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_2_gram13_left.bind (run row11986Orientation.signs 2 0xa0515130))).map Grid.toRows)
private def box11986_2_gram14_run0 : Option (Grid 12) := box11986_2_gram14_run0Rows.map Grid.ofRows
private theorem box11986_2_gram14_run0_eq : (box11986_2_gram13_left.bind (run row11986Orientation.signs 2 0xa0515130)) = box11986_2_gram14_run0 := by decide +kernel

private theorem box11986_2_gram14_run : box11986_2_gram13_left.bind (run row11986Orientation.signs 2 0xa0515130) = box11986_2_gram14_run0 :=
  box11986_2_gram14_run0_eq

def box11986_2_gram14 : Tree 12 := .close 2 0xa0515130
private theorem box11986_2_gram14_checked : box11986_2_gram14.checkToFrom row11986Orientation.signs (fun _ => false) box11986_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box11986_2_gram14_run (by decide +kernel)

private def box11986_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_2_gram13_right.bind (run row11986Orientation.signs 4 0x50a1a051a1505130))).map Grid.toRows)
private def box11986_2_gram15_run0 : Option (Grid 12) := box11986_2_gram15_run0Rows.map Grid.ofRows
private theorem box11986_2_gram15_run0_eq : (box11986_2_gram13_right.bind (run row11986Orientation.signs 4 0x50a1a051a1505130)) = box11986_2_gram15_run0 := by decide +kernel

private theorem box11986_2_gram15_run : box11986_2_gram13_right.bind (run row11986Orientation.signs 4 0x50a1a051a1505130) = box11986_2_gram15_run0 :=
  box11986_2_gram15_run0_eq

def box11986_2_gram15 : Tree 12 := .close 4 0x50a1a051a1505130
private theorem box11986_2_gram15_checked : box11986_2_gram15.checkToFrom row11986Orientation.signs (fun _ => false) box11986_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box11986_2_gram15_run (by decide +kernel)

def box11986_2_gram13 : Tree 12 := .split 0 0x0 0 5 (60299721364857) box11986_2_gram14 box11986_2_gram15
private theorem box11986_2_gram13_checked : box11986_2_gram13.checkToFrom row11986Orientation.signs (fun _ => false) box11986_2_gram9_right = true :=
  Tree.checkToFrom_split_eq box11986_2_gram13_run box11986_2_gram13_left_eq box11986_2_gram13_right_eq box11986_2_gram14_checked box11986_2_gram15_checked

def box11986_2_gram9 : Tree 12 := .split 0 0x0 0 10 (129451462120346) box11986_2_gram10 box11986_2_gram13
private theorem box11986_2_gram9_checked : box11986_2_gram9.checkToFrom row11986Orientation.signs (fun _ => false) box11986_2_gram8_left = true :=
  Tree.checkToFrom_split_eq box11986_2_gram9_run box11986_2_gram9_left_eq box11986_2_gram9_right_eq box11986_2_gram10_checked box11986_2_gram13_checked

private def box11986_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_2_gram8_right.bind (run row11986Orientation.signs 3 0x817021707053))).map Grid.toRows)
private def box11986_2_gram16_run0 : Option (Grid 12) := box11986_2_gram16_run0Rows.map Grid.ofRows
private theorem box11986_2_gram16_run0_eq : (box11986_2_gram8_right.bind (run row11986Orientation.signs 3 0x817021707053)) = box11986_2_gram16_run0 := by decide +kernel

private theorem box11986_2_gram16_run : box11986_2_gram8_right.bind (run row11986Orientation.signs 3 0x817021707053) = box11986_2_gram16_run0 :=
  box11986_2_gram16_run0_eq

private def box11986_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_2_gram16_run0 0 0 0 10 (129451462120346) false).map Grid.toRows)
private def box11986_2_gram16_left : Option (Grid 12) := box11986_2_gram16_leftRows.map Grid.ofRows
private theorem box11986_2_gram16_left_eq : splitChild? row11986Orientation.signs box11986_2_gram16_run0 0 0 0 10 (129451462120346) false = box11986_2_gram16_left := by decide +kernel

private def box11986_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_2_gram16_run0 0 0 0 10 (129451462120346) true).map Grid.toRows)
private def box11986_2_gram16_right : Option (Grid 12) := box11986_2_gram16_rightRows.map Grid.ofRows
private theorem box11986_2_gram16_right_eq : splitChild? row11986Orientation.signs box11986_2_gram16_run0 0 0 0 10 (129451462120346) true = box11986_2_gram16_right := by decide +kernel

private def box11986_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_2_gram16_left.bind (run row11986Orientation.signs 5 0x9172a130a310a375a780))).map Grid.toRows)
private def box11986_2_gram17_run0 : Option (Grid 12) := box11986_2_gram17_run0Rows.map Grid.ofRows
private theorem box11986_2_gram17_run0_eq : (box11986_2_gram16_left.bind (run row11986Orientation.signs 5 0x9172a130a310a375a780)) = box11986_2_gram17_run0 := by decide +kernel

private theorem box11986_2_gram17_run : box11986_2_gram16_left.bind (run row11986Orientation.signs 5 0x9172a130a310a375a780) = box11986_2_gram17_run0 :=
  box11986_2_gram17_run0_eq

private def box11986_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_2_gram17_run0 0 0 0 5 (145712608732212) false).map Grid.toRows)
private def box11986_2_gram17_left : Option (Grid 12) := box11986_2_gram17_leftRows.map Grid.ofRows
private theorem box11986_2_gram17_left_eq : splitChild? row11986Orientation.signs box11986_2_gram17_run0 0 0 0 5 (145712608732212) false = box11986_2_gram17_left := by decide +kernel

private def box11986_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_2_gram17_run0 0 0 0 5 (145712608732212) true).map Grid.toRows)
private def box11986_2_gram17_right : Option (Grid 12) := box11986_2_gram17_rightRows.map Grid.ofRows
private theorem box11986_2_gram17_right_eq : splitChild? row11986Orientation.signs box11986_2_gram17_run0 0 0 0 5 (145712608732212) true = box11986_2_gram17_right := by decide +kernel

private theorem box11986_2_gram18_run : box11986_2_gram17_left.bind (run row11986Orientation.signs 0 0x0) = box11986_2_gram17_left :=
  run_from_zero row11986Orientation.signs 0 box11986_2_gram17_left

private def box11986_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_2_gram17_left 0 0 0 10 (91729097750863) false).map Grid.toRows)
private def box11986_2_gram18_left : Option (Grid 12) := box11986_2_gram18_leftRows.map Grid.ofRows
private theorem box11986_2_gram18_left_eq : splitChild? row11986Orientation.signs box11986_2_gram17_left 0 0 0 10 (91729097750863) false = box11986_2_gram18_left := by decide +kernel

private def box11986_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_2_gram17_left 0 0 0 10 (91729097750863) true).map Grid.toRows)
private def box11986_2_gram18_right : Option (Grid 12) := box11986_2_gram18_rightRows.map Grid.ofRows
private theorem box11986_2_gram18_right_eq : splitChild? row11986Orientation.signs box11986_2_gram17_left 0 0 0 10 (91729097750863) true = box11986_2_gram18_right := by decide +kernel

private def box11986_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_2_gram18_left.bind (run row11986Orientation.signs 32 0x7210219791a4a1947183a9808194845381539172907290525132927184a09580217043102197728591a480a382539071a9419041403143a032a04310a87591a4a753a25340a182a032a0a250a130a310))).map Grid.toRows)
private def box11986_2_gram19_run0 : Option (Grid 12) := box11986_2_gram19_run0Rows.map Grid.ofRows
private theorem box11986_2_gram19_run0_eq : (box11986_2_gram18_left.bind (run row11986Orientation.signs 32 0x7210219791a4a1947183a9808194845381539172907290525132927184a09580217043102197728591a480a382539071a9419041403143a032a04310a87591a4a753a25340a182a032a0a250a130a310)) = box11986_2_gram19_run0 := by decide +kernel

private def box11986_2_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_2_gram19_run0.bind (run row11986Orientation.signs 8 0x7210219791a4a1947183a98081948453))).map Grid.toRows)
private def box11986_2_gram19_run32 : Option (Grid 12) := box11986_2_gram19_run32Rows.map Grid.ofRows
private theorem box11986_2_gram19_run32_eq : (box11986_2_gram19_run0.bind (run row11986Orientation.signs 8 0x7210219791a4a1947183a98081948453)) = box11986_2_gram19_run32 := by decide +kernel

private theorem box11986_2_gram19_run : box11986_2_gram18_left.bind (run row11986Orientation.signs 40 0x7210219791a4a1947183a9808194845381539172907290525132927184a09580217043102197728591a480a382539071a9419041403143a032a04310a87591a4a753a25340a182a032a0a250a130a310) = box11986_2_gram19_run32 :=
  run_from_eq row11986Orientation.signs 32 8 0x7210219791a4a1947183a9808194845381539172907290525132927184a09580217043102197728591a480a382539071a9419041403143a032a04310a87591a4a753a25340a182a032a0a250a130a310 box11986_2_gram19_run0_eq (box11986_2_gram19_run32_eq)

def box11986_2_gram19 : Tree 12 := .close 40 0x7210219791a4a1947183a9808194845381539172907290525132927184a09580217043102197728591a480a382539071a9419041403143a032a04310a87591a4a753a25340a182a032a0a250a130a310
private theorem box11986_2_gram19_checked : box11986_2_gram19.checkToFrom row11986Orientation.signs (fun _ => false) box11986_2_gram18_left = true :=
  Tree.checkToFrom_close_eq box11986_2_gram19_run (by decide +kernel)

private def box11986_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_2_gram18_right.bind (run row11986Orientation.signs 8 0xb0a891a4825340a132a0a250a130a310))).map Grid.toRows)
private def box11986_2_gram20_run0 : Option (Grid 12) := box11986_2_gram20_run0Rows.map Grid.ofRows
private theorem box11986_2_gram20_run0_eq : (box11986_2_gram18_right.bind (run row11986Orientation.signs 8 0xb0a891a4825340a132a0a250a130a310)) = box11986_2_gram20_run0 := by decide +kernel

private theorem box11986_2_gram20_run : box11986_2_gram18_right.bind (run row11986Orientation.signs 8 0xb0a891a4825340a132a0a250a130a310) = box11986_2_gram20_run0 :=
  box11986_2_gram20_run0_eq

private def box11986_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_2_gram20_run0 0 0 0 5 (125279260769020) false).map Grid.toRows)
private def box11986_2_gram20_left : Option (Grid 12) := box11986_2_gram20_leftRows.map Grid.ofRows
private theorem box11986_2_gram20_left_eq : splitChild? row11986Orientation.signs box11986_2_gram20_run0 0 0 0 5 (125279260769020) false = box11986_2_gram20_left := by decide +kernel

private def box11986_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_2_gram20_run0 0 0 0 5 (125279260769020) true).map Grid.toRows)
private def box11986_2_gram20_right : Option (Grid 12) := box11986_2_gram20_rightRows.map Grid.ofRows
private theorem box11986_2_gram20_right_eq : splitChild? row11986Orientation.signs box11986_2_gram20_run0 0 0 0 5 (125279260769020) true = box11986_2_gram20_right := by decide +kernel

private def box11986_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_2_gram20_left.bind (run row11986Orientation.signs 32 0x421040982197728591a442a37183a253825381539172907290529271a94184a042a051a03250a1502150a31043107285a87591a4a75382537153a053805391724051a94154a082a032a051a0a350a250a15021505130))).map Grid.toRows)
private def box11986_2_gram21_run0 : Option (Grid 12) := box11986_2_gram21_run0Rows.map Grid.ofRows
private theorem box11986_2_gram21_run0_eq : (box11986_2_gram20_left.bind (run row11986Orientation.signs 32 0x421040982197728591a442a37183a253825381539172907290529271a94184a042a051a03250a1502150a31043107285a87591a4a75382537153a053805391724051a94154a082a032a051a0a350a250a15021505130)) = box11986_2_gram21_run0 := by decide +kernel

private def box11986_2_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_2_gram21_run0.bind (run row11986Orientation.signs 11 0x421040982197728591a442a37183a253825381539172))).map Grid.toRows)
private def box11986_2_gram21_run32 : Option (Grid 12) := box11986_2_gram21_run32Rows.map Grid.ofRows
private theorem box11986_2_gram21_run32_eq : (box11986_2_gram21_run0.bind (run row11986Orientation.signs 11 0x421040982197728591a442a37183a253825381539172)) = box11986_2_gram21_run32 := by decide +kernel

private theorem box11986_2_gram21_run : box11986_2_gram20_left.bind (run row11986Orientation.signs 43 0x421040982197728591a442a37183a253825381539172907290529271a94184a042a051a03250a1502150a31043107285a87591a4a75382537153a053805391724051a94154a082a032a051a0a350a250a15021505130) = box11986_2_gram21_run32 :=
  run_from_eq row11986Orientation.signs 32 11 0x421040982197728591a442a37183a253825381539172907290529271a94184a042a051a03250a1502150a31043107285a87591a4a75382537153a053805391724051a94154a082a032a051a0a350a250a15021505130 box11986_2_gram21_run0_eq (box11986_2_gram21_run32_eq)

def box11986_2_gram21 : Tree 12 := .close 43 0x421040982197728591a442a37183a253825381539172907290529271a94184a042a051a03250a1502150a31043107285a87591a4a75382537153a053805391724051a94154a082a032a051a0a350a250a15021505130
private theorem box11986_2_gram21_checked : box11986_2_gram21.checkToFrom row11986Orientation.signs (fun _ => false) box11986_2_gram20_left = true :=
  Tree.checkToFrom_close_eq box11986_2_gram21_run (by decide +kernel)

private def box11986_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_2_gram20_right.bind (run row11986Orientation.signs 21 0xa375a753a7b2a310b296a19491729271b980217072859072905292719071217082a5705390729271a250))).map Grid.toRows)
private def box11986_2_gram22_run0 : Option (Grid 12) := box11986_2_gram22_run0Rows.map Grid.ofRows
private theorem box11986_2_gram22_run0_eq : (box11986_2_gram20_right.bind (run row11986Orientation.signs 21 0xa375a753a7b2a310b296a19491729271b980217072859072905292719071217082a5705390729271a250)) = box11986_2_gram22_run0 := by decide +kernel

private theorem box11986_2_gram22_run : box11986_2_gram20_right.bind (run row11986Orientation.signs 21 0xa375a753a7b2a310b296a19491729271b980217072859072905292719071217082a5705390729271a250) = box11986_2_gram22_run0 :=
  box11986_2_gram22_run0_eq

def box11986_2_gram22 : Tree 12 := .close 21 0xa375a753a7b2a310b296a19491729271b980217072859072905292719071217082a5705390729271a250
private theorem box11986_2_gram22_checked : box11986_2_gram22.checkToFrom row11986Orientation.signs (fun _ => false) box11986_2_gram20_right = true :=
  Tree.checkToFrom_close_eq box11986_2_gram22_run (by decide +kernel)

def box11986_2_gram20 : Tree 12 := .split 8 0xb0a891a4825340a132a0a250a130a310 0 5 (125279260769020) box11986_2_gram21 box11986_2_gram22
private theorem box11986_2_gram20_checked : box11986_2_gram20.checkToFrom row11986Orientation.signs (fun _ => false) box11986_2_gram18_right = true :=
  Tree.checkToFrom_split_eq box11986_2_gram20_run box11986_2_gram20_left_eq box11986_2_gram20_right_eq box11986_2_gram21_checked box11986_2_gram22_checked

def box11986_2_gram18 : Tree 12 := .split 0 0x0 0 10 (91729097750863) box11986_2_gram19 box11986_2_gram20
private theorem box11986_2_gram18_checked : box11986_2_gram18.checkToFrom row11986Orientation.signs (fun _ => false) box11986_2_gram17_left = true :=
  Tree.checkToFrom_split_eq box11986_2_gram18_run box11986_2_gram18_left_eq box11986_2_gram18_right_eq box11986_2_gram19_checked box11986_2_gram20_checked

private def box11986_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_2_gram17_right.bind (run row11986Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11986_2_gram23_run0 : Option (Grid 12) := box11986_2_gram23_run0Rows.map Grid.ofRows
private theorem box11986_2_gram23_run0_eq : (box11986_2_gram17_right.bind (run row11986Orientation.signs 1 0x5130)) = box11986_2_gram23_run0 := by decide +kernel

private theorem box11986_2_gram23_run : box11986_2_gram17_right.bind (run row11986Orientation.signs 1 0x5130) = box11986_2_gram23_run0 :=
  box11986_2_gram23_run0_eq

def box11986_2_gram23 : Tree 12 := .close 1 0x5130
private theorem box11986_2_gram23_checked : box11986_2_gram23.checkToFrom row11986Orientation.signs (fun _ => false) box11986_2_gram17_right = true :=
  Tree.checkToFrom_close_eq box11986_2_gram23_run (by decide +kernel)

def box11986_2_gram17 : Tree 12 := .split 5 0x9172a130a310a375a780 0 5 (145712608732212) box11986_2_gram18 box11986_2_gram23
private theorem box11986_2_gram17_checked : box11986_2_gram17.checkToFrom row11986Orientation.signs (fun _ => false) box11986_2_gram16_left = true :=
  Tree.checkToFrom_split_eq box11986_2_gram17_run box11986_2_gram17_left_eq box11986_2_gram17_right_eq box11986_2_gram18_checked box11986_2_gram23_checked

private theorem box11986_2_gram24_run : box11986_2_gram16_right.bind (run row11986Orientation.signs 0 0x0) = box11986_2_gram16_right :=
  run_from_zero row11986Orientation.signs 0 box11986_2_gram16_right

private def box11986_2_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_2_gram16_right 0 0 0 5 (145712608732212) false).map Grid.toRows)
private def box11986_2_gram24_left : Option (Grid 12) := box11986_2_gram24_leftRows.map Grid.ofRows
private theorem box11986_2_gram24_left_eq : splitChild? row11986Orientation.signs box11986_2_gram16_right 0 0 0 5 (145712608732212) false = box11986_2_gram24_left := by decide +kernel

private def box11986_2_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_2_gram16_right 0 0 0 5 (145712608732212) true).map Grid.toRows)
private def box11986_2_gram24_right : Option (Grid 12) := box11986_2_gram24_rightRows.map Grid.ofRows
private theorem box11986_2_gram24_right_eq : splitChild? row11986Orientation.signs box11986_2_gram16_right 0 0 0 5 (145712608732212) true = box11986_2_gram24_right := by decide +kernel

private theorem box11986_2_gram25_run : box11986_2_gram24_left.bind (run row11986Orientation.signs 0 0x0) = box11986_2_gram24_left :=
  run_from_zero row11986Orientation.signs 0 box11986_2_gram24_left

private def box11986_2_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_2_gram24_left 0 0 0 10 (167173826489829) false).map Grid.toRows)
private def box11986_2_gram25_left : Option (Grid 12) := box11986_2_gram25_leftRows.map Grid.ofRows
private theorem box11986_2_gram25_left_eq : splitChild? row11986Orientation.signs box11986_2_gram24_left 0 0 0 10 (167173826489829) false = box11986_2_gram25_left := by decide +kernel

private def box11986_2_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_2_gram24_left 0 0 0 10 (167173826489829) true).map Grid.toRows)
private def box11986_2_gram25_right : Option (Grid 12) := box11986_2_gram25_rightRows.map Grid.ofRows
private theorem box11986_2_gram25_right_eq : splitChild? row11986Orientation.signs box11986_2_gram24_left 0 0 0 10 (167173826489829) true = box11986_2_gram25_right := by decide +kernel

private def box11986_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_2_gram25_left.bind (run row11986Orientation.signs 10 0x4031431040a5403154a043104031431040a554a0))).map Grid.toRows)
private def box11986_2_gram26_run0 : Option (Grid 12) := box11986_2_gram26_run0Rows.map Grid.ofRows
private theorem box11986_2_gram26_run0_eq : (box11986_2_gram25_left.bind (run row11986Orientation.signs 10 0x4031431040a5403154a043104031431040a554a0)) = box11986_2_gram26_run0 := by decide +kernel

private theorem box11986_2_gram26_run : box11986_2_gram25_left.bind (run row11986Orientation.signs 10 0x4031431040a5403154a043104031431040a554a0) = box11986_2_gram26_run0 :=
  box11986_2_gram26_run0_eq

private def box11986_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_2_gram26_run0 0 0 0 5 (125279260769020) false).map Grid.toRows)
private def box11986_2_gram26_left : Option (Grid 12) := box11986_2_gram26_leftRows.map Grid.ofRows
private theorem box11986_2_gram26_left_eq : splitChild? row11986Orientation.signs box11986_2_gram26_run0 0 0 0 5 (125279260769020) false = box11986_2_gram26_left := by decide +kernel

private def box11986_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_2_gram26_run0 0 0 0 5 (125279260769020) true).map Grid.toRows)
private def box11986_2_gram26_right : Option (Grid 12) := box11986_2_gram26_rightRows.map Grid.ofRows
private theorem box11986_2_gram26_right_eq : splitChild? row11986Orientation.signs box11986_2_gram26_run0 0 0 0 5 (125279260769020) true = box11986_2_gram26_right := by decide +kernel

private def box11986_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_2_gram26_left.bind (run row11986Orientation.signs 4 0xa05151a0a1505130))).map Grid.toRows)
private def box11986_2_gram27_run0 : Option (Grid 12) := box11986_2_gram27_run0Rows.map Grid.ofRows
private theorem box11986_2_gram27_run0_eq : (box11986_2_gram26_left.bind (run row11986Orientation.signs 4 0xa05151a0a1505130)) = box11986_2_gram27_run0 := by decide +kernel

private theorem box11986_2_gram27_run : box11986_2_gram26_left.bind (run row11986Orientation.signs 4 0xa05151a0a1505130) = box11986_2_gram27_run0 :=
  box11986_2_gram27_run0_eq

def box11986_2_gram27 : Tree 12 := .close 4 0xa05151a0a1505130
private theorem box11986_2_gram27_checked : box11986_2_gram27.checkToFrom row11986Orientation.signs (fun _ => false) box11986_2_gram26_left = true :=
  Tree.checkToFrom_close_eq box11986_2_gram27_run (by decide +kernel)

private def box11986_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_2_gram26_right.bind (run row11986Orientation.signs 32 0x4031431040a554a34031431040a554a34031431040a554a34031431040a554a34031431040a554a34031431040a554a34031431040a554a34031a310431040a5a19454a3917292719071403154a0a310431040a5a194917290729271403154a0431040a5a3755183403154a0a78081702170431040a57053403154a0a1504310))).map Grid.toRows)
private def box11986_2_gram28_run0 : Option (Grid 12) := box11986_2_gram28_run0Rows.map Grid.ofRows
private theorem box11986_2_gram28_run0_eq : (box11986_2_gram26_right.bind (run row11986Orientation.signs 32 0x4031431040a554a34031431040a554a34031431040a554a34031431040a554a34031431040a554a34031431040a554a34031431040a554a34031a310431040a5a19454a3917292719071403154a0a310431040a5a194917290729271403154a0431040a5a3755183403154a0a78081702170431040a57053403154a0a1504310)) = box11986_2_gram28_run0 := by decide +kernel

private def box11986_2_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_2_gram28_run0.bind (run row11986Orientation.signs 32 0x4031431040a554a34031431040a554a34031431040a554a34031431040a554a34031431040a554a34031431040a554a34031431040a554a34031a310431040a5))).map Grid.toRows)
private def box11986_2_gram28_run32 : Option (Grid 12) := box11986_2_gram28_run32Rows.map Grid.ofRows
private theorem box11986_2_gram28_run32_eq : (box11986_2_gram28_run0.bind (run row11986Orientation.signs 32 0x4031431040a554a34031431040a554a34031431040a554a34031431040a554a34031431040a554a34031431040a554a34031431040a554a34031a310431040a5)) = box11986_2_gram28_run32 := by decide +kernel

private theorem box11986_2_gram28_run : box11986_2_gram26_right.bind (run row11986Orientation.signs 64 0x4031431040a554a34031431040a554a34031431040a554a34031431040a554a34031431040a554a34031431040a554a34031431040a554a34031a310431040a5a19454a3917292719071403154a0a310431040a5a194917290729271403154a0431040a5a3755183403154a0a78081702170431040a57053403154a0a1504310) = box11986_2_gram28_run32 :=
  run_from_eq row11986Orientation.signs 32 32 0x4031431040a554a34031431040a554a34031431040a554a34031431040a554a34031431040a554a34031431040a554a34031431040a554a34031a310431040a5a19454a3917292719071403154a0a310431040a5a194917290729271403154a0431040a5a3755183403154a0a78081702170431040a57053403154a0a1504310 box11986_2_gram28_run0_eq (box11986_2_gram28_run32_eq)

private def box11986_2_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_2_gram28_run32 0 0 0 10 (148312644305087) false).map Grid.toRows)
private def box11986_2_gram28_left : Option (Grid 12) := box11986_2_gram28_leftRows.map Grid.ofRows
private theorem box11986_2_gram28_left_eq : splitChild? row11986Orientation.signs box11986_2_gram28_run32 0 0 0 10 (148312644305087) false = box11986_2_gram28_left := by decide +kernel

private def box11986_2_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_2_gram28_run32 0 0 0 10 (148312644305087) true).map Grid.toRows)
private def box11986_2_gram28_right : Option (Grid 12) := box11986_2_gram28_rightRows.map Grid.ofRows
private theorem box11986_2_gram28_right_eq : splitChild? row11986Orientation.signs box11986_2_gram28_run32 0 0 0 10 (148312644305087) true = box11986_2_gram28_right := by decide +kernel

private def box11986_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_2_gram28_left.bind (run row11986Orientation.signs 32 0x542151a021a05120a210421021b7b29640a57285b1a4a19454a38253b472917292714271435182b051a021a0b970b470a310321074bab0a8a2b7b296a875a19454a342a3a753745391729072749192719071435151a021a0b480b970a310b0a842a5a875a37591a4a19454a37483a75384539172907240a19271435184a054a051a021a0a250a130a310))).map Grid.toRows)
private def box11986_2_gram29_run0 : Option (Grid 12) := box11986_2_gram29_run0Rows.map Grid.ofRows
private theorem box11986_2_gram29_run0_eq : (box11986_2_gram28_left.bind (run row11986Orientation.signs 32 0x542151a021a05120a210421021b7b29640a57285b1a4a19454a38253b472917292714271435182b051a021a0b970b470a310321074bab0a8a2b7b296a875a19454a342a3a753745391729072749192719071435151a021a0b480b970a310b0a842a5a875a37591a4a19454a37483a75384539172907240a19271435184a054a051a021a0a250a130a310)) = box11986_2_gram29_run0 := by decide +kernel

private def box11986_2_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_2_gram29_run0.bind (run row11986Orientation.signs 32 0x542151a021a05120a210421021b7b29640a57285b1a4a19454a38253b472917292714271435182b051a021a0b970b470a310321074bab0a8a2b7b296a875a19454a342a3a75374539172))).map Grid.toRows)
private def box11986_2_gram29_run32 : Option (Grid 12) := box11986_2_gram29_run32Rows.map Grid.ofRows
private theorem box11986_2_gram29_run32_eq : (box11986_2_gram29_run0.bind (run row11986Orientation.signs 32 0x542151a021a05120a210421021b7b29640a57285b1a4a19454a38253b472917292714271435182b051a021a0b970b470a310321074bab0a8a2b7b296a875a19454a342a3a75374539172)) = box11986_2_gram29_run32 := by decide +kernel

private def box11986_2_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_2_gram29_run32.bind (run row11986Orientation.signs 5 0x542151a021a05120a210))).map Grid.toRows)
private def box11986_2_gram29_run64 : Option (Grid 12) := box11986_2_gram29_run64Rows.map Grid.ofRows
private theorem box11986_2_gram29_run64_eq : (box11986_2_gram29_run32.bind (run row11986Orientation.signs 5 0x542151a021a05120a210)) = box11986_2_gram29_run64 := by decide +kernel

private theorem box11986_2_gram29_run : box11986_2_gram28_left.bind (run row11986Orientation.signs 69 0x542151a021a05120a210421021b7b29640a57285b1a4a19454a38253b472917292714271435182b051a021a0b970b470a310321074bab0a8a2b7b296a875a19454a342a3a753745391729072749192719071435151a021a0b480b970a310b0a842a5a875a37591a4a19454a37483a75384539172907240a19271435184a054a051a021a0a250a130a310) = box11986_2_gram29_run64 :=
  run_from_eq row11986Orientation.signs 32 37 0x542151a021a05120a210421021b7b29640a57285b1a4a19454a38253b472917292714271435182b051a021a0b970b470a310321074bab0a8a2b7b296a875a19454a342a3a753745391729072749192719071435151a021a0b480b970a310b0a842a5a875a37591a4a19454a37483a75384539172907240a19271435184a054a051a021a0a250a130a310 box11986_2_gram29_run0_eq (run_from_eq row11986Orientation.signs 32 5 0x542151a021a05120a210421021b7b29640a57285b1a4a19454a38253b472917292714271435182b051a021a0b970b470a310321074bab0a8a2b7b296a875a19454a342a3a75374539172 box11986_2_gram29_run32_eq (box11986_2_gram29_run64_eq))

def box11986_2_gram29 : Tree 12 := .close 69 0x542151a021a05120a210421021b7b29640a57285b1a4a19454a38253b472917292714271435182b051a021a0b970b470a310321074bab0a8a2b7b296a875a19454a342a3a753745391729072749192719071435151a021a0b480b970a310b0a842a5a875a37591a4a19454a37483a75384539172907240a19271435184a054a051a021a0a250a130a310
private theorem box11986_2_gram29_checked : box11986_2_gram29.checkToFrom row11986Orientation.signs (fun _ => false) box11986_2_gram28_left = true :=
  Tree.checkToFrom_close_eq box11986_2_gram29_run (by decide +kernel)

private def box11986_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_2_gram28_right.bind (run row11986Orientation.signs 32 0x5420421021b7b29640a57285b1a49274a15454a38253b47242714071704182b042a051a021a0b970b870a31043104210321074bab0a8b29640a5a15454a3a753745392714351403151a021a0b480b970b870a1207410a310b0a840a5a875a375a15454a37483a75384539072435151a0a250a310))).map Grid.toRows)
private def box11986_2_gram30_run0 : Option (Grid 12) := box11986_2_gram30_run0Rows.map Grid.ofRows
private theorem box11986_2_gram30_run0_eq : (box11986_2_gram28_right.bind (run row11986Orientation.signs 32 0x5420421021b7b29640a57285b1a49274a15454a38253b47242714071704182b042a051a021a0b970b870a31043104210321074bab0a8b29640a5a15454a3a753745392714351403151a021a0b480b970b870a1207410a310b0a840a5a875a375a15454a37483a75384539072435151a0a250a310)) = box11986_2_gram30_run0 := by decide +kernel

private def box11986_2_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_2_gram30_run0.bind (run row11986Orientation.signs 26 0x5420421021b7b29640a57285b1a49274a15454a38253b47242714071704182b042a051a021a0b970b870a31043104210321074ba))).map Grid.toRows)
private def box11986_2_gram30_run32 : Option (Grid 12) := box11986_2_gram30_run32Rows.map Grid.ofRows
private theorem box11986_2_gram30_run32_eq : (box11986_2_gram30_run0.bind (run row11986Orientation.signs 26 0x5420421021b7b29640a57285b1a49274a15454a38253b47242714071704182b042a051a021a0b970b870a31043104210321074ba)) = box11986_2_gram30_run32 := by decide +kernel

private theorem box11986_2_gram30_run : box11986_2_gram28_right.bind (run row11986Orientation.signs 58 0x5420421021b7b29640a57285b1a49274a15454a38253b47242714071704182b042a051a021a0b970b870a31043104210321074bab0a8b29640a5a15454a3a753745392714351403151a021a0b480b970b870a1207410a310b0a840a5a875a375a15454a37483a75384539072435151a0a250a310) = box11986_2_gram30_run32 :=
  run_from_eq row11986Orientation.signs 32 26 0x5420421021b7b29640a57285b1a49274a15454a38253b47242714071704182b042a051a021a0b970b870a31043104210321074bab0a8b29640a5a15454a3a753745392714351403151a021a0b480b970b870a1207410a310b0a840a5a875a375a15454a37483a75384539072435151a0a250a310 box11986_2_gram30_run0_eq (box11986_2_gram30_run32_eq)

def box11986_2_gram30 : Tree 12 := .close 58 0x5420421021b7b29640a57285b1a49274a15454a38253b47242714071704182b042a051a021a0b970b870a31043104210321074bab0a8b29640a5a15454a3a753745392714351403151a021a0b480b970b870a1207410a310b0a840a5a875a375a15454a37483a75384539072435151a0a250a310
private theorem box11986_2_gram30_checked : box11986_2_gram30.checkToFrom row11986Orientation.signs (fun _ => false) box11986_2_gram28_right = true :=
  Tree.checkToFrom_close_eq box11986_2_gram30_run (by decide +kernel)

def box11986_2_gram28 : Tree 12 := .split 64 0x4031431040a554a34031431040a554a34031431040a554a34031431040a554a34031431040a554a34031431040a554a34031431040a554a34031a310431040a5a19454a3917292719071403154a0a310431040a5a194917290729271403154a0431040a5a3755183403154a0a78081702170431040a57053403154a0a1504310 0 10 (148312644305087) box11986_2_gram29 box11986_2_gram30
private theorem box11986_2_gram28_checked : box11986_2_gram28.checkToFrom row11986Orientation.signs (fun _ => false) box11986_2_gram26_right = true :=
  Tree.checkToFrom_split_eq box11986_2_gram28_run box11986_2_gram28_left_eq box11986_2_gram28_right_eq box11986_2_gram29_checked box11986_2_gram30_checked

def box11986_2_gram26 : Tree 12 := .split 10 0x4031431040a5403154a043104031431040a554a0 0 5 (125279260769020) box11986_2_gram27 box11986_2_gram28
private theorem box11986_2_gram26_checked : box11986_2_gram26.checkToFrom row11986Orientation.signs (fun _ => false) box11986_2_gram25_left = true :=
  Tree.checkToFrom_split_eq box11986_2_gram26_run box11986_2_gram26_left_eq box11986_2_gram26_right_eq box11986_2_gram27_checked box11986_2_gram28_checked

private def box11986_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_2_gram25_right.bind (run row11986Orientation.signs 32 0x704174b0b470b0a840a5b084748354837083845380434031431040a554834031431084ba40a554834031b480431084ba40a5548384534031b480431084ba40a5548384534031b480431084ba40a584534031b480431084ba54ba84534031b480431084534031431040314310b0a840a5))).map Grid.toRows)
private def box11986_2_gram31_run0 : Option (Grid 12) := box11986_2_gram31_run0Rows.map Grid.ofRows
private theorem box11986_2_gram31_run0_eq : (box11986_2_gram25_right.bind (run row11986Orientation.signs 32 0x704174b0b470b0a840a5b084748354837083845380434031431040a554834031431084ba40a554834031b480431084ba40a5548384534031b480431084ba40a5548384534031b480431084ba40a584534031b480431084ba54ba84534031b480431084534031431040314310b0a840a5)) = box11986_2_gram31_run0 := by decide +kernel

private def box11986_2_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_2_gram31_run0.bind (run row11986Orientation.signs 24 0x704174b0b470b0a840a5b084748354837083845380434031431040a554834031431084ba40a554834031b480431084ba))).map Grid.toRows)
private def box11986_2_gram31_run32 : Option (Grid 12) := box11986_2_gram31_run32Rows.map Grid.ofRows
private theorem box11986_2_gram31_run32_eq : (box11986_2_gram31_run0.bind (run row11986Orientation.signs 24 0x704174b0b470b0a840a5b084748354837083845380434031431040a554834031431084ba40a554834031b480431084ba)) = box11986_2_gram31_run32 := by decide +kernel

private theorem box11986_2_gram31_run : box11986_2_gram25_right.bind (run row11986Orientation.signs 56 0x704174b0b470b0a840a5b084748354837083845380434031431040a554834031431084ba40a554834031b480431084ba40a5548384534031b480431084ba40a5548384534031b480431084ba40a584534031b480431084ba54ba84534031b480431084534031431040314310b0a840a5) = box11986_2_gram31_run32 :=
  run_from_eq row11986Orientation.signs 32 24 0x704174b0b470b0a840a5b084748354837083845380434031431040a554834031431084ba40a554834031b480431084ba40a5548384534031b480431084ba40a5548384534031b480431084ba40a584534031b480431084ba54ba84534031b480431084534031431040314310b0a840a5 box11986_2_gram31_run0_eq (box11986_2_gram31_run32_eq)

def box11986_2_gram31 : Tree 12 := .close 56 0x704174b0b470b0a840a5b084748354837083845380434031431040a554834031431084ba40a554834031b480431084ba40a5548384534031b480431084ba40a5548384534031b480431084ba40a584534031b480431084ba54ba84534031b480431084534031431040314310b0a840a5
private theorem box11986_2_gram31_checked : box11986_2_gram31.checkToFrom row11986Orientation.signs (fun _ => false) box11986_2_gram25_right = true :=
  Tree.checkToFrom_close_eq box11986_2_gram31_run (by decide +kernel)

def box11986_2_gram25 : Tree 12 := .split 0 0x0 0 10 (167173826489829) box11986_2_gram26 box11986_2_gram31
private theorem box11986_2_gram25_checked : box11986_2_gram25.checkToFrom row11986Orientation.signs (fun _ => false) box11986_2_gram24_left = true :=
  Tree.checkToFrom_split_eq box11986_2_gram25_run box11986_2_gram25_left_eq box11986_2_gram25_right_eq box11986_2_gram26_checked box11986_2_gram31_checked

private def box11986_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_2_gram24_right.bind (run row11986Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11986_2_gram32_run0 : Option (Grid 12) := box11986_2_gram32_run0Rows.map Grid.ofRows
private theorem box11986_2_gram32_run0_eq : (box11986_2_gram24_right.bind (run row11986Orientation.signs 1 0x5130)) = box11986_2_gram32_run0 := by decide +kernel

private theorem box11986_2_gram32_run : box11986_2_gram24_right.bind (run row11986Orientation.signs 1 0x5130) = box11986_2_gram32_run0 :=
  box11986_2_gram32_run0_eq

def box11986_2_gram32 : Tree 12 := .close 1 0x5130
private theorem box11986_2_gram32_checked : box11986_2_gram32.checkToFrom row11986Orientation.signs (fun _ => false) box11986_2_gram24_right = true :=
  Tree.checkToFrom_close_eq box11986_2_gram32_run (by decide +kernel)

def box11986_2_gram24 : Tree 12 := .split 0 0x0 0 5 (145712608732212) box11986_2_gram25 box11986_2_gram32
private theorem box11986_2_gram24_checked : box11986_2_gram24.checkToFrom row11986Orientation.signs (fun _ => false) box11986_2_gram16_right = true :=
  Tree.checkToFrom_split_eq box11986_2_gram24_run box11986_2_gram24_left_eq box11986_2_gram24_right_eq box11986_2_gram25_checked box11986_2_gram32_checked

def box11986_2_gram16 : Tree 12 := .split 3 0x817021707053 0 10 (129451462120346) box11986_2_gram17 box11986_2_gram24
private theorem box11986_2_gram16_checked : box11986_2_gram16.checkToFrom row11986Orientation.signs (fun _ => false) box11986_2_gram8_right = true :=
  Tree.checkToFrom_split_eq box11986_2_gram16_run box11986_2_gram16_left_eq box11986_2_gram16_right_eq box11986_2_gram17_checked box11986_2_gram24_checked

def box11986_2_gram8 : Tree 12 := .split 0 0x0 0 5 (104845912805828) box11986_2_gram9 box11986_2_gram16
private theorem box11986_2_gram8_checked : box11986_2_gram8.checkToFrom row11986Orientation.signs (fun _ => false) box11986_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box11986_2_gram8_run box11986_2_gram8_left_eq box11986_2_gram8_right_eq box11986_2_gram9_checked box11986_2_gram16_checked

def box11986_2_gram0 : Tree 12 := .split 7 0x2130b5a8a3855173b06240313270 0 10 (54006733381381) box11986_2_gram1 box11986_2_gram8
private theorem box11986_2_gram0_checked : box11986_2_gram0.checkToFrom row11986Orientation.signs (fun _ => false) box11986_2_start = true :=
  Tree.checkToFrom_split_eq box11986_2_gram0_run box11986_2_gram0_left_eq box11986_2_gram0_right_eq box11986_2_gram1_checked box11986_2_gram8_checked

def box11986_2 : CoherenceTree 12 := .box box11986_2_gram0

theorem box11986_2_checked : box11986_2.withAngles row11986Pattern row11986Orientation.signs row11986Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11986Pattern) (s := row11986Orientation.signs) (cuts := row11986Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box11986_2_gram0)
    box11986_2_start_eq box11986_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
