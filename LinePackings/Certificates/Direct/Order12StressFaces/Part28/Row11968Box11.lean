module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11968Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11968Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11968 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11968_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11968Pattern row11968Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box11968_11_start : Option (Grid 12) := box11968_11_startRows.map Grid.ofRows
private theorem box11968_11_start_eq : (some (angleStart row11968Pattern row11968Cuts (207851678114774, 208221114021707))) = box11968_11_start := by decide +kernel

private def box11968_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_11_start.bind (run row11968Orientation.signs 18 0x617021303276b263b372b072607276327032603232766173b263b5926592b37276323270))).map Grid.toRows)
private def box11968_11_gram0_run0 : Option (Grid 12) := box11968_11_gram0_run0Rows.map Grid.ofRows
private theorem box11968_11_gram0_run0_eq : (box11968_11_start.bind (run row11968Orientation.signs 18 0x617021303276b263b372b072607276327032603232766173b263b5926592b37276323270)) = box11968_11_gram0_run0 := by decide +kernel

private theorem box11968_11_gram0_run : box11968_11_start.bind (run row11968Orientation.signs 18 0x617021303276b263b372b072607276327032603232766173b263b5926592b37276323270) = box11968_11_gram0_run0 :=
  box11968_11_gram0_run0_eq

private def box11968_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_11_gram0_run0 0 0 5 11 (-105533157356509) false).map Grid.toRows)
private def box11968_11_gram0_left : Option (Grid 12) := box11968_11_gram0_leftRows.map Grid.ofRows
private theorem box11968_11_gram0_left_eq : splitChild? row11968Orientation.signs box11968_11_gram0_run0 0 0 5 11 (-105533157356509) false = box11968_11_gram0_left := by decide +kernel

private def box11968_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_11_gram0_run0 0 0 5 11 (-105533157356509) true).map Grid.toRows)
private def box11968_11_gram0_right : Option (Grid 12) := box11968_11_gram0_rightRows.map Grid.ofRows
private theorem box11968_11_gram0_right_eq : splitChild? row11968Orientation.signs box11968_11_gram0_run0 0 0 5 11 (-105533157356509) true = box11968_11_gram0_right := by decide +kernel

private def box11968_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_11_gram0_left.bind (run row11968Orientation.signs 9 0xb130a7b8b085b37551738753653253b853b7))).map Grid.toRows)
private def box11968_11_gram1_run0 : Option (Grid 12) := box11968_11_gram1_run0Rows.map Grid.ofRows
private theorem box11968_11_gram1_run0_eq : (box11968_11_gram0_left.bind (run row11968Orientation.signs 9 0xb130a7b8b085b37551738753653253b853b7)) = box11968_11_gram1_run0 := by decide +kernel

private theorem box11968_11_gram1_run : box11968_11_gram0_left.bind (run row11968Orientation.signs 9 0xb130a7b8b085b37551738753653253b853b7) = box11968_11_gram1_run0 :=
  box11968_11_gram1_run0_eq

private def box11968_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_11_gram1_run0 0 0 5 6 (101967625367977) false).map Grid.toRows)
private def box11968_11_gram1_left : Option (Grid 12) := box11968_11_gram1_leftRows.map Grid.ofRows
private theorem box11968_11_gram1_left_eq : splitChild? row11968Orientation.signs box11968_11_gram1_run0 0 0 5 6 (101967625367977) false = box11968_11_gram1_left := by decide +kernel

private def box11968_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_11_gram1_run0 0 0 5 6 (101967625367977) true).map Grid.toRows)
private def box11968_11_gram1_right : Option (Grid 12) := box11968_11_gram1_rightRows.map Grid.ofRows
private theorem box11968_11_gram1_right_eq : splitChild? row11968Orientation.signs box11968_11_gram1_run0 0 0 5 6 (101967625367977) true = box11968_11_gram1_right := by decide +kernel

private def box11968_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_11_gram1_left.bind (run row11968Orientation.signs 24 0x51ba51b7b1a5a194516391726172b1322197b2767295a975b375976597837632513221306398b5969586328593658265))).map Grid.toRows)
private def box11968_11_gram2_run0 : Option (Grid 12) := box11968_11_gram2_run0Rows.map Grid.ofRows
private theorem box11968_11_gram2_run0_eq : (box11968_11_gram1_left.bind (run row11968Orientation.signs 24 0x51ba51b7b1a5a194516391726172b1322197b2767295a975b375976597837632513221306398b5969586328593658265)) = box11968_11_gram2_run0 := by decide +kernel

private theorem box11968_11_gram2_run : box11968_11_gram1_left.bind (run row11968Orientation.signs 24 0x51ba51b7b1a5a194516391726172b1322197b2767295a975b375976597837632513221306398b5969586328593658265) = box11968_11_gram2_run0 :=
  box11968_11_gram2_run0_eq

def box11968_11_gram2 : Tree 12 := .close 24 0x51ba51b7b1a5a194516391726172b1322197b2767295a975b375976597837632513221306398b5969586328593658265
private theorem box11968_11_gram2_checked : box11968_11_gram2.checkToFrom row11968Orientation.signs (fun _ => false) box11968_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box11968_11_gram2_run (by decide +kernel)

private def box11968_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_11_gram1_right.bind (run row11968Orientation.signs 1 0xb065))).map Grid.toRows)
private def box11968_11_gram3_run0 : Option (Grid 12) := box11968_11_gram3_run0Rows.map Grid.ofRows
private theorem box11968_11_gram3_run0_eq : (box11968_11_gram1_right.bind (run row11968Orientation.signs 1 0xb065)) = box11968_11_gram3_run0 := by decide +kernel

private theorem box11968_11_gram3_run : box11968_11_gram1_right.bind (run row11968Orientation.signs 1 0xb065) = box11968_11_gram3_run0 :=
  box11968_11_gram3_run0_eq

def box11968_11_gram3 : Tree 12 := .close 1 0xb065
private theorem box11968_11_gram3_checked : box11968_11_gram3.checkToFrom row11968Orientation.signs (fun _ => false) box11968_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box11968_11_gram3_run (by decide +kernel)

def box11968_11_gram1 : Tree 12 := .split 9 0xb130a7b8b085b37551738753653253b853b7 5 6 (101967625367977) box11968_11_gram2 box11968_11_gram3
private theorem box11968_11_gram1_checked : box11968_11_gram1.checkToFrom row11968Orientation.signs (fun _ => false) box11968_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box11968_11_gram1_run box11968_11_gram1_left_eq box11968_11_gram1_right_eq box11968_11_gram2_checked box11968_11_gram3_checked

private theorem box11968_11_gram4_run : box11968_11_gram0_right.bind (run row11968Orientation.signs 0 0x0) = box11968_11_gram0_right :=
  run_from_zero row11968Orientation.signs 0 box11968_11_gram0_right

private def box11968_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_11_gram0_right 0 0 5 6 (129474129431759) false).map Grid.toRows)
private def box11968_11_gram4_left : Option (Grid 12) := box11968_11_gram4_leftRows.map Grid.ofRows
private theorem box11968_11_gram4_left_eq : splitChild? row11968Orientation.signs box11968_11_gram0_right 0 0 5 6 (129474129431759) false = box11968_11_gram4_left := by decide +kernel

private def box11968_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_11_gram0_right 0 0 5 6 (129474129431759) true).map Grid.toRows)
private def box11968_11_gram4_right : Option (Grid 12) := box11968_11_gram4_rightRows.map Grid.ofRows
private theorem box11968_11_gram4_right_eq : splitChild? row11968Orientation.signs box11968_11_gram0_right 0 0 5 6 (129474129431759) true = box11968_11_gram4_right := by decide +kernel

private def box11968_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_11_gram4_left.bind (run row11968Orientation.signs 1 0x5362))).map Grid.toRows)
private def box11968_11_gram5_run0 : Option (Grid 12) := box11968_11_gram5_run0Rows.map Grid.ofRows
private theorem box11968_11_gram5_run0_eq : (box11968_11_gram4_left.bind (run row11968Orientation.signs 1 0x5362)) = box11968_11_gram5_run0 := by decide +kernel

private theorem box11968_11_gram5_run : box11968_11_gram4_left.bind (run row11968Orientation.signs 1 0x5362) = box11968_11_gram5_run0 :=
  box11968_11_gram5_run0_eq

private def box11968_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_11_gram5_run0 0 0 5 11 (-65514563880804) false).map Grid.toRows)
private def box11968_11_gram5_left : Option (Grid 12) := box11968_11_gram5_leftRows.map Grid.ofRows
private theorem box11968_11_gram5_left_eq : splitChild? row11968Orientation.signs box11968_11_gram5_run0 0 0 5 11 (-65514563880804) false = box11968_11_gram5_left := by decide +kernel

private def box11968_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_11_gram5_run0 0 0 5 11 (-65514563880804) true).map Grid.toRows)
private def box11968_11_gram5_right : Option (Grid 12) := box11968_11_gram5_rightRows.map Grid.ofRows
private theorem box11968_11_gram5_right_eq : splitChild? row11968Orientation.signs box11968_11_gram5_run0 0 0 5 11 (-65514563880804) true = box11968_11_gram5_right := by decide +kernel

private theorem box11968_11_gram6_run : box11968_11_gram5_left.bind (run row11968Orientation.signs 0 0x0) = box11968_11_gram5_left :=
  run_from_zero row11968Orientation.signs 0 box11968_11_gram5_left

private def box11968_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_11_gram5_left 0 0 5 6 (91906655816543) false).map Grid.toRows)
private def box11968_11_gram6_left : Option (Grid 12) := box11968_11_gram6_leftRows.map Grid.ofRows
private theorem box11968_11_gram6_left_eq : splitChild? row11968Orientation.signs box11968_11_gram5_left 0 0 5 6 (91906655816543) false = box11968_11_gram6_left := by decide +kernel

private def box11968_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_11_gram5_left 0 0 5 6 (91906655816543) true).map Grid.toRows)
private def box11968_11_gram6_right : Option (Grid 12) := box11968_11_gram6_rightRows.map Grid.ofRows
private theorem box11968_11_gram6_right_eq : splitChild? row11968Orientation.signs box11968_11_gram5_left 0 0 5 6 (91906655816543) true = box11968_11_gram6_right := by decide +kernel

private def box11968_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_11_gram6_left.bind (run row11968Orientation.signs 5 0x62836352328053868265))).map Grid.toRows)
private def box11968_11_gram7_run0 : Option (Grid 12) := box11968_11_gram7_run0Rows.map Grid.ofRows
private theorem box11968_11_gram7_run0_eq : (box11968_11_gram6_left.bind (run row11968Orientation.signs 5 0x62836352328053868265)) = box11968_11_gram7_run0 := by decide +kernel

private theorem box11968_11_gram7_run : box11968_11_gram6_left.bind (run row11968Orientation.signs 5 0x62836352328053868265) = box11968_11_gram7_run0 :=
  box11968_11_gram7_run0_eq

def box11968_11_gram7 : Tree 12 := .close 5 0x62836352328053868265
private theorem box11968_11_gram7_checked : box11968_11_gram7.checkToFrom row11968Orientation.signs (fun _ => false) box11968_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box11968_11_gram7_run (by decide +kernel)

private def box11968_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_11_gram6_right.bind (run row11968Orientation.signs 3 0x873253768265))).map Grid.toRows)
private def box11968_11_gram8_run0 : Option (Grid 12) := box11968_11_gram8_run0Rows.map Grid.ofRows
private theorem box11968_11_gram8_run0_eq : (box11968_11_gram6_right.bind (run row11968Orientation.signs 3 0x873253768265)) = box11968_11_gram8_run0 := by decide +kernel

private theorem box11968_11_gram8_run : box11968_11_gram6_right.bind (run row11968Orientation.signs 3 0x873253768265) = box11968_11_gram8_run0 :=
  box11968_11_gram8_run0_eq

private def box11968_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_11_gram8_run0 0 0 5 11 (-85523860618657) false).map Grid.toRows)
private def box11968_11_gram8_left : Option (Grid 12) := box11968_11_gram8_leftRows.map Grid.ofRows
private theorem box11968_11_gram8_left_eq : splitChild? row11968Orientation.signs box11968_11_gram8_run0 0 0 5 11 (-85523860618657) false = box11968_11_gram8_left := by decide +kernel

private def box11968_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_11_gram8_run0 0 0 5 11 (-85523860618657) true).map Grid.toRows)
private def box11968_11_gram8_right : Option (Grid 12) := box11968_11_gram8_rightRows.map Grid.ofRows
private theorem box11968_11_gram8_right_eq : splitChild? row11968Orientation.signs box11968_11_gram8_run0 0 0 5 11 (-85523860618657) true = box11968_11_gram8_right := by decide +kernel

private def box11968_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_11_gram8_left.bind (run row11968Orientation.signs 3 0xa7b587b5a2b5))).map Grid.toRows)
private def box11968_11_gram9_run0 : Option (Grid 12) := box11968_11_gram9_run0Rows.map Grid.ofRows
private theorem box11968_11_gram9_run0_eq : (box11968_11_gram8_left.bind (run row11968Orientation.signs 3 0xa7b587b5a2b5)) = box11968_11_gram9_run0 := by decide +kernel

private theorem box11968_11_gram9_run : box11968_11_gram8_left.bind (run row11968Orientation.signs 3 0xa7b587b5a2b5) = box11968_11_gram9_run0 :=
  box11968_11_gram9_run0_eq

private def box11968_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_11_gram9_run0 0 0 5 6 (110690392624151) false).map Grid.toRows)
private def box11968_11_gram9_left : Option (Grid 12) := box11968_11_gram9_leftRows.map Grid.ofRows
private theorem box11968_11_gram9_left_eq : splitChild? row11968Orientation.signs box11968_11_gram9_run0 0 0 5 6 (110690392624151) false = box11968_11_gram9_left := by decide +kernel

private def box11968_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_11_gram9_run0 0 0 5 6 (110690392624151) true).map Grid.toRows)
private def box11968_11_gram9_right : Option (Grid 12) := box11968_11_gram9_rightRows.map Grid.ofRows
private theorem box11968_11_gram9_right_eq : splitChild? row11968Orientation.signs box11968_11_gram9_run0 0 0 5 6 (110690392624151) true = box11968_11_gram9_right := by decide +kernel

private def box11968_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_11_gram9_left.bind (run row11968Orientation.signs 18 0x91a4a1722197a2857285a975a87597659172973287329586928672859765936582655362))).map Grid.toRows)
private def box11968_11_gram10_run0 : Option (Grid 12) := box11968_11_gram10_run0Rows.map Grid.ofRows
private theorem box11968_11_gram10_run0_eq : (box11968_11_gram9_left.bind (run row11968Orientation.signs 18 0x91a4a1722197a2857285a975a87597659172973287329586928672859765936582655362)) = box11968_11_gram10_run0 := by decide +kernel

private theorem box11968_11_gram10_run : box11968_11_gram9_left.bind (run row11968Orientation.signs 18 0x91a4a1722197a2857285a975a87597659172973287329586928672859765936582655362) = box11968_11_gram10_run0 :=
  box11968_11_gram10_run0_eq

def box11968_11_gram10 : Tree 12 := .close 18 0x91a4a1722197a2857285a975a87597659172973287329586928672859765936582655362
private theorem box11968_11_gram10_checked : box11968_11_gram10.checkToFrom row11968Orientation.signs (fun _ => false) box11968_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box11968_11_gram10_run (by decide +kernel)

private def box11968_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_11_gram9_right.bind (run row11968Orientation.signs 23 0x93212130321021a7219791a4a1949372a1729172a95297329721a9869286a6b5a2857285a8759765876593658265))).map Grid.toRows)
private def box11968_11_gram11_run0 : Option (Grid 12) := box11968_11_gram11_run0Rows.map Grid.ofRows
private theorem box11968_11_gram11_run0_eq : (box11968_11_gram9_right.bind (run row11968Orientation.signs 23 0x93212130321021a7219791a4a1949372a1729172a95297329721a9869286a6b5a2857285a8759765876593658265)) = box11968_11_gram11_run0 := by decide +kernel

private theorem box11968_11_gram11_run : box11968_11_gram9_right.bind (run row11968Orientation.signs 23 0x93212130321021a7219791a4a1949372a1729172a95297329721a9869286a6b5a2857285a8759765876593658265) = box11968_11_gram11_run0 :=
  box11968_11_gram11_run0_eq

def box11968_11_gram11 : Tree 12 := .close 23 0x93212130321021a7219791a4a1949372a1729172a95297329721a9869286a6b5a2857285a8759765876593658265
private theorem box11968_11_gram11_checked : box11968_11_gram11.checkToFrom row11968Orientation.signs (fun _ => false) box11968_11_gram9_right = true :=
  Tree.checkToFrom_close_eq box11968_11_gram11_run (by decide +kernel)

def box11968_11_gram9 : Tree 12 := .split 3 0xa7b587b5a2b5 5 6 (110690392624151) box11968_11_gram10 box11968_11_gram11
private theorem box11968_11_gram9_checked : box11968_11_gram9.checkToFrom row11968Orientation.signs (fun _ => false) box11968_11_gram8_left = true :=
  Tree.checkToFrom_split_eq box11968_11_gram9_run box11968_11_gram9_left_eq box11968_11_gram9_right_eq box11968_11_gram10_checked box11968_11_gram11_checked

private def box11968_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_11_gram8_right.bind (run row11968Orientation.signs 7 0x6372728582737285a7b587b5a2b5))).map Grid.toRows)
private def box11968_11_gram12_run0 : Option (Grid 12) := box11968_11_gram12_run0Rows.map Grid.ofRows
private theorem box11968_11_gram12_run0_eq : (box11968_11_gram8_right.bind (run row11968Orientation.signs 7 0x6372728582737285a7b587b5a2b5)) = box11968_11_gram12_run0 := by decide +kernel

private theorem box11968_11_gram12_run : box11968_11_gram8_right.bind (run row11968Orientation.signs 7 0x6372728582737285a7b587b5a2b5) = box11968_11_gram12_run0 :=
  box11968_11_gram12_run0_eq

private def box11968_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_11_gram12_run0 0 0 5 6 (110690392624151) false).map Grid.toRows)
private def box11968_11_gram12_left : Option (Grid 12) := box11968_11_gram12_leftRows.map Grid.ofRows
private theorem box11968_11_gram12_left_eq : splitChild? row11968Orientation.signs box11968_11_gram12_run0 0 0 5 6 (110690392624151) false = box11968_11_gram12_left := by decide +kernel

private def box11968_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_11_gram12_run0 0 0 5 6 (110690392624151) true).map Grid.toRows)
private def box11968_11_gram12_right : Option (Grid 12) := box11968_11_gram12_rightRows.map Grid.ofRows
private theorem box11968_11_gram12_right_eq : splitChild? row11968Orientation.signs box11968_11_gram12_run0 0 0 5 6 (110690392624151) true = box11968_11_gram12_right := by decide +kernel

private def box11968_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_11_gram12_left.bind (run row11968Orientation.signs 18 0x91a4a172917271322130321021977285a975976597838732958692868765936582655362))).map Grid.toRows)
private def box11968_11_gram13_run0 : Option (Grid 12) := box11968_11_gram13_run0Rows.map Grid.ofRows
private theorem box11968_11_gram13_run0_eq : (box11968_11_gram12_left.bind (run row11968Orientation.signs 18 0x91a4a172917271322130321021977285a975976597838732958692868765936582655362)) = box11968_11_gram13_run0 := by decide +kernel

private theorem box11968_11_gram13_run : box11968_11_gram12_left.bind (run row11968Orientation.signs 18 0x91a4a172917271322130321021977285a975976597838732958692868765936582655362) = box11968_11_gram13_run0 :=
  box11968_11_gram13_run0_eq

def box11968_11_gram13 : Tree 12 := .close 18 0x91a4a172917271322130321021977285a975976597838732958692868765936582655362
private theorem box11968_11_gram13_checked : box11968_11_gram13.checkToFrom row11968Orientation.signs (fun _ => false) box11968_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box11968_11_gram13_run (by decide +kernel)

private def box11968_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_11_gram12_right.bind (run row11968Orientation.signs 28 0xa194a1838163a952a271a361639861a7a375a194a972937291726172a95297329721958692865376a6b5a2857285a8759765876593658265))).map Grid.toRows)
private def box11968_11_gram14_run0 : Option (Grid 12) := box11968_11_gram14_run0Rows.map Grid.ofRows
private theorem box11968_11_gram14_run0_eq : (box11968_11_gram12_right.bind (run row11968Orientation.signs 28 0xa194a1838163a952a271a361639861a7a375a194a972937291726172a95297329721958692865376a6b5a2857285a8759765876593658265)) = box11968_11_gram14_run0 := by decide +kernel

private theorem box11968_11_gram14_run : box11968_11_gram12_right.bind (run row11968Orientation.signs 28 0xa194a1838163a952a271a361639861a7a375a194a972937291726172a95297329721958692865376a6b5a2857285a8759765876593658265) = box11968_11_gram14_run0 :=
  box11968_11_gram14_run0_eq

def box11968_11_gram14 : Tree 12 := .close 28 0xa194a1838163a952a271a361639861a7a375a194a972937291726172a95297329721958692865376a6b5a2857285a8759765876593658265
private theorem box11968_11_gram14_checked : box11968_11_gram14.checkToFrom row11968Orientation.signs (fun _ => false) box11968_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box11968_11_gram14_run (by decide +kernel)

def box11968_11_gram12 : Tree 12 := .split 7 0x6372728582737285a7b587b5a2b5 5 6 (110690392624151) box11968_11_gram13 box11968_11_gram14
private theorem box11968_11_gram12_checked : box11968_11_gram12.checkToFrom row11968Orientation.signs (fun _ => false) box11968_11_gram8_right = true :=
  Tree.checkToFrom_split_eq box11968_11_gram12_run box11968_11_gram12_left_eq box11968_11_gram12_right_eq box11968_11_gram13_checked box11968_11_gram14_checked

def box11968_11_gram8 : Tree 12 := .split 3 0x873253768265 5 11 (-85523860618657) box11968_11_gram9 box11968_11_gram12
private theorem box11968_11_gram8_checked : box11968_11_gram8.checkToFrom row11968Orientation.signs (fun _ => false) box11968_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box11968_11_gram8_run box11968_11_gram8_left_eq box11968_11_gram8_right_eq box11968_11_gram9_checked box11968_11_gram12_checked

def box11968_11_gram6 : Tree 12 := .split 0 0x0 5 6 (91906655816543) box11968_11_gram7 box11968_11_gram8
private theorem box11968_11_gram6_checked : box11968_11_gram6.checkToFrom row11968Orientation.signs (fun _ => false) box11968_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box11968_11_gram6_run box11968_11_gram6_left_eq box11968_11_gram6_right_eq box11968_11_gram7_checked box11968_11_gram8_checked

private def box11968_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_11_gram5_right.bind (run row11968Orientation.signs 2 0xb5a7a7b5))).map Grid.toRows)
private def box11968_11_gram15_run0 : Option (Grid 12) := box11968_11_gram15_run0Rows.map Grid.ofRows
private theorem box11968_11_gram15_run0_eq : (box11968_11_gram5_right.bind (run row11968Orientation.signs 2 0xb5a7a7b5)) = box11968_11_gram15_run0 := by decide +kernel

private theorem box11968_11_gram15_run : box11968_11_gram5_right.bind (run row11968Orientation.signs 2 0xb5a7a7b5) = box11968_11_gram15_run0 :=
  box11968_11_gram15_run0_eq

def box11968_11_gram15 : Tree 12 := .close 2 0xb5a7a7b5
private theorem box11968_11_gram15_checked : box11968_11_gram15.checkToFrom row11968Orientation.signs (fun _ => false) box11968_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box11968_11_gram15_run (by decide +kernel)

def box11968_11_gram5 : Tree 12 := .split 1 0x5362 5 11 (-65514563880804) box11968_11_gram6 box11968_11_gram15
private theorem box11968_11_gram5_checked : box11968_11_gram5.checkToFrom row11968Orientation.signs (fun _ => false) box11968_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box11968_11_gram5_run box11968_11_gram5_left_eq box11968_11_gram5_right_eq box11968_11_gram6_checked box11968_11_gram15_checked

private def box11968_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_11_gram4_right.bind (run row11968Orientation.signs 1 0x5376))).map Grid.toRows)
private def box11968_11_gram16_run0 : Option (Grid 12) := box11968_11_gram16_run0Rows.map Grid.ofRows
private theorem box11968_11_gram16_run0_eq : (box11968_11_gram4_right.bind (run row11968Orientation.signs 1 0x5376)) = box11968_11_gram16_run0 := by decide +kernel

private theorem box11968_11_gram16_run : box11968_11_gram4_right.bind (run row11968Orientation.signs 1 0x5376) = box11968_11_gram16_run0 :=
  box11968_11_gram16_run0_eq

private def box11968_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_11_gram16_run0 0 0 5 11 (-65514563880804) false).map Grid.toRows)
private def box11968_11_gram16_left : Option (Grid 12) := box11968_11_gram16_leftRows.map Grid.ofRows
private theorem box11968_11_gram16_left_eq : splitChild? row11968Orientation.signs box11968_11_gram16_run0 0 0 5 11 (-65514563880804) false = box11968_11_gram16_left := by decide +kernel

private def box11968_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_11_gram16_run0 0 0 5 11 (-65514563880804) true).map Grid.toRows)
private def box11968_11_gram16_right : Option (Grid 12) := box11968_11_gram16_rightRows.map Grid.ofRows
private theorem box11968_11_gram16_right_eq : splitChild? row11968Orientation.signs box11968_11_gram16_run0 0 0 5 11 (-65514563880804) true = box11968_11_gram16_right := by decide +kernel

private theorem box11968_11_gram17_run : box11968_11_gram16_left.bind (run row11968Orientation.signs 0 0x0) = box11968_11_gram16_left :=
  run_from_zero row11968Orientation.signs 0 box11968_11_gram16_left

private def box11968_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_11_gram16_left 0 0 5 6 (152265288755218) false).map Grid.toRows)
private def box11968_11_gram17_left : Option (Grid 12) := box11968_11_gram17_leftRows.map Grid.ofRows
private theorem box11968_11_gram17_left_eq : splitChild? row11968Orientation.signs box11968_11_gram16_left 0 0 5 6 (152265288755218) false = box11968_11_gram17_left := by decide +kernel

private def box11968_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_11_gram16_left 0 0 5 6 (152265288755218) true).map Grid.toRows)
private def box11968_11_gram17_right : Option (Grid 12) := box11968_11_gram17_rightRows.map Grid.ofRows
private theorem box11968_11_gram17_right_eq : splitChild? row11968Orientation.signs box11968_11_gram16_left 0 0 5 6 (152265288755218) true = box11968_11_gram17_right := by decide +kernel

private def box11968_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_11_gram17_left.bind (run row11968Orientation.signs 8 0x87329586b28692869765876582655362))).map Grid.toRows)
private def box11968_11_gram18_run0 : Option (Grid 12) := box11968_11_gram18_run0Rows.map Grid.ofRows
private theorem box11968_11_gram18_run0_eq : (box11968_11_gram17_left.bind (run row11968Orientation.signs 8 0x87329586b28692869765876582655362)) = box11968_11_gram18_run0 := by decide +kernel

private theorem box11968_11_gram18_run : box11968_11_gram17_left.bind (run row11968Orientation.signs 8 0x87329586b28692869765876582655362) = box11968_11_gram18_run0 :=
  box11968_11_gram18_run0_eq

private def box11968_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_11_gram18_run0 0 0 5 11 (-84897972258727) false).map Grid.toRows)
private def box11968_11_gram18_left : Option (Grid 12) := box11968_11_gram18_leftRows.map Grid.ofRows
private theorem box11968_11_gram18_left_eq : splitChild? row11968Orientation.signs box11968_11_gram18_run0 0 0 5 11 (-84897972258727) false = box11968_11_gram18_left := by decide +kernel

private def box11968_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_11_gram18_run0 0 0 5 11 (-84897972258727) true).map Grid.toRows)
private def box11968_11_gram18_right : Option (Grid 12) := box11968_11_gram18_rightRows.map Grid.ofRows
private theorem box11968_11_gram18_right_eq : splitChild? row11968Orientation.signs box11968_11_gram18_run0 0 0 5 11 (-84897972258727) true = box11968_11_gram18_right := by decide +kernel

private def box11968_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_11_gram18_left.bind (run row11968Orientation.signs 1 0xb065))).map Grid.toRows)
private def box11968_11_gram19_run0 : Option (Grid 12) := box11968_11_gram19_run0Rows.map Grid.ofRows
private theorem box11968_11_gram19_run0_eq : (box11968_11_gram18_left.bind (run row11968Orientation.signs 1 0xb065)) = box11968_11_gram19_run0 := by decide +kernel

private theorem box11968_11_gram19_run : box11968_11_gram18_left.bind (run row11968Orientation.signs 1 0xb065) = box11968_11_gram19_run0 :=
  box11968_11_gram19_run0_eq

def box11968_11_gram19 : Tree 12 := .close 1 0xb065
private theorem box11968_11_gram19_checked : box11968_11_gram19.checkToFrom row11968Orientation.signs (fun _ => false) box11968_11_gram18_left = true :=
  Tree.checkToFrom_close_eq box11968_11_gram19_run (by decide +kernel)

private def box11968_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_11_gram18_right.bind (run row11968Orientation.signs 22 0x91a4a18381639172a952a271a32161a797857685a2857285a875a375a1949172a9869786a7b587b5a6b5a2b5))).map Grid.toRows)
private def box11968_11_gram20_run0 : Option (Grid 12) := box11968_11_gram20_run0Rows.map Grid.ofRows
private theorem box11968_11_gram20_run0_eq : (box11968_11_gram18_right.bind (run row11968Orientation.signs 22 0x91a4a18381639172a952a271a32161a797857685a2857285a875a375a1949172a9869786a7b587b5a6b5a2b5)) = box11968_11_gram20_run0 := by decide +kernel

private theorem box11968_11_gram20_run : box11968_11_gram18_right.bind (run row11968Orientation.signs 22 0x91a4a18381639172a952a271a32161a797857685a2857285a875a375a1949172a9869786a7b587b5a6b5a2b5) = box11968_11_gram20_run0 :=
  box11968_11_gram20_run0_eq

def box11968_11_gram20 : Tree 12 := .close 22 0x91a4a18381639172a952a271a32161a797857685a2857285a875a375a1949172a9869786a7b587b5a6b5a2b5
private theorem box11968_11_gram20_checked : box11968_11_gram20.checkToFrom row11968Orientation.signs (fun _ => false) box11968_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box11968_11_gram20_run (by decide +kernel)

def box11968_11_gram18 : Tree 12 := .split 8 0x87329586b28692869765876582655362 5 11 (-84897972258727) box11968_11_gram19 box11968_11_gram20
private theorem box11968_11_gram18_checked : box11968_11_gram18.checkToFrom row11968Orientation.signs (fun _ => false) box11968_11_gram17_left = true :=
  Tree.checkToFrom_split_eq box11968_11_gram18_run box11968_11_gram18_left_eq box11968_11_gram18_right_eq box11968_11_gram19_checked box11968_11_gram20_checked

private def box11968_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_11_gram17_right.bind (run row11968Orientation.signs 1 0xb065))).map Grid.toRows)
private def box11968_11_gram21_run0 : Option (Grid 12) := box11968_11_gram21_run0Rows.map Grid.ofRows
private theorem box11968_11_gram21_run0_eq : (box11968_11_gram17_right.bind (run row11968Orientation.signs 1 0xb065)) = box11968_11_gram21_run0 := by decide +kernel

private theorem box11968_11_gram21_run : box11968_11_gram17_right.bind (run row11968Orientation.signs 1 0xb065) = box11968_11_gram21_run0 :=
  box11968_11_gram21_run0_eq

def box11968_11_gram21 : Tree 12 := .close 1 0xb065
private theorem box11968_11_gram21_checked : box11968_11_gram21.checkToFrom row11968Orientation.signs (fun _ => false) box11968_11_gram17_right = true :=
  Tree.checkToFrom_close_eq box11968_11_gram21_run (by decide +kernel)

def box11968_11_gram17 : Tree 12 := .split 0 0x0 5 6 (152265288755218) box11968_11_gram18 box11968_11_gram21
private theorem box11968_11_gram17_checked : box11968_11_gram17.checkToFrom row11968Orientation.signs (fun _ => false) box11968_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box11968_11_gram17_run box11968_11_gram17_left_eq box11968_11_gram17_right_eq box11968_11_gram18_checked box11968_11_gram21_checked

private def box11968_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_11_gram16_right.bind (run row11968Orientation.signs 2 0xb5a7a7b5))).map Grid.toRows)
private def box11968_11_gram22_run0 : Option (Grid 12) := box11968_11_gram22_run0Rows.map Grid.ofRows
private theorem box11968_11_gram22_run0_eq : (box11968_11_gram16_right.bind (run row11968Orientation.signs 2 0xb5a7a7b5)) = box11968_11_gram22_run0 := by decide +kernel

private theorem box11968_11_gram22_run : box11968_11_gram16_right.bind (run row11968Orientation.signs 2 0xb5a7a7b5) = box11968_11_gram22_run0 :=
  box11968_11_gram22_run0_eq

def box11968_11_gram22 : Tree 12 := .close 2 0xb5a7a7b5
private theorem box11968_11_gram22_checked : box11968_11_gram22.checkToFrom row11968Orientation.signs (fun _ => false) box11968_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box11968_11_gram22_run (by decide +kernel)

def box11968_11_gram16 : Tree 12 := .split 1 0x5376 5 11 (-65514563880804) box11968_11_gram17 box11968_11_gram22
private theorem box11968_11_gram16_checked : box11968_11_gram16.checkToFrom row11968Orientation.signs (fun _ => false) box11968_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box11968_11_gram16_run box11968_11_gram16_left_eq box11968_11_gram16_right_eq box11968_11_gram17_checked box11968_11_gram22_checked

def box11968_11_gram4 : Tree 12 := .split 0 0x0 5 6 (129474129431759) box11968_11_gram5 box11968_11_gram16
private theorem box11968_11_gram4_checked : box11968_11_gram4.checkToFrom row11968Orientation.signs (fun _ => false) box11968_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box11968_11_gram4_run box11968_11_gram4_left_eq box11968_11_gram4_right_eq box11968_11_gram5_checked box11968_11_gram16_checked

def box11968_11_gram0 : Tree 12 := .split 18 0x617021303276b263b372b072607276327032603232766173b263b5926592b37276323270 5 11 (-105533157356509) box11968_11_gram1 box11968_11_gram4
private theorem box11968_11_gram0_checked : box11968_11_gram0.checkToFrom row11968Orientation.signs (fun _ => false) box11968_11_start = true :=
  Tree.checkToFrom_split_eq box11968_11_gram0_run box11968_11_gram0_left_eq box11968_11_gram0_right_eq box11968_11_gram1_checked box11968_11_gram4_checked

def box11968_11 : CoherenceTree 12 := .box box11968_11_gram0

theorem box11968_11_checked : box11968_11.withAngles row11968Pattern row11968Orientation.signs row11968Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11968Pattern) (s := row11968Orientation.signs) (cuts := row11968Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box11968_11_gram0)
    box11968_11_start_eq box11968_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
