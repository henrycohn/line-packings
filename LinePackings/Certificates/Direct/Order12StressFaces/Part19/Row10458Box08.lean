module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10458 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10458_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10458Pattern row10458Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box10458_8_start : Option (Grid 12) := box10458_8_startRows.map Grid.ofRows
private theorem box10458_8_start_eq : (some (angleStart row10458Pattern row10458Cuts (207482242207841, 207851678114774))) = box10458_8_start := by decide +kernel

private def box10458_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_8_start.bind (run row10458Orientation.signs 11 0x429692767692703242712130327086ba429792769372))).map Grid.toRows)
private def box10458_8_gram0_run0 : Option (Grid 12) := box10458_8_gram0_run0Rows.map Grid.ofRows
private theorem box10458_8_gram0_run0_eq : (box10458_8_start.bind (run row10458Orientation.signs 11 0x429692767692703242712130327086ba429792769372)) = box10458_8_gram0_run0 := by decide +kernel

private theorem box10458_8_gram0_run : box10458_8_start.bind (run row10458Orientation.signs 11 0x429692767692703242712130327086ba429792769372) = box10458_8_gram0_run0 :=
  box10458_8_gram0_run0_eq

private def box10458_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_8_gram0_run0 0 0 3 9 (-122562726221777) false).map Grid.toRows)
private def box10458_8_gram0_left : Option (Grid 12) := box10458_8_gram0_leftRows.map Grid.ofRows
private theorem box10458_8_gram0_left_eq : splitChild? row10458Orientation.signs box10458_8_gram0_run0 0 0 3 9 (-122562726221777) false = box10458_8_gram0_left := by decide +kernel

private def box10458_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_8_gram0_run0 0 0 3 9 (-122562726221777) true).map Grid.toRows)
private def box10458_8_gram0_right : Option (Grid 12) := box10458_8_gram0_rightRows.map Grid.ofRows
private theorem box10458_8_gram0_right_eq : splitChild? row10458Orientation.signs box10458_8_gram0_run0 0 0 3 9 (-122562726221777) true = box10458_8_gram0_right := by decide +kernel

private def box10458_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_8_gram0_left.bind (run row10458Orientation.signs 2 0x90839831))).map Grid.toRows)
private def box10458_8_gram1_run0 : Option (Grid 12) := box10458_8_gram1_run0Rows.map Grid.ofRows
private theorem box10458_8_gram1_run0_eq : (box10458_8_gram0_left.bind (run row10458Orientation.signs 2 0x90839831)) = box10458_8_gram1_run0 := by decide +kernel

private theorem box10458_8_gram1_run : box10458_8_gram0_left.bind (run row10458Orientation.signs 2 0x90839831) = box10458_8_gram1_run0 :=
  box10458_8_gram1_run0_eq

private def box10458_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_8_gram1_run0 0 0 3 9 (-165207202168276) false).map Grid.toRows)
private def box10458_8_gram1_left : Option (Grid 12) := box10458_8_gram1_leftRows.map Grid.ofRows
private theorem box10458_8_gram1_left_eq : splitChild? row10458Orientation.signs box10458_8_gram1_run0 0 0 3 9 (-165207202168276) false = box10458_8_gram1_left := by decide +kernel

private def box10458_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_8_gram1_run0 0 0 3 9 (-165207202168276) true).map Grid.toRows)
private def box10458_8_gram1_right : Option (Grid 12) := box10458_8_gram1_rightRows.map Grid.ofRows
private theorem box10458_8_gram1_right_eq : splitChild? row10458Orientation.signs box10458_8_gram1_run0 0 0 3 9 (-165207202168276) true = box10458_8_gram1_right := by decide +kernel

private def box10458_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_8_gram1_left.bind (run row10458Orientation.signs 1 0x9831))).map Grid.toRows)
private def box10458_8_gram2_run0 : Option (Grid 12) := box10458_8_gram2_run0Rows.map Grid.ofRows
private theorem box10458_8_gram2_run0_eq : (box10458_8_gram1_left.bind (run row10458Orientation.signs 1 0x9831)) = box10458_8_gram2_run0 := by decide +kernel

private theorem box10458_8_gram2_run : box10458_8_gram1_left.bind (run row10458Orientation.signs 1 0x9831) = box10458_8_gram2_run0 :=
  box10458_8_gram2_run0_eq

def box10458_8_gram2 : Tree 12 := .close 1 0x9831
private theorem box10458_8_gram2_checked : box10458_8_gram2.checkToFrom row10458Orientation.signs (fun _ => false) box10458_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box10458_8_gram2_run (by decide +kernel)

private def box10458_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_8_gram1_right.bind (run row10458Orientation.signs 3 0x879370939031))).map Grid.toRows)
private def box10458_8_gram3_run0 : Option (Grid 12) := box10458_8_gram3_run0Rows.map Grid.ofRows
private theorem box10458_8_gram3_run0_eq : (box10458_8_gram1_right.bind (run row10458Orientation.signs 3 0x879370939031)) = box10458_8_gram3_run0 := by decide +kernel

private theorem box10458_8_gram3_run : box10458_8_gram1_right.bind (run row10458Orientation.signs 3 0x879370939031) = box10458_8_gram3_run0 :=
  box10458_8_gram3_run0_eq

private def box10458_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_8_gram3_run0 0 0 3 4 (86547398436431) false).map Grid.toRows)
private def box10458_8_gram3_left : Option (Grid 12) := box10458_8_gram3_leftRows.map Grid.ofRows
private theorem box10458_8_gram3_left_eq : splitChild? row10458Orientation.signs box10458_8_gram3_run0 0 0 3 4 (86547398436431) false = box10458_8_gram3_left := by decide +kernel

private def box10458_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_8_gram3_run0 0 0 3 4 (86547398436431) true).map Grid.toRows)
private def box10458_8_gram3_right : Option (Grid 12) := box10458_8_gram3_rightRows.map Grid.ofRows
private theorem box10458_8_gram3_right_eq : splitChild? row10458Orientation.signs box10458_8_gram3_run0 0 0 3 4 (86547398436431) true = box10458_8_gram3_right := by decide +kernel

private def box10458_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_8_gram3_left.bind (run row10458Orientation.signs 32 0x8740b3a8a39782b6a094b2547043a741403143808270a398a1987183987387408043829182314031438042703270217098738143804370438241a04140314380427021708740a19840838143804370434031))).map Grid.toRows)
private def box10458_8_gram4_run0 : Option (Grid 12) := box10458_8_gram4_run0Rows.map Grid.ofRows
private theorem box10458_8_gram4_run0_eq : (box10458_8_gram3_left.bind (run row10458Orientation.signs 32 0x8740b3a8a39782b6a094b2547043a741403143808270a398a1987183987387408043829182314031438042703270217098738143804370438241a04140314380427021708740a19840838143804370434031)) = box10458_8_gram4_run0 := by decide +kernel

private def box10458_8_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_8_gram4_run0.bind (run row10458Orientation.signs 9 0x8740b3a8a39782b6a094b2547043a7414031))).map Grid.toRows)
private def box10458_8_gram4_run32 : Option (Grid 12) := box10458_8_gram4_run32Rows.map Grid.ofRows
private theorem box10458_8_gram4_run32_eq : (box10458_8_gram4_run0.bind (run row10458Orientation.signs 9 0x8740b3a8a39782b6a094b2547043a7414031)) = box10458_8_gram4_run32 := by decide +kernel

private theorem box10458_8_gram4_run : box10458_8_gram3_left.bind (run row10458Orientation.signs 41 0x8740b3a8a39782b6a094b2547043a741403143808270a398a1987183987387408043829182314031438042703270217098738143804370438241a04140314380427021708740a19840838143804370434031) = box10458_8_gram4_run32 :=
  run_from_eq row10458Orientation.signs 32 9 0x8740b3a8a39782b6a094b2547043a741403143808270a398a1987183987387408043829182314031438042703270217098738143804370438241a04140314380427021708740a19840838143804370434031 box10458_8_gram4_run0_eq (box10458_8_gram4_run32_eq)

private def box10458_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_8_gram4_run32 0 0 3 9 (-143884964195027) false).map Grid.toRows)
private def box10458_8_gram4_left : Option (Grid 12) := box10458_8_gram4_leftRows.map Grid.ofRows
private theorem box10458_8_gram4_left_eq : splitChild? row10458Orientation.signs box10458_8_gram4_run32 0 0 3 9 (-143884964195027) false = box10458_8_gram4_left := by decide +kernel

private def box10458_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_8_gram4_run32 0 0 3 9 (-143884964195027) true).map Grid.toRows)
private def box10458_8_gram4_right : Option (Grid 12) := box10458_8_gram4_rightRows.map Grid.ofRows
private theorem box10458_8_gram4_right_eq : splitChild? row10458Orientation.signs box10458_8_gram4_run32 0 0 3 9 (-143884964195027) true = box10458_8_gram4_right := by decide +kernel

private def box10458_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_8_gram4_left.bind (run row10458Orientation.signs 32 0x82a68296a2b5b2918291927186a0ba802170a840a2409130a0b8b9a8b0a8b1987183a0437043b0624391b29198319031803192704270217087409130b9a860a8b198a098a3979286a0947094b9a387938193b1839183908398739031))).map Grid.toRows)
private def box10458_8_gram5_run0 : Option (Grid 12) := box10458_8_gram5_run0Rows.map Grid.ofRows
private theorem box10458_8_gram5_run0_eq : (box10458_8_gram4_left.bind (run row10458Orientation.signs 32 0x82a68296a2b5b2918291927186a0ba802170a840a2409130a0b8b9a8b0a8b1987183a0437043b0624391b29198319031803192704270217087409130b9a860a8b198a098a3979286a0947094b9a387938193b1839183908398739031)) = box10458_8_gram5_run0 := by decide +kernel

private def box10458_8_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_8_gram5_run0.bind (run row10458Orientation.signs 14 0x82a68296a2b5b2918291927186a0ba802170a840a2409130a0b8b9a8))).map Grid.toRows)
private def box10458_8_gram5_run32 : Option (Grid 12) := box10458_8_gram5_run32Rows.map Grid.ofRows
private theorem box10458_8_gram5_run32_eq : (box10458_8_gram5_run0.bind (run row10458Orientation.signs 14 0x82a68296a2b5b2918291927186a0ba802170a840a2409130a0b8b9a8)) = box10458_8_gram5_run32 := by decide +kernel

private theorem box10458_8_gram5_run : box10458_8_gram4_left.bind (run row10458Orientation.signs 46 0x82a68296a2b5b2918291927186a0ba802170a840a2409130a0b8b9a8b0a8b1987183a0437043b0624391b29198319031803192704270217087409130b9a860a8b198a098a3979286a0947094b9a387938193b1839183908398739031) = box10458_8_gram5_run32 :=
  run_from_eq row10458Orientation.signs 32 14 0x82a68296a2b5b2918291927186a0ba802170a840a2409130a0b8b9a8b0a8b1987183a0437043b0624391b29198319031803192704270217087409130b9a860a8b198a098a3979286a0947094b9a387938193b1839183908398739031 box10458_8_gram5_run0_eq (box10458_8_gram5_run32_eq)

def box10458_8_gram5 : Tree 12 := .close 46 0x82a68296a2b5b2918291927186a0ba802170a840a2409130a0b8b9a8b0a8b1987183a0437043b0624391b29198319031803192704270217087409130b9a860a8b198a098a3979286a0947094b9a387938193b1839183908398739031
private theorem box10458_8_gram5_checked : box10458_8_gram5.checkToFrom row10458Orientation.signs (fun _ => false) box10458_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box10458_8_gram5_run (by decide +kernel)

private def box10458_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_8_gram4_right.bind (run row10458Orientation.signs 32 0x86bab19882b69286b9a3b062b291ba8086bab0a8b1989286b9a3b062b291ba80b19882b69286b9a3b062b29186baba80b0a8b19882b69286b9a3b062b291ba8086bab1989286b9a3b062b291ba8082b69286b062b291b0a860a8b19882b69286b084b9a3a183b083a043b291b3a8a398b198a098a39782b69286b9a39873b291a741827021708740b198a39782b69286b254b9a3b4a3a783b183a18371837083b3a8a397879398739073))).map Grid.toRows)
private def box10458_8_gram6_run0 : Option (Grid 12) := box10458_8_gram6_run0Rows.map Grid.ofRows
private theorem box10458_8_gram6_run0_eq : (box10458_8_gram4_right.bind (run row10458Orientation.signs 32 0x86bab19882b69286b9a3b062b291ba8086bab0a8b1989286b9a3b062b291ba80b19882b69286b9a3b062b29186baba80b0a8b19882b69286b9a3b062b291ba8086bab1989286b9a3b062b291ba8082b69286b062b291b0a860a8b19882b69286b084b9a3a183b083a043b291b3a8a398b198a098a39782b69286b9a39873b291a741827021708740b198a39782b69286b254b9a3b4a3a783b183a18371837083b3a8a397879398739073)) = box10458_8_gram6_run0 := by decide +kernel

private def box10458_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_8_gram6_run0.bind (run row10458Orientation.signs 32 0x86bab19882b69286b9a3b062b291ba8086bab0a8b1989286b9a3b062b291ba80b19882b69286b9a3b062b29186baba80b0a8b19882b69286b9a3b062b291ba8086bab1989286b9a3b062b291ba8082b69286b062b291b0a860a8b19882b69286b084b9a3a183b083a043))).map Grid.toRows)
private def box10458_8_gram6_run32 : Option (Grid 12) := box10458_8_gram6_run32Rows.map Grid.ofRows
private theorem box10458_8_gram6_run32_eq : (box10458_8_gram6_run0.bind (run row10458Orientation.signs 32 0x86bab19882b69286b9a3b062b291ba8086bab0a8b1989286b9a3b062b291ba80b19882b69286b9a3b062b29186baba80b0a8b19882b69286b9a3b062b291ba8086bab1989286b9a3b062b291ba8082b69286b062b291b0a860a8b19882b69286b084b9a3a183b083a043)) = box10458_8_gram6_run32 := by decide +kernel

private def box10458_8_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_8_gram6_run32.bind (run row10458Orientation.signs 21 0x86bab19882b69286b9a3b062b291ba8086bab0a8b1989286b9a3b062b291ba80b19882b69286b9a3b062))).map Grid.toRows)
private def box10458_8_gram6_run64 : Option (Grid 12) := box10458_8_gram6_run64Rows.map Grid.ofRows
private theorem box10458_8_gram6_run64_eq : (box10458_8_gram6_run32.bind (run row10458Orientation.signs 21 0x86bab19882b69286b9a3b062b291ba8086bab0a8b1989286b9a3b062b291ba80b19882b69286b9a3b062)) = box10458_8_gram6_run64 := by decide +kernel

private theorem box10458_8_gram6_run : box10458_8_gram4_right.bind (run row10458Orientation.signs 85 0x86bab19882b69286b9a3b062b291ba8086bab0a8b1989286b9a3b062b291ba80b19882b69286b9a3b062b29186baba80b0a8b19882b69286b9a3b062b291ba8086bab1989286b9a3b062b291ba8082b69286b062b291b0a860a8b19882b69286b084b9a3a183b083a043b291b3a8a398b198a098a39782b69286b9a39873b291a741827021708740b198a39782b69286b254b9a3b4a3a783b183a18371837083b3a8a397879398739073) = box10458_8_gram6_run64 :=
  run_from_eq row10458Orientation.signs 32 53 0x86bab19882b69286b9a3b062b291ba8086bab0a8b1989286b9a3b062b291ba80b19882b69286b9a3b062b29186baba80b0a8b19882b69286b9a3b062b291ba8086bab1989286b9a3b062b291ba8082b69286b062b291b0a860a8b19882b69286b084b9a3a183b083a043b291b3a8a398b198a098a39782b69286b9a39873b291a741827021708740b198a39782b69286b254b9a3b4a3a783b183a18371837083b3a8a397879398739073 box10458_8_gram6_run0_eq (run_from_eq row10458Orientation.signs 32 21 0x86bab19882b69286b9a3b062b291ba8086bab0a8b1989286b9a3b062b291ba80b19882b69286b9a3b062b29186baba80b0a8b19882b69286b9a3b062b291ba8086bab1989286b9a3b062b291ba8082b69286b062b291b0a860a8b19882b69286b084b9a3a183b083a043 box10458_8_gram6_run32_eq (box10458_8_gram6_run64_eq))

private def box10458_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_8_gram6_run64 0 0 3 4 (69739853280601) false).map Grid.toRows)
private def box10458_8_gram6_left : Option (Grid 12) := box10458_8_gram6_leftRows.map Grid.ofRows
private theorem box10458_8_gram6_left_eq : splitChild? row10458Orientation.signs box10458_8_gram6_run64 0 0 3 4 (69739853280601) false = box10458_8_gram6_left := by decide +kernel

private def box10458_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_8_gram6_run64 0 0 3 4 (69739853280601) true).map Grid.toRows)
private def box10458_8_gram6_right : Option (Grid 12) := box10458_8_gram6_rightRows.map Grid.ofRows
private theorem box10458_8_gram6_right_eq : splitChild? row10458Orientation.signs box10458_8_gram6_run64 0 0 3 4 (69739853280601) true = box10458_8_gram6_right := by decide +kernel

private def box10458_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_8_gram6_left.bind (run row10458Orientation.signs 7 0xba80a840a0b8a0944083a0438043))).map Grid.toRows)
private def box10458_8_gram7_run0 : Option (Grid 12) := box10458_8_gram7_run0Rows.map Grid.ofRows
private theorem box10458_8_gram7_run0_eq : (box10458_8_gram6_left.bind (run row10458Orientation.signs 7 0xba80a840a0b8a0944083a0438043)) = box10458_8_gram7_run0 := by decide +kernel

private theorem box10458_8_gram7_run : box10458_8_gram6_left.bind (run row10458Orientation.signs 7 0xba80a840a0b8a0944083a0438043) = box10458_8_gram7_run0 :=
  box10458_8_gram7_run0_eq

def box10458_8_gram7 : Tree 12 := .close 7 0xba80a840a0b8a0944083a0438043
private theorem box10458_8_gram7_checked : box10458_8_gram7.checkToFrom row10458Orientation.signs (fun _ => false) box10458_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box10458_8_gram7_run (by decide +kernel)

private def box10458_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_8_gram6_right.bind (run row10458Orientation.signs 32 0xa09898b4a0b490b4b9a4b0a4ba94b984b062b291b4802170b4a8b0a8b198928691a4a094b9a3b4a398738743a1438143a04380437043b062b291a3414031ba80))).map Grid.toRows)
private def box10458_8_gram8_run0 : Option (Grid 12) := box10458_8_gram8_run0Rows.map Grid.ofRows
private theorem box10458_8_gram8_run0_eq : (box10458_8_gram6_right.bind (run row10458Orientation.signs 32 0xa09898b4a0b490b4b9a4b0a4ba94b984b062b291b4802170b4a8b0a8b198928691a4a094b9a3b4a398738743a1438143a04380437043b062b291a3414031ba80)) = box10458_8_gram8_run0 := by decide +kernel

private theorem box10458_8_gram8_run : box10458_8_gram6_right.bind (run row10458Orientation.signs 32 0xa09898b4a0b490b4b9a4b0a4ba94b984b062b291b4802170b4a8b0a8b198928691a4a094b9a3b4a398738743a1438143a04380437043b062b291a3414031ba80) = box10458_8_gram8_run0 :=
  box10458_8_gram8_run0_eq

def box10458_8_gram8 : Tree 12 := .close 32 0xa09898b4a0b490b4b9a4b0a4ba94b984b062b291b4802170b4a8b0a8b198928691a4a094b9a3b4a398738743a1438143a04380437043b062b291a3414031ba80
private theorem box10458_8_gram8_checked : box10458_8_gram8.checkToFrom row10458Orientation.signs (fun _ => false) box10458_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box10458_8_gram8_run (by decide +kernel)

def box10458_8_gram6 : Tree 12 := .split 85 0x86bab19882b69286b9a3b062b291ba8086bab0a8b1989286b9a3b062b291ba80b19882b69286b9a3b062b29186baba80b0a8b19882b69286b9a3b062b291ba8086bab1989286b9a3b062b291ba8082b69286b062b291b0a860a8b19882b69286b084b9a3a183b083a043b291b3a8a398b198a098a39782b69286b9a39873b291a741827021708740b198a39782b69286b254b9a3b4a3a783b183a18371837083b3a8a397879398739073 3 4 (69739853280601) box10458_8_gram7 box10458_8_gram8
private theorem box10458_8_gram6_checked : box10458_8_gram6.checkToFrom row10458Orientation.signs (fun _ => false) box10458_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box10458_8_gram6_run box10458_8_gram6_left_eq box10458_8_gram6_right_eq box10458_8_gram7_checked box10458_8_gram8_checked

def box10458_8_gram4 : Tree 12 := .split 41 0x8740b3a8a39782b6a094b2547043a741403143808270a398a1987183987387408043829182314031438042703270217098738143804370438241a04140314380427021708740a19840838143804370434031 3 9 (-143884964195027) box10458_8_gram5 box10458_8_gram6
private theorem box10458_8_gram4_checked : box10458_8_gram4.checkToFrom row10458Orientation.signs (fun _ => false) box10458_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box10458_8_gram4_run box10458_8_gram4_left_eq box10458_8_gram4_right_eq box10458_8_gram5_checked box10458_8_gram6_checked

private def box10458_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_8_gram3_right.bind (run row10458Orientation.signs 1 0x9043))).map Grid.toRows)
private def box10458_8_gram9_run0 : Option (Grid 12) := box10458_8_gram9_run0Rows.map Grid.ofRows
private theorem box10458_8_gram9_run0_eq : (box10458_8_gram3_right.bind (run row10458Orientation.signs 1 0x9043)) = box10458_8_gram9_run0 := by decide +kernel

private theorem box10458_8_gram9_run : box10458_8_gram3_right.bind (run row10458Orientation.signs 1 0x9043) = box10458_8_gram9_run0 :=
  box10458_8_gram9_run0_eq

def box10458_8_gram9 : Tree 12 := .close 1 0x9043
private theorem box10458_8_gram9_checked : box10458_8_gram9.checkToFrom row10458Orientation.signs (fun _ => false) box10458_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box10458_8_gram9_run (by decide +kernel)

def box10458_8_gram3 : Tree 12 := .split 3 0x879370939031 3 4 (86547398436431) box10458_8_gram4 box10458_8_gram9
private theorem box10458_8_gram3_checked : box10458_8_gram3.checkToFrom row10458Orientation.signs (fun _ => false) box10458_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box10458_8_gram3_run box10458_8_gram3_left_eq box10458_8_gram3_right_eq box10458_8_gram4_checked box10458_8_gram9_checked

def box10458_8_gram1 : Tree 12 := .split 2 0x90839831 3 9 (-165207202168276) box10458_8_gram2 box10458_8_gram3
private theorem box10458_8_gram1_checked : box10458_8_gram1.checkToFrom row10458Orientation.signs (fun _ => false) box10458_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box10458_8_gram1_run box10458_8_gram1_left_eq box10458_8_gram1_right_eq box10458_8_gram2_checked box10458_8_gram3_checked

private def box10458_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_8_gram0_right.bind (run row10458Orientation.signs 26 0x40314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380))).map Grid.toRows)
private def box10458_8_gram10_run0 : Option (Grid 12) := box10458_8_gram10_run0Rows.map Grid.ofRows
private theorem box10458_8_gram10_run0_eq : (box10458_8_gram0_right.bind (run row10458Orientation.signs 26 0x40314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380)) = box10458_8_gram10_run0 := by decide +kernel

private theorem box10458_8_gram10_run : box10458_8_gram0_right.bind (run row10458Orientation.signs 26 0x40314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380) = box10458_8_gram10_run0 :=
  box10458_8_gram10_run0_eq

private def box10458_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_8_gram10_run0 0 0 3 4 (96372400788563) false).map Grid.toRows)
private def box10458_8_gram10_left : Option (Grid 12) := box10458_8_gram10_leftRows.map Grid.ofRows
private theorem box10458_8_gram10_left_eq : splitChild? row10458Orientation.signs box10458_8_gram10_run0 0 0 3 4 (96372400788563) false = box10458_8_gram10_left := by decide +kernel

private def box10458_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_8_gram10_run0 0 0 3 4 (96372400788563) true).map Grid.toRows)
private def box10458_8_gram10_right : Option (Grid 12) := box10458_8_gram10_rightRows.map Grid.ofRows
private theorem box10458_8_gram10_right_eq : splitChild? row10458Orientation.signs box10458_8_gram10_run0 0 0 3 4 (96372400788563) true = box10458_8_gram10_right := by decide +kernel

private def box10458_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_8_gram10_left.bind (run row10458Orientation.signs 11 0x32708241427087407043904140314380403143804031))).map Grid.toRows)
private def box10458_8_gram11_run0 : Option (Grid 12) := box10458_8_gram11_run0Rows.map Grid.ofRows
private theorem box10458_8_gram11_run0_eq : (box10458_8_gram10_left.bind (run row10458Orientation.signs 11 0x32708241427087407043904140314380403143804031)) = box10458_8_gram11_run0 := by decide +kernel

private theorem box10458_8_gram11_run : box10458_8_gram10_left.bind (run row10458Orientation.signs 11 0x32708241427087407043904140314380403143804031) = box10458_8_gram11_run0 :=
  box10458_8_gram11_run0_eq

private def box10458_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_8_gram11_run0 0 0 3 9 (-79918250275278) false).map Grid.toRows)
private def box10458_8_gram11_left : Option (Grid 12) := box10458_8_gram11_leftRows.map Grid.ofRows
private theorem box10458_8_gram11_left_eq : splitChild? row10458Orientation.signs box10458_8_gram11_run0 0 0 3 9 (-79918250275278) false = box10458_8_gram11_left := by decide +kernel

private def box10458_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_8_gram11_run0 0 0 3 9 (-79918250275278) true).map Grid.toRows)
private def box10458_8_gram11_right : Option (Grid 12) := box10458_8_gram11_rightRows.map Grid.ofRows
private theorem box10458_8_gram11_right_eq : splitChild? row10458Orientation.signs box10458_8_gram11_run0 0 0 3 9 (-79918250275278) true = box10458_8_gram11_right := by decide +kernel

private def box10458_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_8_gram11_left.bind (run row10458Orientation.signs 1 0x9873))).map Grid.toRows)
private def box10458_8_gram12_run0 : Option (Grid 12) := box10458_8_gram12_run0Rows.map Grid.ofRows
private theorem box10458_8_gram12_run0_eq : (box10458_8_gram11_left.bind (run row10458Orientation.signs 1 0x9873)) = box10458_8_gram12_run0 := by decide +kernel

private theorem box10458_8_gram12_run : box10458_8_gram11_left.bind (run row10458Orientation.signs 1 0x9873) = box10458_8_gram12_run0 :=
  box10458_8_gram12_run0_eq

private def box10458_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_8_gram12_run0 0 0 3 4 (72986266317584) false).map Grid.toRows)
private def box10458_8_gram12_left : Option (Grid 12) := box10458_8_gram12_leftRows.map Grid.ofRows
private theorem box10458_8_gram12_left_eq : splitChild? row10458Orientation.signs box10458_8_gram12_run0 0 0 3 4 (72986266317584) false = box10458_8_gram12_left := by decide +kernel

private def box10458_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_8_gram12_run0 0 0 3 4 (72986266317584) true).map Grid.toRows)
private def box10458_8_gram12_right : Option (Grid 12) := box10458_8_gram12_rightRows.map Grid.ofRows
private theorem box10458_8_gram12_right_eq : splitChild? row10458Orientation.signs box10458_8_gram12_run0 0 0 3 4 (72986266317584) true = box10458_8_gram12_right := by decide +kernel

private def box10458_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_8_gram12_left.bind (run row10458Orientation.signs 22 0x4280824082964296927121709840642060a8a084718390738743704382314380427021704083814380437043))).map Grid.toRows)
private def box10458_8_gram13_run0 : Option (Grid 12) := box10458_8_gram13_run0Rows.map Grid.ofRows
private theorem box10458_8_gram13_run0_eq : (box10458_8_gram12_left.bind (run row10458Orientation.signs 22 0x4280824082964296927121709840642060a8a084718390738743704382314380427021704083814380437043)) = box10458_8_gram13_run0 := by decide +kernel

private theorem box10458_8_gram13_run : box10458_8_gram12_left.bind (run row10458Orientation.signs 22 0x4280824082964296927121709840642060a8a084718390738743704382314380427021704083814380437043) = box10458_8_gram13_run0 :=
  box10458_8_gram13_run0_eq

def box10458_8_gram13 : Tree 12 := .close 22 0x4280824082964296927121709840642060a8a084718390738743704382314380427021704083814380437043
private theorem box10458_8_gram13_checked : box10458_8_gram13.checkToFrom row10458Orientation.signs (fun _ => false) box10458_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box10458_8_gram13_run (by decide +kernel)

private def box10458_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_8_gram12_right.bind (run row10458Orientation.signs 13 0x823182733240a042427021707183907387438143704390414031))).map Grid.toRows)
private def box10458_8_gram14_run0 : Option (Grid 12) := box10458_8_gram14_run0Rows.map Grid.ofRows
private theorem box10458_8_gram14_run0_eq : (box10458_8_gram12_right.bind (run row10458Orientation.signs 13 0x823182733240a042427021707183907387438143704390414031)) = box10458_8_gram14_run0 := by decide +kernel

private theorem box10458_8_gram14_run : box10458_8_gram12_right.bind (run row10458Orientation.signs 13 0x823182733240a042427021707183907387438143704390414031) = box10458_8_gram14_run0 :=
  box10458_8_gram14_run0_eq

private def box10458_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_8_gram14_run0 0 0 3 9 (-101240488248528) false).map Grid.toRows)
private def box10458_8_gram14_left : Option (Grid 12) := box10458_8_gram14_leftRows.map Grid.ofRows
private theorem box10458_8_gram14_left_eq : splitChild? row10458Orientation.signs box10458_8_gram14_run0 0 0 3 9 (-101240488248528) false = box10458_8_gram14_left := by decide +kernel

private def box10458_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_8_gram14_run0 0 0 3 9 (-101240488248528) true).map Grid.toRows)
private def box10458_8_gram14_right : Option (Grid 12) := box10458_8_gram14_rightRows.map Grid.ofRows
private theorem box10458_8_gram14_right_eq : splitChild? row10458Orientation.signs box10458_8_gram14_run0 0 0 3 9 (-101240488248528) true = box10458_8_gram14_right := by decide +kernel

private def box10458_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_8_gram14_left.bind (run row10458Orientation.signs 32 0x82b69286b2a38291324082b642969286b2a38291324082b642969286b2a38291324082b642969286b2a38291324082b642969286b2a38291324082b642969286b2a38291324042969286829182b69286b2a382913240b3a8a39782b642969286b084b4a3b2a3a741a341a39782b6b2a3a183b083a741a341b3a8a098a397a19771838291a741a341a041a19887939873))).map Grid.toRows)
private def box10458_8_gram15_run0 : Option (Grid 12) := box10458_8_gram15_run0Rows.map Grid.ofRows
private theorem box10458_8_gram15_run0_eq : (box10458_8_gram14_left.bind (run row10458Orientation.signs 32 0x82b69286b2a38291324082b642969286b2a38291324082b642969286b2a38291324082b642969286b2a38291324082b642969286b2a38291324082b642969286b2a38291324042969286829182b69286b2a382913240b3a8a39782b642969286b084b4a3b2a3a741a341a39782b6b2a3a183b083a741a341b3a8a098a397a19771838291a741a341a041a19887939873)) = box10458_8_gram15_run0 := by decide +kernel

private def box10458_8_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_8_gram15_run0.bind (run row10458Orientation.signs 32 0x82b69286b2a38291324082b642969286b2a38291324082b642969286b2a38291324082b642969286b2a38291324082b642969286b2a38291324082b642969286b2a38291324042969286829182b69286))).map Grid.toRows)
private def box10458_8_gram15_run32 : Option (Grid 12) := box10458_8_gram15_run32Rows.map Grid.ofRows
private theorem box10458_8_gram15_run32_eq : (box10458_8_gram15_run0.bind (run row10458Orientation.signs 32 0x82b69286b2a38291324082b642969286b2a38291324082b642969286b2a38291324082b642969286b2a38291324082b642969286b2a38291324082b642969286b2a38291324042969286829182b69286)) = box10458_8_gram15_run32 := by decide +kernel

private def box10458_8_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_8_gram15_run32.bind (run row10458Orientation.signs 8 0x82b69286b2a38291324082b642969286))).map Grid.toRows)
private def box10458_8_gram15_run64 : Option (Grid 12) := box10458_8_gram15_run64Rows.map Grid.ofRows
private theorem box10458_8_gram15_run64_eq : (box10458_8_gram15_run32.bind (run row10458Orientation.signs 8 0x82b69286b2a38291324082b642969286)) = box10458_8_gram15_run64 := by decide +kernel

private theorem box10458_8_gram15_run : box10458_8_gram14_left.bind (run row10458Orientation.signs 72 0x82b69286b2a38291324082b642969286b2a38291324082b642969286b2a38291324082b642969286b2a38291324082b642969286b2a38291324082b642969286b2a38291324042969286829182b69286b2a382913240b3a8a39782b642969286b084b4a3b2a3a741a341a39782b6b2a3a183b083a741a341b3a8a098a397a19771838291a741a341a041a19887939873) = box10458_8_gram15_run64 :=
  run_from_eq row10458Orientation.signs 32 40 0x82b69286b2a38291324082b642969286b2a38291324082b642969286b2a38291324082b642969286b2a38291324082b642969286b2a38291324082b642969286b2a38291324042969286829182b69286b2a382913240b3a8a39782b642969286b084b4a3b2a3a741a341a39782b6b2a3a183b083a741a341b3a8a098a397a19771838291a741a341a041a19887939873 box10458_8_gram15_run0_eq (run_from_eq row10458Orientation.signs 32 8 0x82b69286b2a38291324082b642969286b2a38291324082b642969286b2a38291324082b642969286b2a38291324082b642969286b2a38291324082b642969286b2a38291324042969286829182b69286 box10458_8_gram15_run32_eq (box10458_8_gram15_run64_eq))

private def box10458_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_8_gram15_run64 0 0 3 4 (84679333553073) false).map Grid.toRows)
private def box10458_8_gram15_left : Option (Grid 12) := box10458_8_gram15_leftRows.map Grid.ofRows
private theorem box10458_8_gram15_left_eq : splitChild? row10458Orientation.signs box10458_8_gram15_run64 0 0 3 4 (84679333553073) false = box10458_8_gram15_left := by decide +kernel

private def box10458_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_8_gram15_run64 0 0 3 4 (84679333553073) true).map Grid.toRows)
private def box10458_8_gram15_right : Option (Grid 12) := box10458_8_gram15_rightRows.map Grid.ofRows
private theorem box10458_8_gram15_right_eq : splitChild? row10458Orientation.signs box10458_8_gram15_run64 0 0 3 4 (84679333553073) true = box10458_8_gram15_right := by decide +kernel

private def box10458_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_8_gram15_left.bind (run row10458Orientation.signs 24 0xba80a840a0b8b062ba80b2a3a243b062b291427021703240b0a860a8b198b184b9a398738743a04380437043a3414031))).map Grid.toRows)
private def box10458_8_gram16_run0 : Option (Grid 12) := box10458_8_gram16_run0Rows.map Grid.ofRows
private theorem box10458_8_gram16_run0_eq : (box10458_8_gram15_left.bind (run row10458Orientation.signs 24 0xba80a840a0b8b062ba80b2a3a243b062b291427021703240b0a860a8b198b184b9a398738743a04380437043a3414031)) = box10458_8_gram16_run0 := by decide +kernel

private theorem box10458_8_gram16_run : box10458_8_gram15_left.bind (run row10458Orientation.signs 24 0xba80a840a0b8b062ba80b2a3a243b062b291427021703240b0a860a8b198b184b9a398738743a04380437043a3414031) = box10458_8_gram16_run0 :=
  box10458_8_gram16_run0_eq

def box10458_8_gram16 : Tree 12 := .close 24 0xba80a840a0b8b062ba80b2a3a243b062b291427021703240b0a860a8b198b184b9a398738743a04380437043a3414031
private theorem box10458_8_gram16_checked : box10458_8_gram16.checkToFrom row10458Orientation.signs (fun _ => false) box10458_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box10458_8_gram16_run (by decide +kernel)

private def box10458_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_8_gram15_right.bind (run row10458Orientation.signs 28 0xb043b0a2a042a2b042b0b4a0b2a042a0ba80b480a840a240a0b8b062b2a3a24342703240b0a860a842969286a043804370438291a3414031))).map Grid.toRows)
private def box10458_8_gram17_run0 : Option (Grid 12) := box10458_8_gram17_run0Rows.map Grid.ofRows
private theorem box10458_8_gram17_run0_eq : (box10458_8_gram15_right.bind (run row10458Orientation.signs 28 0xb043b0a2a042a2b042b0b4a0b2a042a0ba80b480a840a240a0b8b062b2a3a24342703240b0a860a842969286a043804370438291a3414031)) = box10458_8_gram17_run0 := by decide +kernel

private theorem box10458_8_gram17_run : box10458_8_gram15_right.bind (run row10458Orientation.signs 28 0xb043b0a2a042a2b042b0b4a0b2a042a0ba80b480a840a240a0b8b062b2a3a24342703240b0a860a842969286a043804370438291a3414031) = box10458_8_gram17_run0 :=
  box10458_8_gram17_run0_eq

def box10458_8_gram17 : Tree 12 := .close 28 0xb043b0a2a042a2b042b0b4a0b2a042a0ba80b480a840a240a0b8b062b2a3a24342703240b0a860a842969286a043804370438291a3414031
private theorem box10458_8_gram17_checked : box10458_8_gram17.checkToFrom row10458Orientation.signs (fun _ => false) box10458_8_gram15_right = true :=
  Tree.checkToFrom_close_eq box10458_8_gram17_run (by decide +kernel)

def box10458_8_gram15 : Tree 12 := .split 72 0x82b69286b2a38291324082b642969286b2a38291324082b642969286b2a38291324082b642969286b2a38291324082b642969286b2a38291324082b642969286b2a38291324042969286829182b69286b2a382913240b3a8a39782b642969286b084b4a3b2a3a741a341a39782b6b2a3a183b083a741a341b3a8a098a397a19771838291a741a341a041a19887939873 3 4 (84679333553073) box10458_8_gram16 box10458_8_gram17
private theorem box10458_8_gram15_checked : box10458_8_gram15.checkToFrom row10458Orientation.signs (fun _ => false) box10458_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box10458_8_gram15_run box10458_8_gram15_left_eq box10458_8_gram15_right_eq box10458_8_gram16_checked box10458_8_gram17_checked

private def box10458_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_8_gram14_right.bind (run row10458Orientation.signs 32 0xb0622130b2a3a263a24332909286b3a8a39782b6b084b4a3b2a3a741a341b3a863a8a397a197b0a67183a34163908290329042709840a74060a8a198a098a09487937093987390739031))).map Grid.toRows)
private def box10458_8_gram18_run0 : Option (Grid 12) := box10458_8_gram18_run0Rows.map Grid.ofRows
private theorem box10458_8_gram18_run0_eq : (box10458_8_gram14_right.bind (run row10458Orientation.signs 32 0xb0622130b2a3a263a24332909286b3a8a39782b6b084b4a3b2a3a741a341b3a863a8a397a197b0a67183a34163908290329042709840a74060a8a198a098a09487937093987390739031)) = box10458_8_gram18_run0 := by decide +kernel

private def box10458_8_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_8_gram18_run0.bind (run row10458Orientation.signs 5 0xb0622130b2a3a263a243))).map Grid.toRows)
private def box10458_8_gram18_run32 : Option (Grid 12) := box10458_8_gram18_run32Rows.map Grid.ofRows
private theorem box10458_8_gram18_run32_eq : (box10458_8_gram18_run0.bind (run row10458Orientation.signs 5 0xb0622130b2a3a263a243)) = box10458_8_gram18_run32 := by decide +kernel

private theorem box10458_8_gram18_run : box10458_8_gram14_right.bind (run row10458Orientation.signs 37 0xb0622130b2a3a263a24332909286b3a8a39782b6b084b4a3b2a3a741a341b3a863a8a397a197b0a67183a34163908290329042709840a74060a8a198a098a09487937093987390739031) = box10458_8_gram18_run32 :=
  run_from_eq row10458Orientation.signs 32 5 0xb0622130b2a3a263a24332909286b3a8a39782b6b084b4a3b2a3a741a341b3a863a8a397a197b0a67183a34163908290329042709840a74060a8a198a098a09487937093987390739031 box10458_8_gram18_run0_eq (box10458_8_gram18_run32_eq)

private def box10458_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_8_gram18_run32 0 0 3 4 (84679333553073) false).map Grid.toRows)
private def box10458_8_gram18_left : Option (Grid 12) := box10458_8_gram18_leftRows.map Grid.ofRows
private theorem box10458_8_gram18_left_eq : splitChild? row10458Orientation.signs box10458_8_gram18_run32 0 0 3 4 (84679333553073) false = box10458_8_gram18_left := by decide +kernel

private def box10458_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_8_gram18_run32 0 0 3 4 (84679333553073) true).map Grid.toRows)
private def box10458_8_gram18_right : Option (Grid 12) := box10458_8_gram18_rightRows.map Grid.ofRows
private theorem box10458_8_gram18_right_eq : splitChild? row10458Orientation.signs box10458_8_gram18_run32 0 0 3 4 (84679333553073) true = box10458_8_gram18_right := by decide +kernel

private def box10458_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_8_gram18_left.bind (run row10458Orientation.signs 3 0x907390437043))).map Grid.toRows)
private def box10458_8_gram19_run0 : Option (Grid 12) := box10458_8_gram19_run0Rows.map Grid.ofRows
private theorem box10458_8_gram19_run0_eq : (box10458_8_gram18_left.bind (run row10458Orientation.signs 3 0x907390437043)) = box10458_8_gram19_run0 := by decide +kernel

private theorem box10458_8_gram19_run : box10458_8_gram18_left.bind (run row10458Orientation.signs 3 0x907390437043) = box10458_8_gram19_run0 :=
  box10458_8_gram19_run0_eq

def box10458_8_gram19 : Tree 12 := .close 3 0x907390437043
private theorem box10458_8_gram19_checked : box10458_8_gram19.checkToFrom row10458Orientation.signs (fun _ => false) box10458_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box10458_8_gram19_run (by decide +kernel)

private def box10458_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_8_gram18_right.bind (run row10458Orientation.signs 19 0xa042a2b042b0b4a0b2a0ba80b480a840a240a0b8b0a8a0949073a04380437043a34142314031))).map Grid.toRows)
private def box10458_8_gram20_run0 : Option (Grid 12) := box10458_8_gram20_run0Rows.map Grid.ofRows
private theorem box10458_8_gram20_run0_eq : (box10458_8_gram18_right.bind (run row10458Orientation.signs 19 0xa042a2b042b0b4a0b2a0ba80b480a840a240a0b8b0a8a0949073a04380437043a34142314031)) = box10458_8_gram20_run0 := by decide +kernel

private theorem box10458_8_gram20_run : box10458_8_gram18_right.bind (run row10458Orientation.signs 19 0xa042a2b042b0b4a0b2a0ba80b480a840a240a0b8b0a8a0949073a04380437043a34142314031) = box10458_8_gram20_run0 :=
  box10458_8_gram20_run0_eq

def box10458_8_gram20 : Tree 12 := .close 19 0xa042a2b042b0b4a0b2a0ba80b480a840a240a0b8b0a8a0949073a04380437043a34142314031
private theorem box10458_8_gram20_checked : box10458_8_gram20.checkToFrom row10458Orientation.signs (fun _ => false) box10458_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box10458_8_gram20_run (by decide +kernel)

def box10458_8_gram18 : Tree 12 := .split 37 0xb0622130b2a3a263a24332909286b3a8a39782b6b084b4a3b2a3a741a341b3a863a8a397a197b0a67183a34163908290329042709840a74060a8a198a098a09487937093987390739031 3 4 (84679333553073) box10458_8_gram19 box10458_8_gram20
private theorem box10458_8_gram18_checked : box10458_8_gram18.checkToFrom row10458Orientation.signs (fun _ => false) box10458_8_gram14_right = true :=
  Tree.checkToFrom_split_eq box10458_8_gram18_run box10458_8_gram18_left_eq box10458_8_gram18_right_eq box10458_8_gram19_checked box10458_8_gram20_checked

def box10458_8_gram14 : Tree 12 := .split 13 0x823182733240a042427021707183907387438143704390414031 3 9 (-101240488248528) box10458_8_gram15 box10458_8_gram18
private theorem box10458_8_gram14_checked : box10458_8_gram14.checkToFrom row10458Orientation.signs (fun _ => false) box10458_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box10458_8_gram14_run box10458_8_gram14_left_eq box10458_8_gram14_right_eq box10458_8_gram15_checked box10458_8_gram18_checked

def box10458_8_gram12 : Tree 12 := .split 1 0x9873 3 4 (72986266317584) box10458_8_gram13 box10458_8_gram14
private theorem box10458_8_gram12_checked : box10458_8_gram12.checkToFrom row10458Orientation.signs (fun _ => false) box10458_8_gram11_left = true :=
  Tree.checkToFrom_split_eq box10458_8_gram12_run box10458_8_gram12_left_eq box10458_8_gram12_right_eq box10458_8_gram13_checked box10458_8_gram14_checked

private def box10458_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_8_gram11_right.bind (run row10458Orientation.signs 5 0x90319130931090739031))).map Grid.toRows)
private def box10458_8_gram21_run0 : Option (Grid 12) := box10458_8_gram21_run0Rows.map Grid.ofRows
private theorem box10458_8_gram21_run0_eq : (box10458_8_gram11_right.bind (run row10458Orientation.signs 5 0x90319130931090739031)) = box10458_8_gram21_run0 := by decide +kernel

private theorem box10458_8_gram21_run : box10458_8_gram11_right.bind (run row10458Orientation.signs 5 0x90319130931090739031) = box10458_8_gram21_run0 :=
  box10458_8_gram21_run0_eq

def box10458_8_gram21 : Tree 12 := .close 5 0x90319130931090739031
private theorem box10458_8_gram21_checked : box10458_8_gram21.checkToFrom row10458Orientation.signs (fun _ => false) box10458_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box10458_8_gram21_run (by decide +kernel)

def box10458_8_gram11 : Tree 12 := .split 11 0x32708241427087407043904140314380403143804031 3 9 (-79918250275278) box10458_8_gram12 box10458_8_gram21
private theorem box10458_8_gram11_checked : box10458_8_gram11.checkToFrom row10458Orientation.signs (fun _ => false) box10458_8_gram10_left = true :=
  Tree.checkToFrom_split_eq box10458_8_gram11_run box10458_8_gram11_left_eq box10458_8_gram11_right_eq box10458_8_gram12_checked box10458_8_gram21_checked

private def box10458_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_8_gram10_right.bind (run row10458Orientation.signs 32 0xb0a842969286b2a3a243b06298719271a341a04142314031b4a0a840324021306420a19782b64296928691a4b2a371838743a2438143a0438043b06298719271a341a0414231324021306420431086ba74a9b3a8b0a8a19782b64296928691a4b2a371838743a24398719271a741a34142314031a840324021306420431086bab3a8a19782b64296928691a4b2a371838743a243814398719271a341a04142314031a840324021306420431086ba74a9b3a8a19782b64296927691a4b2a371838743a2438143a04380437692927182714271a741a341a0414031a840324021306420431086ba74a9b3a8a19791a47183874381434271a741a341a0414031a84032402130431074a9a197b0a691a4718387434271a741a041403132402130431074a960a8a197718387438143a0438043a741a341a04142314031324021304310a19771838273874381434271a7414031324021304310a19898747183874381434231403132708740431070434031431040314310))).map Grid.toRows)
private def box10458_8_gram22_run0 : Option (Grid 12) := box10458_8_gram22_run0Rows.map Grid.ofRows
private theorem box10458_8_gram22_run0_eq : (box10458_8_gram10_right.bind (run row10458Orientation.signs 32 0xb0a842969286b2a3a243b06298719271a341a04142314031b4a0a840324021306420a19782b64296928691a4b2a371838743a2438143a0438043b06298719271a341a0414231324021306420431086ba74a9b3a8b0a8a19782b64296928691a4b2a371838743a24398719271a741a34142314031a840324021306420431086bab3a8a19782b64296928691a4b2a371838743a243814398719271a341a04142314031a840324021306420431086ba74a9b3a8a19782b64296927691a4b2a371838743a2438143a04380437692927182714271a741a341a0414031a840324021306420431086ba74a9b3a8a19791a47183874381434271a741a341a0414031a84032402130431074a9a197b0a691a4718387434271a741a041403132402130431074a960a8a197718387438143a0438043a741a341a04142314031324021304310a19771838273874381434271a7414031324021304310a19898747183874381434231403132708740431070434031431040314310)) = box10458_8_gram22_run0 := by decide +kernel

private def box10458_8_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_8_gram22_run0.bind (run row10458Orientation.signs 32 0xb0a842969286b2a3a243b06298719271a341a04142314031b4a0a840324021306420a19782b64296928691a4b2a371838743a2438143a0438043b06298719271a341a0414231324021306420431086ba74a9b3a8b0a8a19782b64296928691a4b2a371838743a24398719271a741a34142314031a840324021306420431086bab3a8a19782b64296928691a4b2a371838743a243814398719271a341a04142314031a840324021306420431086ba74a9b3a8a19782b64296927691a4b2a371838743a2438143a04380437692927182714271a741a341a0414031a840324021306420431086ba74a9b3a8a19791a47183874381434271a741a341a0414031a84032402130431074a9a197b0a691a4718387434271a741a041403132402130431074a960a8a197718387438143a0438043a741a341))).map Grid.toRows)
private def box10458_8_gram22_run32 : Option (Grid 12) := box10458_8_gram22_run32Rows.map Grid.ofRows
private theorem box10458_8_gram22_run32_eq : (box10458_8_gram22_run0.bind (run row10458Orientation.signs 32 0xb0a842969286b2a3a243b06298719271a341a04142314031b4a0a840324021306420a19782b64296928691a4b2a371838743a2438143a0438043b06298719271a341a0414231324021306420431086ba74a9b3a8b0a8a19782b64296928691a4b2a371838743a24398719271a741a34142314031a840324021306420431086bab3a8a19782b64296928691a4b2a371838743a243814398719271a341a04142314031a840324021306420431086ba74a9b3a8a19782b64296927691a4b2a371838743a2438143a04380437692927182714271a741a341a0414031a840324021306420431086ba74a9b3a8a19791a47183874381434271a741a341a0414031a84032402130431074a9a197b0a691a4718387434271a741a041403132402130431074a960a8a197718387438143a0438043a741a341)) = box10458_8_gram22_run32 := by decide +kernel

private def box10458_8_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_8_gram22_run32.bind (run row10458Orientation.signs 32 0xb0a842969286b2a3a243b06298719271a341a04142314031b4a0a840324021306420a19782b64296928691a4b2a371838743a2438143a0438043b06298719271a341a0414231324021306420431086ba74a9b3a8b0a8a19782b64296928691a4b2a371838743a24398719271a741a34142314031a840324021306420431086bab3a8a19782b64296928691a4b2a371838743a243814398719271a341a04142314031a840324021306420431086ba74a9b3a8a19782b64296927691a4b2a371838743a2438143a04380437692927182714271a741a341a0414031a840324021306420431086ba74a9b3a8a19791a4718387438143))).map Grid.toRows)
private def box10458_8_gram22_run64 : Option (Grid 12) := box10458_8_gram22_run64Rows.map Grid.ofRows
private theorem box10458_8_gram22_run64_eq : (box10458_8_gram22_run32.bind (run row10458Orientation.signs 32 0xb0a842969286b2a3a243b06298719271a341a04142314031b4a0a840324021306420a19782b64296928691a4b2a371838743a2438143a0438043b06298719271a341a0414231324021306420431086ba74a9b3a8b0a8a19782b64296928691a4b2a371838743a24398719271a741a34142314031a840324021306420431086bab3a8a19782b64296928691a4b2a371838743a243814398719271a341a04142314031a840324021306420431086ba74a9b3a8a19782b64296927691a4b2a371838743a2438143a04380437692927182714271a741a341a0414031a840324021306420431086ba74a9b3a8a19791a4718387438143)) = box10458_8_gram22_run64 := by decide +kernel

private def box10458_8_gram22_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_8_gram22_run64.bind (run row10458Orientation.signs 32 0xb0a842969286b2a3a243b06298719271a341a04142314031b4a0a840324021306420a19782b64296928691a4b2a371838743a2438143a0438043b06298719271a341a0414231324021306420431086ba74a9b3a8b0a8a19782b64296928691a4b2a371838743a24398719271a741a34142314031a840324021306420431086bab3a8a19782b64296928691a4b2a371838743a243814398719271a341a04142314031a840324021306420431086ba74a9b3a8a197))).map Grid.toRows)
private def box10458_8_gram22_run96 : Option (Grid 12) := box10458_8_gram22_run96Rows.map Grid.ofRows
private theorem box10458_8_gram22_run96_eq : (box10458_8_gram22_run64.bind (run row10458Orientation.signs 32 0xb0a842969286b2a3a243b06298719271a341a04142314031b4a0a840324021306420a19782b64296928691a4b2a371838743a2438143a0438043b06298719271a341a0414231324021306420431086ba74a9b3a8b0a8a19782b64296928691a4b2a371838743a24398719271a741a34142314031a840324021306420431086bab3a8a19782b64296928691a4b2a371838743a243814398719271a341a04142314031a840324021306420431086ba74a9b3a8a197)) = box10458_8_gram22_run96 := by decide +kernel

private def box10458_8_gram22_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_8_gram22_run96.bind (run row10458Orientation.signs 32 0xb0a842969286b2a3a243b06298719271a341a04142314031b4a0a840324021306420a19782b64296928691a4b2a371838743a2438143a0438043b06298719271a341a0414231324021306420431086ba74a9b3a8b0a8a19782b64296928691a4b2a371838743a24398719271a741a34142314031))).map Grid.toRows)
private def box10458_8_gram22_run128 : Option (Grid 12) := box10458_8_gram22_run128Rows.map Grid.ofRows
private theorem box10458_8_gram22_run128_eq : (box10458_8_gram22_run96.bind (run row10458Orientation.signs 32 0xb0a842969286b2a3a243b06298719271a341a04142314031b4a0a840324021306420a19782b64296928691a4b2a371838743a2438143a0438043b06298719271a341a0414231324021306420431086ba74a9b3a8b0a8a19782b64296928691a4b2a371838743a24398719271a741a34142314031)) = box10458_8_gram22_run128 := by decide +kernel

private def box10458_8_gram22_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_8_gram22_run128.bind (run row10458Orientation.signs 26 0xb0a842969286b2a3a243b06298719271a341a04142314031b4a0a840324021306420a19782b64296928691a4b2a371838743a243))).map Grid.toRows)
private def box10458_8_gram22_run160 : Option (Grid 12) := box10458_8_gram22_run160Rows.map Grid.ofRows
private theorem box10458_8_gram22_run160_eq : (box10458_8_gram22_run128.bind (run row10458Orientation.signs 26 0xb0a842969286b2a3a243b06298719271a341a04142314031b4a0a840324021306420a19782b64296928691a4b2a371838743a243)) = box10458_8_gram22_run160 := by decide +kernel

private theorem box10458_8_gram22_run : box10458_8_gram10_right.bind (run row10458Orientation.signs 186 0xb0a842969286b2a3a243b06298719271a341a04142314031b4a0a840324021306420a19782b64296928691a4b2a371838743a2438143a0438043b06298719271a341a0414231324021306420431086ba74a9b3a8b0a8a19782b64296928691a4b2a371838743a24398719271a741a34142314031a840324021306420431086bab3a8a19782b64296928691a4b2a371838743a243814398719271a341a04142314031a840324021306420431086ba74a9b3a8a19782b64296927691a4b2a371838743a2438143a04380437692927182714271a741a341a0414031a840324021306420431086ba74a9b3a8a19791a47183874381434271a741a341a0414031a84032402130431074a9a197b0a691a4718387434271a741a041403132402130431074a960a8a197718387438143a0438043a741a341a04142314031324021304310a19771838273874381434271a7414031324021304310a19898747183874381434231403132708740431070434031431040314310) = box10458_8_gram22_run160 :=
  run_from_eq row10458Orientation.signs 32 154 0xb0a842969286b2a3a243b06298719271a341a04142314031b4a0a840324021306420a19782b64296928691a4b2a371838743a2438143a0438043b06298719271a341a0414231324021306420431086ba74a9b3a8b0a8a19782b64296928691a4b2a371838743a24398719271a741a34142314031a840324021306420431086bab3a8a19782b64296928691a4b2a371838743a243814398719271a341a04142314031a840324021306420431086ba74a9b3a8a19782b64296927691a4b2a371838743a2438143a04380437692927182714271a741a341a0414031a840324021306420431086ba74a9b3a8a19791a47183874381434271a741a341a0414031a84032402130431074a9a197b0a691a4718387434271a741a041403132402130431074a960a8a197718387438143a0438043a741a341a04142314031324021304310a19771838273874381434271a7414031324021304310a19898747183874381434231403132708740431070434031431040314310 box10458_8_gram22_run0_eq (run_from_eq row10458Orientation.signs 32 122 0xb0a842969286b2a3a243b06298719271a341a04142314031b4a0a840324021306420a19782b64296928691a4b2a371838743a2438143a0438043b06298719271a341a0414231324021306420431086ba74a9b3a8b0a8a19782b64296928691a4b2a371838743a24398719271a741a34142314031a840324021306420431086bab3a8a19782b64296928691a4b2a371838743a243814398719271a341a04142314031a840324021306420431086ba74a9b3a8a19782b64296927691a4b2a371838743a2438143a04380437692927182714271a741a341a0414031a840324021306420431086ba74a9b3a8a19791a47183874381434271a741a341a0414031a84032402130431074a9a197b0a691a4718387434271a741a041403132402130431074a960a8a197718387438143a0438043a741a341 box10458_8_gram22_run32_eq (run_from_eq row10458Orientation.signs 32 90 0xb0a842969286b2a3a243b06298719271a341a04142314031b4a0a840324021306420a19782b64296928691a4b2a371838743a2438143a0438043b06298719271a341a0414231324021306420431086ba74a9b3a8b0a8a19782b64296928691a4b2a371838743a24398719271a741a34142314031a840324021306420431086bab3a8a19782b64296928691a4b2a371838743a243814398719271a341a04142314031a840324021306420431086ba74a9b3a8a19782b64296927691a4b2a371838743a2438143a04380437692927182714271a741a341a0414031a840324021306420431086ba74a9b3a8a19791a4718387438143 box10458_8_gram22_run64_eq (run_from_eq row10458Orientation.signs 32 58 0xb0a842969286b2a3a243b06298719271a341a04142314031b4a0a840324021306420a19782b64296928691a4b2a371838743a2438143a0438043b06298719271a341a0414231324021306420431086ba74a9b3a8b0a8a19782b64296928691a4b2a371838743a24398719271a741a34142314031a840324021306420431086bab3a8a19782b64296928691a4b2a371838743a243814398719271a341a04142314031a840324021306420431086ba74a9b3a8a197 box10458_8_gram22_run96_eq (run_from_eq row10458Orientation.signs 32 26 0xb0a842969286b2a3a243b06298719271a341a04142314031b4a0a840324021306420a19782b64296928691a4b2a371838743a2438143a0438043b06298719271a341a0414231324021306420431086ba74a9b3a8b0a8a19782b64296928691a4b2a371838743a24398719271a741a34142314031 box10458_8_gram22_run128_eq (box10458_8_gram22_run160_eq)))))

private def box10458_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_8_gram22_run160 0 0 3 9 (-81354547913149) false).map Grid.toRows)
private def box10458_8_gram22_left : Option (Grid 12) := box10458_8_gram22_leftRows.map Grid.ofRows
private theorem box10458_8_gram22_left_eq : splitChild? row10458Orientation.signs box10458_8_gram22_run160 0 0 3 9 (-81354547913149) false = box10458_8_gram22_left := by decide +kernel

private def box10458_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_8_gram22_run160 0 0 3 9 (-81354547913149) true).map Grid.toRows)
private def box10458_8_gram22_right : Option (Grid 12) := box10458_8_gram22_rightRows.map Grid.ofRows
private theorem box10458_8_gram22_right_eq : splitChild? row10458Orientation.signs box10458_8_gram22_run160 0 0 3 9 (-81354547913149) true = box10458_8_gram22_right := by decide +kernel

private def box10458_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_8_gram22_left.bind (run row10458Orientation.signs 2 0xb480b420))).map Grid.toRows)
private def box10458_8_gram23_run0 : Option (Grid 12) := box10458_8_gram23_run0Rows.map Grid.ofRows
private theorem box10458_8_gram23_run0_eq : (box10458_8_gram22_left.bind (run row10458Orientation.signs 2 0xb480b420)) = box10458_8_gram23_run0 := by decide +kernel

private theorem box10458_8_gram23_run : box10458_8_gram22_left.bind (run row10458Orientation.signs 2 0xb480b420) = box10458_8_gram23_run0 :=
  box10458_8_gram23_run0_eq

def box10458_8_gram23 : Tree 12 := .close 2 0xb480b420
private theorem box10458_8_gram23_checked : box10458_8_gram23.checkToFrom row10458Orientation.signs (fun _ => false) box10458_8_gram22_left = true :=
  Tree.checkToFrom_close_eq box10458_8_gram23_run (by decide +kernel)

private def box10458_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_8_gram22_right.bind (run row10458Orientation.signs 2 0xb480b420))).map Grid.toRows)
private def box10458_8_gram24_run0 : Option (Grid 12) := box10458_8_gram24_run0Rows.map Grid.ofRows
private theorem box10458_8_gram24_run0_eq : (box10458_8_gram22_right.bind (run row10458Orientation.signs 2 0xb480b420)) = box10458_8_gram24_run0 := by decide +kernel

private theorem box10458_8_gram24_run : box10458_8_gram22_right.bind (run row10458Orientation.signs 2 0xb480b420) = box10458_8_gram24_run0 :=
  box10458_8_gram24_run0_eq

def box10458_8_gram24 : Tree 12 := .close 2 0xb480b420
private theorem box10458_8_gram24_checked : box10458_8_gram24.checkToFrom row10458Orientation.signs (fun _ => false) box10458_8_gram22_right = true :=
  Tree.checkToFrom_close_eq box10458_8_gram24_run (by decide +kernel)

def box10458_8_gram22 : Tree 12 := .split 186 0xb0a842969286b2a3a243b06298719271a341a04142314031b4a0a840324021306420a19782b64296928691a4b2a371838743a2438143a0438043b06298719271a341a0414231324021306420431086ba74a9b3a8b0a8a19782b64296928691a4b2a371838743a24398719271a741a34142314031a840324021306420431086bab3a8a19782b64296928691a4b2a371838743a243814398719271a341a04142314031a840324021306420431086ba74a9b3a8a19782b64296927691a4b2a371838743a2438143a04380437692927182714271a741a341a0414031a840324021306420431086ba74a9b3a8a19791a47183874381434271a741a341a0414031a84032402130431074a9a197b0a691a4718387434271a741a041403132402130431074a960a8a197718387438143a0438043a741a341a04142314031324021304310a19771838273874381434271a7414031324021304310a19898747183874381434231403132708740431070434031431040314310 3 9 (-81354547913149) box10458_8_gram23 box10458_8_gram24
private theorem box10458_8_gram22_checked : box10458_8_gram22.checkToFrom row10458Orientation.signs (fun _ => false) box10458_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box10458_8_gram22_run box10458_8_gram22_left_eq box10458_8_gram22_right_eq box10458_8_gram23_checked box10458_8_gram24_checked

def box10458_8_gram10 : Tree 12 := .split 26 0x40314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380 3 4 (96372400788563) box10458_8_gram11 box10458_8_gram22
private theorem box10458_8_gram10_checked : box10458_8_gram10.checkToFrom row10458Orientation.signs (fun _ => false) box10458_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box10458_8_gram10_run box10458_8_gram10_left_eq box10458_8_gram10_right_eq box10458_8_gram11_checked box10458_8_gram22_checked

def box10458_8_gram0 : Tree 12 := .split 11 0x429692767692703242712130327086ba429792769372 3 9 (-122562726221777) box10458_8_gram1 box10458_8_gram10
private theorem box10458_8_gram0_checked : box10458_8_gram0.checkToFrom row10458Orientation.signs (fun _ => false) box10458_8_start = true :=
  Tree.checkToFrom_split_eq box10458_8_gram0_run box10458_8_gram0_left_eq box10458_8_gram0_right_eq box10458_8_gram1_checked box10458_8_gram10_checked

def box10458_8 : CoherenceTree 12 := .box box10458_8_gram0

theorem box10458_8_checked : box10458_8.withAngles row10458Pattern row10458Orientation.signs row10458Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10458Pattern) (s := row10458Orientation.signs) (cuts := row10458Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box10458_8_gram0)
    box10458_8_start_eq box10458_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
