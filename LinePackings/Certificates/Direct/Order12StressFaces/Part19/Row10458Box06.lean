module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10458 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10458_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10458Pattern row10458Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box10458_6_start : Option (Grid 12) := box10458_6_startRows.map Grid.ofRows
private theorem box10458_6_start_eq : (some (angleStart row10458Pattern row10458Cuts (206743370393976, 207112806300908))) = box10458_6_start := by decide +kernel

private def box10458_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_6_start.bind (run row10458Orientation.signs 7 0x4271213086ba4297429692763270))).map Grid.toRows)
private def box10458_6_gram0_run0 : Option (Grid 12) := box10458_6_gram0_run0Rows.map Grid.ofRows
private theorem box10458_6_gram0_run0_eq : (box10458_6_start.bind (run row10458Orientation.signs 7 0x4271213086ba4297429692763270)) = box10458_6_gram0_run0 := by decide +kernel

private theorem box10458_6_gram0_run : box10458_6_start.bind (run row10458Orientation.signs 7 0x4271213086ba4297429692763270) = box10458_6_gram0_run0 :=
  box10458_6_gram0_run0_eq

private def box10458_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_6_gram0_run0 0 0 3 9 (-119987440105612) false).map Grid.toRows)
private def box10458_6_gram0_left : Option (Grid 12) := box10458_6_gram0_leftRows.map Grid.ofRows
private theorem box10458_6_gram0_left_eq : splitChild? row10458Orientation.signs box10458_6_gram0_run0 0 0 3 9 (-119987440105612) false = box10458_6_gram0_left := by decide +kernel

private def box10458_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_6_gram0_run0 0 0 3 9 (-119987440105612) true).map Grid.toRows)
private def box10458_6_gram0_right : Option (Grid 12) := box10458_6_gram0_rightRows.map Grid.ofRows
private theorem box10458_6_gram0_right_eq : splitChild? row10458Orientation.signs box10458_6_gram0_run0 0 0 3 9 (-119987440105612) true = box10458_6_gram0_right := by decide +kernel

private def box10458_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_6_gram0_left.bind (run row10458Orientation.signs 4 0x4380403143809083))).map Grid.toRows)
private def box10458_6_gram1_run0 : Option (Grid 12) := box10458_6_gram1_run0Rows.map Grid.ofRows
private theorem box10458_6_gram1_run0_eq : (box10458_6_gram0_left.bind (run row10458Orientation.signs 4 0x4380403143809083)) = box10458_6_gram1_run0 := by decide +kernel

private theorem box10458_6_gram1_run : box10458_6_gram0_left.bind (run row10458Orientation.signs 4 0x4380403143809083) = box10458_6_gram1_run0 :=
  box10458_6_gram1_run0_eq

private def box10458_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_6_gram1_run0 0 0 3 9 (-163550123203260) false).map Grid.toRows)
private def box10458_6_gram1_left : Option (Grid 12) := box10458_6_gram1_leftRows.map Grid.ofRows
private theorem box10458_6_gram1_left_eq : splitChild? row10458Orientation.signs box10458_6_gram1_run0 0 0 3 9 (-163550123203260) false = box10458_6_gram1_left := by decide +kernel

private def box10458_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_6_gram1_run0 0 0 3 9 (-163550123203260) true).map Grid.toRows)
private def box10458_6_gram1_right : Option (Grid 12) := box10458_6_gram1_rightRows.map Grid.ofRows
private theorem box10458_6_gram1_right_eq : splitChild? row10458Orientation.signs box10458_6_gram1_run0 0 0 3 9 (-163550123203260) true = box10458_6_gram1_right := by decide +kernel

private def box10458_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_6_gram1_left.bind (run row10458Orientation.signs 1 0x9043))).map Grid.toRows)
private def box10458_6_gram2_run0 : Option (Grid 12) := box10458_6_gram2_run0Rows.map Grid.ofRows
private theorem box10458_6_gram2_run0_eq : (box10458_6_gram1_left.bind (run row10458Orientation.signs 1 0x9043)) = box10458_6_gram2_run0 := by decide +kernel

private theorem box10458_6_gram2_run : box10458_6_gram1_left.bind (run row10458Orientation.signs 1 0x9043) = box10458_6_gram2_run0 :=
  box10458_6_gram2_run0_eq

def box10458_6_gram2 : Tree 12 := .close 1 0x9043
private theorem box10458_6_gram2_checked : box10458_6_gram2.checkToFrom row10458Orientation.signs (fun _ => false) box10458_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box10458_6_gram2_run (by decide +kernel)

private def box10458_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_6_gram1_right.bind (run row10458Orientation.signs 1 0x7093))).map Grid.toRows)
private def box10458_6_gram3_run0 : Option (Grid 12) := box10458_6_gram3_run0Rows.map Grid.ofRows
private theorem box10458_6_gram3_run0_eq : (box10458_6_gram1_right.bind (run row10458Orientation.signs 1 0x7093)) = box10458_6_gram3_run0 := by decide +kernel

private theorem box10458_6_gram3_run : box10458_6_gram1_right.bind (run row10458Orientation.signs 1 0x7093) = box10458_6_gram3_run0 :=
  box10458_6_gram3_run0_eq

private def box10458_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_6_gram3_run0 0 0 3 4 (87312486702145) false).map Grid.toRows)
private def box10458_6_gram3_left : Option (Grid 12) := box10458_6_gram3_leftRows.map Grid.ofRows
private theorem box10458_6_gram3_left_eq : splitChild? row10458Orientation.signs box10458_6_gram3_run0 0 0 3 4 (87312486702145) false = box10458_6_gram3_left := by decide +kernel

private def box10458_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_6_gram3_run0 0 0 3 4 (87312486702145) true).map Grid.toRows)
private def box10458_6_gram3_right : Option (Grid 12) := box10458_6_gram3_rightRows.map Grid.ofRows
private theorem box10458_6_gram3_right_eq : splitChild? row10458Orientation.signs box10458_6_gram3_run0 0 0 3 4 (87312486702145) true = box10458_6_gram3_right := by decide +kernel

private def box10458_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_6_gram3_left.bind (run row10458Orientation.signs 32 0x87a9b3a8a397a197429692867183a7414270874087a9a19782b6a094b254b4a37183a7414031438042702170874087a9a397a197718381438043a741874087a9b3a8a398a397a197a74140314380a1977183987380437043a74140314380874087a9a197a741403143807183874087a980437043a74140314380a1989873814380438291a041823140314380327021708740a198987381438043704382414031438042708740804370434031))).map Grid.toRows)
private def box10458_6_gram4_run0 : Option (Grid 12) := box10458_6_gram4_run0Rows.map Grid.ofRows
private theorem box10458_6_gram4_run0_eq : (box10458_6_gram3_left.bind (run row10458Orientation.signs 32 0x87a9b3a8a397a197429692867183a7414270874087a9a19782b6a094b254b4a37183a7414031438042702170874087a9a397a197718381438043a741874087a9b3a8a398a397a197a74140314380a1977183987380437043a74140314380874087a9a197a741403143807183874087a980437043a74140314380a1989873814380438291a041823140314380327021708740a198987381438043704382414031438042708740804370434031)) = box10458_6_gram4_run0 := by decide +kernel

private def box10458_6_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_6_gram4_run0.bind (run row10458Orientation.signs 32 0x87a9b3a8a397a197429692867183a7414270874087a9a19782b6a094b254b4a37183a7414031438042702170874087a9a397a197718381438043a741874087a9b3a8a398a397a197a74140314380a1977183987380437043a74140314380874087a9a197a741403143807183))).map Grid.toRows)
private def box10458_6_gram4_run32 : Option (Grid 12) := box10458_6_gram4_run32Rows.map Grid.ofRows
private theorem box10458_6_gram4_run32_eq : (box10458_6_gram4_run0.bind (run row10458Orientation.signs 32 0x87a9b3a8a397a197429692867183a7414270874087a9a19782b6a094b254b4a37183a7414031438042702170874087a9a397a197718381438043a741874087a9b3a8a398a397a197a74140314380a1977183987380437043a74140314380874087a9a197a741403143807183)) = box10458_6_gram4_run32 := by decide +kernel

private def box10458_6_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_6_gram4_run32.bind (run row10458Orientation.signs 22 0x87a9b3a8a397a197429692867183a7414270874087a9a19782b6a094b254b4a37183a7414031438042702170))).map Grid.toRows)
private def box10458_6_gram4_run64 : Option (Grid 12) := box10458_6_gram4_run64Rows.map Grid.ofRows
private theorem box10458_6_gram4_run64_eq : (box10458_6_gram4_run32.bind (run row10458Orientation.signs 22 0x87a9b3a8a397a197429692867183a7414270874087a9a19782b6a094b254b4a37183a7414031438042702170)) = box10458_6_gram4_run64 := by decide +kernel

private theorem box10458_6_gram4_run : box10458_6_gram3_left.bind (run row10458Orientation.signs 86 0x87a9b3a8a397a197429692867183a7414270874087a9a19782b6a094b254b4a37183a7414031438042702170874087a9a397a197718381438043a741874087a9b3a8a398a397a197a74140314380a1977183987380437043a74140314380874087a9a197a741403143807183874087a980437043a74140314380a1989873814380438291a041823140314380327021708740a198987381438043704382414031438042708740804370434031) = box10458_6_gram4_run64 :=
  run_from_eq row10458Orientation.signs 32 54 0x87a9b3a8a397a197429692867183a7414270874087a9a19782b6a094b254b4a37183a7414031438042702170874087a9a397a197718381438043a741874087a9b3a8a398a397a197a74140314380a1977183987380437043a74140314380874087a9a197a741403143807183874087a980437043a74140314380a1989873814380438291a041823140314380327021708740a198987381438043704382414031438042708740804370434031 box10458_6_gram4_run0_eq (run_from_eq row10458Orientation.signs 32 22 0x87a9b3a8a397a197429692867183a7414270874087a9a19782b6a094b254b4a37183a7414031438042702170874087a9a397a197718381438043a741874087a9b3a8a398a397a197a74140314380a1977183987380437043a74140314380874087a9a197a741403143807183 box10458_6_gram4_run32_eq (box10458_6_gram4_run64_eq))

private def box10458_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_6_gram4_run64 0 0 3 9 (-141768781654436) false).map Grid.toRows)
private def box10458_6_gram4_left : Option (Grid 12) := box10458_6_gram4_leftRows.map Grid.ofRows
private theorem box10458_6_gram4_left_eq : splitChild? row10458Orientation.signs box10458_6_gram4_run64 0 0 3 9 (-141768781654436) false = box10458_6_gram4_left := by decide +kernel

private def box10458_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_6_gram4_run64 0 0 3 9 (-141768781654436) true).map Grid.toRows)
private def box10458_6_gram4_right : Option (Grid 12) := box10458_6_gram4_rightRows.map Grid.ofRows
private theorem box10458_6_gram4_right_eq : splitChild? row10458Orientation.signs box10458_6_gram4_run64 0 0 3 9 (-141768781654436) true = box10458_6_gram4_right := by decide +kernel

private def box10458_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_6_gram4_left.bind (run row10458Orientation.signs 18 0xba80a84080baa0b8b0a8a043b062b29160a8b198a098a3979286b184b9a3908398739031))).map Grid.toRows)
private def box10458_6_gram5_run0 : Option (Grid 12) := box10458_6_gram5_run0Rows.map Grid.ofRows
private theorem box10458_6_gram5_run0_eq : (box10458_6_gram4_left.bind (run row10458Orientation.signs 18 0xba80a84080baa0b8b0a8a043b062b29160a8b198a098a3979286b184b9a3908398739031)) = box10458_6_gram5_run0 := by decide +kernel

private theorem box10458_6_gram5_run : box10458_6_gram4_left.bind (run row10458Orientation.signs 18 0xba80a84080baa0b8b0a8a043b062b29160a8b198a098a3979286b184b9a3908398739031) = box10458_6_gram5_run0 :=
  box10458_6_gram5_run0_eq

def box10458_6_gram5 : Tree 12 := .close 18 0xba80a84080baa0b8b0a8a043b062b29160a8b198a098a3979286b184b9a3908398739031
private theorem box10458_6_gram5_checked : box10458_6_gram5.checkToFrom row10458Orientation.signs (fun _ => false) box10458_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box10458_6_gram5_run (by decide +kernel)

private def box10458_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_6_gram4_right.bind (run row10458Orientation.signs 32 0xb3a4b480b4a8b0a8b062b291a8b0ba80b0a8b1989286b9a3a043b062b291a8b0ba80b3a8b0a8b198a39782b69286b9a3a043b062b291a741b3a860a8b198a39782b69286b184b084b9a3b4a3b2a37183b083a741b3a8a398a098a397a19782b6a294b254b4a38793718398739073a741))).map Grid.toRows)
private def box10458_6_gram6_run0 : Option (Grid 12) := box10458_6_gram6_run0Rows.map Grid.ofRows
private theorem box10458_6_gram6_run0_eq : (box10458_6_gram4_right.bind (run row10458Orientation.signs 32 0xb3a4b480b4a8b0a8b062b291a8b0ba80b0a8b1989286b9a3a043b062b291a8b0ba80b3a8b0a8b198a39782b69286b9a3a043b062b291a741b3a860a8b198a39782b69286b184b084b9a3b4a3b2a37183b083a741b3a8a398a098a397a19782b6a294b254b4a38793718398739073a741)) = box10458_6_gram6_run0 := by decide +kernel

private def box10458_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_6_gram6_run0.bind (run row10458Orientation.signs 24 0xb3a4b480b4a8b0a8b062b291a8b0ba80b0a8b1989286b9a3a043b062b291a8b0ba80b3a8b0a8b198a39782b69286b9a3))).map Grid.toRows)
private def box10458_6_gram6_run32 : Option (Grid 12) := box10458_6_gram6_run32Rows.map Grid.ofRows
private theorem box10458_6_gram6_run32_eq : (box10458_6_gram6_run0.bind (run row10458Orientation.signs 24 0xb3a4b480b4a8b0a8b062b291a8b0ba80b0a8b1989286b9a3a043b062b291a8b0ba80b3a8b0a8b198a39782b69286b9a3)) = box10458_6_gram6_run32 := by decide +kernel

private theorem box10458_6_gram6_run : box10458_6_gram4_right.bind (run row10458Orientation.signs 56 0xb3a4b480b4a8b0a8b062b291a8b0ba80b0a8b1989286b9a3a043b062b291a8b0ba80b3a8b0a8b198a39782b69286b9a3a043b062b291a741b3a860a8b198a39782b69286b184b084b9a3b4a3b2a37183b083a741b3a8a398a098a397a19782b6a294b254b4a38793718398739073a741) = box10458_6_gram6_run32 :=
  run_from_eq row10458Orientation.signs 32 24 0xb3a4b480b4a8b0a8b062b291a8b0ba80b0a8b1989286b9a3a043b062b291a8b0ba80b3a8b0a8b198a39782b69286b9a3a043b062b291a741b3a860a8b198a39782b69286b184b084b9a3b4a3b2a37183b083a741b3a8a398a098a397a19782b6a294b254b4a38793718398739073a741 box10458_6_gram6_run0_eq (box10458_6_gram6_run32_eq)

def box10458_6_gram6 : Tree 12 := .close 56 0xb3a4b480b4a8b0a8b062b291a8b0ba80b0a8b1989286b9a3a043b062b291a8b0ba80b3a8b0a8b198a39782b69286b9a3a043b062b291a741b3a860a8b198a39782b69286b184b084b9a3b4a3b2a37183b083a741b3a8a398a098a397a19782b6a294b254b4a38793718398739073a741
private theorem box10458_6_gram6_checked : box10458_6_gram6.checkToFrom row10458Orientation.signs (fun _ => false) box10458_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box10458_6_gram6_run (by decide +kernel)

def box10458_6_gram4 : Tree 12 := .split 86 0x87a9b3a8a397a197429692867183a7414270874087a9a19782b6a094b254b4a37183a7414031438042702170874087a9a397a197718381438043a741874087a9b3a8a398a397a197a74140314380a1977183987380437043a74140314380874087a9a197a741403143807183874087a980437043a74140314380a1989873814380438291a041823140314380327021708740a198987381438043704382414031438042708740804370434031 3 9 (-141768781654436) box10458_6_gram5 box10458_6_gram6
private theorem box10458_6_gram4_checked : box10458_6_gram4.checkToFrom row10458Orientation.signs (fun _ => false) box10458_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box10458_6_gram4_run box10458_6_gram4_left_eq box10458_6_gram4_right_eq box10458_6_gram5_checked box10458_6_gram6_checked

private def box10458_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_6_gram3_right.bind (run row10458Orientation.signs 1 0x9043))).map Grid.toRows)
private def box10458_6_gram7_run0 : Option (Grid 12) := box10458_6_gram7_run0Rows.map Grid.ofRows
private theorem box10458_6_gram7_run0_eq : (box10458_6_gram3_right.bind (run row10458Orientation.signs 1 0x9043)) = box10458_6_gram7_run0 := by decide +kernel

private theorem box10458_6_gram7_run : box10458_6_gram3_right.bind (run row10458Orientation.signs 1 0x9043) = box10458_6_gram7_run0 :=
  box10458_6_gram7_run0_eq

def box10458_6_gram7 : Tree 12 := .close 1 0x9043
private theorem box10458_6_gram7_checked : box10458_6_gram7.checkToFrom row10458Orientation.signs (fun _ => false) box10458_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box10458_6_gram7_run (by decide +kernel)

def box10458_6_gram3 : Tree 12 := .split 1 0x7093 3 4 (87312486702145) box10458_6_gram4 box10458_6_gram7
private theorem box10458_6_gram3_checked : box10458_6_gram3.checkToFrom row10458Orientation.signs (fun _ => false) box10458_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box10458_6_gram3_run box10458_6_gram3_left_eq box10458_6_gram3_right_eq box10458_6_gram4_checked box10458_6_gram7_checked

def box10458_6_gram1 : Tree 12 := .split 4 0x4380403143809083 3 9 (-163550123203260) box10458_6_gram2 box10458_6_gram3
private theorem box10458_6_gram1_checked : box10458_6_gram1.checkToFrom row10458Orientation.signs (fun _ => false) box10458_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box10458_6_gram1_run box10458_6_gram1_left_eq box10458_6_gram1_right_eq box10458_6_gram2_checked box10458_6_gram3_checked

private def box10458_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_6_gram0_right.bind (run row10458Orientation.signs 25 0x4031431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380))).map Grid.toRows)
private def box10458_6_gram8_run0 : Option (Grid 12) := box10458_6_gram8_run0Rows.map Grid.ofRows
private theorem box10458_6_gram8_run0_eq : (box10458_6_gram0_right.bind (run row10458Orientation.signs 25 0x4031431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380)) = box10458_6_gram8_run0 := by decide +kernel

private theorem box10458_6_gram8_run : box10458_6_gram0_right.bind (run row10458Orientation.signs 25 0x4031431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380) = box10458_6_gram8_run0 :=
  box10458_6_gram8_run0_eq

private def box10458_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_6_gram8_run0 0 0 3 4 (94565615824648) false).map Grid.toRows)
private def box10458_6_gram8_left : Option (Grid 12) := box10458_6_gram8_leftRows.map Grid.ofRows
private theorem box10458_6_gram8_left_eq : splitChild? row10458Orientation.signs box10458_6_gram8_run0 0 0 3 4 (94565615824648) false = box10458_6_gram8_left := by decide +kernel

private def box10458_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_6_gram8_run0 0 0 3 4 (94565615824648) true).map Grid.toRows)
private def box10458_6_gram8_right : Option (Grid 12) := box10458_6_gram8_rightRows.map Grid.ofRows
private theorem box10458_6_gram8_right_eq : splitChild? row10458Orientation.signs box10458_6_gram8_run0 0 0 3 4 (94565615824648) true = box10458_6_gram8_right := by decide +kernel

private def box10458_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_6_gram8_left.bind (run row10458Orientation.signs 14 0x82412170874040314380427032709071904140314380704340314380))).map Grid.toRows)
private def box10458_6_gram9_run0 : Option (Grid 12) := box10458_6_gram9_run0Rows.map Grid.ofRows
private theorem box10458_6_gram9_run0_eq : (box10458_6_gram8_left.bind (run row10458Orientation.signs 14 0x82412170874040314380427032709071904140314380704340314380)) = box10458_6_gram9_run0 := by decide +kernel

private theorem box10458_6_gram9_run : box10458_6_gram8_left.bind (run row10458Orientation.signs 14 0x82412170874040314380427032709071904140314380704340314380) = box10458_6_gram9_run0 :=
  box10458_6_gram9_run0_eq

private def box10458_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_6_gram9_run0 0 0 3 9 (-76424757007964) false).map Grid.toRows)
private def box10458_6_gram9_left : Option (Grid 12) := box10458_6_gram9_leftRows.map Grid.ofRows
private theorem box10458_6_gram9_left_eq : splitChild? row10458Orientation.signs box10458_6_gram9_run0 0 0 3 9 (-76424757007964) false = box10458_6_gram9_left := by decide +kernel

private def box10458_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_6_gram9_run0 0 0 3 9 (-76424757007964) true).map Grid.toRows)
private def box10458_6_gram9_right : Option (Grid 12) := box10458_6_gram9_rightRows.map Grid.ofRows
private theorem box10458_6_gram9_right_eq : splitChild? row10458Orientation.signs box10458_6_gram9_run0 0 0 3 9 (-76424757007964) true = box10458_6_gram9_right := by decide +kernel

private def box10458_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_6_gram9_left.bind (run row10458Orientation.signs 1 0x9031))).map Grid.toRows)
private def box10458_6_gram10_run0 : Option (Grid 12) := box10458_6_gram10_run0Rows.map Grid.ofRows
private theorem box10458_6_gram10_run0_eq : (box10458_6_gram9_left.bind (run row10458Orientation.signs 1 0x9031)) = box10458_6_gram10_run0 := by decide +kernel

private theorem box10458_6_gram10_run : box10458_6_gram9_left.bind (run row10458Orientation.signs 1 0x9031) = box10458_6_gram10_run0 :=
  box10458_6_gram10_run0_eq

private def box10458_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_6_gram10_run0 0 0 3 4 (71353859417947) false).map Grid.toRows)
private def box10458_6_gram10_left : Option (Grid 12) := box10458_6_gram10_leftRows.map Grid.ofRows
private theorem box10458_6_gram10_left_eq : splitChild? row10458Orientation.signs box10458_6_gram10_run0 0 0 3 4 (71353859417947) false = box10458_6_gram10_left := by decide +kernel

private def box10458_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_6_gram10_run0 0 0 3 4 (71353859417947) true).map Grid.toRows)
private def box10458_6_gram10_right : Option (Grid 12) := box10458_6_gram10_rightRows.map Grid.ofRows
private theorem box10458_6_gram10_right_eq : splitChild? row10458Orientation.signs box10458_6_gram10_run0 0 0 3 4 (71353859417947) true = box10458_6_gram10_right := by decide +kernel

private def box10458_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_6_gram10_left.bind (run row10458Orientation.signs 15 0x821021988296829192712170984071834083987390738743814380437043))).map Grid.toRows)
private def box10458_6_gram11_run0 : Option (Grid 12) := box10458_6_gram11_run0Rows.map Grid.ofRows
private theorem box10458_6_gram11_run0_eq : (box10458_6_gram10_left.bind (run row10458Orientation.signs 15 0x821021988296829192712170984071834083987390738743814380437043)) = box10458_6_gram11_run0 := by decide +kernel

private theorem box10458_6_gram11_run : box10458_6_gram10_left.bind (run row10458Orientation.signs 15 0x821021988296829192712170984071834083987390738743814380437043) = box10458_6_gram11_run0 :=
  box10458_6_gram11_run0_eq

def box10458_6_gram11 : Tree 12 := .close 15 0x821021988296829192712170984071834083987390738743814380437043
private theorem box10458_6_gram11_checked : box10458_6_gram11.checkToFrom row10458Orientation.signs (fun _ => false) box10458_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box10458_6_gram11_run (by decide +kernel)

private def box10458_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_6_gram10_right.bind (run row10458Orientation.signs 32 0x42969286a741a34182b6b084b4a3b2a3a183b083a243a341b3a8a098a397a197a741a341a041a197a7403240a0428291823142703240a198a09471839873907387438143804370434031))).map Grid.toRows)
private def box10458_6_gram12_run0 : Option (Grid 12) := box10458_6_gram12_run0Rows.map Grid.ofRows
private theorem box10458_6_gram12_run0_eq : (box10458_6_gram10_right.bind (run row10458Orientation.signs 32 0x42969286a741a34182b6b084b4a3b2a3a183b083a243a341b3a8a098a397a197a741a341a041a197a7403240a0428291823142703240a198a09471839873907387438143804370434031)) = box10458_6_gram12_run0 := by decide +kernel

private def box10458_6_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_6_gram12_run0.bind (run row10458Orientation.signs 5 0x42969286a741a34182b6))).map Grid.toRows)
private def box10458_6_gram12_run32 : Option (Grid 12) := box10458_6_gram12_run32Rows.map Grid.ofRows
private theorem box10458_6_gram12_run32_eq : (box10458_6_gram12_run0.bind (run row10458Orientation.signs 5 0x42969286a741a34182b6)) = box10458_6_gram12_run32 := by decide +kernel

private theorem box10458_6_gram12_run : box10458_6_gram10_right.bind (run row10458Orientation.signs 37 0x42969286a741a34182b6b084b4a3b2a3a183b083a243a341b3a8a098a397a197a741a341a041a197a7403240a0428291823142703240a198a09471839873907387438143804370434031) = box10458_6_gram12_run32 :=
  run_from_eq row10458Orientation.signs 32 5 0x42969286a741a34182b6b084b4a3b2a3a183b083a243a341b3a8a098a397a197a741a341a041a197a7403240a0428291823142703240a198a09471839873907387438143804370434031 box10458_6_gram12_run0_eq (box10458_6_gram12_run32_eq)

private def box10458_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_6_gram12_run32 0 0 3 9 (-98206098556788) false).map Grid.toRows)
private def box10458_6_gram12_left : Option (Grid 12) := box10458_6_gram12_leftRows.map Grid.ofRows
private theorem box10458_6_gram12_left_eq : splitChild? row10458Orientation.signs box10458_6_gram12_run32 0 0 3 9 (-98206098556788) false = box10458_6_gram12_left := by decide +kernel

private def box10458_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_6_gram12_run32 0 0 3 9 (-98206098556788) true).map Grid.toRows)
private def box10458_6_gram12_right : Option (Grid 12) := box10458_6_gram12_rightRows.map Grid.ofRows
private theorem box10458_6_gram12_right_eq : splitChild? row10458Orientation.signs box10458_6_gram12_run32 0 0 3 9 (-98206098556788) true = box10458_6_gram12_right := by decide +kernel

private def box10458_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_6_gram12_left.bind (run row10458Orientation.signs 29 0xba80a840a0b8b0a8b062a8b0ba80b2a3a243b0623240b0a860a8a2b642969286b2a3a243a0433240b3a8a39782b642969286b2a39873a2433240))).map Grid.toRows)
private def box10458_6_gram13_run0 : Option (Grid 12) := box10458_6_gram13_run0Rows.map Grid.ofRows
private theorem box10458_6_gram13_run0_eq : (box10458_6_gram12_left.bind (run row10458Orientation.signs 29 0xba80a840a0b8b0a8b062a8b0ba80b2a3a243b0623240b0a860a8a2b642969286b2a3a243a0433240b3a8a39782b642969286b2a39873a2433240)) = box10458_6_gram13_run0 := by decide +kernel

private theorem box10458_6_gram13_run : box10458_6_gram12_left.bind (run row10458Orientation.signs 29 0xba80a840a0b8b0a8b062a8b0ba80b2a3a243b0623240b0a860a8a2b642969286b2a3a243a0433240b3a8a39782b642969286b2a39873a2433240) = box10458_6_gram13_run0 :=
  box10458_6_gram13_run0_eq

def box10458_6_gram13 : Tree 12 := .close 29 0xba80a840a0b8b0a8b062a8b0ba80b2a3a243b0623240b0a860a8a2b642969286b2a3a243a0433240b3a8a39782b642969286b2a39873a2433240
private theorem box10458_6_gram13_checked : box10458_6_gram13.checkToFrom row10458Orientation.signs (fun _ => false) box10458_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box10458_6_gram13_run (by decide +kernel)

private def box10458_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_6_gram12_right.bind (run row10458Orientation.signs 2 0xa397a394))).map Grid.toRows)
private def box10458_6_gram14_run0 : Option (Grid 12) := box10458_6_gram14_run0Rows.map Grid.ofRows
private theorem box10458_6_gram14_run0_eq : (box10458_6_gram12_right.bind (run row10458Orientation.signs 2 0xa397a394)) = box10458_6_gram14_run0 := by decide +kernel

private theorem box10458_6_gram14_run : box10458_6_gram12_right.bind (run row10458Orientation.signs 2 0xa397a394) = box10458_6_gram14_run0 :=
  box10458_6_gram14_run0_eq

def box10458_6_gram14 : Tree 12 := .close 2 0xa397a394
private theorem box10458_6_gram14_checked : box10458_6_gram14.checkToFrom row10458Orientation.signs (fun _ => false) box10458_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box10458_6_gram14_run (by decide +kernel)

def box10458_6_gram12 : Tree 12 := .split 37 0x42969286a741a34182b6b084b4a3b2a3a183b083a243a341b3a8a098a397a197a741a341a041a197a7403240a0428291823142703240a198a09471839873907387438143804370434031 3 9 (-98206098556788) box10458_6_gram13 box10458_6_gram14
private theorem box10458_6_gram12_checked : box10458_6_gram12.checkToFrom row10458Orientation.signs (fun _ => false) box10458_6_gram10_right = true :=
  Tree.checkToFrom_split_eq box10458_6_gram12_run box10458_6_gram12_left_eq box10458_6_gram12_right_eq box10458_6_gram13_checked box10458_6_gram14_checked

def box10458_6_gram10 : Tree 12 := .split 1 0x9031 3 4 (71353859417947) box10458_6_gram11 box10458_6_gram12
private theorem box10458_6_gram10_checked : box10458_6_gram10.checkToFrom row10458Orientation.signs (fun _ => false) box10458_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box10458_6_gram10_run box10458_6_gram10_left_eq box10458_6_gram10_right_eq box10458_6_gram11_checked box10458_6_gram12_checked

private def box10458_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_6_gram9_right.bind (run row10458Orientation.signs 3 0x931090739031))).map Grid.toRows)
private def box10458_6_gram15_run0 : Option (Grid 12) := box10458_6_gram15_run0Rows.map Grid.ofRows
private theorem box10458_6_gram15_run0_eq : (box10458_6_gram9_right.bind (run row10458Orientation.signs 3 0x931090739031)) = box10458_6_gram15_run0 := by decide +kernel

private theorem box10458_6_gram15_run : box10458_6_gram9_right.bind (run row10458Orientation.signs 3 0x931090739031) = box10458_6_gram15_run0 :=
  box10458_6_gram15_run0_eq

def box10458_6_gram15 : Tree 12 := .close 3 0x931090739031
private theorem box10458_6_gram15_checked : box10458_6_gram15.checkToFrom row10458Orientation.signs (fun _ => false) box10458_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box10458_6_gram15_run (by decide +kernel)

def box10458_6_gram9 : Tree 12 := .split 14 0x82412170874040314380427032709071904140314380704340314380 3 9 (-76424757007964) box10458_6_gram10 box10458_6_gram15
private theorem box10458_6_gram9_checked : box10458_6_gram9.checkToFrom row10458Orientation.signs (fun _ => false) box10458_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box10458_6_gram9_run box10458_6_gram9_left_eq box10458_6_gram9_right_eq box10458_6_gram10_checked box10458_6_gram15_checked

private def box10458_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_6_gram8_right.bind (run row10458Orientation.signs 32 0x8620821086ba219882b69286b2a3a243814380439871a34140314270a840a34082403240213086204310b3a860a882964296a086927691a4718387438143a043804370437692987192718271a341a04140314270324021306420431060a8a197a09771838273907387438143a043804370439371a741a3414031427032404310a198987471838743814370434231403132708740213043107043403132704310704340314310))).map Grid.toRows)
private def box10458_6_gram16_run0 : Option (Grid 12) := box10458_6_gram16_run0Rows.map Grid.ofRows
private theorem box10458_6_gram16_run0_eq : (box10458_6_gram8_right.bind (run row10458Orientation.signs 32 0x8620821086ba219882b69286b2a3a243814380439871a34140314270a840a34082403240213086204310b3a860a882964296a086927691a4718387438143a043804370437692987192718271a341a04140314270324021306420431060a8a197a09771838273907387438143a043804370439371a741a3414031427032404310a198987471838743814370434231403132708740213043107043403132704310704340314310)) = box10458_6_gram16_run0 := by decide +kernel

private def box10458_6_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_6_gram16_run0.bind (run row10458Orientation.signs 32 0x8620821086ba219882b69286b2a3a243814380439871a34140314270a840a34082403240213086204310b3a860a882964296a086927691a4718387438143a043804370437692987192718271a341a04140314270324021306420431060a8a197a09771838273))).map Grid.toRows)
private def box10458_6_gram16_run32 : Option (Grid 12) := box10458_6_gram16_run32Rows.map Grid.ofRows
private theorem box10458_6_gram16_run32_eq : (box10458_6_gram16_run0.bind (run row10458Orientation.signs 32 0x8620821086ba219882b69286b2a3a243814380439871a34140314270a840a34082403240213086204310b3a860a882964296a086927691a4718387438143a043804370437692987192718271a341a04140314270324021306420431060a8a197a09771838273)) = box10458_6_gram16_run32 := by decide +kernel

private def box10458_6_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_6_gram16_run32.bind (run row10458Orientation.signs 19 0x8620821086ba219882b69286b2a3a243814380439871a34140314270a840a340824032402130))).map Grid.toRows)
private def box10458_6_gram16_run64 : Option (Grid 12) := box10458_6_gram16_run64Rows.map Grid.ofRows
private theorem box10458_6_gram16_run64_eq : (box10458_6_gram16_run32.bind (run row10458Orientation.signs 19 0x8620821086ba219882b69286b2a3a243814380439871a34140314270a840a340824032402130)) = box10458_6_gram16_run64 := by decide +kernel

private theorem box10458_6_gram16_run : box10458_6_gram8_right.bind (run row10458Orientation.signs 83 0x8620821086ba219882b69286b2a3a243814380439871a34140314270a840a34082403240213086204310b3a860a882964296a086927691a4718387438143a043804370437692987192718271a341a04140314270324021306420431060a8a197a09771838273907387438143a043804370439371a741a3414031427032404310a198987471838743814370434231403132708740213043107043403132704310704340314310) = box10458_6_gram16_run64 :=
  run_from_eq row10458Orientation.signs 32 51 0x8620821086ba219882b69286b2a3a243814380439871a34140314270a840a34082403240213086204310b3a860a882964296a086927691a4718387438143a043804370437692987192718271a341a04140314270324021306420431060a8a197a09771838273907387438143a043804370439371a741a3414031427032404310a198987471838743814370434231403132708740213043107043403132704310704340314310 box10458_6_gram16_run0_eq (run_from_eq row10458Orientation.signs 32 19 0x8620821086ba219882b69286b2a3a243814380439871a34140314270a840a34082403240213086204310b3a860a882964296a086927691a4718387438143a043804370437692987192718271a341a04140314270324021306420431060a8a197a09771838273 box10458_6_gram16_run32_eq (box10458_6_gram16_run64_eq))

def box10458_6_gram16 : Tree 12 := .close 83 0x8620821086ba219882b69286b2a3a243814380439871a34140314270a840a34082403240213086204310b3a860a882964296a086927691a4718387438143a043804370437692987192718271a341a04140314270324021306420431060a8a197a09771838273907387438143a043804370439371a741a3414031427032404310a198987471838743814370434231403132708740213043107043403132704310704340314310
private theorem box10458_6_gram16_checked : box10458_6_gram16.checkToFrom row10458Orientation.signs (fun _ => false) box10458_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box10458_6_gram16_run (by decide +kernel)

def box10458_6_gram8 : Tree 12 := .split 25 0x4031431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380 3 4 (94565615824648) box10458_6_gram9 box10458_6_gram16
private theorem box10458_6_gram8_checked : box10458_6_gram8.checkToFrom row10458Orientation.signs (fun _ => false) box10458_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box10458_6_gram8_run box10458_6_gram8_left_eq box10458_6_gram8_right_eq box10458_6_gram9_checked box10458_6_gram16_checked

def box10458_6_gram0 : Tree 12 := .split 7 0x4271213086ba4297429692763270 3 9 (-119987440105612) box10458_6_gram1 box10458_6_gram8
private theorem box10458_6_gram0_checked : box10458_6_gram0.checkToFrom row10458Orientation.signs (fun _ => false) box10458_6_start = true :=
  Tree.checkToFrom_split_eq box10458_6_gram0_run box10458_6_gram0_left_eq box10458_6_gram0_right_eq box10458_6_gram1_checked box10458_6_gram8_checked

def box10458_6 : CoherenceTree 12 := .box box10458_6_gram0

theorem box10458_6_checked : box10458_6.withAngles row10458Pattern row10458Orientation.signs row10458Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10458Pattern) (s := row10458Orientation.signs) (cuts := row10458Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box10458_6_gram0)
    box10458_6_start_eq box10458_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
