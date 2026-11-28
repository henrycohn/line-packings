module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box08.Bounds

/-! # Gram checks for row 11156 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11156_8_gram1_run : box11156_8_gram0_left.bind (run row11156Orientation.signs 0 0x0) = box11156_8_gram0_left :=
  run_from_zero row11156Orientation.signs 0 box11156_8_gram0_left

private def box11156_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram0_left 0 0 3 4 (102681399283098) false).map Grid.toRows)
private def box11156_8_gram1_left : Option (Grid 12) := box11156_8_gram1_leftRows.map Grid.ofRows
private theorem box11156_8_gram1_left_eq : splitChild? row11156Orientation.signs box11156_8_gram0_left 0 0 3 4 (102681399283098) false = box11156_8_gram1_left := by decide +kernel

private def box11156_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram0_left 0 0 3 4 (102681399283098) true).map Grid.toRows)
private def box11156_8_gram1_right : Option (Grid 12) := box11156_8_gram1_rightRows.map Grid.ofRows
private theorem box11156_8_gram1_right_eq : splitChild? row11156Orientation.signs box11156_8_gram0_left 0 0 3 4 (102681399283098) true = box11156_8_gram1_right := by decide +kernel

private def box11156_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram1_left.bind (run row11156Orientation.signs 2 0x32102140))).map Grid.toRows)
private def box11156_8_gram2_run0 : Option (Grid 12) := box11156_8_gram2_run0Rows.map Grid.ofRows
private theorem box11156_8_gram2_run0_eq : (box11156_8_gram1_left.bind (run row11156Orientation.signs 2 0x32102140)) = box11156_8_gram2_run0 := by decide +kernel

private theorem box11156_8_gram2_run : box11156_8_gram1_left.bind (run row11156Orientation.signs 2 0x32102140) = box11156_8_gram2_run0 :=
  box11156_8_gram2_run0_eq

private def box11156_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram2_run0 0 0 3 6 (68033080325441) false).map Grid.toRows)
private def box11156_8_gram2_left : Option (Grid 12) := box11156_8_gram2_leftRows.map Grid.ofRows
private theorem box11156_8_gram2_left_eq : splitChild? row11156Orientation.signs box11156_8_gram2_run0 0 0 3 6 (68033080325441) false = box11156_8_gram2_left := by decide +kernel

private def box11156_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram2_run0 0 0 3 6 (68033080325441) true).map Grid.toRows)
private def box11156_8_gram2_right : Option (Grid 12) := box11156_8_gram2_rightRows.map Grid.ofRows
private theorem box11156_8_gram2_right_eq : splitChild? row11156Orientation.signs box11156_8_gram2_run0 0 0 3 6 (68033080325441) true = box11156_8_gram2_right := by decide +kernel

private theorem box11156_8_gram3_run : box11156_8_gram2_left.bind (run row11156Orientation.signs 0 0x0) = box11156_8_gram2_left :=
  run_from_zero row11156Orientation.signs 0 box11156_8_gram2_left

private def box11156_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram2_left 0 0 3 4 (62456216840595) false).map Grid.toRows)
private def box11156_8_gram3_left : Option (Grid 12) := box11156_8_gram3_leftRows.map Grid.ofRows
private theorem box11156_8_gram3_left_eq : splitChild? row11156Orientation.signs box11156_8_gram2_left 0 0 3 4 (62456216840595) false = box11156_8_gram3_left := by decide +kernel

private def box11156_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram2_left 0 0 3 4 (62456216840595) true).map Grid.toRows)
private def box11156_8_gram3_right : Option (Grid 12) := box11156_8_gram3_rightRows.map Grid.ofRows
private theorem box11156_8_gram3_right_eq : splitChild? row11156Orientation.signs box11156_8_gram2_left 0 0 3 4 (62456216840595) true = box11156_8_gram3_right := by decide +kernel

private theorem box11156_8_gram4_run : box11156_8_gram3_left.bind (run row11156Orientation.signs 0 0x0) = box11156_8_gram3_left :=
  run_from_zero row11156Orientation.signs 0 box11156_8_gram3_left

private def box11156_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram3_left 0 0 3 6 (45132057361766) false).map Grid.toRows)
private def box11156_8_gram4_left : Option (Grid 12) := box11156_8_gram4_leftRows.map Grid.ofRows
private theorem box11156_8_gram4_left_eq : splitChild? row11156Orientation.signs box11156_8_gram3_left 0 0 3 6 (45132057361766) false = box11156_8_gram4_left := by decide +kernel

private def box11156_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram3_left 0 0 3 6 (45132057361766) true).map Grid.toRows)
private def box11156_8_gram4_right : Option (Grid 12) := box11156_8_gram4_rightRows.map Grid.ofRows
private theorem box11156_8_gram4_right_eq : splitChild? row11156Orientation.signs box11156_8_gram3_left 0 0 3 6 (45132057361766) true = box11156_8_gram4_right := by decide +kernel

private def box11156_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram4_left.bind (run row11156Orientation.signs 32 0x54bab4a5b4322130321054bab4a542632163b4322130321054bab4a542632163b4322130321054bab4a542632163b4322130321054ba216321303210b4a542632163b4322130321054ba2163b432213032104263216321303210216321303210216332102163326021409364406360326031))).map Grid.toRows)
private def box11156_8_gram5_run0 : Option (Grid 12) := box11156_8_gram5_run0Rows.map Grid.ofRows
private theorem box11156_8_gram5_run0_eq : (box11156_8_gram4_left.bind (run row11156Orientation.signs 32 0x54bab4a5b4322130321054bab4a542632163b4322130321054bab4a542632163b4322130321054bab4a542632163b4322130321054ba216321303210b4a542632163b4322130321054ba2163b432213032104263216321303210216321303210216332102163326021409364406360326031)) = box11156_8_gram5_run0 := by decide +kernel

private def box11156_8_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram5_run0.bind (run row11156Orientation.signs 25 0x54bab4a5b4322130321054bab4a542632163b4322130321054bab4a542632163b4322130321054bab4a542632163b4322130))).map Grid.toRows)
private def box11156_8_gram5_run32 : Option (Grid 12) := box11156_8_gram5_run32Rows.map Grid.ofRows
private theorem box11156_8_gram5_run32_eq : (box11156_8_gram5_run0.bind (run row11156Orientation.signs 25 0x54bab4a5b4322130321054bab4a542632163b4322130321054bab4a542632163b4322130321054bab4a542632163b4322130)) = box11156_8_gram5_run32 := by decide +kernel

private theorem box11156_8_gram5_run : box11156_8_gram4_left.bind (run row11156Orientation.signs 57 0x54bab4a5b4322130321054bab4a542632163b4322130321054bab4a542632163b4322130321054bab4a542632163b4322130321054ba216321303210b4a542632163b4322130321054ba2163b432213032104263216321303210216321303210216332102163326021409364406360326031) = box11156_8_gram5_run32 :=
  run_from_eq row11156Orientation.signs 32 25 0x54bab4a5b4322130321054bab4a542632163b4322130321054bab4a542632163b4322130321054bab4a542632163b4322130321054ba216321303210b4a542632163b4322130321054ba2163b432213032104263216321303210216321303210216332102163326021409364406360326031 box11156_8_gram5_run0_eq (box11156_8_gram5_run32_eq)

private def box11156_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram5_run32 0 0 3 4 (42343625619343) false).map Grid.toRows)
private def box11156_8_gram5_left : Option (Grid 12) := box11156_8_gram5_leftRows.map Grid.ofRows
private theorem box11156_8_gram5_left_eq : splitChild? row11156Orientation.signs box11156_8_gram5_run32 0 0 3 4 (42343625619343) false = box11156_8_gram5_left := by decide +kernel

private def box11156_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram5_run32 0 0 3 4 (42343625619343) true).map Grid.toRows)
private def box11156_8_gram5_right : Option (Grid 12) := box11156_8_gram5_rightRows.map Grid.ofRows
private theorem box11156_8_gram5_right_eq : splitChild? row11156Orientation.signs box11156_8_gram5_run32 0 0 3 4 (42343625619343) true = box11156_8_gram5_right := by decide +kernel

private def box11156_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram5_left.bind (run row11156Orientation.signs 19 0x30baa398a3b5b34253429341321054bab4a59364916442632163914361432143b43263413210))).map Grid.toRows)
private def box11156_8_gram6_run0 : Option (Grid 12) := box11156_8_gram6_run0Rows.map Grid.ofRows
private theorem box11156_8_gram6_run0_eq : (box11156_8_gram5_left.bind (run row11156Orientation.signs 19 0x30baa398a3b5b34253429341321054bab4a59364916442632163914361432143b43263413210)) = box11156_8_gram6_run0 := by decide +kernel

private theorem box11156_8_gram6_run : box11156_8_gram5_left.bind (run row11156Orientation.signs 19 0x30baa398a3b5b34253429341321054bab4a59364916442632163914361432143b43263413210) = box11156_8_gram6_run0 :=
  box11156_8_gram6_run0_eq

def box11156_8_gram6 : Tree 12 := .close 19 0x30baa398a3b5b34253429341321054bab4a59364916442632163914361432143b43263413210
private theorem box11156_8_gram6_checked : box11156_8_gram6.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box11156_8_gram6_run (by decide +kernel)

private def box11156_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram5_right.bind (run row11156Orientation.signs 9 0xa398a341a340a140a0989364904390414031))).map Grid.toRows)
private def box11156_8_gram7_run0 : Option (Grid 12) := box11156_8_gram7_run0Rows.map Grid.ofRows
private theorem box11156_8_gram7_run0_eq : (box11156_8_gram5_right.bind (run row11156Orientation.signs 9 0xa398a341a340a140a0989364904390414031)) = box11156_8_gram7_run0 := by decide +kernel

private theorem box11156_8_gram7_run : box11156_8_gram5_right.bind (run row11156Orientation.signs 9 0xa398a341a340a140a0989364904390414031) = box11156_8_gram7_run0 :=
  box11156_8_gram7_run0_eq

def box11156_8_gram7 : Tree 12 := .close 9 0xa398a341a340a140a0989364904390414031
private theorem box11156_8_gram7_checked : box11156_8_gram7.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box11156_8_gram7_run (by decide +kernel)

def box11156_8_gram5 : Tree 12 := .split 57 0x54bab4a5b4322130321054bab4a542632163b4322130321054bab4a542632163b4322130321054bab4a542632163b4322130321054ba216321303210b4a542632163b4322130321054ba2163b432213032104263216321303210216321303210216332102163326021409364406360326031 3 4 (42343625619343) box11156_8_gram6 box11156_8_gram7
private theorem box11156_8_gram5_checked : box11156_8_gram5.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box11156_8_gram5_run box11156_8_gram5_left_eq box11156_8_gram5_right_eq box11156_8_gram6_checked box11156_8_gram7_checked

private def box11156_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram4_right.bind (run row11156Orientation.signs 1 0x9364))).map Grid.toRows)
private def box11156_8_gram8_run0 : Option (Grid 12) := box11156_8_gram8_run0Rows.map Grid.ofRows
private theorem box11156_8_gram8_run0_eq : (box11156_8_gram4_right.bind (run row11156Orientation.signs 1 0x9364)) = box11156_8_gram8_run0 := by decide +kernel

private theorem box11156_8_gram8_run : box11156_8_gram4_right.bind (run row11156Orientation.signs 1 0x9364) = box11156_8_gram8_run0 :=
  box11156_8_gram8_run0_eq

private def box11156_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram8_run0 0 0 3 4 (42343625619343) false).map Grid.toRows)
private def box11156_8_gram8_left : Option (Grid 12) := box11156_8_gram8_leftRows.map Grid.ofRows
private theorem box11156_8_gram8_left_eq : splitChild? row11156Orientation.signs box11156_8_gram8_run0 0 0 3 4 (42343625619343) false = box11156_8_gram8_left := by decide +kernel

private def box11156_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram8_run0 0 0 3 4 (42343625619343) true).map Grid.toRows)
private def box11156_8_gram8_right : Option (Grid 12) := box11156_8_gram8_rightRows.map Grid.ofRows
private theorem box11156_8_gram8_right_eq : splitChild? row11156Orientation.signs box11156_8_gram8_run0 0 0 3 4 (42343625619343) true = box11156_8_gram8_right := by decide +kernel

private def box11156_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram8_left.bind (run row11156Orientation.signs 32 0x3210328682a521a551a46384a184a25486a3a8638463a2638163a643a36154ba86a9b4a6b6a4a163a943a6433260a398a340a098619484939143904390316031a39493649143614360434031))).map Grid.toRows)
private def box11156_8_gram9_run0 : Option (Grid 12) := box11156_8_gram9_run0Rows.map Grid.ofRows
private theorem box11156_8_gram9_run0_eq : (box11156_8_gram8_left.bind (run row11156Orientation.signs 32 0x3210328682a521a551a46384a184a25486a3a8638463a2638163a643a36154ba86a9b4a6b6a4a163a943a6433260a398a340a098619484939143904390316031a39493649143614360434031)) = box11156_8_gram9_run0 := by decide +kernel

private def box11156_8_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram9_run0.bind (run row11156Orientation.signs 6 0x3210328682a521a551a46384))).map Grid.toRows)
private def box11156_8_gram9_run32 : Option (Grid 12) := box11156_8_gram9_run32Rows.map Grid.ofRows
private theorem box11156_8_gram9_run32_eq : (box11156_8_gram9_run0.bind (run row11156Orientation.signs 6 0x3210328682a521a551a46384)) = box11156_8_gram9_run32 := by decide +kernel

private theorem box11156_8_gram9_run : box11156_8_gram8_left.bind (run row11156Orientation.signs 38 0x3210328682a521a551a46384a184a25486a3a8638463a2638163a643a36154ba86a9b4a6b6a4a163a943a6433260a398a340a098619484939143904390316031a39493649143614360434031) = box11156_8_gram9_run32 :=
  run_from_eq row11156Orientation.signs 32 6 0x3210328682a521a551a46384a184a25486a3a8638463a2638163a643a36154ba86a9b4a6b6a4a163a943a6433260a398a340a098619484939143904390316031a39493649143614360434031 box11156_8_gram9_run0_eq (box11156_8_gram9_run32_eq)

def box11156_8_gram9 : Tree 12 := .close 38 0x3210328682a521a551a46384a184a25486a3a8638463a2638163a643a36154ba86a9b4a6b6a4a163a943a6433260a398a340a098619484939143904390316031a39493649143614360434031
private theorem box11156_8_gram9_checked : box11156_8_gram9.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box11156_8_gram9_run (by decide +kernel)

private def box11156_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram8_right.bind (run row11156Orientation.signs 26 0xa194918484a391a384938193a9839143a341a14093a8a398a09890438043a3418490a340a14090a8a09893648493904390414031))).map Grid.toRows)
private def box11156_8_gram10_run0 : Option (Grid 12) := box11156_8_gram10_run0Rows.map Grid.ofRows
private theorem box11156_8_gram10_run0_eq : (box11156_8_gram8_right.bind (run row11156Orientation.signs 26 0xa194918484a391a384938193a9839143a341a14093a8a398a09890438043a3418490a340a14090a8a09893648493904390414031)) = box11156_8_gram10_run0 := by decide +kernel

private theorem box11156_8_gram10_run : box11156_8_gram8_right.bind (run row11156Orientation.signs 26 0xa194918484a391a384938193a9839143a341a14093a8a398a09890438043a3418490a340a14090a8a09893648493904390414031) = box11156_8_gram10_run0 :=
  box11156_8_gram10_run0_eq

def box11156_8_gram10 : Tree 12 := .close 26 0xa194918484a391a384938193a9839143a341a14093a8a398a09890438043a3418490a340a14090a8a09893648493904390414031
private theorem box11156_8_gram10_checked : box11156_8_gram10.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box11156_8_gram10_run (by decide +kernel)

def box11156_8_gram8 : Tree 12 := .split 1 0x9364 3 4 (42343625619343) box11156_8_gram9 box11156_8_gram10
private theorem box11156_8_gram8_checked : box11156_8_gram8.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box11156_8_gram8_run box11156_8_gram8_left_eq box11156_8_gram8_right_eq box11156_8_gram9_checked box11156_8_gram10_checked

def box11156_8_gram4 : Tree 12 := .split 0 0x0 3 6 (45132057361766) box11156_8_gram5 box11156_8_gram8
private theorem box11156_8_gram4_checked : box11156_8_gram4.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box11156_8_gram4_run box11156_8_gram4_left_eq box11156_8_gram4_right_eq box11156_8_gram5_checked box11156_8_gram8_checked

private def box11156_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram3_right.bind (run row11156Orientation.signs 3 0x324093644031))).map Grid.toRows)
private def box11156_8_gram11_run0 : Option (Grid 12) := box11156_8_gram11_run0Rows.map Grid.ofRows
private theorem box11156_8_gram11_run0_eq : (box11156_8_gram3_right.bind (run row11156Orientation.signs 3 0x324093644031)) = box11156_8_gram11_run0 := by decide +kernel

private theorem box11156_8_gram11_run : box11156_8_gram3_right.bind (run row11156Orientation.signs 3 0x324093644031) = box11156_8_gram11_run0 :=
  box11156_8_gram11_run0_eq

private def box11156_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram11_run0 0 0 3 6 (45132057361766) false).map Grid.toRows)
private def box11156_8_gram11_left : Option (Grid 12) := box11156_8_gram11_leftRows.map Grid.ofRows
private theorem box11156_8_gram11_left_eq : splitChild? row11156Orientation.signs box11156_8_gram11_run0 0 0 3 6 (45132057361766) false = box11156_8_gram11_left := by decide +kernel

private def box11156_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram11_run0 0 0 3 6 (45132057361766) true).map Grid.toRows)
private def box11156_8_gram11_right : Option (Grid 12) := box11156_8_gram11_rightRows.map Grid.ofRows
private theorem box11156_8_gram11_right_eq : splitChild? row11156Orientation.signs box11156_8_gram11_run0 0 0 3 6 (45132057361766) true = box11156_8_gram11_right := by decide +kernel

private def box11156_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram11_left.bind (run row11156Orientation.signs 3 0xb4a593645463))).map Grid.toRows)
private def box11156_8_gram12_run0 : Option (Grid 12) := box11156_8_gram12_run0Rows.map Grid.ofRows
private theorem box11156_8_gram12_run0_eq : (box11156_8_gram11_left.bind (run row11156Orientation.signs 3 0xb4a593645463)) = box11156_8_gram12_run0 := by decide +kernel

private theorem box11156_8_gram12_run : box11156_8_gram11_left.bind (run row11156Orientation.signs 3 0xb4a593645463) = box11156_8_gram12_run0 :=
  box11156_8_gram12_run0_eq

private def box11156_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram12_run0 0 0 3 4 (82568808061846) false).map Grid.toRows)
private def box11156_8_gram12_left : Option (Grid 12) := box11156_8_gram12_leftRows.map Grid.ofRows
private theorem box11156_8_gram12_left_eq : splitChild? row11156Orientation.signs box11156_8_gram12_run0 0 0 3 4 (82568808061846) false = box11156_8_gram12_left := by decide +kernel

private def box11156_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram12_run0 0 0 3 4 (82568808061846) true).map Grid.toRows)
private def box11156_8_gram12_right : Option (Grid 12) := box11156_8_gram12_rightRows.map Grid.ofRows
private theorem box11156_8_gram12_right_eq : splitChild? row11156Orientation.signs box11156_8_gram12_run0 0 0 3 4 (82568808061846) true = box11156_8_gram12_right := by decide +kernel

private def box11156_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram12_left.bind (run row11156Orientation.signs 22 0x50a4a0845483804353425042849054ba90a8b4a542639043b432324054ba93644263b432a041904140313240))).map Grid.toRows)
private def box11156_8_gram13_run0 : Option (Grid 12) := box11156_8_gram13_run0Rows.map Grid.ofRows
private theorem box11156_8_gram13_run0_eq : (box11156_8_gram12_left.bind (run row11156Orientation.signs 22 0x50a4a0845483804353425042849054ba90a8b4a542639043b432324054ba93644263b432a041904140313240)) = box11156_8_gram13_run0 := by decide +kernel

private theorem box11156_8_gram13_run : box11156_8_gram12_left.bind (run row11156Orientation.signs 22 0x50a4a0845483804353425042849054ba90a8b4a542639043b432324054ba93644263b432a041904140313240) = box11156_8_gram13_run0 :=
  box11156_8_gram13_run0_eq

def box11156_8_gram13 : Tree 12 := .close 22 0x50a4a0845483804353425042849054ba90a8b4a542639043b432324054ba93644263b432a041904140313240
private theorem box11156_8_gram13_checked : box11156_8_gram13.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box11156_8_gram13_run (by decide +kernel)

private def box11156_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram12_right.bind (run row11156Orientation.signs 9 0xa398a341a340a140a0989364904390414031))).map Grid.toRows)
private def box11156_8_gram14_run0 : Option (Grid 12) := box11156_8_gram14_run0Rows.map Grid.ofRows
private theorem box11156_8_gram14_run0_eq : (box11156_8_gram12_right.bind (run row11156Orientation.signs 9 0xa398a341a340a140a0989364904390414031)) = box11156_8_gram14_run0 := by decide +kernel

private theorem box11156_8_gram14_run : box11156_8_gram12_right.bind (run row11156Orientation.signs 9 0xa398a341a340a140a0989364904390414031) = box11156_8_gram14_run0 :=
  box11156_8_gram14_run0_eq

def box11156_8_gram14 : Tree 12 := .close 9 0xa398a341a340a140a0989364904390414031
private theorem box11156_8_gram14_checked : box11156_8_gram14.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box11156_8_gram14_run (by decide +kernel)

def box11156_8_gram12 : Tree 12 := .split 3 0xb4a593645463 3 4 (82568808061846) box11156_8_gram13 box11156_8_gram14
private theorem box11156_8_gram12_checked : box11156_8_gram12.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram11_left = true :=
  Tree.checkToFrom_split_eq box11156_8_gram12_run box11156_8_gram12_left_eq box11156_8_gram12_right_eq box11156_8_gram13_checked box11156_8_gram14_checked

private def box11156_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram11_right.bind (run row11156Orientation.signs 5 0x92439362924393626031))).map Grid.toRows)
private def box11156_8_gram15_run0 : Option (Grid 12) := box11156_8_gram15_run0Rows.map Grid.ofRows
private theorem box11156_8_gram15_run0_eq : (box11156_8_gram11_right.bind (run row11156Orientation.signs 5 0x92439362924393626031)) = box11156_8_gram15_run0 := by decide +kernel

private theorem box11156_8_gram15_run : box11156_8_gram11_right.bind (run row11156Orientation.signs 5 0x92439362924393626031) = box11156_8_gram15_run0 :=
  box11156_8_gram15_run0_eq

private def box11156_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram15_run0 0 0 3 4 (82568808061846) false).map Grid.toRows)
private def box11156_8_gram15_left : Option (Grid 12) := box11156_8_gram15_leftRows.map Grid.ofRows
private theorem box11156_8_gram15_left_eq : splitChild? row11156Orientation.signs box11156_8_gram15_run0 0 0 3 4 (82568808061846) false = box11156_8_gram15_left := by decide +kernel

private def box11156_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram15_run0 0 0 3 4 (82568808061846) true).map Grid.toRows)
private def box11156_8_gram15_right : Option (Grid 12) := box11156_8_gram15_rightRows.map Grid.ofRows
private theorem box11156_8_gram15_right_eq : splitChild? row11156Orientation.signs box11156_8_gram15_run0 0 0 3 4 (82568808061846) true = box11156_8_gram15_right := by decide +kernel

private def box11156_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram15_left.bind (run row11156Orientation.signs 11 0x946393a8a341a340a140a098904390629364a0414031))).map Grid.toRows)
private def box11156_8_gram16_run0 : Option (Grid 12) := box11156_8_gram16_run0Rows.map Grid.ofRows
private theorem box11156_8_gram16_run0_eq : (box11156_8_gram15_left.bind (run row11156Orientation.signs 11 0x946393a8a341a340a140a098904390629364a0414031)) = box11156_8_gram16_run0 := by decide +kernel

private theorem box11156_8_gram16_run : box11156_8_gram15_left.bind (run row11156Orientation.signs 11 0x946393a8a341a340a140a098904390629364a0414031) = box11156_8_gram16_run0 :=
  box11156_8_gram16_run0_eq

def box11156_8_gram16 : Tree 12 := .close 11 0x946393a8a341a340a140a098904390629364a0414031
private theorem box11156_8_gram16_checked : box11156_8_gram16.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box11156_8_gram16_run (by decide +kernel)

private def box11156_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram15_right.bind (run row11156Orientation.signs 27 0xa983a9439362a341324093a892644263a132a3413240a1402130a398a0989364a2545463426390439062a3426032a041904140313240))).map Grid.toRows)
private def box11156_8_gram17_run0 : Option (Grid 12) := box11156_8_gram17_run0Rows.map Grid.ofRows
private theorem box11156_8_gram17_run0_eq : (box11156_8_gram15_right.bind (run row11156Orientation.signs 27 0xa983a9439362a341324093a892644263a132a3413240a1402130a398a0989364a2545463426390439062a3426032a041904140313240)) = box11156_8_gram17_run0 := by decide +kernel

private theorem box11156_8_gram17_run : box11156_8_gram15_right.bind (run row11156Orientation.signs 27 0xa983a9439362a341324093a892644263a132a3413240a1402130a398a0989364a2545463426390439062a3426032a041904140313240) = box11156_8_gram17_run0 :=
  box11156_8_gram17_run0_eq

def box11156_8_gram17 : Tree 12 := .close 27 0xa983a9439362a341324093a892644263a132a3413240a1402130a398a0989364a2545463426390439062a3426032a041904140313240
private theorem box11156_8_gram17_checked : box11156_8_gram17.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram15_right = true :=
  Tree.checkToFrom_close_eq box11156_8_gram17_run (by decide +kernel)

def box11156_8_gram15 : Tree 12 := .split 5 0x92439362924393626031 3 4 (82568808061846) box11156_8_gram16 box11156_8_gram17
private theorem box11156_8_gram15_checked : box11156_8_gram15.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram11_right = true :=
  Tree.checkToFrom_split_eq box11156_8_gram15_run box11156_8_gram15_left_eq box11156_8_gram15_right_eq box11156_8_gram16_checked box11156_8_gram17_checked

def box11156_8_gram11 : Tree 12 := .split 3 0x324093644031 3 6 (45132057361766) box11156_8_gram12 box11156_8_gram15
private theorem box11156_8_gram11_checked : box11156_8_gram11.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box11156_8_gram11_run box11156_8_gram11_left_eq box11156_8_gram11_right_eq box11156_8_gram12_checked box11156_8_gram15_checked

def box11156_8_gram3 : Tree 12 := .split 0 0x0 3 4 (62456216840595) box11156_8_gram4 box11156_8_gram11
private theorem box11156_8_gram3_checked : box11156_8_gram3.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box11156_8_gram3_run box11156_8_gram3_left_eq box11156_8_gram3_right_eq box11156_8_gram4_checked box11156_8_gram11_checked

private theorem box11156_8_gram18_run : box11156_8_gram2_right.bind (run row11156Orientation.signs 0 0x0) = box11156_8_gram2_right :=
  run_from_zero row11156Orientation.signs 0 box11156_8_gram2_right

private def box11156_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram2_right 0 0 3 4 (62456216840595) false).map Grid.toRows)
private def box11156_8_gram18_left : Option (Grid 12) := box11156_8_gram18_leftRows.map Grid.ofRows
private theorem box11156_8_gram18_left_eq : splitChild? row11156Orientation.signs box11156_8_gram2_right 0 0 3 4 (62456216840595) false = box11156_8_gram18_left := by decide +kernel

private def box11156_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram2_right 0 0 3 4 (62456216840595) true).map Grid.toRows)
private def box11156_8_gram18_right : Option (Grid 12) := box11156_8_gram18_rightRows.map Grid.ofRows
private theorem box11156_8_gram18_right_eq : splitChild? row11156Orientation.signs box11156_8_gram2_right 0 0 3 4 (62456216840595) true = box11156_8_gram18_right := by decide +kernel

private theorem box11156_8_gram19_run : box11156_8_gram18_left.bind (run row11156Orientation.signs 0 0x0) = box11156_8_gram18_left :=
  run_from_zero row11156Orientation.signs 0 box11156_8_gram18_left

private def box11156_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram18_left 0 0 3 6 (90934103289116) false).map Grid.toRows)
private def box11156_8_gram19_left : Option (Grid 12) := box11156_8_gram19_leftRows.map Grid.ofRows
private theorem box11156_8_gram19_left_eq : splitChild? row11156Orientation.signs box11156_8_gram18_left 0 0 3 6 (90934103289116) false = box11156_8_gram19_left := by decide +kernel

private def box11156_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram18_left 0 0 3 6 (90934103289116) true).map Grid.toRows)
private def box11156_8_gram19_right : Option (Grid 12) := box11156_8_gram19_rightRows.map Grid.ofRows
private theorem box11156_8_gram19_right_eq : splitChild? row11156Orientation.signs box11156_8_gram18_left 0 0 3 6 (90934103289116) true = box11156_8_gram19_right := by decide +kernel

private theorem box11156_8_gram20_run : box11156_8_gram19_left.bind (run row11156Orientation.signs 0 0x0) = box11156_8_gram19_left :=
  run_from_zero row11156Orientation.signs 0 box11156_8_gram19_left

private def box11156_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram19_left 0 0 3 4 (42343625619343) false).map Grid.toRows)
private def box11156_8_gram20_left : Option (Grid 12) := box11156_8_gram20_leftRows.map Grid.ofRows
private theorem box11156_8_gram20_left_eq : splitChild? row11156Orientation.signs box11156_8_gram19_left 0 0 3 4 (42343625619343) false = box11156_8_gram20_left := by decide +kernel

private def box11156_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram19_left 0 0 3 4 (42343625619343) true).map Grid.toRows)
private def box11156_8_gram20_right : Option (Grid 12) := box11156_8_gram20_rightRows.map Grid.ofRows
private theorem box11156_8_gram20_right_eq : splitChild? row11156Orientation.signs box11156_8_gram19_left 0 0 3 4 (42343625619343) true = box11156_8_gram20_right := by decide +kernel

private def box11156_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram20_left.bind (run row11156Orientation.signs 9 0xa09861949143904332409364a34190414031))).map Grid.toRows)
private def box11156_8_gram21_run0 : Option (Grid 12) := box11156_8_gram21_run0Rows.map Grid.ofRows
private theorem box11156_8_gram21_run0_eq : (box11156_8_gram20_left.bind (run row11156Orientation.signs 9 0xa09861949143904332409364a34190414031)) = box11156_8_gram21_run0 := by decide +kernel

private theorem box11156_8_gram21_run : box11156_8_gram20_left.bind (run row11156Orientation.signs 9 0xa09861949143904332409364a34190414031) = box11156_8_gram21_run0 :=
  box11156_8_gram21_run0_eq

private def box11156_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram21_run0 0 0 3 6 (79483591807278) false).map Grid.toRows)
private def box11156_8_gram21_left : Option (Grid 12) := box11156_8_gram21_leftRows.map Grid.ofRows
private theorem box11156_8_gram21_left_eq : splitChild? row11156Orientation.signs box11156_8_gram21_run0 0 0 3 6 (79483591807278) false = box11156_8_gram21_left := by decide +kernel

private def box11156_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram21_run0 0 0 3 6 (79483591807278) true).map Grid.toRows)
private def box11156_8_gram21_right : Option (Grid 12) := box11156_8_gram21_rightRows.map Grid.ofRows
private theorem box11156_8_gram21_right_eq : splitChild? row11156Orientation.signs box11156_8_gram21_run0 0 0 3 6 (79483591807278) true = box11156_8_gram21_right := by decide +kernel

private def box11156_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram21_left.bind (run row11156Orientation.signs 32 0x312032b621b6b1a6b2a5b3a4a254b183b873b6738763b342b632b432324054ba86a987a6b4a681a6b4a5b2a542a5b6a4b3a4a254a763a263a1638163a643a36154ba86a9b4a64263a163a643a398b673a3406194a084a674849374639143b34232607430b4a593645463706360436031))).map Grid.toRows)
private def box11156_8_gram22_run0 : Option (Grid 12) := box11156_8_gram22_run0Rows.map Grid.ofRows
private theorem box11156_8_gram22_run0_eq : (box11156_8_gram21_left.bind (run row11156Orientation.signs 32 0x312032b621b6b1a6b2a5b3a4a254b183b873b6738763b342b632b432324054ba86a987a6b4a681a6b4a5b2a542a5b6a4b3a4a254a763a263a1638163a643a36154ba86a9b4a64263a163a643a398b673a3406194a084a674849374639143b34232607430b4a593645463706360436031)) = box11156_8_gram22_run0 := by decide +kernel

private def box11156_8_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram22_run0.bind (run row11156Orientation.signs 24 0x312032b621b6b1a6b2a5b3a4a254b183b873b6738763b342b632b432324054ba86a987a6b4a681a6b4a5b2a542a5b6a4))).map Grid.toRows)
private def box11156_8_gram22_run32 : Option (Grid 12) := box11156_8_gram22_run32Rows.map Grid.ofRows
private theorem box11156_8_gram22_run32_eq : (box11156_8_gram22_run0.bind (run row11156Orientation.signs 24 0x312032b621b6b1a6b2a5b3a4a254b183b873b6738763b342b632b432324054ba86a987a6b4a681a6b4a5b2a542a5b6a4)) = box11156_8_gram22_run32 := by decide +kernel

private theorem box11156_8_gram22_run : box11156_8_gram21_left.bind (run row11156Orientation.signs 56 0x312032b621b6b1a6b2a5b3a4a254b183b873b6738763b342b632b432324054ba86a987a6b4a681a6b4a5b2a542a5b6a4b3a4a254a763a263a1638163a643a36154ba86a9b4a64263a163a643a398b673a3406194a084a674849374639143b34232607430b4a593645463706360436031) = box11156_8_gram22_run32 :=
  run_from_eq row11156Orientation.signs 32 24 0x312032b621b6b1a6b2a5b3a4a254b183b873b6738763b342b632b432324054ba86a987a6b4a681a6b4a5b2a542a5b6a4b3a4a254a763a263a1638163a643a36154ba86a9b4a64263a163a643a398b673a3406194a084a674849374639143b34232607430b4a593645463706360436031 box11156_8_gram22_run0_eq (box11156_8_gram22_run32_eq)

def box11156_8_gram22 : Tree 12 := .close 56 0x312032b621b6b1a6b2a5b3a4a254b183b873b6738763b342b632b432324054ba86a987a6b4a681a6b4a5b2a542a5b6a4b3a4a254a763a263a1638163a643a36154ba86a9b4a64263a163a643a398b673a3406194a084a674849374639143b34232607430b4a593645463706360436031
private theorem box11156_8_gram22_checked : box11156_8_gram22.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram21_left = true :=
  Tree.checkToFrom_close_eq box11156_8_gram22_run (by decide +kernel)

private def box11156_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram21_right.bind (run row11156Orientation.signs 32 0x65ba54bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673a643a243b342a36154ba86a9b4a6b4a5b2a5a254b673b34254bab4a6b4a5b673b34254bab4a6b4a5a163a643a36154bab6a7b4a6a763a643a243a361a163a643a143a398a3406194a084a6748493b67374639143b3427430b4a593645463706360436031))).map Grid.toRows)
private def box11156_8_gram23_run0 : Option (Grid 12) := box11156_8_gram23_run0Rows.map Grid.ofRows
private theorem box11156_8_gram23_run0_eq : (box11156_8_gram21_right.bind (run row11156Orientation.signs 32 0x65ba54bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673a643a243b342a36154ba86a9b4a6b4a5b2a5a254b673b34254bab4a6b4a5b673b34254bab4a6b4a5a163a643a36154bab6a7b4a6a763a643a243a361a163a643a143a398a3406194a084a6748493b67374639143b3427430b4a593645463706360436031)) = box11156_8_gram23_run0 := by decide +kernel

private def box11156_8_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram23_run0.bind (run row11156Orientation.signs 32 0x65ba54bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673a643a243b342a36154ba86a9b4a6b4a5b2a5a254b673b34254bab4a6b4a5b673b34254ba))).map Grid.toRows)
private def box11156_8_gram23_run32 : Option (Grid 12) := box11156_8_gram23_run32Rows.map Grid.ofRows
private theorem box11156_8_gram23_run32_eq : (box11156_8_gram23_run0.bind (run row11156Orientation.signs 32 0x65ba54bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673a643a243b342a36154ba86a9b4a6b4a5b2a5a254b673b34254bab4a6b4a5b673b34254ba)) = box11156_8_gram23_run32 := by decide +kernel

private def box11156_8_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram23_run32.bind (run row11156Orientation.signs 14 0x65ba54bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673))).map Grid.toRows)
private def box11156_8_gram23_run64 : Option (Grid 12) := box11156_8_gram23_run64Rows.map Grid.ofRows
private theorem box11156_8_gram23_run64_eq : (box11156_8_gram23_run32.bind (run row11156Orientation.signs 14 0x65ba54bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673)) = box11156_8_gram23_run64 := by decide +kernel

private theorem box11156_8_gram23_run : box11156_8_gram21_right.bind (run row11156Orientation.signs 78 0x65ba54bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673a643a243b342a36154ba86a9b4a6b4a5b2a5a254b673b34254bab4a6b4a5b673b34254bab4a6b4a5a163a643a36154bab6a7b4a6a763a643a243a361a163a643a143a398a3406194a084a6748493b67374639143b3427430b4a593645463706360436031) = box11156_8_gram23_run64 :=
  run_from_eq row11156Orientation.signs 32 46 0x65ba54bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673a643a243b342a36154ba86a9b4a6b4a5b2a5a254b673b34254bab4a6b4a5b673b34254bab4a6b4a5a163a643a36154bab6a7b4a6a763a643a243a361a163a643a143a398a3406194a084a6748493b67374639143b3427430b4a593645463706360436031 box11156_8_gram23_run0_eq (run_from_eq row11156Orientation.signs 32 14 0x65ba54bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673a643a243b342a36154ba86a9b4a6b4a5b2a5a254b673b34254bab4a6b4a5b673b34254ba box11156_8_gram23_run32_eq (box11156_8_gram23_run64_eq))

private def box11156_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram23_run64 0 0 3 4 (32287330008717) false).map Grid.toRows)
private def box11156_8_gram23_left : Option (Grid 12) := box11156_8_gram23_leftRows.map Grid.ofRows
private theorem box11156_8_gram23_left_eq : splitChild? row11156Orientation.signs box11156_8_gram23_run64 0 0 3 4 (32287330008717) false = box11156_8_gram23_left := by decide +kernel

private def box11156_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram23_run64 0 0 3 4 (32287330008717) true).map Grid.toRows)
private def box11156_8_gram23_right : Option (Grid 12) := box11156_8_gram23_rightRows.map Grid.ofRows
private theorem box11156_8_gram23_right_eq : splitChild? row11156Orientation.signs box11156_8_gram23_run64 0 0 3 4 (32287330008717) true = box11156_8_gram23_right := by decide +kernel

private def box11156_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram23_left.bind (run row11156Orientation.signs 32 0x80b7b08550a4b873876370638643a0438043b06250626052b3426031326065ba54ba86a9a398b4a6b4a5b2a5b0a5b3a450a487649364b6738463a643a2436143a04360435062b3424031))).map Grid.toRows)
private def box11156_8_gram24_run0 : Option (Grid 12) := box11156_8_gram24_run0Rows.map Grid.ofRows
private theorem box11156_8_gram24_run0_eq : (box11156_8_gram23_left.bind (run row11156Orientation.signs 32 0x80b7b08550a4b873876370638643a0438043b06250626052b3426031326065ba54ba86a9a398b4a6b4a5b2a5b0a5b3a450a487649364b6738463a643a2436143a04360435062b3424031)) = box11156_8_gram24_run0 := by decide +kernel

private def box11156_8_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram24_run0.bind (run row11156Orientation.signs 5 0x80b7b08550a4b8738763))).map Grid.toRows)
private def box11156_8_gram24_run32 : Option (Grid 12) := box11156_8_gram24_run32Rows.map Grid.ofRows
private theorem box11156_8_gram24_run32_eq : (box11156_8_gram24_run0.bind (run row11156Orientation.signs 5 0x80b7b08550a4b8738763)) = box11156_8_gram24_run32 := by decide +kernel

private theorem box11156_8_gram24_run : box11156_8_gram23_left.bind (run row11156Orientation.signs 37 0x80b7b08550a4b873876370638643a0438043b06250626052b3426031326065ba54ba86a9a398b4a6b4a5b2a5b0a5b3a450a487649364b6738463a643a2436143a04360435062b3424031) = box11156_8_gram24_run32 :=
  run_from_eq row11156Orientation.signs 32 5 0x80b7b08550a4b873876370638643a0438043b06250626052b3426031326065ba54ba86a9a398b4a6b4a5b2a5b0a5b3a450a487649364b6738463a643a2436143a04360435062b3424031 box11156_8_gram24_run0_eq (box11156_8_gram24_run32_eq)

def box11156_8_gram24 : Tree 12 := .close 37 0x80b7b08550a4b873876370638643a0438043b06250626052b3426031326065ba54ba86a9a398b4a6b4a5b2a5b0a5b3a450a487649364b6738463a643a2436143a04360435062b3424031
private theorem box11156_8_gram24_checked : box11156_8_gram24.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram23_left = true :=
  Tree.checkToFrom_close_eq box11156_8_gram24_run (by decide +kernel)

private def box11156_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram23_right.bind (run row11156Orientation.signs 12 0x605265ba50a4b673a643a04360435062b342a34140313240))).map Grid.toRows)
private def box11156_8_gram25_run0 : Option (Grid 12) := box11156_8_gram25_run0Rows.map Grid.ofRows
private theorem box11156_8_gram25_run0_eq : (box11156_8_gram23_right.bind (run row11156Orientation.signs 12 0x605265ba50a4b673a643a04360435062b342a34140313240)) = box11156_8_gram25_run0 := by decide +kernel

private theorem box11156_8_gram25_run : box11156_8_gram23_right.bind (run row11156Orientation.signs 12 0x605265ba50a4b673a643a04360435062b342a34140313240) = box11156_8_gram25_run0 :=
  box11156_8_gram25_run0_eq

def box11156_8_gram25 : Tree 12 := .close 12 0x605265ba50a4b673a643a04360435062b342a34140313240
private theorem box11156_8_gram25_checked : box11156_8_gram25.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram23_right = true :=
  Tree.checkToFrom_close_eq box11156_8_gram25_run (by decide +kernel)

def box11156_8_gram23 : Tree 12 := .split 78 0x65ba54bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673a643a243b342a36154ba86a9b4a6b4a5b2a5a254b673b34254bab4a6b4a5b673b34254bab4a6b4a5a163a643a36154bab6a7b4a6a763a643a243a361a163a643a143a398a3406194a084a6748493b67374639143b3427430b4a593645463706360436031 3 4 (32287330008717) box11156_8_gram24 box11156_8_gram25
private theorem box11156_8_gram23_checked : box11156_8_gram23.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram21_right = true :=
  Tree.checkToFrom_split_eq box11156_8_gram23_run box11156_8_gram23_left_eq box11156_8_gram23_right_eq box11156_8_gram24_checked box11156_8_gram25_checked

def box11156_8_gram21 : Tree 12 := .split 9 0xa09861949143904332409364a34190414031 3 6 (79483591807278) box11156_8_gram22 box11156_8_gram23
private theorem box11156_8_gram21_checked : box11156_8_gram21.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram20_left = true :=
  Tree.checkToFrom_split_eq box11156_8_gram21_run box11156_8_gram21_left_eq box11156_8_gram21_right_eq box11156_8_gram22_checked box11156_8_gram23_checked

private def box11156_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram20_right.bind (run row11156Orientation.signs 15 0xb273b372b342b376b4a5b673b63254ba7263b342b4323240b4a554634031))).map Grid.toRows)
private def box11156_8_gram26_run0 : Option (Grid 12) := box11156_8_gram26_run0Rows.map Grid.ofRows
private theorem box11156_8_gram26_run0_eq : (box11156_8_gram20_right.bind (run row11156Orientation.signs 15 0xb273b372b342b376b4a5b673b63254ba7263b342b4323240b4a554634031)) = box11156_8_gram26_run0 := by decide +kernel

private theorem box11156_8_gram26_run : box11156_8_gram20_right.bind (run row11156Orientation.signs 15 0xb273b372b342b376b4a5b673b63254ba7263b342b4323240b4a554634031) = box11156_8_gram26_run0 :=
  box11156_8_gram26_run0_eq

def box11156_8_gram26 : Tree 12 := .close 15 0xb273b372b342b376b4a5b673b63254ba7263b342b4323240b4a554634031
private theorem box11156_8_gram26_checked : box11156_8_gram26.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram20_right = true :=
  Tree.checkToFrom_close_eq box11156_8_gram26_run (by decide +kernel)

def box11156_8_gram20 : Tree 12 := .split 0 0x0 3 4 (42343625619343) box11156_8_gram21 box11156_8_gram26
private theorem box11156_8_gram20_checked : box11156_8_gram20.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram19_left = true :=
  Tree.checkToFrom_split_eq box11156_8_gram20_run box11156_8_gram20_left_eq box11156_8_gram20_right_eq box11156_8_gram21_checked box11156_8_gram26_checked

private theorem box11156_8_gram27_run : box11156_8_gram19_right.bind (run row11156Orientation.signs 0 0x0) = box11156_8_gram19_right :=
  run_from_zero row11156Orientation.signs 0 box11156_8_gram19_right

private def box11156_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram19_right 0 0 3 4 (42343625619343) false).map Grid.toRows)
private def box11156_8_gram27_left : Option (Grid 12) := box11156_8_gram27_leftRows.map Grid.ofRows
private theorem box11156_8_gram27_left_eq : splitChild? row11156Orientation.signs box11156_8_gram19_right 0 0 3 4 (42343625619343) false = box11156_8_gram27_left := by decide +kernel

private def box11156_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram19_right 0 0 3 4 (42343625619343) true).map Grid.toRows)
private def box11156_8_gram27_right : Option (Grid 12) := box11156_8_gram27_rightRows.map Grid.ofRows
private theorem box11156_8_gram27_right_eq : splitChild? row11156Orientation.signs box11156_8_gram19_right 0 0 3 4 (42343625619343) true = box11156_8_gram27_right := by decide +kernel

private def box11156_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram27_left.bind (run row11156Orientation.signs 3 0x324090414031))).map Grid.toRows)
private def box11156_8_gram28_run0 : Option (Grid 12) := box11156_8_gram28_run0Rows.map Grid.ofRows
private theorem box11156_8_gram28_run0_eq : (box11156_8_gram27_left.bind (run row11156Orientation.signs 3 0x324090414031)) = box11156_8_gram28_run0 := by decide +kernel

private theorem box11156_8_gram28_run : box11156_8_gram27_left.bind (run row11156Orientation.signs 3 0x324090414031) = box11156_8_gram28_run0 :=
  box11156_8_gram28_run0_eq

private def box11156_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram28_run0 0 0 3 6 (102384614770953) false).map Grid.toRows)
private def box11156_8_gram28_left : Option (Grid 12) := box11156_8_gram28_leftRows.map Grid.ofRows
private theorem box11156_8_gram28_left_eq : splitChild? row11156Orientation.signs box11156_8_gram28_run0 0 0 3 6 (102384614770953) false = box11156_8_gram28_left := by decide +kernel

private def box11156_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram28_run0 0 0 3 6 (102384614770953) true).map Grid.toRows)
private def box11156_8_gram28_right : Option (Grid 12) := box11156_8_gram28_rightRows.map Grid.ofRows
private theorem box11156_8_gram28_right_eq : splitChild? row11156Orientation.signs box11156_8_gram28_run0 0 0 3 6 (102384614770953) true = box11156_8_gram28_right := by decide +kernel

private def box11156_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram28_left.bind (run row11156Orientation.signs 9 0xa084a098849390437432b4a5936454637263))).map Grid.toRows)
private def box11156_8_gram29_run0 : Option (Grid 12) := box11156_8_gram29_run0Rows.map Grid.ofRows
private theorem box11156_8_gram29_run0_eq : (box11156_8_gram28_left.bind (run row11156Orientation.signs 9 0xa084a098849390437432b4a5936454637263)) = box11156_8_gram29_run0 := by decide +kernel

private theorem box11156_8_gram29_run : box11156_8_gram28_left.bind (run row11156Orientation.signs 9 0xa084a098849390437432b4a5936454637263) = box11156_8_gram29_run0 :=
  box11156_8_gram29_run0_eq

private def box11156_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram29_run0 0 0 3 4 (32287330008717) false).map Grid.toRows)
private def box11156_8_gram29_left : Option (Grid 12) := box11156_8_gram29_leftRows.map Grid.ofRows
private theorem box11156_8_gram29_left_eq : splitChild? row11156Orientation.signs box11156_8_gram29_run0 0 0 3 4 (32287330008717) false = box11156_8_gram29_left := by decide +kernel

private def box11156_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram29_run0 0 0 3 4 (32287330008717) true).map Grid.toRows)
private def box11156_8_gram29_right : Option (Grid 12) := box11156_8_gram29_rightRows.map Grid.ofRows
private theorem box11156_8_gram29_right_eq : splitChild? row11156Orientation.signs box11156_8_gram29_run0 0 0 3 4 (32287330008717) true = box11156_8_gram29_right := by decide +kernel

private def box11156_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram29_left.bind (run row11156Orientation.signs 32 0x87b0b097b085b873706360b2b3625062b98065bab2a5b685a254b873b673b0737063654360b2b062b342534054bab9a6b4a6b4a5b2a5b0a5b3a450a4a254b673b07387635062b34265ba54bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5b3a4a254b673a643a243b34254bab4a6b4a5b2a5a254b673b342a36154bab4a6b4a5b2a5b3a48764a164a254a643a243a36154ba86a9b4a6a1637063a643a043804390316031a3986194a1648493b67391439043b342a3403240a674a764936474636043a3414031))).map Grid.toRows)
private def box11156_8_gram30_run0 : Option (Grid 12) := box11156_8_gram30_run0Rows.map Grid.ofRows
private theorem box11156_8_gram30_run0_eq : (box11156_8_gram29_left.bind (run row11156Orientation.signs 32 0x87b0b097b085b873706360b2b3625062b98065bab2a5b685a254b873b673b0737063654360b2b062b342534054bab9a6b4a6b4a5b2a5b0a5b3a450a4a254b673b07387635062b34265ba54bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5b3a4a254b673a643a243b34254bab4a6b4a5b2a5a254b673b342a36154bab4a6b4a5b2a5b3a48764a164a254a643a243a36154ba86a9b4a6a1637063a643a043804390316031a3986194a1648493b67391439043b342a3403240a674a764936474636043a3414031)) = box11156_8_gram30_run0 := by decide +kernel

private def box11156_8_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram30_run0.bind (run row11156Orientation.signs 32 0x87b0b097b085b873706360b2b3625062b98065bab2a5b685a254b873b673b0737063654360b2b062b342534054bab9a6b4a6b4a5b2a5b0a5b3a450a4a254b673b07387635062b34265ba54bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5b3a4a254b673a643a243b34254bab4a6b4a5b2a5a254b673b342a36154bab4a6b4a5b2a5b3a48764))).map Grid.toRows)
private def box11156_8_gram30_run32 : Option (Grid 12) := box11156_8_gram30_run32Rows.map Grid.ofRows
private theorem box11156_8_gram30_run32_eq : (box11156_8_gram30_run0.bind (run row11156Orientation.signs 32 0x87b0b097b085b873706360b2b3625062b98065bab2a5b685a254b873b673b0737063654360b2b062b342534054bab9a6b4a6b4a5b2a5b0a5b3a450a4a254b673b07387635062b34265ba54bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5b3a4a254b673a643a243b34254bab4a6b4a5b2a5a254b673b342a36154bab4a6b4a5b2a5b3a48764)) = box11156_8_gram30_run32 := by decide +kernel

private def box11156_8_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram30_run32.bind (run row11156Orientation.signs 32 0x87b0b097b085b873706360b2b3625062b98065bab2a5b685a254b873b673b0737063654360b2b062b342534054bab9a6b4a6b4a5b2a5b0a5b3a450a4a254b673b07387635062b342))).map Grid.toRows)
private def box11156_8_gram30_run64 : Option (Grid 12) := box11156_8_gram30_run64Rows.map Grid.ofRows
private theorem box11156_8_gram30_run64_eq : (box11156_8_gram30_run32.bind (run row11156Orientation.signs 32 0x87b0b097b085b873706360b2b3625062b98065bab2a5b685a254b873b673b0737063654360b2b062b342534054bab9a6b4a6b4a5b2a5b0a5b3a450a4a254b673b07387635062b342)) = box11156_8_gram30_run64 := by decide +kernel

private def box11156_8_gram30_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram30_run64.bind (run row11156Orientation.signs 4 0x87b0b097b085b873))).map Grid.toRows)
private def box11156_8_gram30_run96 : Option (Grid 12) := box11156_8_gram30_run96Rows.map Grid.ofRows
private theorem box11156_8_gram30_run96_eq : (box11156_8_gram30_run64.bind (run row11156Orientation.signs 4 0x87b0b097b085b873)) = box11156_8_gram30_run96 := by decide +kernel

private theorem box11156_8_gram30_run : box11156_8_gram29_left.bind (run row11156Orientation.signs 100 0x87b0b097b085b873706360b2b3625062b98065bab2a5b685a254b873b673b0737063654360b2b062b342534054bab9a6b4a6b4a5b2a5b0a5b3a450a4a254b673b07387635062b34265ba54bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5b3a4a254b673a643a243b34254bab4a6b4a5b2a5a254b673b342a36154bab4a6b4a5b2a5b3a48764a164a254a643a243a36154ba86a9b4a6a1637063a643a043804390316031a3986194a1648493b67391439043b342a3403240a674a764936474636043a3414031) = box11156_8_gram30_run96 :=
  run_from_eq row11156Orientation.signs 32 68 0x87b0b097b085b873706360b2b3625062b98065bab2a5b685a254b873b673b0737063654360b2b062b342534054bab9a6b4a6b4a5b2a5b0a5b3a450a4a254b673b07387635062b34265ba54bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5b3a4a254b673a643a243b34254bab4a6b4a5b2a5a254b673b342a36154bab4a6b4a5b2a5b3a48764a164a254a643a243a36154ba86a9b4a6a1637063a643a043804390316031a3986194a1648493b67391439043b342a3403240a674a764936474636043a3414031 box11156_8_gram30_run0_eq (run_from_eq row11156Orientation.signs 32 36 0x87b0b097b085b873706360b2b3625062b98065bab2a5b685a254b873b673b0737063654360b2b062b342534054bab9a6b4a6b4a5b2a5b0a5b3a450a4a254b673b07387635062b34265ba54bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5b3a4a254b673a643a243b34254bab4a6b4a5b2a5a254b673b342a36154bab4a6b4a5b2a5b3a48764 box11156_8_gram30_run32_eq (run_from_eq row11156Orientation.signs 32 4 0x87b0b097b085b873706360b2b3625062b98065bab2a5b685a254b873b673b0737063654360b2b062b342534054bab9a6b4a6b4a5b2a5b0a5b3a450a4a254b673b07387635062b342 box11156_8_gram30_run64_eq (box11156_8_gram30_run96_eq)))

def box11156_8_gram30 : Tree 12 := .close 100 0x87b0b097b085b873706360b2b3625062b98065bab2a5b685a254b873b673b0737063654360b2b062b342534054bab9a6b4a6b4a5b2a5b0a5b3a450a4a254b673b07387635062b34265ba54bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5b3a4a254b673a643a243b34254bab4a6b4a5b2a5a254b673b342a36154bab4a6b4a5b2a5b3a48764a164a254a643a243a36154ba86a9b4a6a1637063a643a043804390316031a3986194a1648493b67391439043b342a3403240a674a764936474636043a3414031
private theorem box11156_8_gram30_checked : box11156_8_gram30.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram29_left = true :=
  Tree.checkToFrom_close_eq box11156_8_gram30_run (by decide +kernel)

private def box11156_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram29_right.bind (run row11156Orientation.signs 13 0x20a6a2b5b2737263a243b3423240a398b4a5936454634031a340))).map Grid.toRows)
private def box11156_8_gram31_run0 : Option (Grid 12) := box11156_8_gram31_run0Rows.map Grid.ofRows
private theorem box11156_8_gram31_run0_eq : (box11156_8_gram29_right.bind (run row11156Orientation.signs 13 0x20a6a2b5b2737263a243b3423240a398b4a5936454634031a340)) = box11156_8_gram31_run0 := by decide +kernel

private theorem box11156_8_gram31_run : box11156_8_gram29_right.bind (run row11156Orientation.signs 13 0x20a6a2b5b2737263a243b3423240a398b4a5936454634031a340) = box11156_8_gram31_run0 :=
  box11156_8_gram31_run0_eq

def box11156_8_gram31 : Tree 12 := .close 13 0x20a6a2b5b2737263a243b3423240a398b4a5936454634031a340
private theorem box11156_8_gram31_checked : box11156_8_gram31.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram29_right = true :=
  Tree.checkToFrom_close_eq box11156_8_gram31_run (by decide +kernel)

def box11156_8_gram29 : Tree 12 := .split 9 0xa084a098849390437432b4a5936454637263 3 4 (32287330008717) box11156_8_gram30 box11156_8_gram31
private theorem box11156_8_gram29_checked : box11156_8_gram29.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram28_left = true :=
  Tree.checkToFrom_split_eq box11156_8_gram29_run box11156_8_gram29_left_eq box11156_8_gram29_right_eq box11156_8_gram30_checked box11156_8_gram31_checked

private def box11156_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram28_right.bind (run row11156Orientation.signs 5 0x7432b4a5936454637263))).map Grid.toRows)
private def box11156_8_gram32_run0 : Option (Grid 12) := box11156_8_gram32_run0Rows.map Grid.ofRows
private theorem box11156_8_gram32_run0_eq : (box11156_8_gram28_right.bind (run row11156Orientation.signs 5 0x7432b4a5936454637263)) = box11156_8_gram32_run0 := by decide +kernel

private theorem box11156_8_gram32_run : box11156_8_gram28_right.bind (run row11156Orientation.signs 5 0x7432b4a5936454637263) = box11156_8_gram32_run0 :=
  box11156_8_gram32_run0_eq

private def box11156_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram32_run0 0 0 3 4 (32287330008717) false).map Grid.toRows)
private def box11156_8_gram32_left : Option (Grid 12) := box11156_8_gram32_leftRows.map Grid.ofRows
private theorem box11156_8_gram32_left_eq : splitChild? row11156Orientation.signs box11156_8_gram32_run0 0 0 3 4 (32287330008717) false = box11156_8_gram32_left := by decide +kernel

private def box11156_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram32_run0 0 0 3 4 (32287330008717) true).map Grid.toRows)
private def box11156_8_gram32_right : Option (Grid 12) := box11156_8_gram32_rightRows.map Grid.ofRows
private theorem box11156_8_gram32_right_eq : splitChild? row11156Orientation.signs box11156_8_gram32_run0 0 0 3 4 (32287330008717) true = box11156_8_gram32_right := by decide +kernel

private def box11156_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram32_left.bind (run row11156Orientation.signs 16 0xa6438143a398a36484939043b3423240a674a7649364746386436543a3414031))).map Grid.toRows)
private def box11156_8_gram33_run0 : Option (Grid 12) := box11156_8_gram33_run0Rows.map Grid.ofRows
private theorem box11156_8_gram33_run0_eq : (box11156_8_gram32_left.bind (run row11156Orientation.signs 16 0xa6438143a398a36484939043b3423240a674a7649364746386436543a3414031)) = box11156_8_gram33_run0 := by decide +kernel

private theorem box11156_8_gram33_run : box11156_8_gram32_left.bind (run row11156Orientation.signs 16 0xa6438143a398a36484939043b3423240a674a7649364746386436543a3414031) = box11156_8_gram33_run0 :=
  box11156_8_gram33_run0_eq

private def box11156_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram33_run0 0 0 3 6 (108109870511872) false).map Grid.toRows)
private def box11156_8_gram33_left : Option (Grid 12) := box11156_8_gram33_leftRows.map Grid.ofRows
private theorem box11156_8_gram33_left_eq : splitChild? row11156Orientation.signs box11156_8_gram33_run0 0 0 3 6 (108109870511872) false = box11156_8_gram33_left := by decide +kernel

private def box11156_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram33_run0 0 0 3 6 (108109870511872) true).map Grid.toRows)
private def box11156_8_gram33_right : Option (Grid 12) := box11156_8_gram33_rightRows.map Grid.ofRows
private theorem box11156_8_gram33_right_eq : splitChild? row11156Orientation.signs box11156_8_gram33_run0 0 0 3 6 (108109870511872) true = box11156_8_gram33_right := by decide +kernel

private def box11156_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram33_left.bind (run row11156Orientation.signs 32 0x42b7b476b2a5b685a254652165ba54ba86a9b476b4a5b68551a4a164b8735163a643a2436521217065ba54ba5186b476b68551a4a384a16487938493b873b6738763a643b3427261879086a9a398b4a5976493647463546372637063a64361436043))).map Grid.toRows)
private def box11156_8_gram34_run0 : Option (Grid 12) := box11156_8_gram34_run0Rows.map Grid.ofRows
private theorem box11156_8_gram34_run0_eq : (box11156_8_gram33_left.bind (run row11156Orientation.signs 32 0x42b7b476b2a5b685a254652165ba54ba86a9b476b4a5b68551a4a164b8735163a643a2436521217065ba54ba5186b476b68551a4a384a16487938493b873b6738763a643b3427261879086a9a398b4a5976493647463546372637063a64361436043)) = box11156_8_gram34_run0 := by decide +kernel

private def box11156_8_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram34_run0.bind (run row11156Orientation.signs 17 0x42b7b476b2a5b685a254652165ba54ba86a9b476b4a5b68551a4a164b8735163a643))).map Grid.toRows)
private def box11156_8_gram34_run32 : Option (Grid 12) := box11156_8_gram34_run32Rows.map Grid.ofRows
private theorem box11156_8_gram34_run32_eq : (box11156_8_gram34_run0.bind (run row11156Orientation.signs 17 0x42b7b476b2a5b685a254652165ba54ba86a9b476b4a5b68551a4a164b8735163a643)) = box11156_8_gram34_run32 := by decide +kernel

private theorem box11156_8_gram34_run : box11156_8_gram33_left.bind (run row11156Orientation.signs 49 0x42b7b476b2a5b685a254652165ba54ba86a9b476b4a5b68551a4a164b8735163a643a2436521217065ba54ba5186b476b68551a4a384a16487938493b873b6738763a643b3427261879086a9a398b4a5976493647463546372637063a64361436043) = box11156_8_gram34_run32 :=
  run_from_eq row11156Orientation.signs 32 17 0x42b7b476b2a5b685a254652165ba54ba86a9b476b4a5b68551a4a164b8735163a643a2436521217065ba54ba5186b476b68551a4a384a16487938493b873b6738763a643b3427261879086a9a398b4a5976493647463546372637063a64361436043 box11156_8_gram34_run0_eq (box11156_8_gram34_run32_eq)

def box11156_8_gram34 : Tree 12 := .close 49 0x42b7b476b2a5b685a254652165ba54ba86a9b476b4a5b68551a4a164b8735163a643a2436521217065ba54ba5186b476b68551a4a384a16487938493b873b6738763a643b3427261879086a9a398b4a5976493647463546372637063a64361436043
private theorem box11156_8_gram34_checked : box11156_8_gram34.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram33_left = true :=
  Tree.checkToFrom_close_eq box11156_8_gram34_run (by decide +kernel)

private def box11156_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram33_right.bind (run row11156Orientation.signs 23 0x42b7b476b4a5b2a5b685a254a24365ba54bab8a6b476b685b6737263b342b8a6b4a53264b6737463546386436543))).map Grid.toRows)
private def box11156_8_gram35_run0 : Option (Grid 12) := box11156_8_gram35_run0Rows.map Grid.ofRows
private theorem box11156_8_gram35_run0_eq : (box11156_8_gram33_right.bind (run row11156Orientation.signs 23 0x42b7b476b4a5b2a5b685a254a24365ba54bab8a6b476b685b6737263b342b8a6b4a53264b6737463546386436543)) = box11156_8_gram35_run0 := by decide +kernel

private theorem box11156_8_gram35_run : box11156_8_gram33_right.bind (run row11156Orientation.signs 23 0x42b7b476b4a5b2a5b685a254a24365ba54bab8a6b476b685b6737263b342b8a6b4a53264b6737463546386436543) = box11156_8_gram35_run0 :=
  box11156_8_gram35_run0_eq

def box11156_8_gram35 : Tree 12 := .close 23 0x42b7b476b4a5b2a5b685a254a24365ba54bab8a6b476b685b6737263b342b8a6b4a53264b6737463546386436543
private theorem box11156_8_gram35_checked : box11156_8_gram35.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram33_right = true :=
  Tree.checkToFrom_close_eq box11156_8_gram35_run (by decide +kernel)

def box11156_8_gram33 : Tree 12 := .split 16 0xa6438143a398a36484939043b3423240a674a7649364746386436543a3414031 3 6 (108109870511872) box11156_8_gram34 box11156_8_gram35
private theorem box11156_8_gram33_checked : box11156_8_gram33.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram32_left = true :=
  Tree.checkToFrom_split_eq box11156_8_gram33_run box11156_8_gram33_left_eq box11156_8_gram33_right_eq box11156_8_gram34_checked box11156_8_gram35_checked

private def box11156_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram32_right.bind (run row11156Orientation.signs 20 0xa296a2b5a684a2548493b273726386439243b3423240b4a5a6749364326484938463746354634031))).map Grid.toRows)
private def box11156_8_gram36_run0 : Option (Grid 12) := box11156_8_gram36_run0Rows.map Grid.ofRows
private theorem box11156_8_gram36_run0_eq : (box11156_8_gram32_right.bind (run row11156Orientation.signs 20 0xa296a2b5a684a2548493b273726386439243b3423240b4a5a6749364326484938463746354634031)) = box11156_8_gram36_run0 := by decide +kernel

private theorem box11156_8_gram36_run : box11156_8_gram32_right.bind (run row11156Orientation.signs 20 0xa296a2b5a684a2548493b273726386439243b3423240b4a5a6749364326484938463746354634031) = box11156_8_gram36_run0 :=
  box11156_8_gram36_run0_eq

def box11156_8_gram36 : Tree 12 := .close 20 0xa296a2b5a684a2548493b273726386439243b3423240b4a5a6749364326484938463746354634031
private theorem box11156_8_gram36_checked : box11156_8_gram36.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram32_right = true :=
  Tree.checkToFrom_close_eq box11156_8_gram36_run (by decide +kernel)

def box11156_8_gram32 : Tree 12 := .split 5 0x7432b4a5936454637263 3 4 (32287330008717) box11156_8_gram33 box11156_8_gram36
private theorem box11156_8_gram32_checked : box11156_8_gram32.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram28_right = true :=
  Tree.checkToFrom_split_eq box11156_8_gram32_run box11156_8_gram32_left_eq box11156_8_gram32_right_eq box11156_8_gram33_checked box11156_8_gram36_checked

def box11156_8_gram28 : Tree 12 := .split 3 0x324090414031 3 6 (102384614770953) box11156_8_gram29 box11156_8_gram32
private theorem box11156_8_gram28_checked : box11156_8_gram28.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram27_left = true :=
  Tree.checkToFrom_split_eq box11156_8_gram28_run box11156_8_gram28_left_eq box11156_8_gram28_right_eq box11156_8_gram29_checked box11156_8_gram32_checked

private def box11156_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram27_right.bind (run row11156Orientation.signs 7 0x32b77263b3423240b4a554634031))).map Grid.toRows)
private def box11156_8_gram37_run0 : Option (Grid 12) := box11156_8_gram37_run0Rows.map Grid.ofRows
private theorem box11156_8_gram37_run0_eq : (box11156_8_gram27_right.bind (run row11156Orientation.signs 7 0x32b77263b3423240b4a554634031)) = box11156_8_gram37_run0 := by decide +kernel

private theorem box11156_8_gram37_run : box11156_8_gram27_right.bind (run row11156Orientation.signs 7 0x32b77263b3423240b4a554634031) = box11156_8_gram37_run0 :=
  box11156_8_gram37_run0_eq

def box11156_8_gram37 : Tree 12 := .close 7 0x32b77263b3423240b4a554634031
private theorem box11156_8_gram37_checked : box11156_8_gram37.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram27_right = true :=
  Tree.checkToFrom_close_eq box11156_8_gram37_run (by decide +kernel)

def box11156_8_gram27 : Tree 12 := .split 0 0x0 3 4 (42343625619343) box11156_8_gram28 box11156_8_gram37
private theorem box11156_8_gram27_checked : box11156_8_gram27.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram19_right = true :=
  Tree.checkToFrom_split_eq box11156_8_gram27_run box11156_8_gram27_left_eq box11156_8_gram27_right_eq box11156_8_gram28_checked box11156_8_gram37_checked

def box11156_8_gram19 : Tree 12 := .split 0 0x0 3 6 (90934103289116) box11156_8_gram20 box11156_8_gram27
private theorem box11156_8_gram19_checked : box11156_8_gram19.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram18_left = true :=
  Tree.checkToFrom_split_eq box11156_8_gram19_run box11156_8_gram19_left_eq box11156_8_gram19_right_eq box11156_8_gram20_checked box11156_8_gram27_checked

private def box11156_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram18_right.bind (run row11156Orientation.signs 4 0x9243324093644031))).map Grid.toRows)
private def box11156_8_gram38_run0 : Option (Grid 12) := box11156_8_gram38_run0Rows.map Grid.ofRows
private theorem box11156_8_gram38_run0_eq : (box11156_8_gram18_right.bind (run row11156Orientation.signs 4 0x9243324093644031)) = box11156_8_gram38_run0 := by decide +kernel

private theorem box11156_8_gram38_run : box11156_8_gram18_right.bind (run row11156Orientation.signs 4 0x9243324093644031) = box11156_8_gram38_run0 :=
  box11156_8_gram38_run0_eq

private def box11156_8_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram38_run0 0 0 3 6 (90934103289116) false).map Grid.toRows)
private def box11156_8_gram38_left : Option (Grid 12) := box11156_8_gram38_leftRows.map Grid.ofRows
private theorem box11156_8_gram38_left_eq : splitChild? row11156Orientation.signs box11156_8_gram38_run0 0 0 3 6 (90934103289116) false = box11156_8_gram38_left := by decide +kernel

private def box11156_8_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram38_run0 0 0 3 6 (90934103289116) true).map Grid.toRows)
private def box11156_8_gram38_right : Option (Grid 12) := box11156_8_gram38_rightRows.map Grid.ofRows
private theorem box11156_8_gram38_right_eq : splitChild? row11156Orientation.signs box11156_8_gram38_run0 0 0 3 6 (90934103289116) true = box11156_8_gram38_right := by decide +kernel

private def box11156_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram38_left.bind (run row11156Orientation.signs 19 0x80439062b34260428490a340a09892644263904393629062604260323240b4a5926454634263))).map Grid.toRows)
private def box11156_8_gram39_run0 : Option (Grid 12) := box11156_8_gram39_run0Rows.map Grid.ofRows
private theorem box11156_8_gram39_run0_eq : (box11156_8_gram38_left.bind (run row11156Orientation.signs 19 0x80439062b34260428490a340a09892644263904393629062604260323240b4a5926454634263)) = box11156_8_gram39_run0 := by decide +kernel

private theorem box11156_8_gram39_run : box11156_8_gram38_left.bind (run row11156Orientation.signs 19 0x80439062b34260428490a340a09892644263904393629062604260323240b4a5926454634263) = box11156_8_gram39_run0 :=
  box11156_8_gram39_run0_eq

private def box11156_8_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram39_run0 0 0 3 4 (82568808061846) false).map Grid.toRows)
private def box11156_8_gram39_left : Option (Grid 12) := box11156_8_gram39_leftRows.map Grid.ofRows
private theorem box11156_8_gram39_left_eq : splitChild? row11156Orientation.signs box11156_8_gram39_run0 0 0 3 4 (82568808061846) false = box11156_8_gram39_left := by decide +kernel

private def box11156_8_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram39_run0 0 0 3 4 (82568808061846) true).map Grid.toRows)
private def box11156_8_gram39_right : Option (Grid 12) := box11156_8_gram39_rightRows.map Grid.ofRows
private theorem box11156_8_gram39_right_eq : splitChild? row11156Orientation.signs box11156_8_gram39_run0 0 0 3 4 (82568808061846) true = box11156_8_gram39_right := by decide +kernel

private def box11156_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram39_left.bind (run row11156Orientation.signs 29 0xb2a3b2737263a243a3b2b372b3427261a3413240a140a398a098b3769364a254b67372634263214380439062b342b6326032a041403184903240))).map Grid.toRows)
private def box11156_8_gram40_run0 : Option (Grid 12) := box11156_8_gram40_run0Rows.map Grid.ofRows
private theorem box11156_8_gram40_run0_eq : (box11156_8_gram39_left.bind (run row11156Orientation.signs 29 0xb2a3b2737263a243a3b2b372b3427261a3413240a140a398a098b3769364a254b67372634263214380439062b342b6326032a041403184903240)) = box11156_8_gram40_run0 := by decide +kernel

private theorem box11156_8_gram40_run : box11156_8_gram39_left.bind (run row11156Orientation.signs 29 0xb2a3b2737263a243a3b2b372b3427261a3413240a140a398a098b3769364a254b67372634263214380439062b342b6326032a041403184903240) = box11156_8_gram40_run0 :=
  box11156_8_gram40_run0_eq

def box11156_8_gram40 : Tree 12 := .close 29 0xb2a3b2737263a243a3b2b372b3427261a3413240a140a398a098b3769364a254b67372634263214380439062b342b6326032a041403184903240
private theorem box11156_8_gram40_checked : box11156_8_gram40.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram39_left = true :=
  Tree.checkToFrom_close_eq box11156_8_gram40_run (by decide +kernel)

private def box11156_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram39_right.bind (run row11156Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11156_8_gram41_run0 : Option (Grid 12) := box11156_8_gram41_run0Rows.map Grid.ofRows
private theorem box11156_8_gram41_run0_eq : (box11156_8_gram39_right.bind (run row11156Orientation.signs 3 0x432032644031)) = box11156_8_gram41_run0 := by decide +kernel

private theorem box11156_8_gram41_run : box11156_8_gram39_right.bind (run row11156Orientation.signs 3 0x432032644031) = box11156_8_gram41_run0 :=
  box11156_8_gram41_run0_eq

def box11156_8_gram41 : Tree 12 := .close 3 0x432032644031
private theorem box11156_8_gram41_checked : box11156_8_gram41.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram39_right = true :=
  Tree.checkToFrom_close_eq box11156_8_gram41_run (by decide +kernel)

def box11156_8_gram39 : Tree 12 := .split 19 0x80439062b34260428490a340a09892644263904393629062604260323240b4a5926454634263 3 4 (82568808061846) box11156_8_gram40 box11156_8_gram41
private theorem box11156_8_gram39_checked : box11156_8_gram39.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram38_left = true :=
  Tree.checkToFrom_split_eq box11156_8_gram39_run box11156_8_gram39_left_eq box11156_8_gram39_right_eq box11156_8_gram40_checked box11156_8_gram41_checked

private def box11156_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram38_right.bind (run row11156Orientation.signs 4 0x3120326421434362))).map Grid.toRows)
private def box11156_8_gram42_run0 : Option (Grid 12) := box11156_8_gram42_run0Rows.map Grid.ofRows
private theorem box11156_8_gram42_run0_eq : (box11156_8_gram38_right.bind (run row11156Orientation.signs 4 0x3120326421434362)) = box11156_8_gram42_run0 := by decide +kernel

private theorem box11156_8_gram42_run : box11156_8_gram38_right.bind (run row11156Orientation.signs 4 0x3120326421434362) = box11156_8_gram42_run0 :=
  box11156_8_gram42_run0_eq

def box11156_8_gram42 : Tree 12 := .close 4 0x3120326421434362
private theorem box11156_8_gram42_checked : box11156_8_gram42.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram38_right = true :=
  Tree.checkToFrom_close_eq box11156_8_gram42_run (by decide +kernel)

def box11156_8_gram38 : Tree 12 := .split 4 0x9243324093644031 3 6 (90934103289116) box11156_8_gram39 box11156_8_gram42
private theorem box11156_8_gram38_checked : box11156_8_gram38.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram18_right = true :=
  Tree.checkToFrom_split_eq box11156_8_gram38_run box11156_8_gram38_left_eq box11156_8_gram38_right_eq box11156_8_gram39_checked box11156_8_gram42_checked

def box11156_8_gram18 : Tree 12 := .split 0 0x0 3 4 (62456216840595) box11156_8_gram19 box11156_8_gram38
private theorem box11156_8_gram18_checked : box11156_8_gram18.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box11156_8_gram18_run box11156_8_gram18_left_eq box11156_8_gram18_right_eq box11156_8_gram19_checked box11156_8_gram38_checked

def box11156_8_gram2 : Tree 12 := .split 2 0x32102140 3 6 (68033080325441) box11156_8_gram3 box11156_8_gram18
private theorem box11156_8_gram2_checked : box11156_8_gram2.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box11156_8_gram2_run box11156_8_gram2_left_eq box11156_8_gram2_right_eq box11156_8_gram3_checked box11156_8_gram18_checked

private def box11156_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_gram1_right.bind (run row11156Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11156_8_gram43_run0 : Option (Grid 12) := box11156_8_gram43_run0Rows.map Grid.ofRows
private theorem box11156_8_gram43_run0_eq : (box11156_8_gram1_right.bind (run row11156Orientation.signs 1 0x3041)) = box11156_8_gram43_run0 := by decide +kernel

private theorem box11156_8_gram43_run : box11156_8_gram1_right.bind (run row11156Orientation.signs 1 0x3041) = box11156_8_gram43_run0 :=
  box11156_8_gram43_run0_eq

def box11156_8_gram43 : Tree 12 := .close 1 0x3041
private theorem box11156_8_gram43_checked : box11156_8_gram43.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box11156_8_gram43_run (by decide +kernel)

def box11156_8_gram1 : Tree 12 := .split 0 0x0 3 4 (102681399283098) box11156_8_gram2 box11156_8_gram43
theorem box11156_8_gram1_checked : box11156_8_gram1.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box11156_8_gram1_run box11156_8_gram1_left_eq box11156_8_gram1_right_eq box11156_8_gram2_checked box11156_8_gram43_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
