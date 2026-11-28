module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box13.Bounds

/-! # Gram checks for row 13172 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13172_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram0_left.bind (run row13172Orientation.signs 1 0x43a1))).map Grid.toRows)
private def box13172_13_gram1_run0 : Option (Grid 12) := box13172_13_gram1_run0Rows.map Grid.ofRows
private theorem box13172_13_gram1_run0_eq : (box13172_13_gram0_left.bind (run row13172Orientation.signs 1 0x43a1)) = box13172_13_gram1_run0 := by decide +kernel

private theorem box13172_13_gram1_run : box13172_13_gram0_left.bind (run row13172Orientation.signs 1 0x43a1) = box13172_13_gram1_run0 :=
  box13172_13_gram1_run0_eq

private def box13172_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram1_run0 0 0 3 4 (73896163992327) false).map Grid.toRows)
private def box13172_13_gram1_left : Option (Grid 12) := box13172_13_gram1_leftRows.map Grid.ofRows
private theorem box13172_13_gram1_left_eq : splitChild? row13172Orientation.signs box13172_13_gram1_run0 0 0 3 4 (73896163992327) false = box13172_13_gram1_left := by decide +kernel

private def box13172_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram1_run0 0 0 3 4 (73896163992327) true).map Grid.toRows)
private def box13172_13_gram1_right : Option (Grid 12) := box13172_13_gram1_rightRows.map Grid.ofRows
private theorem box13172_13_gram1_right_eq : splitChild? row13172Orientation.signs box13172_13_gram1_run0 0 0 3 4 (73896163992327) true = box13172_13_gram1_right := by decide +kernel

private def box13172_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram1_left.bind (run row13172Orientation.signs 1 0x4031))).map Grid.toRows)
private def box13172_13_gram2_run0 : Option (Grid 12) := box13172_13_gram2_run0Rows.map Grid.ofRows
private theorem box13172_13_gram2_run0_eq : (box13172_13_gram1_left.bind (run row13172Orientation.signs 1 0x4031)) = box13172_13_gram2_run0 := by decide +kernel

private theorem box13172_13_gram2_run : box13172_13_gram1_left.bind (run row13172Orientation.signs 1 0x4031) = box13172_13_gram2_run0 :=
  box13172_13_gram2_run0_eq

private def box13172_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram2_run0 0 0 3 10 (-167807183912615) false).map Grid.toRows)
private def box13172_13_gram2_left : Option (Grid 12) := box13172_13_gram2_leftRows.map Grid.ofRows
private theorem box13172_13_gram2_left_eq : splitChild? row13172Orientation.signs box13172_13_gram2_run0 0 0 3 10 (-167807183912615) false = box13172_13_gram2_left := by decide +kernel

private def box13172_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram2_run0 0 0 3 10 (-167807183912615) true).map Grid.toRows)
private def box13172_13_gram2_right : Option (Grid 12) := box13172_13_gram2_rightRows.map Grid.ofRows
private theorem box13172_13_gram2_right_eq : splitChild? row13172Orientation.signs box13172_13_gram2_run0 0 0 3 10 (-167807183912615) true = box13172_13_gram2_right := by decide +kernel

private def box13172_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram2_left.bind (run row13172Orientation.signs 1 0xa031))).map Grid.toRows)
private def box13172_13_gram3_run0 : Option (Grid 12) := box13172_13_gram3_run0Rows.map Grid.ofRows
private theorem box13172_13_gram3_run0_eq : (box13172_13_gram2_left.bind (run row13172Orientation.signs 1 0xa031)) = box13172_13_gram3_run0 := by decide +kernel

private theorem box13172_13_gram3_run : box13172_13_gram2_left.bind (run row13172Orientation.signs 1 0xa031) = box13172_13_gram3_run0 :=
  box13172_13_gram3_run0_eq

def box13172_13_gram3 : Tree 12 := .close 1 0xa031
private theorem box13172_13_gram3_checked : box13172_13_gram3.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box13172_13_gram3_run (by decide +kernel)

private def box13172_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram2_right.bind (run row13172Orientation.signs 30 0x86b986b3b3a7b7838753b3a8b38553745483a873537454838473875353a7a57454838473875353a7a5745483847387307043407163a770a3a073a031))).map Grid.toRows)
private def box13172_13_gram4_run0 : Option (Grid 12) := box13172_13_gram4_run0Rows.map Grid.ofRows
private theorem box13172_13_gram4_run0_eq : (box13172_13_gram2_right.bind (run row13172Orientation.signs 30 0x86b986b3b3a7b7838753b3a8b38553745483a873537454838473875353a7a57454838473875353a7a5745483847387307043407163a770a3a073a031)) = box13172_13_gram4_run0 := by decide +kernel

private theorem box13172_13_gram4_run : box13172_13_gram2_right.bind (run row13172Orientation.signs 30 0x86b986b3b3a7b7838753b3a8b38553745483a873537454838473875353a7a57454838473875353a7a5745483847387307043407163a770a3a073a031) = box13172_13_gram4_run0 :=
  box13172_13_gram4_run0_eq

private def box13172_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram4_run0 0 0 3 4 (50789228047327) false).map Grid.toRows)
private def box13172_13_gram4_left : Option (Grid 12) := box13172_13_gram4_leftRows.map Grid.ofRows
private theorem box13172_13_gram4_left_eq : splitChild? row13172Orientation.signs box13172_13_gram4_run0 0 0 3 4 (50789228047327) false = box13172_13_gram4_left := by decide +kernel

private def box13172_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram4_run0 0 0 3 4 (50789228047327) true).map Grid.toRows)
private def box13172_13_gram4_right : Option (Grid 12) := box13172_13_gram4_rightRows.map Grid.ofRows
private theorem box13172_13_gram4_right_eq : splitChild? row13172Orientation.signs box13172_13_gram4_run0 0 0 3 4 (50789228047327) true = box13172_13_gram4_right := by decide +kernel

private def box13172_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram4_left.bind (run row13172Orientation.signs 11 0x87535384537474835483845353845374548384738453))).map Grid.toRows)
private def box13172_13_gram5_run0 : Option (Grid 12) := box13172_13_gram5_run0Rows.map Grid.ofRows
private theorem box13172_13_gram5_run0_eq : (box13172_13_gram4_left.bind (run row13172Orientation.signs 11 0x87535384537474835483845353845374548384738453)) = box13172_13_gram5_run0 := by decide +kernel

private theorem box13172_13_gram5_run : box13172_13_gram4_left.bind (run row13172Orientation.signs 11 0x87535384537474835483845353845374548384738453) = box13172_13_gram5_run0 :=
  box13172_13_gram5_run0_eq

def box13172_13_gram5 : Tree 12 := .close 11 0x87535384537474835483845353845374548384738453
private theorem box13172_13_gram5_checked : box13172_13_gram5.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box13172_13_gram5_run (by decide +kernel)

private def box13172_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram4_right.bind (run row13172Orientation.signs 9 0x42b5b2969286825442703270847370434031))).map Grid.toRows)
private def box13172_13_gram6_run0 : Option (Grid 12) := box13172_13_gram6_run0Rows.map Grid.ofRows
private theorem box13172_13_gram6_run0_eq : (box13172_13_gram4_right.bind (run row13172Orientation.signs 9 0x42b5b2969286825442703270847370434031)) = box13172_13_gram6_run0 := by decide +kernel

private theorem box13172_13_gram6_run : box13172_13_gram4_right.bind (run row13172Orientation.signs 9 0x42b5b2969286825442703270847370434031) = box13172_13_gram6_run0 :=
  box13172_13_gram6_run0_eq

private def box13172_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram6_run0 0 0 3 10 (-147230782951136) false).map Grid.toRows)
private def box13172_13_gram6_left : Option (Grid 12) := box13172_13_gram6_leftRows.map Grid.ofRows
private theorem box13172_13_gram6_left_eq : splitChild? row13172Orientation.signs box13172_13_gram6_run0 0 0 3 10 (-147230782951136) false = box13172_13_gram6_left := by decide +kernel

private def box13172_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram6_run0 0 0 3 10 (-147230782951136) true).map Grid.toRows)
private def box13172_13_gram6_right : Option (Grid 12) := box13172_13_gram6_rightRows.map Grid.ofRows
private theorem box13172_13_gram6_right_eq : splitChild? row13172Orientation.signs box13172_13_gram6_run0 0 0 3 10 (-147230782951136) true = box13172_13_gram6_right := by decide +kernel

private def box13172_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram6_left.bind (run row13172Orientation.signs 32 0xa062a0323240a230423060a832a7a29672b542b5a0b4b783a8538753b253a9439243b052324093b8b29642b5a57453745074b25454b39243324074ba53a8b3a7b29642b5537454b3b783a873924332a0b296a296a9439243a03193b8b3a7b3a4a143a043))).map Grid.toRows)
private def box13172_13_gram7_run0 : Option (Grid 12) := box13172_13_gram7_run0Rows.map Grid.ofRows
private theorem box13172_13_gram7_run0_eq : (box13172_13_gram6_left.bind (run row13172Orientation.signs 32 0xa062a0323240a230423060a832a7a29672b542b5a0b4b783a8538753b253a9439243b052324093b8b29642b5a57453745074b25454b39243324074ba53a8b3a7b29642b5537454b3b783a873924332a0b296a296a9439243a03193b8b3a7b3a4a143a043)) = box13172_13_gram7_run0 := by decide +kernel

private def box13172_13_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram7_run0.bind (run row13172Orientation.signs 18 0xa062a0323240a230423060a832a7a29672b542b5a0b4b783a8538753b253a9439243b052))).map Grid.toRows)
private def box13172_13_gram7_run32 : Option (Grid 12) := box13172_13_gram7_run32Rows.map Grid.ofRows
private theorem box13172_13_gram7_run32_eq : (box13172_13_gram7_run0.bind (run row13172Orientation.signs 18 0xa062a0323240a230423060a832a7a29672b542b5a0b4b783a8538753b253a9439243b052)) = box13172_13_gram7_run32 := by decide +kernel

private theorem box13172_13_gram7_run : box13172_13_gram6_left.bind (run row13172Orientation.signs 50 0xa062a0323240a230423060a832a7a29672b542b5a0b4b783a8538753b253a9439243b052324093b8b29642b5a57453745074b25454b39243324074ba53a8b3a7b29642b5537454b3b783a873924332a0b296a296a9439243a03193b8b3a7b3a4a143a043) = box13172_13_gram7_run32 :=
  run_from_eq row13172Orientation.signs 32 18 0xa062a0323240a230423060a832a7a29672b542b5a0b4b783a8538753b253a9439243b052324093b8b29642b5a57453745074b25454b39243324074ba53a8b3a7b29642b5537454b3b783a873924332a0b296a296a9439243a03193b8b3a7b3a4a143a043 box13172_13_gram7_run0_eq (box13172_13_gram7_run32_eq)

def box13172_13_gram7 : Tree 12 := .close 50 0xa062a0323240a230423060a832a7a29672b542b5a0b4b783a8538753b253a9439243b052324093b8b29642b5a57453745074b25454b39243324074ba53a8b3a7b29642b5537454b3b783a873924332a0b296a296a9439243a03193b8b3a7b3a4a143a043
private theorem box13172_13_gram7_checked : box13172_13_gram7.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box13172_13_gram7_run (by decide +kernel)

private def box13172_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram6_right.bind (run row13172Orientation.signs 13 0x537454b353a8b3a7a5745374a8b3b783548393b8b3a8b3a7a873))).map Grid.toRows)
private def box13172_13_gram8_run0 : Option (Grid 12) := box13172_13_gram8_run0Rows.map Grid.ofRows
private theorem box13172_13_gram8_run0_eq : (box13172_13_gram6_right.bind (run row13172Orientation.signs 13 0x537454b353a8b3a7a5745374a8b3b783548393b8b3a8b3a7a873)) = box13172_13_gram8_run0 := by decide +kernel

private theorem box13172_13_gram8_run : box13172_13_gram6_right.bind (run row13172Orientation.signs 13 0x537454b353a8b3a7a5745374a8b3b783548393b8b3a8b3a7a873) = box13172_13_gram8_run0 :=
  box13172_13_gram8_run0_eq

private def box13172_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram8_run0 0 0 3 4 (62342696019827) false).map Grid.toRows)
private def box13172_13_gram8_left : Option (Grid 12) := box13172_13_gram8_leftRows.map Grid.ofRows
private theorem box13172_13_gram8_left_eq : splitChild? row13172Orientation.signs box13172_13_gram8_run0 0 0 3 4 (62342696019827) false = box13172_13_gram8_left := by decide +kernel

private def box13172_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram8_run0 0 0 3 4 (62342696019827) true).map Grid.toRows)
private def box13172_13_gram8_right : Option (Grid 12) := box13172_13_gram8_rightRows.map Grid.ofRows
private theorem box13172_13_gram8_right_eq : splitChild? row13172Orientation.signs box13172_13_gram8_run0 0 0 3 4 (62342696019827) true = box13172_13_gram8_right := by decide +kernel

private def box13172_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram8_left.bind (run row13172Orientation.signs 32 0x432042a732a7a29672b542b59285b7a4a974b25442b3748354838453974395433240a9b8b3a8b2969785b3859285b875b7a4938453845374b254825474835483a873875384539543427093845384537454838473845370434031))).map Grid.toRows)
private def box13172_13_gram9_run0 : Option (Grid 12) := box13172_13_gram9_run0Rows.map Grid.ofRows
private theorem box13172_13_gram9_run0_eq : (box13172_13_gram8_left.bind (run row13172Orientation.signs 32 0x432042a732a7a29672b542b59285b7a4a974b25442b3748354838453974395433240a9b8b3a8b2969785b3859285b875b7a4938453845374b254825474835483a873875384539543427093845384537454838473845370434031)) = box13172_13_gram9_run0 := by decide +kernel

private def box13172_13_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram9_run0.bind (run row13172Orientation.signs 13 0x432042a732a7a29672b542b59285b7a4a974b25442b374835483))).map Grid.toRows)
private def box13172_13_gram9_run32 : Option (Grid 12) := box13172_13_gram9_run32Rows.map Grid.ofRows
private theorem box13172_13_gram9_run32_eq : (box13172_13_gram9_run0.bind (run row13172Orientation.signs 13 0x432042a732a7a29672b542b59285b7a4a974b25442b374835483)) = box13172_13_gram9_run32 := by decide +kernel

private theorem box13172_13_gram9_run : box13172_13_gram8_left.bind (run row13172Orientation.signs 45 0x432042a732a7a29672b542b59285b7a4a974b25442b3748354838453974395433240a9b8b3a8b2969785b3859285b875b7a4938453845374b254825474835483a873875384539543427093845384537454838473845370434031) = box13172_13_gram9_run32 :=
  run_from_eq row13172Orientation.signs 32 13 0x432042a732a7a29672b542b59285b7a4a974b25442b3748354838453974395433240a9b8b3a8b2969785b3859285b875b7a4938453845374b254825474835483a873875384539543427093845384537454838473845370434031 box13172_13_gram9_run0_eq (box13172_13_gram9_run32_eq)

def box13172_13_gram9 : Tree 12 := .close 45 0x432042a732a7a29672b542b59285b7a4a974b25442b3748354838453974395433240a9b8b3a8b2969785b3859285b875b7a4938453845374b254825474835483a873875384539543427093845384537454838473845370434031
private theorem box13172_13_gram9_checked : box13172_13_gram9.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box13172_13_gram9_run (by decide +kernel)

private def box13172_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram8_right.bind (run row13172Orientation.signs 32 0x432032a742a6a296a273a96232406420a9b892a642a6a296a873a2738753924332406420a9b853a860a842b5a0b4b052b296a87387539243324042b5a574537450744270b2969286825484734031))).map Grid.toRows)
private def box13172_13_gram10_run0 : Option (Grid 12) := box13172_13_gram10_run0Rows.map Grid.ofRows
private theorem box13172_13_gram10_run0_eq : (box13172_13_gram8_right.bind (run row13172Orientation.signs 32 0x432032a742a6a296a273a96232406420a9b892a642a6a296a873a2738753924332406420a9b853a860a842b5a0b4b052b296a87387539243324042b5a574537450744270b2969286825484734031)) = box13172_13_gram10_run0 := by decide +kernel

private def box13172_13_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram10_run0.bind (run row13172Orientation.signs 7 0x432032a742a6a296a273a9623240))).map Grid.toRows)
private def box13172_13_gram10_run32 : Option (Grid 12) := box13172_13_gram10_run32Rows.map Grid.ofRows
private theorem box13172_13_gram10_run32_eq : (box13172_13_gram10_run0.bind (run row13172Orientation.signs 7 0x432032a742a6a296a273a9623240)) = box13172_13_gram10_run32 := by decide +kernel

private theorem box13172_13_gram10_run : box13172_13_gram8_right.bind (run row13172Orientation.signs 39 0x432032a742a6a296a273a96232406420a9b892a642a6a296a873a2738753924332406420a9b853a860a842b5a0b4b052b296a87387539243324042b5a574537450744270b2969286825484734031) = box13172_13_gram10_run32 :=
  run_from_eq row13172Orientation.signs 32 7 0x432032a742a6a296a273a96232406420a9b892a642a6a296a873a2738753924332406420a9b853a860a842b5a0b4b052b296a87387539243324042b5a574537450744270b2969286825484734031 box13172_13_gram10_run0_eq (box13172_13_gram10_run32_eq)

def box13172_13_gram10 : Tree 12 := .close 39 0x432032a742a6a296a273a96232406420a9b892a642a6a296a873a2738753924332406420a9b853a860a842b5a0b4b052b296a87387539243324042b5a574537450744270b2969286825484734031
private theorem box13172_13_gram10_checked : box13172_13_gram10.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box13172_13_gram10_run (by decide +kernel)

def box13172_13_gram8 : Tree 12 := .split 13 0x537454b353a8b3a7a5745374a8b3b783548393b8b3a8b3a7a873 3 4 (62342696019827) box13172_13_gram9 box13172_13_gram10
private theorem box13172_13_gram8_checked : box13172_13_gram8.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box13172_13_gram8_run box13172_13_gram8_left_eq box13172_13_gram8_right_eq box13172_13_gram9_checked box13172_13_gram10_checked

def box13172_13_gram6 : Tree 12 := .split 9 0x42b5b2969286825442703270847370434031 3 10 (-147230782951136) box13172_13_gram7 box13172_13_gram8
private theorem box13172_13_gram6_checked : box13172_13_gram6.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box13172_13_gram6_run box13172_13_gram6_left_eq box13172_13_gram6_right_eq box13172_13_gram7_checked box13172_13_gram8_checked

def box13172_13_gram4 : Tree 12 := .split 30 0x86b986b3b3a7b7838753b3a8b38553745483a873537454838473875353a7a57454838473875353a7a5745483847387307043407163a770a3a073a031 3 4 (50789228047327) box13172_13_gram5 box13172_13_gram6
private theorem box13172_13_gram4_checked : box13172_13_gram4.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box13172_13_gram4_run box13172_13_gram4_left_eq box13172_13_gram4_right_eq box13172_13_gram5_checked box13172_13_gram6_checked

def box13172_13_gram2 : Tree 12 := .split 1 0x4031 3 10 (-167807183912615) box13172_13_gram3 box13172_13_gram4
private theorem box13172_13_gram2_checked : box13172_13_gram2.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box13172_13_gram2_run box13172_13_gram2_left_eq box13172_13_gram2_right_eq box13172_13_gram3_checked box13172_13_gram4_checked

private def box13172_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram1_right.bind (run row13172Orientation.signs 3 0x63a7a0434031))).map Grid.toRows)
private def box13172_13_gram11_run0 : Option (Grid 12) := box13172_13_gram11_run0Rows.map Grid.ofRows
private theorem box13172_13_gram11_run0_eq : (box13172_13_gram1_right.bind (run row13172Orientation.signs 3 0x63a7a0434031)) = box13172_13_gram11_run0 := by decide +kernel

private theorem box13172_13_gram11_run : box13172_13_gram1_right.bind (run row13172Orientation.signs 3 0x63a7a0434031) = box13172_13_gram11_run0 :=
  box13172_13_gram11_run0_eq

private def box13172_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram11_run0 0 0 3 10 (-154369836142182) false).map Grid.toRows)
private def box13172_13_gram11_left : Option (Grid 12) := box13172_13_gram11_leftRows.map Grid.ofRows
private theorem box13172_13_gram11_left_eq : splitChild? row13172Orientation.signs box13172_13_gram11_run0 0 0 3 10 (-154369836142182) false = box13172_13_gram11_left := by decide +kernel

private def box13172_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram11_run0 0 0 3 10 (-154369836142182) true).map Grid.toRows)
private def box13172_13_gram11_right : Option (Grid 12) := box13172_13_gram11_rightRows.map Grid.ofRows
private theorem box13172_13_gram11_right_eq : splitChild? row13172Orientation.signs box13172_13_gram11_run0 0 0 3 10 (-154369836142182) true = box13172_13_gram11_right := by decide +kernel

private def box13172_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram11_left.bind (run row13172Orientation.signs 1 0xa043))).map Grid.toRows)
private def box13172_13_gram12_run0 : Option (Grid 12) := box13172_13_gram12_run0Rows.map Grid.ofRows
private theorem box13172_13_gram12_run0_eq : (box13172_13_gram11_left.bind (run row13172Orientation.signs 1 0xa043)) = box13172_13_gram12_run0 := by decide +kernel

private theorem box13172_13_gram12_run : box13172_13_gram11_left.bind (run row13172Orientation.signs 1 0xa043) = box13172_13_gram12_run0 :=
  box13172_13_gram12_run0_eq

def box13172_13_gram12 : Tree 12 := .close 1 0xa043
private theorem box13172_13_gram12_checked : box13172_13_gram12.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box13172_13_gram12_run (by decide +kernel)

private def box13172_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram11_right.bind (run row13172Orientation.signs 32 0x53a8b3a753a7b3a4a57484a3b783a87387535480327043ba53a850a8b3a753a7b3a4a574a8b384a3b783a87387534031548043ba53a850a8b3a753a7b3a4a57484a3b783a87387534031548043ba53a850a8b3a753a7a574548084a3b783a873875353a850a853a7a574548084a3a873875390b850a853a7b0a4a5749083548093b850a893b6a0b4b3a484a3a8738753a04343ba63b860b853a7b086b3a4b0a4a5744031548043ba86b950a8b3a4a574a8b386b384a3a873874043bab3a470a3a031))).map Grid.toRows)
private def box13172_13_gram13_run0 : Option (Grid 12) := box13172_13_gram13_run0Rows.map Grid.ofRows
private theorem box13172_13_gram13_run0_eq : (box13172_13_gram11_right.bind (run row13172Orientation.signs 32 0x53a8b3a753a7b3a4a57484a3b783a87387535480327043ba53a850a8b3a753a7b3a4a574a8b384a3b783a87387534031548043ba53a850a8b3a753a7b3a4a57484a3b783a87387534031548043ba53a850a8b3a753a7a574548084a3b783a873875353a850a853a7a574548084a3a873875390b850a853a7b0a4a5749083548093b850a893b6a0b4b3a484a3a8738753a04343ba63b860b853a7b086b3a4b0a4a5744031548043ba86b950a8b3a4a574a8b386b384a3a873874043bab3a470a3a031)) = box13172_13_gram13_run0 := by decide +kernel

private def box13172_13_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram13_run0.bind (run row13172Orientation.signs 32 0x53a8b3a753a7b3a4a57484a3b783a87387535480327043ba53a850a8b3a753a7b3a4a574a8b384a3b783a87387534031548043ba53a850a8b3a753a7b3a4a57484a3b783a87387534031548043ba53a850a8b3a753a7a574548084a3b783a873875353a850a853a7a574548084a3a873875390b850a853a7b0a4a5749083548093b8))).map Grid.toRows)
private def box13172_13_gram13_run32 : Option (Grid 12) := box13172_13_gram13_run32Rows.map Grid.ofRows
private theorem box13172_13_gram13_run32_eq : (box13172_13_gram13_run0.bind (run row13172Orientation.signs 32 0x53a8b3a753a7b3a4a57484a3b783a87387535480327043ba53a850a8b3a753a7b3a4a574a8b384a3b783a87387534031548043ba53a850a8b3a753a7b3a4a57484a3b783a87387534031548043ba53a850a8b3a753a7a574548084a3b783a873875353a850a853a7a574548084a3a873875390b850a853a7b0a4a5749083548093b8)) = box13172_13_gram13_run32 := by decide +kernel

private def box13172_13_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram13_run32.bind (run row13172Orientation.signs 32 0x53a8b3a753a7b3a4a57484a3b783a87387535480327043ba53a850a8b3a753a7b3a4a574a8b384a3b783a87387534031548043ba53a850a8b3a753a7b3a4a57484a3))).map Grid.toRows)
private def box13172_13_gram13_run64 : Option (Grid 12) := box13172_13_gram13_run64Rows.map Grid.ofRows
private theorem box13172_13_gram13_run64_eq : (box13172_13_gram13_run32.bind (run row13172Orientation.signs 32 0x53a8b3a753a7b3a4a57484a3b783a87387535480327043ba53a850a8b3a753a7b3a4a574a8b384a3b783a87387534031548043ba53a850a8b3a753a7b3a4a57484a3)) = box13172_13_gram13_run64 := by decide +kernel

private def box13172_13_gram13_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram13_run64.bind (run row13172Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box13172_13_gram13_run96 : Option (Grid 12) := box13172_13_gram13_run96Rows.map Grid.ofRows
private theorem box13172_13_gram13_run96_eq : (box13172_13_gram13_run64.bind (run row13172Orientation.signs 1 0x53a8)) = box13172_13_gram13_run96 := by decide +kernel

private theorem box13172_13_gram13_run : box13172_13_gram11_right.bind (run row13172Orientation.signs 97 0x53a8b3a753a7b3a4a57484a3b783a87387535480327043ba53a850a8b3a753a7b3a4a574a8b384a3b783a87387534031548043ba53a850a8b3a753a7b3a4a57484a3b783a87387534031548043ba53a850a8b3a753a7a574548084a3b783a873875353a850a853a7a574548084a3a873875390b850a853a7b0a4a5749083548093b850a893b6a0b4b3a484a3a8738753a04343ba63b860b853a7b086b3a4b0a4a5744031548043ba86b950a8b3a4a574a8b386b384a3a873874043bab3a470a3a031) = box13172_13_gram13_run96 :=
  run_from_eq row13172Orientation.signs 32 65 0x53a8b3a753a7b3a4a57484a3b783a87387535480327043ba53a850a8b3a753a7b3a4a574a8b384a3b783a87387534031548043ba53a850a8b3a753a7b3a4a57484a3b783a87387534031548043ba53a850a8b3a753a7a574548084a3b783a873875353a850a853a7a574548084a3a873875390b850a853a7b0a4a5749083548093b850a893b6a0b4b3a484a3a8738753a04343ba63b860b853a7b086b3a4b0a4a5744031548043ba86b950a8b3a4a574a8b386b384a3a873874043bab3a470a3a031 box13172_13_gram13_run0_eq (run_from_eq row13172Orientation.signs 32 33 0x53a8b3a753a7b3a4a57484a3b783a87387535480327043ba53a850a8b3a753a7b3a4a574a8b384a3b783a87387534031548043ba53a850a8b3a753a7b3a4a57484a3b783a87387534031548043ba53a850a8b3a753a7a574548084a3b783a873875353a850a853a7a574548084a3a873875390b850a853a7b0a4a5749083548093b8 box13172_13_gram13_run32_eq (run_from_eq row13172Orientation.signs 32 1 0x53a8b3a753a7b3a4a57484a3b783a87387535480327043ba53a850a8b3a753a7b3a4a574a8b384a3b783a87387534031548043ba53a850a8b3a753a7b3a4a57484a3 box13172_13_gram13_run64_eq (box13172_13_gram13_run96_eq)))

private def box13172_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram13_run96 0 0 3 4 (95377814026358) false).map Grid.toRows)
private def box13172_13_gram13_left : Option (Grid 12) := box13172_13_gram13_leftRows.map Grid.ofRows
private theorem box13172_13_gram13_left_eq : splitChild? row13172Orientation.signs box13172_13_gram13_run96 0 0 3 4 (95377814026358) false = box13172_13_gram13_left := by decide +kernel

private def box13172_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram13_run96 0 0 3 4 (95377814026358) true).map Grid.toRows)
private def box13172_13_gram13_right : Option (Grid 12) := box13172_13_gram13_rightRows.map Grid.ofRows
private theorem box13172_13_gram13_right_eq : splitChild? row13172Orientation.signs box13172_13_gram13_run96 0 0 3 4 (95377814026358) true = box13172_13_gram13_right := by decide +kernel

private def box13172_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram13_left.bind (run row13172Orientation.signs 32 0xa08642b580434231849032402130b29642b592438043423132402130b29642b59243423132402130b29642b59271849097804270974032402130b29642b570a37183874381438043927132a084909780427097402130b296a296a08670a371838743814380437043927132a084909780213074baa296a086b78371838743814380437043927132a084909780213074baa296a086b78371838743814380437043927132a08490213074ba60a8a296b783978371838743914381438043927132a0849097409340213090a6a276a0b4a8b376a3978387439143b043804332a084909340b3a790a6a276a0b484a381a3b783a8738753a943b043904393b863b853a860a8b3a753a7a0b4b3a4a574a8b3b7835483a8738753b043a0437043427140312130))).map Grid.toRows)
private def box13172_13_gram14_run0 : Option (Grid 12) := box13172_13_gram14_run0Rows.map Grid.ofRows
private theorem box13172_13_gram14_run0_eq : (box13172_13_gram13_left.bind (run row13172Orientation.signs 32 0xa08642b580434231849032402130b29642b592438043423132402130b29642b59243423132402130b29642b59271849097804270974032402130b29642b570a37183874381438043927132a084909780427097402130b296a296a08670a371838743814380437043927132a084909780213074baa296a086b78371838743814380437043927132a084909780213074baa296a086b78371838743814380437043927132a08490213074ba60a8a296b783978371838743914381438043927132a0849097409340213090a6a276a0b4a8b376a3978387439143b043804332a084909340b3a790a6a276a0b484a381a3b783a8738753a943b043904393b863b853a860a8b3a753a7a0b4b3a4a574a8b3b7835483a8738753b043a0437043427140312130)) = box13172_13_gram14_run0 := by decide +kernel

private def box13172_13_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram14_run0.bind (run row13172Orientation.signs 32 0xa08642b580434231849032402130b29642b592438043423132402130b29642b59243423132402130b29642b59271849097804270974032402130b29642b570a37183874381438043927132a084909780427097402130b296a296a08670a371838743814380437043927132a084909780213074baa296a086b78371838743814380437043927132a084909780213074baa296a086b78371838743814380437043927132a08490213074ba60a8a296b783978371838743914381438043927132a0849097409340213090a6a276a0b4a8b376a3978387439143b043804332a084909340))).map Grid.toRows)
private def box13172_13_gram14_run32 : Option (Grid 12) := box13172_13_gram14_run32Rows.map Grid.ofRows
private theorem box13172_13_gram14_run32_eq : (box13172_13_gram14_run0.bind (run row13172Orientation.signs 32 0xa08642b580434231849032402130b29642b592438043423132402130b29642b59243423132402130b29642b59271849097804270974032402130b29642b570a37183874381438043927132a084909780427097402130b296a296a08670a371838743814380437043927132a084909780213074baa296a086b78371838743814380437043927132a084909780213074baa296a086b78371838743814380437043927132a08490213074ba60a8a296b783978371838743914381438043927132a0849097409340213090a6a276a0b4a8b376a3978387439143b043804332a084909340)) = box13172_13_gram14_run32 := by decide +kernel

private def box13172_13_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram14_run32.bind (run row13172Orientation.signs 32 0xa08642b580434231849032402130b29642b592438043423132402130b29642b59243423132402130b29642b59271849097804270974032402130b29642b570a37183874381438043927132a084909780427097402130b296a296a08670a371838743814380437043927132a084909780213074baa296a086b78371838743814380437043927132a084909780213074baa296a086b783718387438143804370439271))).map Grid.toRows)
private def box13172_13_gram14_run64 : Option (Grid 12) := box13172_13_gram14_run64Rows.map Grid.ofRows
private theorem box13172_13_gram14_run64_eq : (box13172_13_gram14_run32.bind (run row13172Orientation.signs 32 0xa08642b580434231849032402130b29642b592438043423132402130b29642b59243423132402130b29642b59271849097804270974032402130b29642b570a37183874381438043927132a084909780427097402130b296a296a08670a371838743814380437043927132a084909780213074baa296a086b78371838743814380437043927132a084909780213074baa296a086b783718387438143804370439271)) = box13172_13_gram14_run64 := by decide +kernel

private def box13172_13_gram14_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram14_run64.bind (run row13172Orientation.signs 32 0xa08642b580434231849032402130b29642b592438043423132402130b29642b59243423132402130b29642b59271849097804270974032402130b29642b570a37183874381438043927132a084909780427097402130b296a296a08670a371838743))).map Grid.toRows)
private def box13172_13_gram14_run96 : Option (Grid 12) := box13172_13_gram14_run96Rows.map Grid.ofRows
private theorem box13172_13_gram14_run96_eq : (box13172_13_gram14_run64.bind (run row13172Orientation.signs 32 0xa08642b580434231849032402130b29642b592438043423132402130b29642b59243423132402130b29642b59271849097804270974032402130b29642b570a37183874381438043927132a084909780427097402130b296a296a08670a371838743)) = box13172_13_gram14_run96 := by decide +kernel

private def box13172_13_gram14_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram14_run96.bind (run row13172Orientation.signs 17 0xa08642b580434231849032402130b29642b592438043423132402130b29642b59243))).map Grid.toRows)
private def box13172_13_gram14_run128 : Option (Grid 12) := box13172_13_gram14_run128Rows.map Grid.ofRows
private theorem box13172_13_gram14_run128_eq : (box13172_13_gram14_run96.bind (run row13172Orientation.signs 17 0xa08642b580434231849032402130b29642b592438043423132402130b29642b59243)) = box13172_13_gram14_run128 := by decide +kernel

private theorem box13172_13_gram14_run : box13172_13_gram13_left.bind (run row13172Orientation.signs 145 0xa08642b580434231849032402130b29642b592438043423132402130b29642b59243423132402130b29642b59271849097804270974032402130b29642b570a37183874381438043927132a084909780427097402130b296a296a08670a371838743814380437043927132a084909780213074baa296a086b78371838743814380437043927132a084909780213074baa296a086b78371838743814380437043927132a08490213074ba60a8a296b783978371838743914381438043927132a0849097409340213090a6a276a0b4a8b376a3978387439143b043804332a084909340b3a790a6a276a0b484a381a3b783a8738753a943b043904393b863b853a860a8b3a753a7a0b4b3a4a574a8b3b7835483a8738753b043a0437043427140312130) = box13172_13_gram14_run128 :=
  run_from_eq row13172Orientation.signs 32 113 0xa08642b580434231849032402130b29642b592438043423132402130b29642b59243423132402130b29642b59271849097804270974032402130b29642b570a37183874381438043927132a084909780427097402130b296a296a08670a371838743814380437043927132a084909780213074baa296a086b78371838743814380437043927132a084909780213074baa296a086b78371838743814380437043927132a08490213074ba60a8a296b783978371838743914381438043927132a0849097409340213090a6a276a0b4a8b376a3978387439143b043804332a084909340b3a790a6a276a0b484a381a3b783a8738753a943b043904393b863b853a860a8b3a753a7a0b4b3a4a574a8b3b7835483a8738753b043a0437043427140312130 box13172_13_gram14_run0_eq (run_from_eq row13172Orientation.signs 32 81 0xa08642b580434231849032402130b29642b592438043423132402130b29642b59243423132402130b29642b59271849097804270974032402130b29642b570a37183874381438043927132a084909780427097402130b296a296a08670a371838743814380437043927132a084909780213074baa296a086b78371838743814380437043927132a084909780213074baa296a086b78371838743814380437043927132a08490213074ba60a8a296b783978371838743914381438043927132a0849097409340213090a6a276a0b4a8b376a3978387439143b043804332a084909340 box13172_13_gram14_run32_eq (run_from_eq row13172Orientation.signs 32 49 0xa08642b580434231849032402130b29642b592438043423132402130b29642b59243423132402130b29642b59271849097804270974032402130b29642b570a37183874381438043927132a084909780427097402130b296a296a08670a371838743814380437043927132a084909780213074baa296a086b78371838743814380437043927132a084909780213074baa296a086b783718387438143804370439271 box13172_13_gram14_run64_eq (run_from_eq row13172Orientation.signs 32 17 0xa08642b580434231849032402130b29642b592438043423132402130b29642b59243423132402130b29642b59271849097804270974032402130b29642b570a37183874381438043927132a084909780427097402130b296a296a08670a371838743 box13172_13_gram14_run96_eq (box13172_13_gram14_run128_eq))))

private def box13172_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram14_run128 0 0 3 10 (-140512109065919) false).map Grid.toRows)
private def box13172_13_gram14_left : Option (Grid 12) := box13172_13_gram14_leftRows.map Grid.ofRows
private theorem box13172_13_gram14_left_eq : splitChild? row13172Orientation.signs box13172_13_gram14_run128 0 0 3 10 (-140512109065919) false = box13172_13_gram14_left := by decide +kernel

private def box13172_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram14_run128 0 0 3 10 (-140512109065919) true).map Grid.toRows)
private def box13172_13_gram14_right : Option (Grid 12) := box13172_13_gram14_rightRows.map Grid.ofRows
private theorem box13172_13_gram14_right_eq : splitChild? row13172Orientation.signs box13172_13_gram14_run128 0 0 3 10 (-140512109065919) true = box13172_13_gram14_right := by decide +kernel

private def box13172_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram14_left.bind (run row13172Orientation.signs 1 0xa043))).map Grid.toRows)
private def box13172_13_gram15_run0 : Option (Grid 12) := box13172_13_gram15_run0Rows.map Grid.ofRows
private theorem box13172_13_gram15_run0_eq : (box13172_13_gram14_left.bind (run row13172Orientation.signs 1 0xa043)) = box13172_13_gram15_run0 := by decide +kernel

private theorem box13172_13_gram15_run : box13172_13_gram14_left.bind (run row13172Orientation.signs 1 0xa043) = box13172_13_gram15_run0 :=
  box13172_13_gram15_run0_eq

def box13172_13_gram15 : Tree 12 := .close 1 0xa043
private theorem box13172_13_gram15_checked : box13172_13_gram15.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box13172_13_gram15_run (by decide +kernel)

private def box13172_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram14_right.bind (run row13172Orientation.signs 32 0x321032a7219792a6a29672b572a3b7837183b243a2439243914381439172a9629271423132a08490978097409340a2302130b3a732a790a6b296a296a08681a370a37183a873a9439243814380434231849032402130))).map Grid.toRows)
private def box13172_13_gram16_run0 : Option (Grid 12) := box13172_13_gram16_run0Rows.map Grid.ofRows
private theorem box13172_13_gram16_run0_eq : (box13172_13_gram14_right.bind (run row13172Orientation.signs 32 0x321032a7219792a6a29672b572a3b7837183b243a2439243914381439172a9629271423132a08490978097409340a2302130b3a732a790a6b296a296a08681a370a37183a873a9439243814380434231849032402130)) = box13172_13_gram16_run0 := by decide +kernel

private def box13172_13_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram16_run0.bind (run row13172Orientation.signs 11 0x321032a7219792a6a29672b572a3b7837183b243a243))).map Grid.toRows)
private def box13172_13_gram16_run32 : Option (Grid 12) := box13172_13_gram16_run32Rows.map Grid.ofRows
private theorem box13172_13_gram16_run32_eq : (box13172_13_gram16_run0.bind (run row13172Orientation.signs 11 0x321032a7219792a6a29672b572a3b7837183b243a243)) = box13172_13_gram16_run32 := by decide +kernel

private theorem box13172_13_gram16_run : box13172_13_gram14_right.bind (run row13172Orientation.signs 43 0x321032a7219792a6a29672b572a3b7837183b243a2439243914381439172a9629271423132a08490978097409340a2302130b3a732a790a6b296a296a08681a370a37183a873a9439243814380434231849032402130) = box13172_13_gram16_run32 :=
  run_from_eq row13172Orientation.signs 32 11 0x321032a7219792a6a29672b572a3b7837183b243a2439243914381439172a9629271423132a08490978097409340a2302130b3a732a790a6b296a296a08681a370a37183a873a9439243814380434231849032402130 box13172_13_gram16_run0_eq (box13172_13_gram16_run32_eq)

def box13172_13_gram16 : Tree 12 := .close 43 0x321032a7219792a6a29672b572a3b7837183b243a2439243914381439172a9629271423132a08490978097409340a2302130b3a732a790a6b296a296a08681a370a37183a873a9439243814380434231849032402130
private theorem box13172_13_gram16_checked : box13172_13_gram16.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box13172_13_gram16_run (by decide +kernel)

def box13172_13_gram14 : Tree 12 := .split 145 0xa08642b580434231849032402130b29642b592438043423132402130b29642b59243423132402130b29642b59271849097804270974032402130b29642b570a37183874381438043927132a084909780427097402130b296a296a08670a371838743814380437043927132a084909780213074baa296a086b78371838743814380437043927132a084909780213074baa296a086b78371838743814380437043927132a08490213074ba60a8a296b783978371838743914381438043927132a0849097409340213090a6a276a0b4a8b376a3978387439143b043804332a084909340b3a790a6a276a0b484a381a3b783a8738753a943b043904393b863b853a860a8b3a753a7a0b4b3a4a574a8b3b7835483a8738753b043a0437043427140312130 3 10 (-140512109065919) box13172_13_gram15 box13172_13_gram16
private theorem box13172_13_gram14_checked : box13172_13_gram14.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram13_left = true :=
  Tree.checkToFrom_split_eq box13172_13_gram14_run box13172_13_gram14_left_eq box13172_13_gram14_right_eq box13172_13_gram15_checked box13172_13_gram16_checked

private def box13172_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram13_right.bind (run row13172Orientation.signs 1 0xa043))).map Grid.toRows)
private def box13172_13_gram17_run0 : Option (Grid 12) := box13172_13_gram17_run0Rows.map Grid.ofRows
private theorem box13172_13_gram17_run0_eq : (box13172_13_gram13_right.bind (run row13172Orientation.signs 1 0xa043)) = box13172_13_gram17_run0 := by decide +kernel

private theorem box13172_13_gram17_run : box13172_13_gram13_right.bind (run row13172Orientation.signs 1 0xa043) = box13172_13_gram17_run0 :=
  box13172_13_gram17_run0_eq

def box13172_13_gram17 : Tree 12 := .close 1 0xa043
private theorem box13172_13_gram17_checked : box13172_13_gram17.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box13172_13_gram17_run (by decide +kernel)

def box13172_13_gram13 : Tree 12 := .split 97 0x53a8b3a753a7b3a4a57484a3b783a87387535480327043ba53a850a8b3a753a7b3a4a574a8b384a3b783a87387534031548043ba53a850a8b3a753a7b3a4a57484a3b783a87387534031548043ba53a850a8b3a753a7a574548084a3b783a873875353a850a853a7a574548084a3a873875390b850a853a7b0a4a5749083548093b850a893b6a0b4b3a484a3a8738753a04343ba63b860b853a7b086b3a4b0a4a5744031548043ba86b950a8b3a4a574a8b386b384a3a873874043bab3a470a3a031 3 4 (95377814026358) box13172_13_gram14 box13172_13_gram17
private theorem box13172_13_gram13_checked : box13172_13_gram13.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box13172_13_gram13_run box13172_13_gram13_left_eq box13172_13_gram13_right_eq box13172_13_gram14_checked box13172_13_gram17_checked

def box13172_13_gram11 : Tree 12 := .split 3 0x63a7a0434031 3 10 (-154369836142182) box13172_13_gram12 box13172_13_gram13
private theorem box13172_13_gram11_checked : box13172_13_gram11.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box13172_13_gram11_run box13172_13_gram11_left_eq box13172_13_gram11_right_eq box13172_13_gram12_checked box13172_13_gram13_checked

def box13172_13_gram1 : Tree 12 := .split 1 0x43a1 3 4 (73896163992327) box13172_13_gram2 box13172_13_gram11
theorem box13172_13_gram1_checked : box13172_13_gram1.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box13172_13_gram1_run box13172_13_gram1_left_eq box13172_13_gram1_right_eq box13172_13_gram2_checked box13172_13_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
