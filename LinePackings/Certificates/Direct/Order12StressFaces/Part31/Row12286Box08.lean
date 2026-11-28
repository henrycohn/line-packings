module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12286 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12286_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12286Pattern row12286Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box12286_8_start : Option (Grid 12) := box12286_8_startRows.map Grid.ofRows
private theorem box12286_8_start_eq : (some (angleStart row12286Pattern row12286Cuts (206743370393976, 207112806300908))) = box12286_8_start := by decide +kernel

private def box12286_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_8_start.bind (run row12286Orientation.signs 12 0x21303210213032102130321021303210b062326065826082))).map Grid.toRows)
private def box12286_8_gram0_run0 : Option (Grid 12) := box12286_8_gram0_run0Rows.map Grid.ofRows
private theorem box12286_8_gram0_run0_eq : (box12286_8_start.bind (run row12286Orientation.signs 12 0x21303210213032102130321021303210b062326065826082)) = box12286_8_gram0_run0 := by decide +kernel

private theorem box12286_8_gram0_run : box12286_8_start.bind (run row12286Orientation.signs 12 0x21303210213032102130321021303210b062326065826082) = box12286_8_gram0_run0 :=
  box12286_8_gram0_run0_eq

private def box12286_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_8_gram0_run0 0 0 6 11 (-113297883259621) false).map Grid.toRows)
private def box12286_8_gram0_left : Option (Grid 12) := box12286_8_gram0_leftRows.map Grid.ofRows
private theorem box12286_8_gram0_left_eq : splitChild? row12286Orientation.signs box12286_8_gram0_run0 0 0 6 11 (-113297883259621) false = box12286_8_gram0_left := by decide +kernel

private def box12286_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_8_gram0_run0 0 0 6 11 (-113297883259621) true).map Grid.toRows)
private def box12286_8_gram0_right : Option (Grid 12) := box12286_8_gram0_rightRows.map Grid.ofRows
private theorem box12286_8_gram0_right_eq : splitChild? row12286Orientation.signs box12286_8_gram0_run0 0 0 6 11 (-113297883259621) true = box12286_8_gram0_right := by decide +kernel

private def box12286_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_8_gram0_left.bind (run row12286Orientation.signs 13 0x514242515142425151424296512092b65086b68564ba65b964b9))).map Grid.toRows)
private def box12286_8_gram1_run0 : Option (Grid 12) := box12286_8_gram1_run0Rows.map Grid.ofRows
private theorem box12286_8_gram1_run0_eq : (box12286_8_gram0_left.bind (run row12286Orientation.signs 13 0x514242515142425151424296512092b65086b68564ba65b964b9)) = box12286_8_gram1_run0 := by decide +kernel

private theorem box12286_8_gram1_run : box12286_8_gram0_left.bind (run row12286Orientation.signs 13 0x514242515142425151424296512092b65086b68564ba65b964b9) = box12286_8_gram1_run0 :=
  box12286_8_gram1_run0_eq

private def box12286_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_8_gram1_run0 0 0 5 6 (93404598331065) false).map Grid.toRows)
private def box12286_8_gram1_left : Option (Grid 12) := box12286_8_gram1_leftRows.map Grid.ofRows
private theorem box12286_8_gram1_left_eq : splitChild? row12286Orientation.signs box12286_8_gram1_run0 0 0 5 6 (93404598331065) false = box12286_8_gram1_left := by decide +kernel

private def box12286_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_8_gram1_run0 0 0 5 6 (93404598331065) true).map Grid.toRows)
private def box12286_8_gram1_right : Option (Grid 12) := box12286_8_gram1_rightRows.map Grid.ofRows
private theorem box12286_8_gram1_right_eq : splitChild? row12286Orientation.signs box12286_8_gram1_run0 0 0 5 6 (93404598331065) true = box12286_8_gram1_right := by decide +kernel

private def box12286_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_8_gram1_left.bind (run row12286Orientation.signs 32 0x61545142645142516130213063203210429651426451613021306320512061a460825062a142514242513260512042965086869564956582608251424251512042966495829592655062))).map Grid.toRows)
private def box12286_8_gram2_run0 : Option (Grid 12) := box12286_8_gram2_run0Rows.map Grid.ofRows
private theorem box12286_8_gram2_run0_eq : (box12286_8_gram1_left.bind (run row12286Orientation.signs 32 0x61545142645142516130213063203210429651426451613021306320512061a460825062a142514242513260512042965086869564956582608251424251512042966495829592655062)) = box12286_8_gram2_run0 := by decide +kernel

private def box12286_8_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_8_gram2_run0.bind (run row12286Orientation.signs 5 0x61545142645142516130))).map Grid.toRows)
private def box12286_8_gram2_run32 : Option (Grid 12) := box12286_8_gram2_run32Rows.map Grid.ofRows
private theorem box12286_8_gram2_run32_eq : (box12286_8_gram2_run0.bind (run row12286Orientation.signs 5 0x61545142645142516130)) = box12286_8_gram2_run32 := by decide +kernel

private theorem box12286_8_gram2_run : box12286_8_gram1_left.bind (run row12286Orientation.signs 37 0x61545142645142516130213063203210429651426451613021306320512061a460825062a142514242513260512042965086869564956582608251424251512042966495829592655062) = box12286_8_gram2_run32 :=
  run_from_eq row12286Orientation.signs 32 5 0x61545142645142516130213063203210429651426451613021306320512061a460825062a142514242513260512042965086869564956582608251424251512042966495829592655062 box12286_8_gram2_run0_eq (box12286_8_gram2_run32_eq)

def box12286_8_gram2 : Tree 12 := .close 37 0x61545142645142516130213063203210429651426451613021306320512061a460825062a142514242513260512042965086869564956582608251424251512042966495829592655062
private theorem box12286_8_gram2_checked : box12286_8_gram2.checkToFrom row12286Orientation.signs (fun _ => false) box12286_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box12286_8_gram2_run (by decide +kernel)

private def box12286_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_8_gram1_right.bind (run row12286Orientation.signs 1 0xb065))).map Grid.toRows)
private def box12286_8_gram3_run0 : Option (Grid 12) := box12286_8_gram3_run0Rows.map Grid.ofRows
private theorem box12286_8_gram3_run0_eq : (box12286_8_gram1_right.bind (run row12286Orientation.signs 1 0xb065)) = box12286_8_gram3_run0 := by decide +kernel

private theorem box12286_8_gram3_run : box12286_8_gram1_right.bind (run row12286Orientation.signs 1 0xb065) = box12286_8_gram3_run0 :=
  box12286_8_gram3_run0_eq

def box12286_8_gram3 : Tree 12 := .close 1 0xb065
private theorem box12286_8_gram3_checked : box12286_8_gram3.checkToFrom row12286Orientation.signs (fun _ => false) box12286_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box12286_8_gram3_run (by decide +kernel)

def box12286_8_gram1 : Tree 12 := .split 13 0x514242515142425151424296512092b65086b68564ba65b964b9 5 6 (93404598331065) box12286_8_gram2 box12286_8_gram3
private theorem box12286_8_gram1_checked : box12286_8_gram1.checkToFrom row12286Orientation.signs (fun _ => false) box12286_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box12286_8_gram1_run box12286_8_gram1_left_eq box12286_8_gram1_right_eq box12286_8_gram2_checked box12286_8_gram3_checked

private def box12286_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_8_gram0_right.bind (run row12286Orientation.signs 3 0x613063203210))).map Grid.toRows)
private def box12286_8_gram4_run0 : Option (Grid 12) := box12286_8_gram4_run0Rows.map Grid.ofRows
private theorem box12286_8_gram4_run0_eq : (box12286_8_gram0_right.bind (run row12286Orientation.signs 3 0x613063203210)) = box12286_8_gram4_run0 := by decide +kernel

private theorem box12286_8_gram4_run : box12286_8_gram0_right.bind (run row12286Orientation.signs 3 0x613063203210) = box12286_8_gram4_run0 :=
  box12286_8_gram4_run0_eq

private def box12286_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_8_gram4_run0 0 0 5 6 (129366020148848) false).map Grid.toRows)
private def box12286_8_gram4_left : Option (Grid 12) := box12286_8_gram4_leftRows.map Grid.ofRows
private theorem box12286_8_gram4_left_eq : splitChild? row12286Orientation.signs box12286_8_gram4_run0 0 0 5 6 (129366020148848) false = box12286_8_gram4_left := by decide +kernel

private def box12286_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_8_gram4_run0 0 0 5 6 (129366020148848) true).map Grid.toRows)
private def box12286_8_gram4_right : Option (Grid 12) := box12286_8_gram4_rightRows.map Grid.ofRows
private theorem box12286_8_gram4_right_eq : splitChild? row12286Orientation.signs box12286_8_gram4_run0 0 0 5 6 (129366020148848) true = box12286_8_gram4_right := by decide +kernel

private def box12286_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_8_gram4_left.bind (run row12286Orientation.signs 1 0x9265))).map Grid.toRows)
private def box12286_8_gram5_run0 : Option (Grid 12) := box12286_8_gram5_run0Rows.map Grid.ofRows
private theorem box12286_8_gram5_run0_eq : (box12286_8_gram4_left.bind (run row12286Orientation.signs 1 0x9265)) = box12286_8_gram5_run0 := by decide +kernel

private theorem box12286_8_gram5_run : box12286_8_gram4_left.bind (run row12286Orientation.signs 1 0x9265) = box12286_8_gram5_run0 :=
  box12286_8_gram5_run0_eq

private def box12286_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_8_gram5_run0 0 0 6 11 (-67764458828857) false).map Grid.toRows)
private def box12286_8_gram5_left : Option (Grid 12) := box12286_8_gram5_leftRows.map Grid.ofRows
private theorem box12286_8_gram5_left_eq : splitChild? row12286Orientation.signs box12286_8_gram5_run0 0 0 6 11 (-67764458828857) false = box12286_8_gram5_left := by decide +kernel

private def box12286_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_8_gram5_run0 0 0 6 11 (-67764458828857) true).map Grid.toRows)
private def box12286_8_gram5_right : Option (Grid 12) := box12286_8_gram5_rightRows.map Grid.ofRows
private theorem box12286_8_gram5_right_eq : splitChild? row12286Orientation.signs box12286_8_gram5_run0 0 0 6 11 (-67764458828857) true = box12286_8_gram5_right := by decide +kernel

private theorem box12286_8_gram6_run : box12286_8_gram5_left.bind (run row12286Orientation.signs 0 0x0) = box12286_8_gram5_left :=
  run_from_zero row12286Orientation.signs 0 box12286_8_gram5_left

private def box12286_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_8_gram5_left 0 0 5 6 (90492627072818) false).map Grid.toRows)
private def box12286_8_gram6_left : Option (Grid 12) := box12286_8_gram6_leftRows.map Grid.ofRows
private theorem box12286_8_gram6_left_eq : splitChild? row12286Orientation.signs box12286_8_gram5_left 0 0 5 6 (90492627072818) false = box12286_8_gram6_left := by decide +kernel

private def box12286_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_8_gram5_left 0 0 5 6 (90492627072818) true).map Grid.toRows)
private def box12286_8_gram6_right : Option (Grid 12) := box12286_8_gram6_rightRows.map Grid.ofRows
private theorem box12286_8_gram6_right_eq : splitChild? row12286Orientation.signs box12286_8_gram5_left 0 0 5 6 (90492627072818) true = box12286_8_gram6_right := by decide +kernel

private def box12286_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_8_gram6_left.bind (run row12286Orientation.signs 32 0x603163206310615451424251321042966451619491525142425161302130632032105142425132602130512060825082506251423260429686956495829592656582608282959265))).map Grid.toRows)
private def box12286_8_gram7_run0 : Option (Grid 12) := box12286_8_gram7_run0Rows.map Grid.ofRows
private theorem box12286_8_gram7_run0_eq : (box12286_8_gram6_left.bind (run row12286Orientation.signs 32 0x603163206310615451424251321042966451619491525142425161302130632032105142425132602130512060825082506251423260429686956495829592656582608282959265)) = box12286_8_gram7_run0 := by decide +kernel

private def box12286_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_8_gram7_run0.bind (run row12286Orientation.signs 4 0x6031632063106154))).map Grid.toRows)
private def box12286_8_gram7_run32 : Option (Grid 12) := box12286_8_gram7_run32Rows.map Grid.ofRows
private theorem box12286_8_gram7_run32_eq : (box12286_8_gram7_run0.bind (run row12286Orientation.signs 4 0x6031632063106154)) = box12286_8_gram7_run32 := by decide +kernel

private theorem box12286_8_gram7_run : box12286_8_gram6_left.bind (run row12286Orientation.signs 36 0x603163206310615451424251321042966451619491525142425161302130632032105142425132602130512060825082506251423260429686956495829592656582608282959265) = box12286_8_gram7_run32 :=
  run_from_eq row12286Orientation.signs 32 4 0x603163206310615451424251321042966451619491525142425161302130632032105142425132602130512060825082506251423260429686956495829592656582608282959265 box12286_8_gram7_run0_eq (box12286_8_gram7_run32_eq)

def box12286_8_gram7 : Tree 12 := .close 36 0x603163206310615451424251321042966451619491525142425161302130632032105142425132602130512060825082506251423260429686956495829592656582608282959265
private theorem box12286_8_gram7_checked : box12286_8_gram7.checkToFrom row12286Orientation.signs (fun _ => false) box12286_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box12286_8_gram7_run (by decide +kernel)

private def box12286_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_8_gram6_right.bind (run row12286Orientation.signs 16 0x51424251213032105142213053603260608251204296508664a5869582959265))).map Grid.toRows)
private def box12286_8_gram8_run0 : Option (Grid 12) := box12286_8_gram8_run0Rows.map Grid.ofRows
private theorem box12286_8_gram8_run0_eq : (box12286_8_gram6_right.bind (run row12286Orientation.signs 16 0x51424251213032105142213053603260608251204296508664a5869582959265)) = box12286_8_gram8_run0 := by decide +kernel

private theorem box12286_8_gram8_run : box12286_8_gram6_right.bind (run row12286Orientation.signs 16 0x51424251213032105142213053603260608251204296508664a5869582959265) = box12286_8_gram8_run0 :=
  box12286_8_gram8_run0_eq

private def box12286_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_8_gram8_run0 0 0 6 11 (-90531171044239) false).map Grid.toRows)
private def box12286_8_gram8_left : Option (Grid 12) := box12286_8_gram8_leftRows.map Grid.ofRows
private theorem box12286_8_gram8_left_eq : splitChild? row12286Orientation.signs box12286_8_gram8_run0 0 0 6 11 (-90531171044239) false = box12286_8_gram8_left := by decide +kernel

private def box12286_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_8_gram8_run0 0 0 6 11 (-90531171044239) true).map Grid.toRows)
private def box12286_8_gram8_right : Option (Grid 12) := box12286_8_gram8_rightRows.map Grid.ofRows
private theorem box12286_8_gram8_right_eq : splitChild? row12286Orientation.signs box12286_8_gram8_run0 0 0 6 11 (-90531171044239) true = box12286_8_gram8_right := by decide +kernel

private def box12286_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_8_gram8_left.bind (run row12286Orientation.signs 7 0xa9b7a7b653865142425163203210))).map Grid.toRows)
private def box12286_8_gram9_run0 : Option (Grid 12) := box12286_8_gram9_run0Rows.map Grid.ofRows
private theorem box12286_8_gram9_run0_eq : (box12286_8_gram8_left.bind (run row12286Orientation.signs 7 0xa9b7a7b653865142425163203210)) = box12286_8_gram9_run0 := by decide +kernel

private theorem box12286_8_gram9_run : box12286_8_gram8_left.bind (run row12286Orientation.signs 7 0xa9b7a7b653865142425163203210) = box12286_8_gram9_run0 :=
  box12286_8_gram9_run0_eq

private def box12286_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_8_gram9_run0 0 0 5 6 (109929323610833) false).map Grid.toRows)
private def box12286_8_gram9_left : Option (Grid 12) := box12286_8_gram9_leftRows.map Grid.ofRows
private theorem box12286_8_gram9_left_eq : splitChild? row12286Orientation.signs box12286_8_gram9_run0 0 0 5 6 (109929323610833) false = box12286_8_gram9_left := by decide +kernel

private def box12286_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_8_gram9_run0 0 0 5 6 (109929323610833) true).map Grid.toRows)
private def box12286_8_gram9_right : Option (Grid 12) := box12286_8_gram9_rightRows.map Grid.ofRows
private theorem box12286_8_gram9_right_eq : splitChild? row12286Orientation.signs box12286_8_gram9_run0 0 0 5 6 (109929323610833) true = box12286_8_gram9_right := by decide +kernel

private def box12286_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_8_gram9_left.bind (run row12286Orientation.signs 24 0x61b7b1a671a6b176a176a1946194645291526152514242512130b120512042963286b0865086869564958295b2659265))).map Grid.toRows)
private def box12286_8_gram10_run0 : Option (Grid 12) := box12286_8_gram10_run0Rows.map Grid.ofRows
private theorem box12286_8_gram10_run0_eq : (box12286_8_gram9_left.bind (run row12286Orientation.signs 24 0x61b7b1a671a6b176a176a1946194645291526152514242512130b120512042963286b0865086869564958295b2659265)) = box12286_8_gram10_run0 := by decide +kernel

private theorem box12286_8_gram10_run : box12286_8_gram9_left.bind (run row12286Orientation.signs 24 0x61b7b1a671a6b176a176a1946194645291526152514242512130b120512042963286b0865086869564958295b2659265) = box12286_8_gram10_run0 :=
  box12286_8_gram10_run0_eq

def box12286_8_gram10 : Tree 12 := .close 24 0x61b7b1a671a6b176a176a1946194645291526152514242512130b120512042963286b0865086869564958295b2659265
private theorem box12286_8_gram10_checked : box12286_8_gram10.checkToFrom row12286Orientation.signs (fun _ => false) box12286_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box12286_8_gram10_run (by decide +kernel)

private def box12286_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_8_gram9_right.bind (run row12286Orientation.signs 7 0x3120328686958295638592655362))).map Grid.toRows)
private def box12286_8_gram11_run0 : Option (Grid 12) := box12286_8_gram11_run0Rows.map Grid.ofRows
private theorem box12286_8_gram11_run0_eq : (box12286_8_gram9_right.bind (run row12286Orientation.signs 7 0x3120328686958295638592655362)) = box12286_8_gram11_run0 := by decide +kernel

private theorem box12286_8_gram11_run : box12286_8_gram9_right.bind (run row12286Orientation.signs 7 0x3120328686958295638592655362) = box12286_8_gram11_run0 :=
  box12286_8_gram11_run0_eq

def box12286_8_gram11 : Tree 12 := .close 7 0x3120328686958295638592655362
private theorem box12286_8_gram11_checked : box12286_8_gram11.checkToFrom row12286Orientation.signs (fun _ => false) box12286_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box12286_8_gram11_run (by decide +kernel)

def box12286_8_gram9 : Tree 12 := .split 7 0xa9b7a7b653865142425163203210 5 6 (109929323610833) box12286_8_gram10 box12286_8_gram11
private theorem box12286_8_gram9_checked : box12286_8_gram9.checkToFrom row12286Orientation.signs (fun _ => false) box12286_8_gram8_left = true :=
  Tree.checkToFrom_split_eq box12286_8_gram9_run box12286_8_gram9_left_eq box12286_8_gram9_right_eq box12286_8_gram10_checked box12286_8_gram11_checked

private def box12286_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_8_gram8_right.bind (run row12286Orientation.signs 4 0xa9b7a7b653866320))).map Grid.toRows)
private def box12286_8_gram12_run0 : Option (Grid 12) := box12286_8_gram12_run0Rows.map Grid.ofRows
private theorem box12286_8_gram12_run0_eq : (box12286_8_gram8_right.bind (run row12286Orientation.signs 4 0xa9b7a7b653866320)) = box12286_8_gram12_run0 := by decide +kernel

private theorem box12286_8_gram12_run : box12286_8_gram8_right.bind (run row12286Orientation.signs 4 0xa9b7a7b653866320) = box12286_8_gram12_run0 :=
  box12286_8_gram12_run0_eq

private def box12286_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_8_gram12_run0 0 0 5 6 (109929323610833) false).map Grid.toRows)
private def box12286_8_gram12_left : Option (Grid 12) := box12286_8_gram12_leftRows.map Grid.ofRows
private theorem box12286_8_gram12_left_eq : splitChild? row12286Orientation.signs box12286_8_gram12_run0 0 0 5 6 (109929323610833) false = box12286_8_gram12_left := by decide +kernel

private def box12286_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_8_gram12_run0 0 0 5 6 (109929323610833) true).map Grid.toRows)
private def box12286_8_gram12_right : Option (Grid 12) := box12286_8_gram12_rightRows.map Grid.ofRows
private theorem box12286_8_gram12_right_eq : splitChild? row12286Orientation.signs box12286_8_gram12_run0 0 0 5 6 (109929323610833) true = box12286_8_gram12_right := by decide +kernel

private def box12286_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_8_gram12_left.bind (run row12286Orientation.signs 22 0xa1b7b1a671a6b176a176a19461946452b152915261525142425121305120b296429632865086869582959265))).map Grid.toRows)
private def box12286_8_gram13_run0 : Option (Grid 12) := box12286_8_gram13_run0Rows.map Grid.ofRows
private theorem box12286_8_gram13_run0_eq : (box12286_8_gram12_left.bind (run row12286Orientation.signs 22 0xa1b7b1a671a6b176a176a19461946452b152915261525142425121305120b296429632865086869582959265)) = box12286_8_gram13_run0 := by decide +kernel

private theorem box12286_8_gram13_run : box12286_8_gram12_left.bind (run row12286Orientation.signs 22 0xa1b7b1a671a6b176a176a19461946452b152915261525142425121305120b296429632865086869582959265) = box12286_8_gram13_run0 :=
  box12286_8_gram13_run0_eq

def box12286_8_gram13 : Tree 12 := .close 22 0xa1b7b1a671a6b176a176a19461946452b152915261525142425121305120b296429632865086869582959265
private theorem box12286_8_gram13_checked : box12286_8_gram13.checkToFrom row12286Orientation.signs (fun _ => false) box12286_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box12286_8_gram13_run (by decide +kernel)

private def box12286_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_8_gram12_right.bind (run row12286Orientation.signs 7 0x3120328686958295638592655362))).map Grid.toRows)
private def box12286_8_gram14_run0 : Option (Grid 12) := box12286_8_gram14_run0Rows.map Grid.ofRows
private theorem box12286_8_gram14_run0_eq : (box12286_8_gram12_right.bind (run row12286Orientation.signs 7 0x3120328686958295638592655362)) = box12286_8_gram14_run0 := by decide +kernel

private theorem box12286_8_gram14_run : box12286_8_gram12_right.bind (run row12286Orientation.signs 7 0x3120328686958295638592655362) = box12286_8_gram14_run0 :=
  box12286_8_gram14_run0_eq

def box12286_8_gram14 : Tree 12 := .close 7 0x3120328686958295638592655362
private theorem box12286_8_gram14_checked : box12286_8_gram14.checkToFrom row12286Orientation.signs (fun _ => false) box12286_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box12286_8_gram14_run (by decide +kernel)

def box12286_8_gram12 : Tree 12 := .split 4 0xa9b7a7b653866320 5 6 (109929323610833) box12286_8_gram13 box12286_8_gram14
private theorem box12286_8_gram12_checked : box12286_8_gram12.checkToFrom row12286Orientation.signs (fun _ => false) box12286_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box12286_8_gram12_run box12286_8_gram12_left_eq box12286_8_gram12_right_eq box12286_8_gram13_checked box12286_8_gram14_checked

def box12286_8_gram8 : Tree 12 := .split 16 0x51424251213032105142213053603260608251204296508664a5869582959265 6 11 (-90531171044239) box12286_8_gram9 box12286_8_gram12
private theorem box12286_8_gram8_checked : box12286_8_gram8.checkToFrom row12286Orientation.signs (fun _ => false) box12286_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box12286_8_gram8_run box12286_8_gram8_left_eq box12286_8_gram8_right_eq box12286_8_gram9_checked box12286_8_gram12_checked

def box12286_8_gram6 : Tree 12 := .split 0 0x0 5 6 (90492627072818) box12286_8_gram7 box12286_8_gram8
private theorem box12286_8_gram6_checked : box12286_8_gram6.checkToFrom row12286Orientation.signs (fun _ => false) box12286_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box12286_8_gram6_run box12286_8_gram6_left_eq box12286_8_gram6_right_eq box12286_8_gram7_checked box12286_8_gram8_checked

private def box12286_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_8_gram5_right.bind (run row12286Orientation.signs 29 0x91a6a19691a4a19491b2a12061b7b197a9b697a6a076b2a591a4a594a132b120a3b7b6a7a9b6a7b670b6b376b2a5a9b7b6a7a7b6b296b086b176))).map Grid.toRows)
private def box12286_8_gram15_run0 : Option (Grid 12) := box12286_8_gram15_run0Rows.map Grid.ofRows
private theorem box12286_8_gram15_run0_eq : (box12286_8_gram5_right.bind (run row12286Orientation.signs 29 0x91a6a19691a4a19491b2a12061b7b197a9b697a6a076b2a591a4a594a132b120a3b7b6a7a9b6a7b670b6b376b2a5a9b7b6a7a7b6b296b086b176)) = box12286_8_gram15_run0 := by decide +kernel

private theorem box12286_8_gram15_run : box12286_8_gram5_right.bind (run row12286Orientation.signs 29 0x91a6a19691a4a19491b2a12061b7b197a9b697a6a076b2a591a4a594a132b120a3b7b6a7a9b6a7b670b6b376b2a5a9b7b6a7a7b6b296b086b176) = box12286_8_gram15_run0 :=
  box12286_8_gram15_run0_eq

def box12286_8_gram15 : Tree 12 := .close 29 0x91a6a19691a4a19491b2a12061b7b197a9b697a6a076b2a591a4a594a132b120a3b7b6a7a9b6a7b670b6b376b2a5a9b7b6a7a7b6b296b086b176
private theorem box12286_8_gram15_checked : box12286_8_gram15.checkToFrom row12286Orientation.signs (fun _ => false) box12286_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box12286_8_gram15_run (by decide +kernel)

def box12286_8_gram5 : Tree 12 := .split 1 0x9265 6 11 (-67764458828857) box12286_8_gram6 box12286_8_gram15
private theorem box12286_8_gram5_checked : box12286_8_gram5.checkToFrom row12286Orientation.signs (fun _ => false) box12286_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box12286_8_gram5_run box12286_8_gram5_left_eq box12286_8_gram5_right_eq box12286_8_gram6_checked box12286_8_gram15_checked

private def box12286_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_8_gram4_right.bind (run row12286Orientation.signs 4 0x64a5b2a5a765a562))).map Grid.toRows)
private def box12286_8_gram16_run0 : Option (Grid 12) := box12286_8_gram16_run0Rows.map Grid.ofRows
private theorem box12286_8_gram16_run0_eq : (box12286_8_gram4_right.bind (run row12286Orientation.signs 4 0x64a5b2a5a765a562)) = box12286_8_gram16_run0 := by decide +kernel

private theorem box12286_8_gram16_run : box12286_8_gram4_right.bind (run row12286Orientation.signs 4 0x64a5b2a5a765a562) = box12286_8_gram16_run0 :=
  box12286_8_gram16_run0_eq

private def box12286_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_8_gram16_run0 0 0 6 11 (-67764458828857) false).map Grid.toRows)
private def box12286_8_gram16_left : Option (Grid 12) := box12286_8_gram16_leftRows.map Grid.ofRows
private theorem box12286_8_gram16_left_eq : splitChild? row12286Orientation.signs box12286_8_gram16_run0 0 0 6 11 (-67764458828857) false = box12286_8_gram16_left := by decide +kernel

private def box12286_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_8_gram16_run0 0 0 6 11 (-67764458828857) true).map Grid.toRows)
private def box12286_8_gram16_right : Option (Grid 12) := box12286_8_gram16_rightRows.map Grid.ofRows
private theorem box12286_8_gram16_right_eq : splitChild? row12286Orientation.signs box12286_8_gram16_run0 0 0 6 11 (-67764458828857) true = box12286_8_gram16_right := by decide +kernel

private def box12286_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_8_gram16_left.bind (run row12286Orientation.signs 32 0xa24121303210a17661a4a1545183536251625142326081606130213032105398a17661a46082a142a13232606130213063203210a3b7429692b542a58295b3859385b865b265926560825362326021306320321065b95398a5b68295b9859385b86560825362213092b586958295b2659265326065b992b5b985b865b265608265b98695b985b86565b9))).map Grid.toRows)
private def box12286_8_gram17_run0 : Option (Grid 12) := box12286_8_gram17_run0Rows.map Grid.ofRows
private theorem box12286_8_gram17_run0_eq : (box12286_8_gram16_left.bind (run row12286Orientation.signs 32 0xa24121303210a17661a4a1545183536251625142326081606130213032105398a17661a46082a142a13232606130213063203210a3b7429692b542a58295b3859385b865b265926560825362326021306320321065b95398a5b68295b9859385b86560825362213092b586958295b2659265326065b992b5b985b865b265608265b98695b985b86565b9)) = box12286_8_gram17_run0 := by decide +kernel

private def box12286_8_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_8_gram17_run0.bind (run row12286Orientation.signs 32 0xa24121303210a17661a4a1545183536251625142326081606130213032105398a17661a46082a142a13232606130213063203210a3b7429692b542a58295b3859385b865b26592656082))).map Grid.toRows)
private def box12286_8_gram17_run32 : Option (Grid 12) := box12286_8_gram17_run32Rows.map Grid.ofRows
private theorem box12286_8_gram17_run32_eq : (box12286_8_gram17_run0.bind (run row12286Orientation.signs 32 0xa24121303210a17661a4a1545183536251625142326081606130213032105398a17661a46082a142a13232606130213063203210a3b7429692b542a58295b3859385b865b26592656082)) = box12286_8_gram17_run32 := by decide +kernel

private def box12286_8_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_8_gram17_run32.bind (run row12286Orientation.signs 5 0xa24121303210a17661a4))).map Grid.toRows)
private def box12286_8_gram17_run64 : Option (Grid 12) := box12286_8_gram17_run64Rows.map Grid.ofRows
private theorem box12286_8_gram17_run64_eq : (box12286_8_gram17_run32.bind (run row12286Orientation.signs 5 0xa24121303210a17661a4)) = box12286_8_gram17_run64 := by decide +kernel

private theorem box12286_8_gram17_run : box12286_8_gram16_left.bind (run row12286Orientation.signs 69 0xa24121303210a17661a4a1545183536251625142326081606130213032105398a17661a46082a142a13232606130213063203210a3b7429692b542a58295b3859385b865b265926560825362326021306320321065b95398a5b68295b9859385b86560825362213092b586958295b2659265326065b992b5b985b865b265608265b98695b985b86565b9) = box12286_8_gram17_run64 :=
  run_from_eq row12286Orientation.signs 32 37 0xa24121303210a17661a4a1545183536251625142326081606130213032105398a17661a46082a142a13232606130213063203210a3b7429692b542a58295b3859385b865b265926560825362326021306320321065b95398a5b68295b9859385b86560825362213092b586958295b2659265326065b992b5b985b865b265608265b98695b985b86565b9 box12286_8_gram17_run0_eq (run_from_eq row12286Orientation.signs 32 5 0xa24121303210a17661a4a1545183536251625142326081606130213032105398a17661a46082a142a13232606130213063203210a3b7429692b542a58295b3859385b865b26592656082 box12286_8_gram17_run32_eq (box12286_8_gram17_run64_eq))

def box12286_8_gram17 : Tree 12 := .close 69 0xa24121303210a17661a4a1545183536251625142326081606130213032105398a17661a46082a142a13232606130213063203210a3b7429692b542a58295b3859385b865b265926560825362326021306320321065b95398a5b68295b9859385b86560825362213092b586958295b2659265326065b992b5b985b865b265608265b98695b985b86565b9
private theorem box12286_8_gram17_checked : box12286_8_gram17.checkToFrom row12286Orientation.signs (fun _ => false) box12286_8_gram16_left = true :=
  Tree.checkToFrom_close_eq box12286_8_gram17_run (by decide +kernel)

private def box12286_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_8_gram16_right.bind (run row12286Orientation.signs 18 0xa19691a461a4a19491b2a132a3b7a9b6a7b6b3769265b12065b9a9b7b6a7a7b6b086b176))).map Grid.toRows)
private def box12286_8_gram18_run0 : Option (Grid 12) := box12286_8_gram18_run0Rows.map Grid.ofRows
private theorem box12286_8_gram18_run0_eq : (box12286_8_gram16_right.bind (run row12286Orientation.signs 18 0xa19691a461a4a19491b2a132a3b7a9b6a7b6b3769265b12065b9a9b7b6a7a7b6b086b176)) = box12286_8_gram18_run0 := by decide +kernel

private theorem box12286_8_gram18_run : box12286_8_gram16_right.bind (run row12286Orientation.signs 18 0xa19691a461a4a19491b2a132a3b7a9b6a7b6b3769265b12065b9a9b7b6a7a7b6b086b176) = box12286_8_gram18_run0 :=
  box12286_8_gram18_run0_eq

def box12286_8_gram18 : Tree 12 := .close 18 0xa19691a461a4a19491b2a132a3b7a9b6a7b6b3769265b12065b9a9b7b6a7a7b6b086b176
private theorem box12286_8_gram18_checked : box12286_8_gram18.checkToFrom row12286Orientation.signs (fun _ => false) box12286_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box12286_8_gram18_run (by decide +kernel)

def box12286_8_gram16 : Tree 12 := .split 4 0x64a5b2a5a765a562 6 11 (-67764458828857) box12286_8_gram17 box12286_8_gram18
private theorem box12286_8_gram16_checked : box12286_8_gram16.checkToFrom row12286Orientation.signs (fun _ => false) box12286_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box12286_8_gram16_run box12286_8_gram16_left_eq box12286_8_gram16_right_eq box12286_8_gram17_checked box12286_8_gram18_checked

def box12286_8_gram4 : Tree 12 := .split 3 0x613063203210 5 6 (129366020148848) box12286_8_gram5 box12286_8_gram16
private theorem box12286_8_gram4_checked : box12286_8_gram4.checkToFrom row12286Orientation.signs (fun _ => false) box12286_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box12286_8_gram4_run box12286_8_gram4_left_eq box12286_8_gram4_right_eq box12286_8_gram5_checked box12286_8_gram16_checked

def box12286_8_gram0 : Tree 12 := .split 12 0x21303210213032102130321021303210b062326065826082 6 11 (-113297883259621) box12286_8_gram1 box12286_8_gram4
private theorem box12286_8_gram0_checked : box12286_8_gram0.checkToFrom row12286Orientation.signs (fun _ => false) box12286_8_start = true :=
  Tree.checkToFrom_split_eq box12286_8_gram0_run box12286_8_gram0_left_eq box12286_8_gram0_right_eq box12286_8_gram1_checked box12286_8_gram4_checked

def box12286_8 : CoherenceTree 12 := .box box12286_8_gram0

theorem box12286_8_checked : box12286_8.withAngles row12286Pattern row12286Orientation.signs row12286Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12286Pattern) (s := row12286Orientation.signs) (cuts := row12286Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box12286_8_gram0)
    box12286_8_start_eq box12286_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
