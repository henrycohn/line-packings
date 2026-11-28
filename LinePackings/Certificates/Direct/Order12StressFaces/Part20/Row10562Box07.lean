module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10562Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10562Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10562 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10562_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10562Pattern row10562Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box10562_7_start : Option (Grid 12) := box10562_7_startRows.map Grid.ofRows
private theorem box10562_7_start_eq : (some (angleStart row10562Pattern row10562Cuts (206373934487043, 206743370393976))) = box10562_7_start := by decide +kernel

private def box10562_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_7_start.bind (run row10562Orientation.signs 9 0x7083213087a3326072a842a8a387a0836582))).map Grid.toRows)
private def box10562_7_gram0_run0 : Option (Grid 12) := box10562_7_gram0_run0Rows.map Grid.ofRows
private theorem box10562_7_gram0_run0_eq : (box10562_7_start.bind (run row10562Orientation.signs 9 0x7083213087a3326072a842a8a387a0836582)) = box10562_7_gram0_run0 := by decide +kernel

private theorem box10562_7_gram0_run : box10562_7_start.bind (run row10562Orientation.signs 9 0x7083213087a3326072a842a8a387a0836582) = box10562_7_gram0_run0 :=
  box10562_7_gram0_run0_eq

private def box10562_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_7_gram0_run0 0 0 4 7 (-113944985933378) false).map Grid.toRows)
private def box10562_7_gram0_left : Option (Grid 12) := box10562_7_gram0_leftRows.map Grid.ofRows
private theorem box10562_7_gram0_left_eq : splitChild? row10562Orientation.signs box10562_7_gram0_run0 0 0 4 7 (-113944985933378) false = box10562_7_gram0_left := by decide +kernel

private def box10562_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_7_gram0_run0 0 0 4 7 (-113944985933378) true).map Grid.toRows)
private def box10562_7_gram0_right : Option (Grid 12) := box10562_7_gram0_rightRows.map Grid.ofRows
private theorem box10562_7_gram0_right_eq : splitChild? row10562Orientation.signs box10562_7_gram0_run0 0 0 4 7 (-113944985933378) true = box10562_7_gram0_right := by decide +kernel

private def box10562_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_7_gram0_left.bind (run row10562Orientation.signs 15 0x438065b885b665b885b665b885b64031438065b8648785b6437140314380))).map Grid.toRows)
private def box10562_7_gram1_run0 : Option (Grid 12) := box10562_7_gram1_run0Rows.map Grid.ofRows
private theorem box10562_7_gram1_run0_eq : (box10562_7_gram0_left.bind (run row10562Orientation.signs 15 0x438065b885b665b885b665b885b64031438065b8648785b6437140314380)) = box10562_7_gram1_run0 := by decide +kernel

private theorem box10562_7_gram1_run : box10562_7_gram0_left.bind (run row10562Orientation.signs 15 0x438065b885b665b885b665b885b64031438065b8648785b6437140314380) = box10562_7_gram1_run0 :=
  box10562_7_gram1_run0_eq

private def box10562_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_7_gram1_run0 0 0 3 4 (89738802450903) false).map Grid.toRows)
private def box10562_7_gram1_left : Option (Grid 12) := box10562_7_gram1_leftRows.map Grid.ofRows
private theorem box10562_7_gram1_left_eq : splitChild? row10562Orientation.signs box10562_7_gram1_run0 0 0 3 4 (89738802450903) false = box10562_7_gram1_left := by decide +kernel

private def box10562_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_7_gram1_run0 0 0 3 4 (89738802450903) true).map Grid.toRows)
private def box10562_7_gram1_right : Option (Grid 12) := box10562_7_gram1_rightRows.map Grid.ofRows
private theorem box10562_7_gram1_right_eq : splitChild? row10562Orientation.signs box10562_7_gram1_run0 0 0 3 4 (89738802450903) true = box10562_7_gram1_right := by decide +kernel

private def box10562_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_7_gram1_left.bind (run row10562Orientation.signs 24 0x4250b1834031548043805082506285b6b38460846483814380434031438065b885b680434031438065b885b680434031))).map Grid.toRows)
private def box10562_7_gram2_run0 : Option (Grid 12) := box10562_7_gram2_run0Rows.map Grid.ofRows
private theorem box10562_7_gram2_run0_eq : (box10562_7_gram1_left.bind (run row10562Orientation.signs 24 0x4250b1834031548043805082506285b6b38460846483814380434031438065b885b680434031438065b885b680434031)) = box10562_7_gram2_run0 := by decide +kernel

private theorem box10562_7_gram2_run : box10562_7_gram1_left.bind (run row10562Orientation.signs 24 0x4250b1834031548043805082506285b6b38460846483814380434031438065b885b680434031438065b885b680434031) = box10562_7_gram2_run0 :=
  box10562_7_gram2_run0_eq

private def box10562_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_7_gram2_run0 0 0 4 7 (-147537798102628) false).map Grid.toRows)
private def box10562_7_gram2_left : Option (Grid 12) := box10562_7_gram2_leftRows.map Grid.ofRows
private theorem box10562_7_gram2_left_eq : splitChild? row10562Orientation.signs box10562_7_gram2_run0 0 0 4 7 (-147537798102628) false = box10562_7_gram2_left := by decide +kernel

private def box10562_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_7_gram2_run0 0 0 4 7 (-147537798102628) true).map Grid.toRows)
private def box10562_7_gram2_right : Option (Grid 12) := box10562_7_gram2_rightRows.map Grid.ofRows
private theorem box10562_7_gram2_right_eq : splitChild? row10562Orientation.signs box10562_7_gram2_run0 0 0 4 7 (-147537798102628) true = box10562_7_gram2_right := by decide +kernel

private def box10562_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_7_gram2_left.bind (run row10562Orientation.signs 32 0x31202187728575a4874354b054a075804380728072a8a087b0a5ba9471847084a97470838743b04340314380a2807430a087b081a0418031a187817470838743))).map Grid.toRows)
private def box10562_7_gram3_run0 : Option (Grid 12) := box10562_7_gram3_run0Rows.map Grid.ofRows
private theorem box10562_7_gram3_run0_eq : (box10562_7_gram2_left.bind (run row10562Orientation.signs 32 0x31202187728575a4874354b054a075804380728072a8a087b0a5ba9471847084a97470838743b04340314380a2807430a087b081a0418031a187817470838743)) = box10562_7_gram3_run0 := by decide +kernel

private theorem box10562_7_gram3_run : box10562_7_gram2_left.bind (run row10562Orientation.signs 32 0x31202187728575a4874354b054a075804380728072a8a087b0a5ba9471847084a97470838743b04340314380a2807430a087b081a0418031a187817470838743) = box10562_7_gram3_run0 :=
  box10562_7_gram3_run0_eq

def box10562_7_gram3 : Tree 12 := .close 32 0x31202187728575a4874354b054a075804380728072a8a087b0a5ba9471847084a97470838743b04340314380a2807430a087b081a0418031a187817470838743
private theorem box10562_7_gram3_checked : box10562_7_gram3.checkToFrom row10562Orientation.signs (fun _ => false) box10562_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box10562_7_gram3_run (by decide +kernel)

private def box10562_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_7_gram2_right.bind (run row10562Orientation.signs 9 0x42102130324042102130ba94a97432404210))).map Grid.toRows)
private def box10562_7_gram4_run0 : Option (Grid 12) := box10562_7_gram4_run0Rows.map Grid.ofRows
private theorem box10562_7_gram4_run0_eq : (box10562_7_gram2_right.bind (run row10562Orientation.signs 9 0x42102130324042102130ba94a97432404210)) = box10562_7_gram4_run0 := by decide +kernel

private theorem box10562_7_gram4_run : box10562_7_gram2_right.bind (run row10562Orientation.signs 9 0x42102130324042102130ba94a97432404210) = box10562_7_gram4_run0 :=
  box10562_7_gram4_run0_eq

private def box10562_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_7_gram4_run0 0 0 3 4 (69104932879493) false).map Grid.toRows)
private def box10562_7_gram4_left : Option (Grid 12) := box10562_7_gram4_leftRows.map Grid.ofRows
private theorem box10562_7_gram4_left_eq : splitChild? row10562Orientation.signs box10562_7_gram4_run0 0 0 3 4 (69104932879493) false = box10562_7_gram4_left := by decide +kernel

private def box10562_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_7_gram4_run0 0 0 3 4 (69104932879493) true).map Grid.toRows)
private def box10562_7_gram4_right : Option (Grid 12) := box10562_7_gram4_rightRows.map Grid.ofRows
private theorem box10562_7_gram4_right_eq : splitChild? row10562Orientation.signs box10562_7_gram4_run0 0 0 3 4 (69104932879493) true = box10562_7_gram4_right := by decide +kernel

private def box10562_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_7_gram4_left.bind (run row10562Orientation.signs 22 0xb2a5a2747263b243769132414231438042803280425021304210321076946184648321834083814380433240))).map Grid.toRows)
private def box10562_7_gram5_run0 : Option (Grid 12) := box10562_7_gram5_run0Rows.map Grid.ofRows
private theorem box10562_7_gram5_run0_eq : (box10562_7_gram4_left.bind (run row10562Orientation.signs 22 0xb2a5a2747263b243769132414231438042803280425021304210321076946184648321834083814380433240)) = box10562_7_gram5_run0 := by decide +kernel

private theorem box10562_7_gram5_run : box10562_7_gram4_left.bind (run row10562Orientation.signs 22 0xb2a5a2747263b243769132414231438042803280425021304210321076946184648321834083814380433240) = box10562_7_gram5_run0 :=
  box10562_7_gram5_run0_eq

def box10562_7_gram5 : Tree 12 := .close 22 0xb2a5a2747263b243769132414231438042803280425021304210321076946184648321834083814380433240
private theorem box10562_7_gram5_checked : box10562_7_gram5.checkToFrom row10562Orientation.signs (fun _ => false) box10562_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box10562_7_gram5_run (by decide +kernel)

private def box10562_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_7_gram4_right.bind (run row10562Orientation.signs 10 0x4082823142312130421032102183324042104031))).map Grid.toRows)
private def box10562_7_gram6_run0 : Option (Grid 12) := box10562_7_gram6_run0Rows.map Grid.ofRows
private theorem box10562_7_gram6_run0_eq : (box10562_7_gram4_right.bind (run row10562Orientation.signs 10 0x4082823142312130421032102183324042104031)) = box10562_7_gram6_run0 := by decide +kernel

private theorem box10562_7_gram6_run : box10562_7_gram4_right.bind (run row10562Orientation.signs 10 0x4082823142312130421032102183324042104031) = box10562_7_gram6_run0 :=
  box10562_7_gram6_run0_eq

def box10562_7_gram6 : Tree 12 := .close 10 0x4082823142312130421032102183324042104031
private theorem box10562_7_gram6_checked : box10562_7_gram6.checkToFrom row10562Orientation.signs (fun _ => false) box10562_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box10562_7_gram6_run (by decide +kernel)

def box10562_7_gram4 : Tree 12 := .split 9 0x42102130324042102130ba94a97432404210 3 4 (69104932879493) box10562_7_gram5 box10562_7_gram6
private theorem box10562_7_gram4_checked : box10562_7_gram4.checkToFrom row10562Orientation.signs (fun _ => false) box10562_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box10562_7_gram4_run box10562_7_gram4_left_eq box10562_7_gram4_right_eq box10562_7_gram5_checked box10562_7_gram6_checked

def box10562_7_gram2 : Tree 12 := .split 24 0x4250b1834031548043805082506285b6b38460846483814380434031438065b885b680434031438065b885b680434031 4 7 (-147537798102628) box10562_7_gram3 box10562_7_gram4
private theorem box10562_7_gram2_checked : box10562_7_gram2.checkToFrom row10562Orientation.signs (fun _ => false) box10562_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box10562_7_gram2_run box10562_7_gram2_left_eq box10562_7_gram2_right_eq box10562_7_gram3_checked box10562_7_gram4_checked

private def box10562_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_7_gram1_right.bind (run row10562Orientation.signs 25 0x4082827142317280425021304210321072a82187a8b5ba94a974874381437043508250624031743072304310608470434031))).map Grid.toRows)
private def box10562_7_gram7_run0 : Option (Grid 12) := box10562_7_gram7_run0Rows.map Grid.ofRows
private theorem box10562_7_gram7_run0_eq : (box10562_7_gram1_right.bind (run row10562Orientation.signs 25 0x4082827142317280425021304210321072a82187a8b5ba94a974874381437043508250624031743072304310608470434031)) = box10562_7_gram7_run0 := by decide +kernel

private theorem box10562_7_gram7_run : box10562_7_gram1_right.bind (run row10562Orientation.signs 25 0x4082827142317280425021304210321072a82187a8b5ba94a974874381437043508250624031743072304310608470434031) = box10562_7_gram7_run0 :=
  box10562_7_gram7_run0_eq

def box10562_7_gram7 : Tree 12 := .close 25 0x4082827142317280425021304210321072a82187a8b5ba94a974874381437043508250624031743072304310608470434031
private theorem box10562_7_gram7_checked : box10562_7_gram7.checkToFrom row10562Orientation.signs (fun _ => false) box10562_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box10562_7_gram7_run (by decide +kernel)

def box10562_7_gram1 : Tree 12 := .split 15 0x438065b885b665b885b665b885b64031438065b8648785b6437140314380 3 4 (89738802450903) box10562_7_gram2 box10562_7_gram7
private theorem box10562_7_gram1_checked : box10562_7_gram1.checkToFrom row10562Orientation.signs (fun _ => false) box10562_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box10562_7_gram1_run box10562_7_gram1_left_eq box10562_7_gram1_right_eq box10562_7_gram2_checked box10562_7_gram7_checked

private def box10562_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_7_gram0_right.bind (run row10562Orientation.signs 30 0x65b885b64031431065b885b640314380431065b885b640314380431065b885b640314380431065b885b6403143804310a2b5b7a5ba94a97440314380))).map Grid.toRows)
private def box10562_7_gram8_run0 : Option (Grid 12) := box10562_7_gram8_run0Rows.map Grid.ofRows
private theorem box10562_7_gram8_run0_eq : (box10562_7_gram0_right.bind (run row10562Orientation.signs 30 0x65b885b64031431065b885b640314380431065b885b640314380431065b885b640314380431065b885b6403143804310a2b5b7a5ba94a97440314380)) = box10562_7_gram8_run0 := by decide +kernel

private theorem box10562_7_gram8_run : box10562_7_gram0_right.bind (run row10562Orientation.signs 30 0x65b885b64031431065b885b640314380431065b885b640314380431065b885b640314380431065b885b6403143804310a2b5b7a5ba94a97440314380) = box10562_7_gram8_run0 :=
  box10562_7_gram8_run0_eq

private def box10562_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_7_gram8_run0 0 0 3 4 (93671218233740) false).map Grid.toRows)
private def box10562_7_gram8_left : Option (Grid 12) := box10562_7_gram8_leftRows.map Grid.ofRows
private theorem box10562_7_gram8_left_eq : splitChild? row10562Orientation.signs box10562_7_gram8_run0 0 0 3 4 (93671218233740) false = box10562_7_gram8_left := by decide +kernel

private def box10562_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_7_gram8_run0 0 0 3 4 (93671218233740) true).map Grid.toRows)
private def box10562_7_gram8_right : Option (Grid 12) := box10562_7_gram8_rightRows.map Grid.ofRows
private theorem box10562_7_gram8_right_eq : splitChild? row10562Orientation.signs box10562_7_gram8_run0 0 0 3 4 (93671218233740) true = box10562_7_gram8_right := by decide +kernel

private def box10562_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_7_gram8_left.bind (run row10562Orientation.signs 24 0xb18350626032b791803140314380a694b384618460846483b183814340314380a6b5ba854031438065b885b6b3844031))).map Grid.toRows)
private def box10562_7_gram9_run0 : Option (Grid 12) := box10562_7_gram9_run0Rows.map Grid.ofRows
private theorem box10562_7_gram9_run0_eq : (box10562_7_gram8_left.bind (run row10562Orientation.signs 24 0xb18350626032b791803140314380a694b384618460846483b183814340314380a6b5ba854031438065b885b6b3844031)) = box10562_7_gram9_run0 := by decide +kernel

private theorem box10562_7_gram9_run : box10562_7_gram8_left.bind (run row10562Orientation.signs 24 0xb18350626032b791803140314380a694b384618460846483b183814340314380a6b5ba854031438065b885b6b3844031) = box10562_7_gram9_run0 :=
  box10562_7_gram9_run0_eq

private def box10562_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_7_gram9_run0 0 0 4 7 (-67545793703079) false).map Grid.toRows)
private def box10562_7_gram9_left : Option (Grid 12) := box10562_7_gram9_leftRows.map Grid.ofRows
private theorem box10562_7_gram9_left_eq : splitChild? row10562Orientation.signs box10562_7_gram9_run0 0 0 4 7 (-67545793703079) false = box10562_7_gram9_left := by decide +kernel

private def box10562_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_7_gram9_run0 0 0 4 7 (-67545793703079) true).map Grid.toRows)
private def box10562_7_gram9_right : Option (Grid 12) := box10562_7_gram9_rightRows.map Grid.ofRows
private theorem box10562_7_gram9_right_eq : splitChild? row10562Orientation.signs box10562_7_gram9_run0 0 0 4 7 (-67545793703079) true = box10562_7_gram9_right := by decide +kernel

private theorem box10562_7_gram10_run : box10562_7_gram9_left.bind (run row10562Orientation.signs 0 0x0) = box10562_7_gram9_left :=
  run_from_zero row10562Orientation.signs 0 box10562_7_gram9_left

private def box10562_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_7_gram9_left 0 0 4 7 (-90745389818229) false).map Grid.toRows)
private def box10562_7_gram10_left : Option (Grid 12) := box10562_7_gram10_leftRows.map Grid.ofRows
private theorem box10562_7_gram10_left_eq : splitChild? row10562Orientation.signs box10562_7_gram9_left 0 0 4 7 (-90745389818229) false = box10562_7_gram10_left := by decide +kernel

private def box10562_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_7_gram9_left 0 0 4 7 (-90745389818229) true).map Grid.toRows)
private def box10562_7_gram10_right : Option (Grid 12) := box10562_7_gram10_rightRows.map Grid.ofRows
private theorem box10562_7_gram10_right_eq : splitChild? row10562Orientation.signs box10562_7_gram9_left 0 0 4 7 (-90745389818229) true = box10562_7_gram10_right := by decide +kernel

private def box10562_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_7_gram10_left.bind (run row10562Orientation.signs 26 0xba80ba5080bab0a8a0b5b0a5b0435082a041b34085bab0a5a174a0825082a041a197ba85a28591a485baa197a8b5ba94a974a174))).map Grid.toRows)
private def box10562_7_gram11_run0 : Option (Grid 12) := box10562_7_gram11_run0Rows.map Grid.ofRows
private theorem box10562_7_gram11_run0_eq : (box10562_7_gram10_left.bind (run row10562Orientation.signs 26 0xba80ba5080bab0a8a0b5b0a5b0435082a041b34085bab0a5a174a0825082a041a197ba85a28591a485baa197a8b5ba94a974a174)) = box10562_7_gram11_run0 := by decide +kernel

private theorem box10562_7_gram11_run : box10562_7_gram10_left.bind (run row10562Orientation.signs 26 0xba80ba5080bab0a8a0b5b0a5b0435082a041b34085bab0a5a174a0825082a041a197ba85a28591a485baa197a8b5ba94a974a174) = box10562_7_gram11_run0 :=
  box10562_7_gram11_run0_eq

def box10562_7_gram11 : Tree 12 := .close 26 0xba80ba5080bab0a8a0b5b0a5b0435082a041b34085bab0a5a174a0825082a041a197ba85a28591a485baa197a8b5ba94a974a174
private theorem box10562_7_gram11_checked : box10562_7_gram11.checkToFrom row10562Orientation.signs (fun _ => false) box10562_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box10562_7_gram11_run (by decide +kernel)

private def box10562_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_7_gram10_right.bind (run row10562Orientation.signs 30 0x82b58231324021304210321042b921b932b885b6b2a565b292b1b291a280213032b8b2a5a082a28032606032a041326060a891a4a174a041a197a974))).map Grid.toRows)
private def box10562_7_gram12_run0 : Option (Grid 12) := box10562_7_gram12_run0Rows.map Grid.ofRows
private theorem box10562_7_gram12_run0_eq : (box10562_7_gram10_right.bind (run row10562Orientation.signs 30 0x82b58231324021304210321042b921b932b885b6b2a565b292b1b291a280213032b8b2a5a082a28032606032a041326060a891a4a174a041a197a974)) = box10562_7_gram12_run0 := by decide +kernel

private theorem box10562_7_gram12_run : box10562_7_gram10_right.bind (run row10562Orientation.signs 30 0x82b58231324021304210321042b921b932b885b6b2a565b292b1b291a280213032b8b2a5a082a28032606032a041326060a891a4a174a041a197a974) = box10562_7_gram12_run0 :=
  box10562_7_gram12_run0_eq

def box10562_7_gram12 : Tree 12 := .close 30 0x82b58231324021304210321042b921b932b885b6b2a565b292b1b291a280213032b8b2a5a082a28032606032a041326060a891a4a174a041a197a974
private theorem box10562_7_gram12_checked : box10562_7_gram12.checkToFrom row10562Orientation.signs (fun _ => false) box10562_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box10562_7_gram12_run (by decide +kernel)

def box10562_7_gram10 : Tree 12 := .split 0 0x0 4 7 (-90745389818229) box10562_7_gram11 box10562_7_gram12
private theorem box10562_7_gram10_checked : box10562_7_gram10.checkToFrom row10562Orientation.signs (fun _ => false) box10562_7_gram9_left = true :=
  Tree.checkToFrom_split_eq box10562_7_gram10_run box10562_7_gram10_left_eq box10562_7_gram10_right_eq box10562_7_gram11_checked box10562_7_gram12_checked

private def box10562_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_7_gram9_right.bind (run row10562Orientation.signs 21 0x60747064647360737643704376914031438064706170713074a976b86084a97480736073764370438741))).map Grid.toRows)
private def box10562_7_gram13_run0 : Option (Grid 12) := box10562_7_gram13_run0Rows.map Grid.ofRows
private theorem box10562_7_gram13_run0_eq : (box10562_7_gram9_right.bind (run row10562Orientation.signs 21 0x60747064647360737643704376914031438064706170713074a976b86084a97480736073764370438741)) = box10562_7_gram13_run0 := by decide +kernel

private theorem box10562_7_gram13_run : box10562_7_gram9_right.bind (run row10562Orientation.signs 21 0x60747064647360737643704376914031438064706170713074a976b86084a97480736073764370438741) = box10562_7_gram13_run0 :=
  box10562_7_gram13_run0_eq

def box10562_7_gram13 : Tree 12 := .close 21 0x60747064647360737643704376914031438064706170713074a976b86084a97480736073764370438741
private theorem box10562_7_gram13_checked : box10562_7_gram13.checkToFrom row10562Orientation.signs (fun _ => false) box10562_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box10562_7_gram13_run (by decide +kernel)

def box10562_7_gram9 : Tree 12 := .split 24 0xb18350626032b791803140314380a694b384618460846483b183814340314380a6b5ba854031438065b885b6b3844031 4 7 (-67545793703079) box10562_7_gram10 box10562_7_gram13
private theorem box10562_7_gram9_checked : box10562_7_gram9.checkToFrom row10562Orientation.signs (fun _ => false) box10562_7_gram8_left = true :=
  Tree.checkToFrom_split_eq box10562_7_gram9_run box10562_7_gram9_left_eq box10562_7_gram9_right_eq box10562_7_gram10_checked box10562_7_gram13_checked

private def box10562_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_7_gram8_right.bind (run row10562Orientation.signs 25 0x4310408242314250324021304310804350825062403132604310421085b68043604360324031431065b885b6649340314310))).map Grid.toRows)
private def box10562_7_gram14_run0 : Option (Grid 12) := box10562_7_gram14_run0Rows.map Grid.ofRows
private theorem box10562_7_gram14_run0_eq : (box10562_7_gram8_right.bind (run row10562Orientation.signs 25 0x4310408242314250324021304310804350825062403132604310421085b68043604360324031431065b885b6649340314310)) = box10562_7_gram14_run0 := by decide +kernel

private theorem box10562_7_gram14_run : box10562_7_gram8_right.bind (run row10562Orientation.signs 25 0x4310408242314250324021304310804350825062403132604310421085b68043604360324031431065b885b6649340314310) = box10562_7_gram14_run0 :=
  box10562_7_gram14_run0_eq

def box10562_7_gram14 : Tree 12 := .close 25 0x4310408242314250324021304310804350825062403132604310421085b68043604360324031431065b885b6649340314310
private theorem box10562_7_gram14_checked : box10562_7_gram14.checkToFrom row10562Orientation.signs (fun _ => false) box10562_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box10562_7_gram14_run (by decide +kernel)

def box10562_7_gram8 : Tree 12 := .split 30 0x65b885b64031431065b885b640314380431065b885b640314380431065b885b640314380431065b885b6403143804310a2b5b7a5ba94a97440314380 3 4 (93671218233740) box10562_7_gram9 box10562_7_gram14
private theorem box10562_7_gram8_checked : box10562_7_gram8.checkToFrom row10562Orientation.signs (fun _ => false) box10562_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box10562_7_gram8_run box10562_7_gram8_left_eq box10562_7_gram8_right_eq box10562_7_gram9_checked box10562_7_gram14_checked

def box10562_7_gram0 : Tree 12 := .split 9 0x7083213087a3326072a842a8a387a0836582 4 7 (-113944985933378) box10562_7_gram1 box10562_7_gram8
private theorem box10562_7_gram0_checked : box10562_7_gram0.checkToFrom row10562Orientation.signs (fun _ => false) box10562_7_start = true :=
  Tree.checkToFrom_split_eq box10562_7_gram0_run box10562_7_gram0_left_eq box10562_7_gram0_right_eq box10562_7_gram1_checked box10562_7_gram8_checked

def box10562_7 : CoherenceTree 12 := .box box10562_7_gram0

theorem box10562_7_checked : box10562_7.withAngles row10562Pattern row10562Orientation.signs row10562Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10562Pattern) (s := row10562Orientation.signs) (cuts := row10562Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box10562_7_gram0)
    box10562_7_start_eq box10562_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
