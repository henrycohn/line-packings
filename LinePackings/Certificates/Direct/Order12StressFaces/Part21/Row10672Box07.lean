module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10672Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10672Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10672 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10672_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10672Pattern row10672Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box10672_7_start : Option (Grid 12) := box10672_7_startRows.map Grid.ofRows
private theorem box10672_7_start_eq : (some (angleStart row10672Pattern row10672Cuts (206373934487043, 206743370393976))) = box10672_7_start := by decide +kernel

private def box10672_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_7_start.bind (run row10672Orientation.signs 6 0x213032102130321090834391))).map Grid.toRows)
private def box10672_7_gram0_run0 : Option (Grid 12) := box10672_7_gram0_run0Rows.map Grid.ofRows
private theorem box10672_7_gram0_run0_eq : (box10672_7_start.bind (run row10672Orientation.signs 6 0x213032102130321090834391)) = box10672_7_gram0_run0 := by decide +kernel

private theorem box10672_7_gram0_run : box10672_7_start.bind (run row10672Orientation.signs 6 0x213032102130321090834391) = box10672_7_gram0_run0 :=
  box10672_7_gram0_run0_eq

private def box10672_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_7_gram0_run0 0 0 1 10 (116139792878994) false).map Grid.toRows)
private def box10672_7_gram0_left : Option (Grid 12) := box10672_7_gram0_leftRows.map Grid.ofRows
private theorem box10672_7_gram0_left_eq : splitChild? row10672Orientation.signs box10672_7_gram0_run0 0 0 1 10 (116139792878994) false = box10672_7_gram0_left := by decide +kernel

private def box10672_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_7_gram0_run0 0 0 1 10 (116139792878994) true).map Grid.toRows)
private def box10672_7_gram0_right : Option (Grid 12) := box10672_7_gram0_rightRows.map Grid.ofRows
private theorem box10672_7_gram0_right_eq : splitChild? row10672Orientation.signs box10672_7_gram0_run0 0 0 1 10 (116139792878994) true = box10672_7_gram0_right := by decide +kernel

private def box10672_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_7_gram0_left.bind (run row10672Orientation.signs 7 0x8143431040314310403143104031))).map Grid.toRows)
private def box10672_7_gram1_run0 : Option (Grid 12) := box10672_7_gram1_run0Rows.map Grid.ofRows
private theorem box10672_7_gram1_run0_eq : (box10672_7_gram0_left.bind (run row10672Orientation.signs 7 0x8143431040314310403143104031)) = box10672_7_gram1_run0 := by decide +kernel

private theorem box10672_7_gram1_run : box10672_7_gram0_left.bind (run row10672Orientation.signs 7 0x8143431040314310403143104031) = box10672_7_gram1_run0 :=
  box10672_7_gram1_run0_eq

private def box10672_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_7_gram1_run0 0 0 1 8 (150661472893375) false).map Grid.toRows)
private def box10672_7_gram1_left : Option (Grid 12) := box10672_7_gram1_leftRows.map Grid.ofRows
private theorem box10672_7_gram1_left_eq : splitChild? row10672Orientation.signs box10672_7_gram1_run0 0 0 1 8 (150661472893375) false = box10672_7_gram1_left := by decide +kernel

private def box10672_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_7_gram1_run0 0 0 1 8 (150661472893375) true).map Grid.toRows)
private def box10672_7_gram1_right : Option (Grid 12) := box10672_7_gram1_rightRows.map Grid.ofRows
private theorem box10672_7_gram1_right_eq : splitChild? row10672Orientation.signs box10672_7_gram1_run0 0 0 1 8 (150661472893375) true = box10672_7_gram1_right := by decide +kernel

private def box10672_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_7_gram1_left.bind (run row10672Orientation.signs 5 0x30414380804140314381))).map Grid.toRows)
private def box10672_7_gram2_run0 : Option (Grid 12) := box10672_7_gram2_run0Rows.map Grid.ofRows
private theorem box10672_7_gram2_run0_eq : (box10672_7_gram1_left.bind (run row10672Orientation.signs 5 0x30414380804140314381)) = box10672_7_gram2_run0 := by decide +kernel

private theorem box10672_7_gram2_run : box10672_7_gram1_left.bind (run row10672Orientation.signs 5 0x30414380804140314381) = box10672_7_gram2_run0 :=
  box10672_7_gram2_run0_eq

def box10672_7_gram2 : Tree 12 := .close 5 0x30414380804140314381
private theorem box10672_7_gram2_checked : box10672_7_gram2.checkToFrom row10672Orientation.signs (fun _ => false) box10672_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box10672_7_gram2_run (by decide +kernel)

private def box10672_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_7_gram1_right.bind (run row10672Orientation.signs 2 0x43919184))).map Grid.toRows)
private def box10672_7_gram3_run0 : Option (Grid 12) := box10672_7_gram3_run0Rows.map Grid.ofRows
private theorem box10672_7_gram3_run0_eq : (box10672_7_gram1_right.bind (run row10672Orientation.signs 2 0x43919184)) = box10672_7_gram3_run0 := by decide +kernel

private theorem box10672_7_gram3_run : box10672_7_gram1_right.bind (run row10672Orientation.signs 2 0x43919184) = box10672_7_gram3_run0 :=
  box10672_7_gram3_run0_eq

private def box10672_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_7_gram3_run0 0 0 1 10 (70838004121503) false).map Grid.toRows)
private def box10672_7_gram3_left : Option (Grid 12) := box10672_7_gram3_leftRows.map Grid.ofRows
private theorem box10672_7_gram3_left_eq : splitChild? row10672Orientation.signs box10672_7_gram3_run0 0 0 1 10 (70838004121503) false = box10672_7_gram3_left := by decide +kernel

private def box10672_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_7_gram3_run0 0 0 1 10 (70838004121503) true).map Grid.toRows)
private def box10672_7_gram3_right : Option (Grid 12) := box10672_7_gram3_rightRows.map Grid.ofRows
private theorem box10672_7_gram3_right_eq : splitChild? row10672Orientation.signs box10672_7_gram3_run0 0 0 1 10 (70838004121503) true = box10672_7_gram3_right := by decide +kernel

private def box10672_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_7_gram3_left.bind (run row10672Orientation.signs 6 0x64a864a9a971a791a971a041))).map Grid.toRows)
private def box10672_7_gram4_run0 : Option (Grid 12) := box10672_7_gram4_run0Rows.map Grid.ofRows
private theorem box10672_7_gram4_run0_eq : (box10672_7_gram3_left.bind (run row10672Orientation.signs 6 0x64a864a9a971a791a971a041)) = box10672_7_gram4_run0 := by decide +kernel

private theorem box10672_7_gram4_run : box10672_7_gram3_left.bind (run row10672Orientation.signs 6 0x64a864a9a971a791a971a041) = box10672_7_gram4_run0 :=
  box10672_7_gram4_run0_eq

private def box10672_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_7_gram4_run0 0 0 1 8 (178702421643675) false).map Grid.toRows)
private def box10672_7_gram4_left : Option (Grid 12) := box10672_7_gram4_leftRows.map Grid.ofRows
private theorem box10672_7_gram4_left_eq : splitChild? row10672Orientation.signs box10672_7_gram4_run0 0 0 1 8 (178702421643675) false = box10672_7_gram4_left := by decide +kernel

private def box10672_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_7_gram4_run0 0 0 1 8 (178702421643675) true).map Grid.toRows)
private def box10672_7_gram4_right : Option (Grid 12) := box10672_7_gram4_rightRows.map Grid.ofRows
private theorem box10672_7_gram4_right_eq : splitChild? row10672Orientation.signs box10672_7_gram4_run0 0 0 1 8 (178702421643675) true = box10672_7_gram4_right := by decide +kernel

private def box10672_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_7_gram4_left.bind (run row10672Orientation.signs 12 0x431040988094906292a143914031918460a24381a0818031))).map Grid.toRows)
private def box10672_7_gram5_run0 : Option (Grid 12) := box10672_7_gram5_run0Rows.map Grid.ofRows
private theorem box10672_7_gram5_run0_eq : (box10672_7_gram4_left.bind (run row10672Orientation.signs 12 0x431040988094906292a143914031918460a24381a0818031)) = box10672_7_gram5_run0 := by decide +kernel

private theorem box10672_7_gram5_run : box10672_7_gram4_left.bind (run row10672Orientation.signs 12 0x431040988094906292a143914031918460a24381a0818031) = box10672_7_gram5_run0 :=
  box10672_7_gram5_run0_eq

def box10672_7_gram5 : Tree 12 := .close 12 0x431040988094906292a143914031918460a24381a0818031
private theorem box10672_7_gram5_checked : box10672_7_gram5.checkToFrom row10672Orientation.signs (fun _ => false) box10672_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box10672_7_gram5_run (by decide +kernel)

private def box10672_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_7_gram4_right.bind (run row10672Orientation.signs 13 0x726172312130321061a72176719372a1a79161a9619761a49184))).map Grid.toRows)
private def box10672_7_gram6_run0 : Option (Grid 12) := box10672_7_gram6_run0Rows.map Grid.ofRows
private theorem box10672_7_gram6_run0_eq : (box10672_7_gram4_right.bind (run row10672Orientation.signs 13 0x726172312130321061a72176719372a1a79161a9619761a49184)) = box10672_7_gram6_run0 := by decide +kernel

private theorem box10672_7_gram6_run : box10672_7_gram4_right.bind (run row10672Orientation.signs 13 0x726172312130321061a72176719372a1a79161a9619761a49184) = box10672_7_gram6_run0 :=
  box10672_7_gram6_run0_eq

def box10672_7_gram6 : Tree 12 := .close 13 0x726172312130321061a72176719372a1a79161a9619761a49184
private theorem box10672_7_gram6_checked : box10672_7_gram6.checkToFrom row10672Orientation.signs (fun _ => false) box10672_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box10672_7_gram6_run (by decide +kernel)

def box10672_7_gram4 : Tree 12 := .split 6 0x64a864a9a971a791a971a041 1 8 (178702421643675) box10672_7_gram5 box10672_7_gram6
private theorem box10672_7_gram4_checked : box10672_7_gram4.checkToFrom row10672Orientation.signs (fun _ => false) box10672_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box10672_7_gram4_run box10672_7_gram4_left_eq box10672_7_gram4_right_eq box10672_7_gram5_checked box10672_7_gram6_checked

private def box10672_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_7_gram3_right.bind (run row10672Orientation.signs 6 0x4310a791a041403143104031))).map Grid.toRows)
private def box10672_7_gram7_run0 : Option (Grid 12) := box10672_7_gram7_run0Rows.map Grid.ofRows
private theorem box10672_7_gram7_run0_eq : (box10672_7_gram3_right.bind (run row10672Orientation.signs 6 0x4310a791a041403143104031)) = box10672_7_gram7_run0 := by decide +kernel

private theorem box10672_7_gram7_run : box10672_7_gram3_right.bind (run row10672Orientation.signs 6 0x4310a791a041403143104031) = box10672_7_gram7_run0 :=
  box10672_7_gram7_run0_eq

private def box10672_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_7_gram7_run0 0 0 1 8 (178702421643675) false).map Grid.toRows)
private def box10672_7_gram7_left : Option (Grid 12) := box10672_7_gram7_leftRows.map Grid.ofRows
private theorem box10672_7_gram7_left_eq : splitChild? row10672Orientation.signs box10672_7_gram7_run0 0 0 1 8 (178702421643675) false = box10672_7_gram7_left := by decide +kernel

private def box10672_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_7_gram7_run0 0 0 1 8 (178702421643675) true).map Grid.toRows)
private def box10672_7_gram7_right : Option (Grid 12) := box10672_7_gram7_rightRows.map Grid.ofRows
private theorem box10672_7_gram7_right_eq : splitChild? row10672Orientation.signs box10672_7_gram7_run0 0 0 1 8 (178702421643675) true = box10672_7_gram7_right := by decide +kernel

private def box10672_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_7_gram7_left.bind (run row10672Orientation.signs 32 0xa940a920a09660a4a0949062a97192319031403132a02140431060a864986497a79486949384749371937491a391a971403142a043106497a794938474937193a971a3414031431093847483a79140314310879174914391a971403191844381a0818031))).map Grid.toRows)
private def box10672_7_gram8_run0 : Option (Grid 12) := box10672_7_gram8_run0Rows.map Grid.ofRows
private theorem box10672_7_gram8_run0_eq : (box10672_7_gram7_left.bind (run row10672Orientation.signs 32 0xa940a920a09660a4a0949062a97192319031403132a02140431060a864986497a79486949384749371937491a391a971403142a043106497a794938474937193a971a3414031431093847483a79140314310879174914391a971403191844381a0818031)) = box10672_7_gram8_run0 := by decide +kernel

private def box10672_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_7_gram8_run0.bind (run row10672Orientation.signs 18 0xa940a920a09660a4a0949062a97192319031403132a02140431060a864986497a7948694))).map Grid.toRows)
private def box10672_7_gram8_run32 : Option (Grid 12) := box10672_7_gram8_run32Rows.map Grid.ofRows
private theorem box10672_7_gram8_run32_eq : (box10672_7_gram8_run0.bind (run row10672Orientation.signs 18 0xa940a920a09660a4a0949062a97192319031403132a02140431060a864986497a7948694)) = box10672_7_gram8_run32 := by decide +kernel

private theorem box10672_7_gram8_run : box10672_7_gram7_left.bind (run row10672Orientation.signs 50 0xa940a920a09660a4a0949062a97192319031403132a02140431060a864986497a79486949384749371937491a391a971403142a043106497a794938474937193a971a3414031431093847483a79140314310879174914391a971403191844381a0818031) = box10672_7_gram8_run32 :=
  run_from_eq row10672Orientation.signs 32 18 0xa940a920a09660a4a0949062a97192319031403132a02140431060a864986497a79486949384749371937491a391a971403142a043106497a794938474937193a971a3414031431093847483a79140314310879174914391a971403191844381a0818031 box10672_7_gram8_run0_eq (box10672_7_gram8_run32_eq)

def box10672_7_gram8 : Tree 12 := .close 50 0xa940a920a09660a4a0949062a97192319031403132a02140431060a864986497a79486949384749371937491a391a971403142a043106497a794938474937193a971a3414031431093847483a79140314310879174914391a971403191844381a0818031
private theorem box10672_7_gram8_checked : box10672_7_gram8.checkToFrom row10672Orientation.signs (fun _ => false) box10672_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box10672_7_gram8_run (by decide +kernel)

private def box10672_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_7_gram7_right.bind (run row10672Orientation.signs 32 0x217672a12130321021a961a7619797a6a296a194719392a1a791a9712130321061a921a997a6a29661a4719392a1a791a97164a897a6a8947193a791a971a9419184))).map Grid.toRows)
private def box10672_7_gram9_run0 : Option (Grid 12) := box10672_7_gram9_run0Rows.map Grid.ofRows
private theorem box10672_7_gram9_run0_eq : (box10672_7_gram7_right.bind (run row10672Orientation.signs 32 0x217672a12130321021a961a7619797a6a296a194719392a1a791a9712130321061a921a997a6a29661a4719392a1a791a97164a897a6a8947193a791a971a9419184)) = box10672_7_gram9_run0 := by decide +kernel

private def box10672_7_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_7_gram9_run0.bind (run row10672Orientation.signs 1 0x2176))).map Grid.toRows)
private def box10672_7_gram9_run32 : Option (Grid 12) := box10672_7_gram9_run32Rows.map Grid.ofRows
private theorem box10672_7_gram9_run32_eq : (box10672_7_gram9_run0.bind (run row10672Orientation.signs 1 0x2176)) = box10672_7_gram9_run32 := by decide +kernel

private theorem box10672_7_gram9_run : box10672_7_gram7_right.bind (run row10672Orientation.signs 33 0x217672a12130321021a961a7619797a6a296a194719392a1a791a9712130321061a921a997a6a29661a4719392a1a791a97164a897a6a8947193a791a971a9419184) = box10672_7_gram9_run32 :=
  run_from_eq row10672Orientation.signs 32 1 0x217672a12130321021a961a7619797a6a296a194719392a1a791a9712130321061a921a997a6a29661a4719392a1a791a97164a897a6a8947193a791a971a9419184 box10672_7_gram9_run0_eq (box10672_7_gram9_run32_eq)

def box10672_7_gram9 : Tree 12 := .close 33 0x217672a12130321021a961a7619797a6a296a194719392a1a791a9712130321061a921a997a6a29661a4719392a1a791a97164a897a6a8947193a791a971a9419184
private theorem box10672_7_gram9_checked : box10672_7_gram9.checkToFrom row10672Orientation.signs (fun _ => false) box10672_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box10672_7_gram9_run (by decide +kernel)

def box10672_7_gram7 : Tree 12 := .split 6 0x4310a791a041403143104031 1 8 (178702421643675) box10672_7_gram8 box10672_7_gram9
private theorem box10672_7_gram7_checked : box10672_7_gram7.checkToFrom row10672Orientation.signs (fun _ => false) box10672_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box10672_7_gram7_run box10672_7_gram7_left_eq box10672_7_gram7_right_eq box10672_7_gram8_checked box10672_7_gram9_checked

def box10672_7_gram3 : Tree 12 := .split 2 0x43919184 1 10 (70838004121503) box10672_7_gram4 box10672_7_gram7
private theorem box10672_7_gram3_checked : box10672_7_gram3.checkToFrom row10672Orientation.signs (fun _ => false) box10672_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box10672_7_gram3_run box10672_7_gram3_left_eq box10672_7_gram3_right_eq box10672_7_gram4_checked box10672_7_gram7_checked

def box10672_7_gram1 : Tree 12 := .split 7 0x8143431040314310403143104031 1 8 (150661472893375) box10672_7_gram2 box10672_7_gram3
private theorem box10672_7_gram1_checked : box10672_7_gram1.checkToFrom row10672Orientation.signs (fun _ => false) box10672_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box10672_7_gram1_run box10672_7_gram1_left_eq box10672_7_gram1_right_eq box10672_7_gram2_checked box10672_7_gram3_checked

private def box10672_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_7_gram0_right.bind (run row10672Orientation.signs 7 0x8143431040314310403143104031))).map Grid.toRows)
private def box10672_7_gram10_run0 : Option (Grid 12) := box10672_7_gram10_run0Rows.map Grid.ofRows
private theorem box10672_7_gram10_run0_eq : (box10672_7_gram0_right.bind (run row10672Orientation.signs 7 0x8143431040314310403143104031)) = box10672_7_gram10_run0 := by decide +kernel

private theorem box10672_7_gram10_run : box10672_7_gram0_right.bind (run row10672Orientation.signs 7 0x8143431040314310403143104031) = box10672_7_gram10_run0 :=
  box10672_7_gram10_run0_eq

private def box10672_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_7_gram10_run0 0 0 1 8 (150661472893375) false).map Grid.toRows)
private def box10672_7_gram10_left : Option (Grid 12) := box10672_7_gram10_leftRows.map Grid.ofRows
private theorem box10672_7_gram10_left_eq : splitChild? row10672Orientation.signs box10672_7_gram10_run0 0 0 1 8 (150661472893375) false = box10672_7_gram10_left := by decide +kernel

private def box10672_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_7_gram10_run0 0 0 1 8 (150661472893375) true).map Grid.toRows)
private def box10672_7_gram10_right : Option (Grid 12) := box10672_7_gram10_rightRows.map Grid.ofRows
private theorem box10672_7_gram10_right_eq : splitChild? row10672Orientation.signs box10672_7_gram10_run0 0 0 1 8 (150661472893375) true = box10672_7_gram10_right := by decide +kernel

private def box10672_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_7_gram10_left.bind (run row10672Orientation.signs 5 0x30414380804140314381))).map Grid.toRows)
private def box10672_7_gram11_run0 : Option (Grid 12) := box10672_7_gram11_run0Rows.map Grid.ofRows
private theorem box10672_7_gram11_run0_eq : (box10672_7_gram10_left.bind (run row10672Orientation.signs 5 0x30414380804140314381)) = box10672_7_gram11_run0 := by decide +kernel

private theorem box10672_7_gram11_run : box10672_7_gram10_left.bind (run row10672Orientation.signs 5 0x30414380804140314381) = box10672_7_gram11_run0 :=
  box10672_7_gram11_run0_eq

def box10672_7_gram11 : Tree 12 := .close 5 0x30414380804140314381
private theorem box10672_7_gram11_checked : box10672_7_gram11.checkToFrom row10672Orientation.signs (fun _ => false) box10672_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box10672_7_gram11_run (by decide +kernel)

private theorem box10672_7_gram12_run : box10672_7_gram10_right.bind (run row10672Orientation.signs 0 0x0) = box10672_7_gram10_right :=
  run_from_zero row10672Orientation.signs 0 box10672_7_gram10_right

private def box10672_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_7_gram10_right 0 0 1 10 (161441581636485) false).map Grid.toRows)
private def box10672_7_gram12_left : Option (Grid 12) := box10672_7_gram12_leftRows.map Grid.ofRows
private theorem box10672_7_gram12_left_eq : splitChild? row10672Orientation.signs box10672_7_gram10_right 0 0 1 10 (161441581636485) false = box10672_7_gram12_left := by decide +kernel

private def box10672_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_7_gram10_right 0 0 1 10 (161441581636485) true).map Grid.toRows)
private def box10672_7_gram12_right : Option (Grid 12) := box10672_7_gram12_rightRows.map Grid.ofRows
private theorem box10672_7_gram12_right_eq : splitChild? row10672Orientation.signs box10672_7_gram10_right 0 0 1 10 (161441581636485) true = box10672_7_gram12_right := by decide +kernel

private theorem box10672_7_gram13_run : box10672_7_gram12_left.bind (run row10672Orientation.signs 0 0x0) = box10672_7_gram12_left :=
  run_from_zero row10672Orientation.signs 0 box10672_7_gram12_left

private def box10672_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_7_gram12_left 0 0 1 8 (178702421643675) false).map Grid.toRows)
private def box10672_7_gram13_left : Option (Grid 12) := box10672_7_gram13_leftRows.map Grid.ofRows
private theorem box10672_7_gram13_left_eq : splitChild? row10672Orientation.signs box10672_7_gram12_left 0 0 1 8 (178702421643675) false = box10672_7_gram13_left := by decide +kernel

private def box10672_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_7_gram12_left 0 0 1 8 (178702421643675) true).map Grid.toRows)
private def box10672_7_gram13_right : Option (Grid 12) := box10672_7_gram13_rightRows.map Grid.ofRows
private theorem box10672_7_gram13_right_eq : splitChild? row10672Orientation.signs box10672_7_gram12_left 0 0 1 8 (178702421643675) true = box10672_7_gram13_right := by decide +kernel

private def box10672_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_7_gram13_left.bind (run row10672Orientation.signs 32 0x932121303210217661a43294719364a27291923142a02140431032104296938464a29231403142a02140431061a8403142a043104391a081a0414031918443818031))).map Grid.toRows)
private def box10672_7_gram14_run0 : Option (Grid 12) := box10672_7_gram14_run0Rows.map Grid.ofRows
private theorem box10672_7_gram14_run0_eq : (box10672_7_gram13_left.bind (run row10672Orientation.signs 32 0x932121303210217661a43294719364a27291923142a02140431032104296938464a29231403142a02140431061a8403142a043104391a081a0414031918443818031)) = box10672_7_gram14_run0 := by decide +kernel

private def box10672_7_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_7_gram14_run0.bind (run row10672Orientation.signs 1 0x9321))).map Grid.toRows)
private def box10672_7_gram14_run32 : Option (Grid 12) := box10672_7_gram14_run32Rows.map Grid.ofRows
private theorem box10672_7_gram14_run32_eq : (box10672_7_gram14_run0.bind (run row10672Orientation.signs 1 0x9321)) = box10672_7_gram14_run32 := by decide +kernel

private theorem box10672_7_gram14_run : box10672_7_gram13_left.bind (run row10672Orientation.signs 33 0x932121303210217661a43294719364a27291923142a02140431032104296938464a29231403142a02140431061a8403142a043104391a081a0414031918443818031) = box10672_7_gram14_run32 :=
  run_from_eq row10672Orientation.signs 32 1 0x932121303210217661a43294719364a27291923142a02140431032104296938464a29231403142a02140431061a8403142a043104391a081a0414031918443818031 box10672_7_gram14_run0_eq (box10672_7_gram14_run32_eq)

def box10672_7_gram14 : Tree 12 := .close 33 0x932121303210217661a43294719364a27291923142a02140431032104296938464a29231403142a02140431061a8403142a043104391a081a0414031918443818031
private theorem box10672_7_gram14_checked : box10672_7_gram14.checkToFrom row10672Orientation.signs (fun _ => false) box10672_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box10672_7_gram14_run (by decide +kernel)

private def box10672_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_7_gram13_right.bind (run row10672Orientation.signs 1 0x9184))).map Grid.toRows)
private def box10672_7_gram15_run0 : Option (Grid 12) := box10672_7_gram15_run0Rows.map Grid.ofRows
private theorem box10672_7_gram15_run0_eq : (box10672_7_gram13_right.bind (run row10672Orientation.signs 1 0x9184)) = box10672_7_gram15_run0 := by decide +kernel

private theorem box10672_7_gram15_run : box10672_7_gram13_right.bind (run row10672Orientation.signs 1 0x9184) = box10672_7_gram15_run0 :=
  box10672_7_gram15_run0_eq

private def box10672_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_7_gram15_run0 0 0 1 10 (138790687257739) false).map Grid.toRows)
private def box10672_7_gram15_left : Option (Grid 12) := box10672_7_gram15_leftRows.map Grid.ofRows
private theorem box10672_7_gram15_left_eq : splitChild? row10672Orientation.signs box10672_7_gram15_run0 0 0 1 10 (138790687257739) false = box10672_7_gram15_left := by decide +kernel

private def box10672_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_7_gram15_run0 0 0 1 10 (138790687257739) true).map Grid.toRows)
private def box10672_7_gram15_right : Option (Grid 12) := box10672_7_gram15_rightRows.map Grid.ofRows
private theorem box10672_7_gram15_right_eq : splitChild? row10672Orientation.signs box10672_7_gram15_run0 0 0 1 10 (138790687257739) true = box10672_7_gram15_right := by decide +kernel

private def box10672_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_7_gram15_left.bind (run row10672Orientation.signs 7 0x312032a921a9a397a791a391a941))).map Grid.toRows)
private def box10672_7_gram16_run0 : Option (Grid 12) := box10672_7_gram16_run0Rows.map Grid.ofRows
private theorem box10672_7_gram16_run0_eq : (box10672_7_gram15_left.bind (run row10672Orientation.signs 7 0x312032a921a9a397a791a391a941)) = box10672_7_gram16_run0 := by decide +kernel

private theorem box10672_7_gram16_run : box10672_7_gram15_left.bind (run row10672Orientation.signs 7 0x312032a921a9a397a791a391a941) = box10672_7_gram16_run0 :=
  box10672_7_gram16_run0_eq

def box10672_7_gram16 : Tree 12 := .close 7 0x312032a921a9a397a791a391a941
private theorem box10672_7_gram16_checked : box10672_7_gram16.checkToFrom row10672Orientation.signs (fun _ => false) box10672_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box10672_7_gram16_run (by decide +kernel)

private def box10672_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_7_gram15_right.bind (run row10672Orientation.signs 7 0x312032a921a9a391a941a984a841))).map Grid.toRows)
private def box10672_7_gram17_run0 : Option (Grid 12) := box10672_7_gram17_run0Rows.map Grid.ofRows
private theorem box10672_7_gram17_run0_eq : (box10672_7_gram15_right.bind (run row10672Orientation.signs 7 0x312032a921a9a391a941a984a841)) = box10672_7_gram17_run0 := by decide +kernel

private theorem box10672_7_gram17_run : box10672_7_gram15_right.bind (run row10672Orientation.signs 7 0x312032a921a9a391a941a984a841) = box10672_7_gram17_run0 :=
  box10672_7_gram17_run0_eq

def box10672_7_gram17 : Tree 12 := .close 7 0x312032a921a9a391a941a984a841
private theorem box10672_7_gram17_checked : box10672_7_gram17.checkToFrom row10672Orientation.signs (fun _ => false) box10672_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box10672_7_gram17_run (by decide +kernel)

def box10672_7_gram15 : Tree 12 := .split 1 0x9184 1 10 (138790687257739) box10672_7_gram16 box10672_7_gram17
private theorem box10672_7_gram15_checked : box10672_7_gram15.checkToFrom row10672Orientation.signs (fun _ => false) box10672_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box10672_7_gram15_run box10672_7_gram15_left_eq box10672_7_gram15_right_eq box10672_7_gram16_checked box10672_7_gram17_checked

def box10672_7_gram13 : Tree 12 := .split 0 0x0 1 8 (178702421643675) box10672_7_gram14 box10672_7_gram15
private theorem box10672_7_gram13_checked : box10672_7_gram13.checkToFrom row10672Orientation.signs (fun _ => false) box10672_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box10672_7_gram13_run box10672_7_gram13_left_eq box10672_7_gram13_right_eq box10672_7_gram14_checked box10672_7_gram15_checked

private theorem box10672_7_gram18_run : box10672_7_gram12_right.bind (run row10672Orientation.signs 0 0x0) = box10672_7_gram12_right :=
  run_from_zero row10672Orientation.signs 0 box10672_7_gram12_right

private def box10672_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_7_gram12_right 0 0 1 8 (178702421643675) false).map Grid.toRows)
private def box10672_7_gram18_left : Option (Grid 12) := box10672_7_gram18_leftRows.map Grid.ofRows
private theorem box10672_7_gram18_left_eq : splitChild? row10672Orientation.signs box10672_7_gram12_right 0 0 1 8 (178702421643675) false = box10672_7_gram18_left := by decide +kernel

private def box10672_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_7_gram12_right 0 0 1 8 (178702421643675) true).map Grid.toRows)
private def box10672_7_gram18_right : Option (Grid 12) := box10672_7_gram18_rightRows.map Grid.ofRows
private theorem box10672_7_gram18_right_eq : splitChild? row10672Orientation.signs box10672_7_gram12_right 0 0 1 8 (178702421643675) true = box10672_7_gram18_right := by decide +kernel

private def box10672_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_7_gram18_left.bind (run row10672Orientation.signs 19 0x705275917291213032a951a49384a943a391a3414310403143104391a9814031519891844381))).map Grid.toRows)
private def box10672_7_gram19_run0 : Option (Grid 12) := box10672_7_gram19_run0Rows.map Grid.ofRows
private theorem box10672_7_gram19_run0_eq : (box10672_7_gram18_left.bind (run row10672Orientation.signs 19 0x705275917291213032a951a49384a943a391a3414310403143104391a9814031519891844381)) = box10672_7_gram19_run0 := by decide +kernel

private theorem box10672_7_gram19_run : box10672_7_gram18_left.bind (run row10672Orientation.signs 19 0x705275917291213032a951a49384a943a391a3414310403143104391a9814031519891844381) = box10672_7_gram19_run0 :=
  box10672_7_gram19_run0_eq

def box10672_7_gram19 : Tree 12 := .close 19 0x705275917291213032a951a49384a943a391a3414310403143104391a9814031519891844381
private theorem box10672_7_gram19_checked : box10672_7_gram19.checkToFrom row10672Orientation.signs (fun _ => false) box10672_7_gram18_left = true :=
  Tree.checkToFrom_close_eq box10672_7_gram19_run (by decide +kernel)

private def box10672_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_7_gram18_right.bind (run row10672Orientation.signs 3 0x918451844381))).map Grid.toRows)
private def box10672_7_gram20_run0 : Option (Grid 12) := box10672_7_gram20_run0Rows.map Grid.ofRows
private theorem box10672_7_gram20_run0_eq : (box10672_7_gram18_right.bind (run row10672Orientation.signs 3 0x918451844381)) = box10672_7_gram20_run0 := by decide +kernel

private theorem box10672_7_gram20_run : box10672_7_gram18_right.bind (run row10672Orientation.signs 3 0x918451844381) = box10672_7_gram20_run0 :=
  box10672_7_gram20_run0_eq

private def box10672_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_7_gram20_run0 0 0 1 10 (184092476015230) false).map Grid.toRows)
private def box10672_7_gram20_left : Option (Grid 12) := box10672_7_gram20_leftRows.map Grid.ofRows
private theorem box10672_7_gram20_left_eq : splitChild? row10672Orientation.signs box10672_7_gram20_run0 0 0 1 10 (184092476015230) false = box10672_7_gram20_left := by decide +kernel

private def box10672_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_7_gram20_run0 0 0 1 10 (184092476015230) true).map Grid.toRows)
private def box10672_7_gram20_right : Option (Grid 12) := box10672_7_gram20_rightRows.map Grid.ofRows
private theorem box10672_7_gram20_right_eq : splitChild? row10672Orientation.signs box10672_7_gram20_run0 0 0 1 10 (184092476015230) true = box10672_7_gram20_right := by decide +kernel

private theorem box10672_7_gram21_run : box10672_7_gram20_left.bind (run row10672Orientation.signs 0 0x0) = box10672_7_gram20_left :=
  run_from_zero row10672Orientation.signs 0 box10672_7_gram20_left

private def box10672_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_7_gram20_left 0 0 1 8 (192722896018825) false).map Grid.toRows)
private def box10672_7_gram21_left : Option (Grid 12) := box10672_7_gram21_leftRows.map Grid.ofRows
private theorem box10672_7_gram21_left_eq : splitChild? row10672Orientation.signs box10672_7_gram20_left 0 0 1 8 (192722896018825) false = box10672_7_gram21_left := by decide +kernel

private def box10672_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_7_gram20_left 0 0 1 8 (192722896018825) true).map Grid.toRows)
private def box10672_7_gram21_right : Option (Grid 12) := box10672_7_gram21_rightRows.map Grid.ofRows
private theorem box10672_7_gram21_right_eq : splitChild? row10672Orientation.signs box10672_7_gram20_left 0 0 1 8 (192722896018825) true = box10672_7_gram21_right := by decide +kernel

private def box10672_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_7_gram21_left.bind (run row10672Orientation.signs 11 0x312032a921a9918492a3a943a391a98193814381a841))).map Grid.toRows)
private def box10672_7_gram22_run0 : Option (Grid 12) := box10672_7_gram22_run0Rows.map Grid.ofRows
private theorem box10672_7_gram22_run0_eq : (box10672_7_gram21_left.bind (run row10672Orientation.signs 11 0x312032a921a9918492a3a943a391a98193814381a841)) = box10672_7_gram22_run0 := by decide +kernel

private theorem box10672_7_gram22_run : box10672_7_gram21_left.bind (run row10672Orientation.signs 11 0x312032a921a9918492a3a943a391a98193814381a841) = box10672_7_gram22_run0 :=
  box10672_7_gram22_run0_eq

def box10672_7_gram22 : Tree 12 := .close 11 0x312032a921a9918492a3a943a391a98193814381a841
private theorem box10672_7_gram22_checked : box10672_7_gram22.checkToFrom row10672Orientation.signs (fun _ => false) box10672_7_gram21_left = true :=
  Tree.checkToFrom_close_eq box10672_7_gram22_run (by decide +kernel)

private def box10672_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_7_gram21_right.bind (run row10672Orientation.signs 8 0x312032a921a992a3a943a391a9814381))).map Grid.toRows)
private def box10672_7_gram23_run0 : Option (Grid 12) := box10672_7_gram23_run0Rows.map Grid.ofRows
private theorem box10672_7_gram23_run0_eq : (box10672_7_gram21_right.bind (run row10672Orientation.signs 8 0x312032a921a992a3a943a391a9814381)) = box10672_7_gram23_run0 := by decide +kernel

private theorem box10672_7_gram23_run : box10672_7_gram21_right.bind (run row10672Orientation.signs 8 0x312032a921a992a3a943a391a9814381) = box10672_7_gram23_run0 :=
  box10672_7_gram23_run0_eq

def box10672_7_gram23 : Tree 12 := .close 8 0x312032a921a992a3a943a391a9814381
private theorem box10672_7_gram23_checked : box10672_7_gram23.checkToFrom row10672Orientation.signs (fun _ => false) box10672_7_gram21_right = true :=
  Tree.checkToFrom_close_eq box10672_7_gram23_run (by decide +kernel)

def box10672_7_gram21 : Tree 12 := .split 0 0x0 1 8 (192722896018825) box10672_7_gram22 box10672_7_gram23
private theorem box10672_7_gram21_checked : box10672_7_gram21.checkToFrom row10672Orientation.signs (fun _ => false) box10672_7_gram20_left = true :=
  Tree.checkToFrom_split_eq box10672_7_gram21_run box10672_7_gram21_left_eq box10672_7_gram21_right_eq box10672_7_gram22_checked box10672_7_gram23_checked

private def box10672_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_7_gram20_right.bind (run row10672Orientation.signs 10 0x705275917291213032a951a492a3a943a391a981))).map Grid.toRows)
private def box10672_7_gram24_run0 : Option (Grid 12) := box10672_7_gram24_run0Rows.map Grid.ofRows
private theorem box10672_7_gram24_run0_eq : (box10672_7_gram20_right.bind (run row10672Orientation.signs 10 0x705275917291213032a951a492a3a943a391a981)) = box10672_7_gram24_run0 := by decide +kernel

private theorem box10672_7_gram24_run : box10672_7_gram20_right.bind (run row10672Orientation.signs 10 0x705275917291213032a951a492a3a943a391a981) = box10672_7_gram24_run0 :=
  box10672_7_gram24_run0_eq

def box10672_7_gram24 : Tree 12 := .close 10 0x705275917291213032a951a492a3a943a391a981
private theorem box10672_7_gram24_checked : box10672_7_gram24.checkToFrom row10672Orientation.signs (fun _ => false) box10672_7_gram20_right = true :=
  Tree.checkToFrom_close_eq box10672_7_gram24_run (by decide +kernel)

def box10672_7_gram20 : Tree 12 := .split 3 0x918451844381 1 10 (184092476015230) box10672_7_gram21 box10672_7_gram24
private theorem box10672_7_gram20_checked : box10672_7_gram20.checkToFrom row10672Orientation.signs (fun _ => false) box10672_7_gram18_right = true :=
  Tree.checkToFrom_split_eq box10672_7_gram20_run box10672_7_gram20_left_eq box10672_7_gram20_right_eq box10672_7_gram21_checked box10672_7_gram24_checked

def box10672_7_gram18 : Tree 12 := .split 0 0x0 1 8 (178702421643675) box10672_7_gram19 box10672_7_gram20
private theorem box10672_7_gram18_checked : box10672_7_gram18.checkToFrom row10672Orientation.signs (fun _ => false) box10672_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box10672_7_gram18_run box10672_7_gram18_left_eq box10672_7_gram18_right_eq box10672_7_gram19_checked box10672_7_gram20_checked

def box10672_7_gram12 : Tree 12 := .split 0 0x0 1 10 (161441581636485) box10672_7_gram13 box10672_7_gram18
private theorem box10672_7_gram12_checked : box10672_7_gram12.checkToFrom row10672Orientation.signs (fun _ => false) box10672_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box10672_7_gram12_run box10672_7_gram12_left_eq box10672_7_gram12_right_eq box10672_7_gram13_checked box10672_7_gram18_checked

def box10672_7_gram10 : Tree 12 := .split 7 0x8143431040314310403143104031 1 8 (150661472893375) box10672_7_gram11 box10672_7_gram12
private theorem box10672_7_gram10_checked : box10672_7_gram10.checkToFrom row10672Orientation.signs (fun _ => false) box10672_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box10672_7_gram10_run box10672_7_gram10_left_eq box10672_7_gram10_right_eq box10672_7_gram11_checked box10672_7_gram12_checked

def box10672_7_gram0 : Tree 12 := .split 6 0x213032102130321090834391 1 10 (116139792878994) box10672_7_gram1 box10672_7_gram10
private theorem box10672_7_gram0_checked : box10672_7_gram0.checkToFrom row10672Orientation.signs (fun _ => false) box10672_7_start = true :=
  Tree.checkToFrom_split_eq box10672_7_gram0_run box10672_7_gram0_left_eq box10672_7_gram0_right_eq box10672_7_gram1_checked box10672_7_gram10_checked

def box10672_7 : CoherenceTree 12 := .box box10672_7_gram0

theorem box10672_7_checked : box10672_7.withAngles row10672Pattern row10672Orientation.signs row10672Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10672Pattern) (s := row10672Orientation.signs) (cuts := row10672Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box10672_7_gram0)
    box10672_7_start_eq box10672_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
