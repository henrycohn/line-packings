module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10672Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10672Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10672 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10672_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10672Pattern row10672Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box10672_11_start : Option (Grid 12) := box10672_11_startRows.map Grid.ofRows
private theorem box10672_11_start_eq : (some (angleStart row10672Pattern row10672Cuts (207851678114774, 208221114021707))) = box10672_11_start := by decide +kernel

private def box10672_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_11_start.bind (run row10672Orientation.signs 8 0x2130321064a543919041403121303210))).map Grid.toRows)
private def box10672_11_gram0_run0 : Option (Grid 12) := box10672_11_gram0_run0Rows.map Grid.ofRows
private theorem box10672_11_gram0_run0_eq : (box10672_11_start.bind (run row10672Orientation.signs 8 0x2130321064a543919041403121303210)) = box10672_11_gram0_run0 := by decide +kernel

private theorem box10672_11_gram0_run : box10672_11_start.bind (run row10672Orientation.signs 8 0x2130321064a543919041403121303210) = box10672_11_gram0_run0 :=
  box10672_11_gram0_run0_eq

private def box10672_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_11_gram0_run0 0 0 1 10 (118922601472234) false).map Grid.toRows)
private def box10672_11_gram0_left : Option (Grid 12) := box10672_11_gram0_leftRows.map Grid.ofRows
private theorem box10672_11_gram0_left_eq : splitChild? row10672Orientation.signs box10672_11_gram0_run0 0 0 1 10 (118922601472234) false = box10672_11_gram0_left := by decide +kernel

private def box10672_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_11_gram0_run0 0 0 1 10 (118922601472234) true).map Grid.toRows)
private def box10672_11_gram0_right : Option (Grid 12) := box10672_11_gram0_rightRows.map Grid.ofRows
private theorem box10672_11_gram0_right_eq : splitChild? row10672Orientation.signs box10672_11_gram0_run0 0 0 1 10 (118922601472234) true = box10672_11_gram0_right := by decide +kernel

private def box10672_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_11_gram0_left.bind (run row10672Orientation.signs 5 0x81434310403143104031))).map Grid.toRows)
private def box10672_11_gram1_run0 : Option (Grid 12) := box10672_11_gram1_run0Rows.map Grid.ofRows
private theorem box10672_11_gram1_run0_eq : (box10672_11_gram0_left.bind (run row10672Orientation.signs 5 0x81434310403143104031)) = box10672_11_gram1_run0 := by decide +kernel

private theorem box10672_11_gram1_run : box10672_11_gram0_left.bind (run row10672Orientation.signs 5 0x81434310403143104031) = box10672_11_gram1_run0 :=
  box10672_11_gram1_run0_eq

private def box10672_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_11_gram1_run0 0 0 1 8 (152494108049877) false).map Grid.toRows)
private def box10672_11_gram1_left : Option (Grid 12) := box10672_11_gram1_leftRows.map Grid.ofRows
private theorem box10672_11_gram1_left_eq : splitChild? row10672Orientation.signs box10672_11_gram1_run0 0 0 1 8 (152494108049877) false = box10672_11_gram1_left := by decide +kernel

private def box10672_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_11_gram1_run0 0 0 1 8 (152494108049877) true).map Grid.toRows)
private def box10672_11_gram1_right : Option (Grid 12) := box10672_11_gram1_rightRows.map Grid.ofRows
private theorem box10672_11_gram1_right_eq : splitChild? row10672Orientation.signs box10672_11_gram1_run0 0 0 1 8 (152494108049877) true = box10672_11_gram1_right := by decide +kernel

private def box10672_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_11_gram1_left.bind (run row10672Orientation.signs 5 0x30414380804140314381))).map Grid.toRows)
private def box10672_11_gram2_run0 : Option (Grid 12) := box10672_11_gram2_run0Rows.map Grid.ofRows
private theorem box10672_11_gram2_run0_eq : (box10672_11_gram1_left.bind (run row10672Orientation.signs 5 0x30414380804140314381)) = box10672_11_gram2_run0 := by decide +kernel

private theorem box10672_11_gram2_run : box10672_11_gram1_left.bind (run row10672Orientation.signs 5 0x30414380804140314381) = box10672_11_gram2_run0 :=
  box10672_11_gram2_run0_eq

def box10672_11_gram2 : Tree 12 := .close 5 0x30414380804140314381
private theorem box10672_11_gram2_checked : box10672_11_gram2.checkToFrom row10672Orientation.signs (fun _ => false) box10672_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box10672_11_gram2_run (by decide +kernel)

private def box10672_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_11_gram1_right.bind (run row10672Orientation.signs 1 0x9184))).map Grid.toRows)
private def box10672_11_gram3_run0 : Option (Grid 12) := box10672_11_gram3_run0Rows.map Grid.ofRows
private theorem box10672_11_gram3_run0_eq : (box10672_11_gram1_right.bind (run row10672Orientation.signs 1 0x9184)) = box10672_11_gram3_run0 := by decide +kernel

private theorem box10672_11_gram3_run : box10672_11_gram1_right.bind (run row10672Orientation.signs 1 0x9184) = box10672_11_gram3_run0 :=
  box10672_11_gram3_run0_eq

private def box10672_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_11_gram3_run0 0 0 1 10 (74273345197498) false).map Grid.toRows)
private def box10672_11_gram3_left : Option (Grid 12) := box10672_11_gram3_leftRows.map Grid.ofRows
private theorem box10672_11_gram3_left_eq : splitChild? row10672Orientation.signs box10672_11_gram3_run0 0 0 1 10 (74273345197498) false = box10672_11_gram3_left := by decide +kernel

private def box10672_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_11_gram3_run0 0 0 1 10 (74273345197498) true).map Grid.toRows)
private def box10672_11_gram3_right : Option (Grid 12) := box10672_11_gram3_rightRows.map Grid.ofRows
private theorem box10672_11_gram3_right_eq : splitChild? row10672Orientation.signs box10672_11_gram3_run0 0 0 1 10 (74273345197498) true = box10672_11_gram3_right := by decide +kernel

private def box10672_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_11_gram3_left.bind (run row10672Orientation.signs 1 0xa041))).map Grid.toRows)
private def box10672_11_gram4_run0 : Option (Grid 12) := box10672_11_gram4_run0Rows.map Grid.ofRows
private theorem box10672_11_gram4_run0_eq : (box10672_11_gram3_left.bind (run row10672Orientation.signs 1 0xa041)) = box10672_11_gram4_run0 := by decide +kernel

private theorem box10672_11_gram4_run : box10672_11_gram3_left.bind (run row10672Orientation.signs 1 0xa041) = box10672_11_gram4_run0 :=
  box10672_11_gram4_run0_eq

private def box10672_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_11_gram4_run0 0 0 1 8 (180357611035792) false).map Grid.toRows)
private def box10672_11_gram4_left : Option (Grid 12) := box10672_11_gram4_leftRows.map Grid.ofRows
private theorem box10672_11_gram4_left_eq : splitChild? row10672Orientation.signs box10672_11_gram4_run0 0 0 1 8 (180357611035792) false = box10672_11_gram4_left := by decide +kernel

private def box10672_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_11_gram4_run0 0 0 1 8 (180357611035792) true).map Grid.toRows)
private def box10672_11_gram4_right : Option (Grid 12) := box10672_11_gram4_rightRows.map Grid.ofRows
private theorem box10672_11_gram4_right_eq : splitChild? row10672Orientation.signs box10672_11_gram4_run0 0 0 1 8 (180357611035792) true = box10672_11_gram4_right := by decide +kernel

private def box10672_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_11_gram4_left.bind (run row10672Orientation.signs 32 0xa810a096a076a894a0948094709360a290627091a081a9714031431060a8a09480949384908471939062403143108694938460a2a0814031431064a9a89492a1a7914391a9414031918443818031))).map Grid.toRows)
private def box10672_11_gram5_run0 : Option (Grid 12) := box10672_11_gram5_run0Rows.map Grid.ofRows
private theorem box10672_11_gram5_run0_eq : (box10672_11_gram4_left.bind (run row10672Orientation.signs 32 0xa810a096a076a894a0948094709360a290627091a081a9714031431060a8a09480949384908471939062403143108694938460a2a0814031431064a9a89492a1a7914391a9414031918443818031)) = box10672_11_gram5_run0 := by decide +kernel

private def box10672_11_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_11_gram5_run0.bind (run row10672Orientation.signs 7 0xa810a096a076a894a09480947093))).map Grid.toRows)
private def box10672_11_gram5_run32 : Option (Grid 12) := box10672_11_gram5_run32Rows.map Grid.ofRows
private theorem box10672_11_gram5_run32_eq : (box10672_11_gram5_run0.bind (run row10672Orientation.signs 7 0xa810a096a076a894a09480947093)) = box10672_11_gram5_run32 := by decide +kernel

private theorem box10672_11_gram5_run : box10672_11_gram4_left.bind (run row10672Orientation.signs 39 0xa810a096a076a894a0948094709360a290627091a081a9714031431060a8a09480949384908471939062403143108694938460a2a0814031431064a9a89492a1a7914391a9414031918443818031) = box10672_11_gram5_run32 :=
  run_from_eq row10672Orientation.signs 32 7 0xa810a096a076a894a0948094709360a290627091a081a9714031431060a8a09480949384908471939062403143108694938460a2a0814031431064a9a89492a1a7914391a9414031918443818031 box10672_11_gram5_run0_eq (box10672_11_gram5_run32_eq)

def box10672_11_gram5 : Tree 12 := .close 39 0xa810a096a076a894a0948094709360a290627091a081a9714031431060a8a09480949384908471939062403143108694938460a2a0814031431064a9a89492a1a7914391a9414031918443818031
private theorem box10672_11_gram5_checked : box10672_11_gram5.checkToFrom row10672Orientation.signs (fun _ => false) box10672_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box10672_11_gram5_run (by decide +kernel)

private def box10672_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_11_gram4_right.bind (run row10672Orientation.signs 7 0xa791403143919031918443818031))).map Grid.toRows)
private def box10672_11_gram6_run0 : Option (Grid 12) := box10672_11_gram6_run0Rows.map Grid.ofRows
private theorem box10672_11_gram6_run0_eq : (box10672_11_gram4_right.bind (run row10672Orientation.signs 7 0xa791403143919031918443818031)) = box10672_11_gram6_run0 := by decide +kernel

private theorem box10672_11_gram6_run : box10672_11_gram4_right.bind (run row10672Orientation.signs 7 0xa791403143919031918443818031) = box10672_11_gram6_run0 :=
  box10672_11_gram6_run0_eq

private def box10672_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_11_gram6_run0 0 0 1 10 (51948717060130) false).map Grid.toRows)
private def box10672_11_gram6_left : Option (Grid 12) := box10672_11_gram6_leftRows.map Grid.ofRows
private theorem box10672_11_gram6_left_eq : splitChild? row10672Orientation.signs box10672_11_gram6_run0 0 0 1 10 (51948717060130) false = box10672_11_gram6_left := by decide +kernel

private def box10672_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_11_gram6_run0 0 0 1 10 (51948717060130) true).map Grid.toRows)
private def box10672_11_gram6_right : Option (Grid 12) := box10672_11_gram6_rightRows.map Grid.ofRows
private theorem box10672_11_gram6_right_eq : splitChild? row10672Orientation.signs box10672_11_gram6_run0 0 0 1 10 (51948717060130) true = box10672_11_gram6_right := by decide +kernel

private def box10672_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_11_gram6_left.bind (run row10672Orientation.signs 12 0x321032762176637161a9619761a4719397a172a1a791a971))).map Grid.toRows)
private def box10672_11_gram7_run0 : Option (Grid 12) := box10672_11_gram7_run0Rows.map Grid.ofRows
private theorem box10672_11_gram7_run0_eq : (box10672_11_gram6_left.bind (run row10672Orientation.signs 12 0x321032762176637161a9619761a4719397a172a1a791a971)) = box10672_11_gram7_run0 := by decide +kernel

private theorem box10672_11_gram7_run : box10672_11_gram6_left.bind (run row10672Orientation.signs 12 0x321032762176637161a9619761a4719397a172a1a791a971) = box10672_11_gram7_run0 :=
  box10672_11_gram7_run0_eq

def box10672_11_gram7 : Tree 12 := .close 12 0x321032762176637161a9619761a4719397a172a1a791a971
private theorem box10672_11_gram7_checked : box10672_11_gram7.checkToFrom row10672Orientation.signs (fun _ => false) box10672_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box10672_11_gram7_run (by decide +kernel)

private def box10672_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_11_gram6_right.bind (run row10672Orientation.signs 30 0xa190a940a910a096a094906292a160a8a894a084a971867161a76197a894719387a1a791a081a97161a997a6a29661a4a89492a1a791a971a941a041))).map Grid.toRows)
private def box10672_11_gram8_run0 : Option (Grid 12) := box10672_11_gram8_run0Rows.map Grid.ofRows
private theorem box10672_11_gram8_run0_eq : (box10672_11_gram6_right.bind (run row10672Orientation.signs 30 0xa190a940a910a096a094906292a160a8a894a084a971867161a76197a894719387a1a791a081a97161a997a6a29661a4a89492a1a791a971a941a041)) = box10672_11_gram8_run0 := by decide +kernel

private theorem box10672_11_gram8_run : box10672_11_gram6_right.bind (run row10672Orientation.signs 30 0xa190a940a910a096a094906292a160a8a894a084a971867161a76197a894719387a1a791a081a97161a997a6a29661a4a89492a1a791a971a941a041) = box10672_11_gram8_run0 :=
  box10672_11_gram8_run0_eq

def box10672_11_gram8 : Tree 12 := .close 30 0xa190a940a910a096a094906292a160a8a894a084a971867161a76197a894719387a1a791a081a97161a997a6a29661a4a89492a1a791a971a941a041
private theorem box10672_11_gram8_checked : box10672_11_gram8.checkToFrom row10672Orientation.signs (fun _ => false) box10672_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box10672_11_gram8_run (by decide +kernel)

def box10672_11_gram6 : Tree 12 := .split 7 0xa791403143919031918443818031 1 10 (51948717060130) box10672_11_gram7 box10672_11_gram8
private theorem box10672_11_gram6_checked : box10672_11_gram6.checkToFrom row10672Orientation.signs (fun _ => false) box10672_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box10672_11_gram6_run box10672_11_gram6_left_eq box10672_11_gram6_right_eq box10672_11_gram7_checked box10672_11_gram8_checked

def box10672_11_gram4 : Tree 12 := .split 1 0xa041 1 8 (180357611035792) box10672_11_gram5 box10672_11_gram6
private theorem box10672_11_gram4_checked : box10672_11_gram4.checkToFrom row10672Orientation.signs (fun _ => false) box10672_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box10672_11_gram4_run box10672_11_gram4_left_eq box10672_11_gram4_right_eq box10672_11_gram5_checked box10672_11_gram6_checked

private def box10672_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_11_gram3_right.bind (run row10672Orientation.signs 3 0xa041a791a941))).map Grid.toRows)
private def box10672_11_gram9_run0 : Option (Grid 12) := box10672_11_gram9_run0Rows.map Grid.ofRows
private theorem box10672_11_gram9_run0_eq : (box10672_11_gram3_right.bind (run row10672Orientation.signs 3 0xa041a791a941)) = box10672_11_gram9_run0 := by decide +kernel

private theorem box10672_11_gram9_run : box10672_11_gram3_right.bind (run row10672Orientation.signs 3 0xa041a791a941) = box10672_11_gram9_run0 :=
  box10672_11_gram9_run0_eq

private def box10672_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_11_gram9_run0 0 0 1 8 (180357611035792) false).map Grid.toRows)
private def box10672_11_gram9_left : Option (Grid 12) := box10672_11_gram9_leftRows.map Grid.ofRows
private theorem box10672_11_gram9_left_eq : splitChild? row10672Orientation.signs box10672_11_gram9_run0 0 0 1 8 (180357611035792) false = box10672_11_gram9_left := by decide +kernel

private def box10672_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_11_gram9_run0 0 0 1 8 (180357611035792) true).map Grid.toRows)
private def box10672_11_gram9_right : Option (Grid 12) := box10672_11_gram9_rightRows.map Grid.ofRows
private theorem box10672_11_gram9_right_eq : splitChild? row10672Orientation.signs box10672_11_gram9_run0 0 0 1 8 (180357611035792) true = box10672_11_gram9_right := by decide +kernel

private def box10672_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_11_gram9_left.bind (run row10672Orientation.signs 32 0x9062923132a0214060a8a09660a48694a0949062a391a97192319031403142a032a0214060a86498a79486947491a391a9716498649786949384749371934310649793847493403142a043109384a341403174304310403143107093749143914031918490844381a0818031))).map Grid.toRows)
private def box10672_11_gram10_run0 : Option (Grid 12) := box10672_11_gram10_run0Rows.map Grid.ofRows
private theorem box10672_11_gram10_run0_eq : (box10672_11_gram9_left.bind (run row10672Orientation.signs 32 0x9062923132a0214060a8a09660a48694a0949062a391a97192319031403142a032a0214060a86498a79486947491a391a9716498649786949384749371934310649793847493403142a043109384a341403174304310403143107093749143914031918490844381a0818031)) = box10672_11_gram10_run0 := by decide +kernel

private def box10672_11_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_11_gram10_run0.bind (run row10672Orientation.signs 22 0x9062923132a0214060a8a09660a48694a0949062a391a97192319031403142a032a0214060a86498a7948694))).map Grid.toRows)
private def box10672_11_gram10_run32 : Option (Grid 12) := box10672_11_gram10_run32Rows.map Grid.ofRows
private theorem box10672_11_gram10_run32_eq : (box10672_11_gram10_run0.bind (run row10672Orientation.signs 22 0x9062923132a0214060a8a09660a48694a0949062a391a97192319031403142a032a0214060a86498a7948694)) = box10672_11_gram10_run32 := by decide +kernel

private theorem box10672_11_gram10_run : box10672_11_gram9_left.bind (run row10672Orientation.signs 54 0x9062923132a0214060a8a09660a48694a0949062a391a97192319031403142a032a0214060a86498a79486947491a391a9716498649786949384749371934310649793847493403142a043109384a341403174304310403143107093749143914031918490844381a0818031) = box10672_11_gram10_run32 :=
  run_from_eq row10672Orientation.signs 32 22 0x9062923132a0214060a8a09660a48694a0949062a391a97192319031403142a032a0214060a86498a79486947491a391a9716498649786949384749371934310649793847493403142a043109384a341403174304310403143107093749143914031918490844381a0818031 box10672_11_gram10_run0_eq (box10672_11_gram10_run32_eq)

def box10672_11_gram10 : Tree 12 := .close 54 0x9062923132a0214060a8a09660a48694a0949062a391a97192319031403142a032a0214060a86498a79486947491a391a9716498649786949384749371934310649793847493403142a043109384a341403174304310403143107093749143914031918490844381a0818031
private theorem box10672_11_gram10_checked : box10672_11_gram10.checkToFrom row10672Orientation.signs (fun _ => false) box10672_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box10672_11_gram10_run (by decide +kernel)

private def box10672_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_11_gram9_right.bind (run row10672Orientation.signs 32 0x64a8649897a6a89486947193a791a97164a8649897a6a89486947193a791a97164a8649897a6a89486947193a791a97164a8649897a6a89486947193a791a97164a8649897a6a89486947193a791a97164a897a6a89486947193a791a97164a897a6a89486947193a791a97197a67193a791a97197a67193a791a97197a67193a97197a6a791a971a941a3419184))).map Grid.toRows)
private def box10672_11_gram11_run0 : Option (Grid 12) := box10672_11_gram11_run0Rows.map Grid.ofRows
private theorem box10672_11_gram11_run0_eq : (box10672_11_gram9_right.bind (run row10672Orientation.signs 32 0x64a8649897a6a89486947193a791a97164a8649897a6a89486947193a791a97164a8649897a6a89486947193a791a97164a8649897a6a89486947193a791a97164a8649897a6a89486947193a791a97164a897a6a89486947193a791a97164a897a6a89486947193a791a97197a67193a791a97197a67193a791a97197a67193a97197a6a791a971a941a3419184)) = box10672_11_gram11_run0 := by decide +kernel

private def box10672_11_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_11_gram11_run0.bind (run row10672Orientation.signs 32 0x64a8649897a6a89486947193a791a97164a8649897a6a89486947193a791a97164a8649897a6a89486947193a791a97164a8649897a6a89486947193a791a97164a8649897a6a89486947193a791))).map Grid.toRows)
private def box10672_11_gram11_run32 : Option (Grid 12) := box10672_11_gram11_run32Rows.map Grid.ofRows
private theorem box10672_11_gram11_run32_eq : (box10672_11_gram11_run0.bind (run row10672Orientation.signs 32 0x64a8649897a6a89486947193a791a97164a8649897a6a89486947193a791a97164a8649897a6a89486947193a791a97164a8649897a6a89486947193a791a97164a8649897a6a89486947193a791)) = box10672_11_gram11_run32 := by decide +kernel

private def box10672_11_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_11_gram11_run32.bind (run row10672Orientation.signs 7 0x64a8649897a6a89486947193a791))).map Grid.toRows)
private def box10672_11_gram11_run64 : Option (Grid 12) := box10672_11_gram11_run64Rows.map Grid.ofRows
private theorem box10672_11_gram11_run64_eq : (box10672_11_gram11_run32.bind (run row10672Orientation.signs 7 0x64a8649897a6a89486947193a791)) = box10672_11_gram11_run64 := by decide +kernel

private theorem box10672_11_gram11_run : box10672_11_gram9_right.bind (run row10672Orientation.signs 71 0x64a8649897a6a89486947193a791a97164a8649897a6a89486947193a791a97164a8649897a6a89486947193a791a97164a8649897a6a89486947193a791a97164a8649897a6a89486947193a791a97164a897a6a89486947193a791a97164a897a6a89486947193a791a97197a67193a791a97197a67193a791a97197a67193a97197a6a791a971a941a3419184) = box10672_11_gram11_run64 :=
  run_from_eq row10672Orientation.signs 32 39 0x64a8649897a6a89486947193a791a97164a8649897a6a89486947193a791a97164a8649897a6a89486947193a791a97164a8649897a6a89486947193a791a97164a8649897a6a89486947193a791a97164a897a6a89486947193a791a97164a897a6a89486947193a791a97197a67193a791a97197a67193a791a97197a67193a97197a6a791a971a941a3419184 box10672_11_gram11_run0_eq (run_from_eq row10672Orientation.signs 32 7 0x64a8649897a6a89486947193a791a97164a8649897a6a89486947193a791a97164a8649897a6a89486947193a791a97164a8649897a6a89486947193a791a97164a8649897a6a89486947193a791 box10672_11_gram11_run32_eq (box10672_11_gram11_run64_eq))

private def box10672_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_11_gram11_run64 0 0 1 10 (96597973334866) false).map Grid.toRows)
private def box10672_11_gram11_left : Option (Grid 12) := box10672_11_gram11_leftRows.map Grid.ofRows
private theorem box10672_11_gram11_left_eq : splitChild? row10672Orientation.signs box10672_11_gram11_run64 0 0 1 10 (96597973334866) false = box10672_11_gram11_left := by decide +kernel

private def box10672_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_11_gram11_run64 0 0 1 10 (96597973334866) true).map Grid.toRows)
private def box10672_11_gram11_right : Option (Grid 12) := box10672_11_gram11_rightRows.map Grid.ofRows
private theorem box10672_11_gram11_right_eq : splitChild? row10672Orientation.signs box10672_11_gram11_run64 0 0 1 10 (96597973334866) true = box10672_11_gram11_right := by decide +kernel

private def box10672_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_11_gram11_left.bind (run row10672Orientation.signs 17 0xa27172612130321072ba21a961a7619797a6a29661a4719397a192a1a791a971a941))).map Grid.toRows)
private def box10672_11_gram12_run0 : Option (Grid 12) := box10672_11_gram12_run0Rows.map Grid.ofRows
private theorem box10672_11_gram12_run0_eq : (box10672_11_gram11_left.bind (run row10672Orientation.signs 17 0xa27172612130321072ba21a961a7619797a6a29661a4719397a192a1a791a971a941)) = box10672_11_gram12_run0 := by decide +kernel

private theorem box10672_11_gram12_run : box10672_11_gram11_left.bind (run row10672Orientation.signs 17 0xa27172612130321072ba21a961a7619797a6a29661a4719397a192a1a791a971a941) = box10672_11_gram12_run0 :=
  box10672_11_gram12_run0_eq

def box10672_11_gram12 : Tree 12 := .close 17 0xa27172612130321072ba21a961a7619797a6a29661a4719397a192a1a791a971a941
private theorem box10672_11_gram12_checked : box10672_11_gram12.checkToFrom row10672Orientation.signs (fun _ => false) box10672_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box10672_11_gram12_run (by decide +kernel)

private def box10672_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_11_gram11_right.bind (run row10672Orientation.signs 26 0x217661a472937193729192312130321064a932a921a993a861a86498a39797a6a296a8948694719397a192a1a791a391a971a941))).map Grid.toRows)
private def box10672_11_gram13_run0 : Option (Grid 12) := box10672_11_gram13_run0Rows.map Grid.ofRows
private theorem box10672_11_gram13_run0_eq : (box10672_11_gram11_right.bind (run row10672Orientation.signs 26 0x217661a472937193729192312130321064a932a921a993a861a86498a39797a6a296a8948694719397a192a1a791a391a971a941)) = box10672_11_gram13_run0 := by decide +kernel

private theorem box10672_11_gram13_run : box10672_11_gram11_right.bind (run row10672Orientation.signs 26 0x217661a472937193729192312130321064a932a921a993a861a86498a39797a6a296a8948694719397a192a1a791a391a971a941) = box10672_11_gram13_run0 :=
  box10672_11_gram13_run0_eq

def box10672_11_gram13 : Tree 12 := .close 26 0x217661a472937193729192312130321064a932a921a993a861a86498a39797a6a296a8948694719397a192a1a791a391a971a941
private theorem box10672_11_gram13_checked : box10672_11_gram13.checkToFrom row10672Orientation.signs (fun _ => false) box10672_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box10672_11_gram13_run (by decide +kernel)

def box10672_11_gram11 : Tree 12 := .split 71 0x64a8649897a6a89486947193a791a97164a8649897a6a89486947193a791a97164a8649897a6a89486947193a791a97164a8649897a6a89486947193a791a97164a8649897a6a89486947193a791a97164a897a6a89486947193a791a97164a897a6a89486947193a791a97197a67193a791a97197a67193a791a97197a67193a97197a6a791a971a941a3419184 1 10 (96597973334866) box10672_11_gram12 box10672_11_gram13
private theorem box10672_11_gram11_checked : box10672_11_gram11.checkToFrom row10672Orientation.signs (fun _ => false) box10672_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box10672_11_gram11_run box10672_11_gram11_left_eq box10672_11_gram11_right_eq box10672_11_gram12_checked box10672_11_gram13_checked

def box10672_11_gram9 : Tree 12 := .split 3 0xa041a791a941 1 8 (180357611035792) box10672_11_gram10 box10672_11_gram11
private theorem box10672_11_gram9_checked : box10672_11_gram9.checkToFrom row10672Orientation.signs (fun _ => false) box10672_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box10672_11_gram9_run box10672_11_gram9_left_eq box10672_11_gram9_right_eq box10672_11_gram10_checked box10672_11_gram11_checked

def box10672_11_gram3 : Tree 12 := .split 1 0x9184 1 10 (74273345197498) box10672_11_gram4 box10672_11_gram9
private theorem box10672_11_gram3_checked : box10672_11_gram3.checkToFrom row10672Orientation.signs (fun _ => false) box10672_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box10672_11_gram3_run box10672_11_gram3_left_eq box10672_11_gram3_right_eq box10672_11_gram4_checked box10672_11_gram9_checked

def box10672_11_gram1 : Tree 12 := .split 5 0x81434310403143104031 1 8 (152494108049877) box10672_11_gram2 box10672_11_gram3
private theorem box10672_11_gram1_checked : box10672_11_gram1.checkToFrom row10672Orientation.signs (fun _ => false) box10672_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box10672_11_gram1_run box10672_11_gram1_left_eq box10672_11_gram1_right_eq box10672_11_gram2_checked box10672_11_gram3_checked

private def box10672_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_11_gram0_right.bind (run row10672Orientation.signs 6 0x8143431040314310403151a4))).map Grid.toRows)
private def box10672_11_gram14_run0 : Option (Grid 12) := box10672_11_gram14_run0Rows.map Grid.ofRows
private theorem box10672_11_gram14_run0_eq : (box10672_11_gram0_right.bind (run row10672Orientation.signs 6 0x8143431040314310403151a4)) = box10672_11_gram14_run0 := by decide +kernel

private theorem box10672_11_gram14_run : box10672_11_gram0_right.bind (run row10672Orientation.signs 6 0x8143431040314310403151a4) = box10672_11_gram14_run0 :=
  box10672_11_gram14_run0_eq

private def box10672_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_11_gram14_run0 0 0 1 8 (152494108049877) false).map Grid.toRows)
private def box10672_11_gram14_left : Option (Grid 12) := box10672_11_gram14_leftRows.map Grid.ofRows
private theorem box10672_11_gram14_left_eq : splitChild? row10672Orientation.signs box10672_11_gram14_run0 0 0 1 8 (152494108049877) false = box10672_11_gram14_left := by decide +kernel

private def box10672_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_11_gram14_run0 0 0 1 8 (152494108049877) true).map Grid.toRows)
private def box10672_11_gram14_right : Option (Grid 12) := box10672_11_gram14_rightRows.map Grid.ofRows
private theorem box10672_11_gram14_right_eq : splitChild? row10672Orientation.signs box10672_11_gram14_run0 0 0 1 8 (152494108049877) true = box10672_11_gram14_right := by decide +kernel

private def box10672_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_11_gram14_left.bind (run row10672Orientation.signs 5 0x30414380804140314381))).map Grid.toRows)
private def box10672_11_gram15_run0 : Option (Grid 12) := box10672_11_gram15_run0Rows.map Grid.ofRows
private theorem box10672_11_gram15_run0_eq : (box10672_11_gram14_left.bind (run row10672Orientation.signs 5 0x30414380804140314381)) = box10672_11_gram15_run0 := by decide +kernel

private theorem box10672_11_gram15_run : box10672_11_gram14_left.bind (run row10672Orientation.signs 5 0x30414380804140314381) = box10672_11_gram15_run0 :=
  box10672_11_gram15_run0_eq

def box10672_11_gram15 : Tree 12 := .close 5 0x30414380804140314381
private theorem box10672_11_gram15_checked : box10672_11_gram15.checkToFrom row10672Orientation.signs (fun _ => false) box10672_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box10672_11_gram15_run (by decide +kernel)

private def box10672_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_11_gram14_right.bind (run row10672Orientation.signs 3 0x403143919184))).map Grid.toRows)
private def box10672_11_gram16_run0 : Option (Grid 12) := box10672_11_gram16_run0Rows.map Grid.ofRows
private theorem box10672_11_gram16_run0_eq : (box10672_11_gram14_right.bind (run row10672Orientation.signs 3 0x403143919184)) = box10672_11_gram16_run0 := by decide +kernel

private theorem box10672_11_gram16_run : box10672_11_gram14_right.bind (run row10672Orientation.signs 3 0x403143919184) = box10672_11_gram16_run0 :=
  box10672_11_gram16_run0_eq

private def box10672_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_11_gram16_run0 0 0 1 10 (163571857746970) false).map Grid.toRows)
private def box10672_11_gram16_left : Option (Grid 12) := box10672_11_gram16_leftRows.map Grid.ofRows
private theorem box10672_11_gram16_left_eq : splitChild? row10672Orientation.signs box10672_11_gram16_run0 0 0 1 10 (163571857746970) false = box10672_11_gram16_left := by decide +kernel

private def box10672_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_11_gram16_run0 0 0 1 10 (163571857746970) true).map Grid.toRows)
private def box10672_11_gram16_right : Option (Grid 12) := box10672_11_gram16_rightRows.map Grid.ofRows
private theorem box10672_11_gram16_right_eq : splitChild? row10672Orientation.signs box10672_11_gram16_run0 0 0 1 10 (163571857746970) true = box10672_11_gram16_right := by decide +kernel

private def box10672_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_11_gram16_left.bind (run row10672Orientation.signs 5 0x43104031431040314310))).map Grid.toRows)
private def box10672_11_gram17_run0 : Option (Grid 12) := box10672_11_gram17_run0Rows.map Grid.ofRows
private theorem box10672_11_gram17_run0_eq : (box10672_11_gram16_left.bind (run row10672Orientation.signs 5 0x43104031431040314310)) = box10672_11_gram17_run0 := by decide +kernel

private theorem box10672_11_gram17_run : box10672_11_gram16_left.bind (run row10672Orientation.signs 5 0x43104031431040314310) = box10672_11_gram17_run0 :=
  box10672_11_gram17_run0_eq

private def box10672_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_11_gram17_run0 0 0 1 8 (180357611035792) false).map Grid.toRows)
private def box10672_11_gram17_left : Option (Grid 12) := box10672_11_gram17_leftRows.map Grid.ofRows
private theorem box10672_11_gram17_left_eq : splitChild? row10672Orientation.signs box10672_11_gram17_run0 0 0 1 8 (180357611035792) false = box10672_11_gram17_left := by decide +kernel

private def box10672_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_11_gram17_run0 0 0 1 8 (180357611035792) true).map Grid.toRows)
private def box10672_11_gram17_right : Option (Grid 12) := box10672_11_gram17_rightRows.map Grid.ofRows
private theorem box10672_11_gram17_right_eq : splitChild? row10672Orientation.signs box10672_11_gram17_run0 0 0 1 8 (180357611035792) true = box10672_11_gram17_right := by decide +kernel

private def box10672_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_11_gram17_left.bind (run row10672Orientation.signs 32 0x932121303210217661a43294719372917251923142a021404310321064985198429664a5869493847193759195714031752142a0a5402140431064a864988694938471935092729192319031403142a0a84021404310321064a886949384403142a0a840214043105198403142a09580431050844391a081a04190314031918443818031))).map Grid.toRows)
private def box10672_11_gram18_run0 : Option (Grid 12) := box10672_11_gram18_run0Rows.map Grid.ofRows
private theorem box10672_11_gram18_run0_eq : (box10672_11_gram17_left.bind (run row10672Orientation.signs 32 0x932121303210217661a43294719372917251923142a021404310321064985198429664a5869493847193759195714031752142a0a5402140431064a864988694938471935092729192319031403142a0a84021404310321064a886949384403142a0a840214043105198403142a09580431050844391a081a04190314031918443818031)) = box10672_11_gram18_run0 := by decide +kernel

private def box10672_11_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_11_gram18_run0.bind (run row10672Orientation.signs 32 0x932121303210217661a43294719372917251923142a021404310321064985198429664a5869493847193759195714031752142a0a5402140431064a86498869493847193))).map Grid.toRows)
private def box10672_11_gram18_run32 : Option (Grid 12) := box10672_11_gram18_run32Rows.map Grid.ofRows
private theorem box10672_11_gram18_run32_eq : (box10672_11_gram18_run0.bind (run row10672Orientation.signs 32 0x932121303210217661a43294719372917251923142a021404310321064985198429664a5869493847193759195714031752142a0a5402140431064a86498869493847193)) = box10672_11_gram18_run32 := by decide +kernel

private def box10672_11_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_11_gram18_run32.bind (run row10672Orientation.signs 2 0x93212130))).map Grid.toRows)
private def box10672_11_gram18_run64 : Option (Grid 12) := box10672_11_gram18_run64Rows.map Grid.ofRows
private theorem box10672_11_gram18_run64_eq : (box10672_11_gram18_run32.bind (run row10672Orientation.signs 2 0x93212130)) = box10672_11_gram18_run64 := by decide +kernel

private theorem box10672_11_gram18_run : box10672_11_gram17_left.bind (run row10672Orientation.signs 66 0x932121303210217661a43294719372917251923142a021404310321064985198429664a5869493847193759195714031752142a0a5402140431064a864988694938471935092729192319031403142a0a84021404310321064a886949384403142a0a840214043105198403142a09580431050844391a081a04190314031918443818031) = box10672_11_gram18_run64 :=
  run_from_eq row10672Orientation.signs 32 34 0x932121303210217661a43294719372917251923142a021404310321064985198429664a5869493847193759195714031752142a0a5402140431064a864988694938471935092729192319031403142a0a84021404310321064a886949384403142a0a840214043105198403142a09580431050844391a081a04190314031918443818031 box10672_11_gram18_run0_eq (run_from_eq row10672Orientation.signs 32 2 0x932121303210217661a43294719372917251923142a021404310321064985198429664a5869493847193759195714031752142a0a5402140431064a86498869493847193 box10672_11_gram18_run32_eq (box10672_11_gram18_run64_eq))

def box10672_11_gram18 : Tree 12 := .close 66 0x932121303210217661a43294719372917251923142a021404310321064985198429664a5869493847193759195714031752142a0a5402140431064a864988694938471935092729192319031403142a0a84021404310321064a886949384403142a0a840214043105198403142a09580431050844391a081a04190314031918443818031
private theorem box10672_11_gram18_checked : box10672_11_gram18.checkToFrom row10672Orientation.signs (fun _ => false) box10672_11_gram17_left = true :=
  Tree.checkToFrom_close_eq box10672_11_gram18_run (by decide +kernel)

private def box10672_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_11_gram17_right.bind (run row10672Orientation.signs 4 0x3210439191844381))).map Grid.toRows)
private def box10672_11_gram19_run0 : Option (Grid 12) := box10672_11_gram19_run0Rows.map Grid.ofRows
private theorem box10672_11_gram19_run0_eq : (box10672_11_gram17_right.bind (run row10672Orientation.signs 4 0x3210439191844381)) = box10672_11_gram19_run0 := by decide +kernel

private theorem box10672_11_gram19_run : box10672_11_gram17_right.bind (run row10672Orientation.signs 4 0x3210439191844381) = box10672_11_gram19_run0 :=
  box10672_11_gram19_run0_eq

private def box10672_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_11_gram19_run0 0 0 1 10 (141247229609602) false).map Grid.toRows)
private def box10672_11_gram19_left : Option (Grid 12) := box10672_11_gram19_leftRows.map Grid.ofRows
private theorem box10672_11_gram19_left_eq : splitChild? row10672Orientation.signs box10672_11_gram19_run0 0 0 1 10 (141247229609602) false = box10672_11_gram19_left := by decide +kernel

private def box10672_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_11_gram19_run0 0 0 1 10 (141247229609602) true).map Grid.toRows)
private def box10672_11_gram19_right : Option (Grid 12) := box10672_11_gram19_rightRows.map Grid.ofRows
private theorem box10672_11_gram19_right_eq : splitChild? row10672Orientation.signs box10672_11_gram19_run0 0 0 1 10 (141247229609602) true = box10672_11_gram19_right := by decide +kernel

private def box10672_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_11_gram19_left.bind (run row10672Orientation.signs 21 0x90a2a092a962a932a2913291923190312130321032a921a992a8a39792a3a083a791a391a081a941a841))).map Grid.toRows)
private def box10672_11_gram20_run0 : Option (Grid 12) := box10672_11_gram20_run0Rows.map Grid.ofRows
private theorem box10672_11_gram20_run0_eq : (box10672_11_gram19_left.bind (run row10672Orientation.signs 21 0x90a2a092a962a932a2913291923190312130321032a921a992a8a39792a3a083a791a391a081a941a841)) = box10672_11_gram20_run0 := by decide +kernel

private theorem box10672_11_gram20_run : box10672_11_gram19_left.bind (run row10672Orientation.signs 21 0x90a2a092a962a932a2913291923190312130321032a921a992a8a39792a3a083a791a391a081a941a841) = box10672_11_gram20_run0 :=
  box10672_11_gram20_run0_eq

def box10672_11_gram20 : Tree 12 := .close 21 0x90a2a092a962a932a2913291923190312130321032a921a992a8a39792a3a083a791a391a081a941a841
private theorem box10672_11_gram20_checked : box10672_11_gram20.checkToFrom row10672Orientation.signs (fun _ => false) box10672_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box10672_11_gram20_run (by decide +kernel)

private def box10672_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_11_gram19_right.bind (run row10672Orientation.signs 1 0xa341))).map Grid.toRows)
private def box10672_11_gram21_run0 : Option (Grid 12) := box10672_11_gram21_run0Rows.map Grid.ofRows
private theorem box10672_11_gram21_run0_eq : (box10672_11_gram19_right.bind (run row10672Orientation.signs 1 0xa341)) = box10672_11_gram21_run0 := by decide +kernel

private theorem box10672_11_gram21_run : box10672_11_gram19_right.bind (run row10672Orientation.signs 1 0xa341) = box10672_11_gram21_run0 :=
  box10672_11_gram21_run0_eq

private def box10672_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_11_gram21_run0 0 0 1 8 (194289362528749) false).map Grid.toRows)
private def box10672_11_gram21_left : Option (Grid 12) := box10672_11_gram21_leftRows.map Grid.ofRows
private theorem box10672_11_gram21_left_eq : splitChild? row10672Orientation.signs box10672_11_gram21_run0 0 0 1 8 (194289362528749) false = box10672_11_gram21_left := by decide +kernel

private def box10672_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_11_gram21_run0 0 0 1 8 (194289362528749) true).map Grid.toRows)
private def box10672_11_gram21_right : Option (Grid 12) := box10672_11_gram21_rightRows.map Grid.ofRows
private theorem box10672_11_gram21_right_eq : splitChild? row10672Orientation.signs box10672_11_gram21_run0 0 0 1 8 (194289362528749) true = box10672_11_gram21_right := by decide +kernel

private def box10672_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_11_gram21_left.bind (run row10672Orientation.signs 8 0x321032a921a992a3a3919381a9419184))).map Grid.toRows)
private def box10672_11_gram22_run0 : Option (Grid 12) := box10672_11_gram22_run0Rows.map Grid.ofRows
private theorem box10672_11_gram22_run0_eq : (box10672_11_gram21_left.bind (run row10672Orientation.signs 8 0x321032a921a992a3a3919381a9419184)) = box10672_11_gram22_run0 := by decide +kernel

private theorem box10672_11_gram22_run : box10672_11_gram21_left.bind (run row10672Orientation.signs 8 0x321032a921a992a3a3919381a9419184) = box10672_11_gram22_run0 :=
  box10672_11_gram22_run0_eq

def box10672_11_gram22 : Tree 12 := .close 8 0x321032a921a992a3a3919381a9419184
private theorem box10672_11_gram22_checked : box10672_11_gram22.checkToFrom row10672Orientation.signs (fun _ => false) box10672_11_gram21_left = true :=
  Tree.checkToFrom_close_eq box10672_11_gram22_run (by decide +kernel)

private def box10672_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_11_gram21_right.bind (run row10672Orientation.signs 11 0x41a8a8968694a94164a99184a943a391a9814381a841))).map Grid.toRows)
private def box10672_11_gram23_run0 : Option (Grid 12) := box10672_11_gram23_run0Rows.map Grid.ofRows
private theorem box10672_11_gram23_run0_eq : (box10672_11_gram21_right.bind (run row10672Orientation.signs 11 0x41a8a8968694a94164a99184a943a391a9814381a841)) = box10672_11_gram23_run0 := by decide +kernel

private theorem box10672_11_gram23_run : box10672_11_gram21_right.bind (run row10672Orientation.signs 11 0x41a8a8968694a94164a99184a943a391a9814381a841) = box10672_11_gram23_run0 :=
  box10672_11_gram23_run0_eq

def box10672_11_gram23 : Tree 12 := .close 11 0x41a8a8968694a94164a99184a943a391a9814381a841
private theorem box10672_11_gram23_checked : box10672_11_gram23.checkToFrom row10672Orientation.signs (fun _ => false) box10672_11_gram21_right = true :=
  Tree.checkToFrom_close_eq box10672_11_gram23_run (by decide +kernel)

def box10672_11_gram21 : Tree 12 := .split 1 0xa341 1 8 (194289362528749) box10672_11_gram22 box10672_11_gram23
private theorem box10672_11_gram21_checked : box10672_11_gram21.checkToFrom row10672Orientation.signs (fun _ => false) box10672_11_gram19_right = true :=
  Tree.checkToFrom_split_eq box10672_11_gram21_run box10672_11_gram21_left_eq box10672_11_gram21_right_eq box10672_11_gram22_checked box10672_11_gram23_checked

def box10672_11_gram19 : Tree 12 := .split 4 0x3210439191844381 1 10 (141247229609602) box10672_11_gram20 box10672_11_gram21
private theorem box10672_11_gram19_checked : box10672_11_gram19.checkToFrom row10672Orientation.signs (fun _ => false) box10672_11_gram17_right = true :=
  Tree.checkToFrom_split_eq box10672_11_gram19_run box10672_11_gram19_left_eq box10672_11_gram19_right_eq box10672_11_gram20_checked box10672_11_gram21_checked

def box10672_11_gram17 : Tree 12 := .split 5 0x43104031431040314310 1 8 (180357611035792) box10672_11_gram18 box10672_11_gram19
private theorem box10672_11_gram17_checked : box10672_11_gram17.checkToFrom row10672Orientation.signs (fun _ => false) box10672_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box10672_11_gram17_run box10672_11_gram17_left_eq box10672_11_gram17_right_eq box10672_11_gram18_checked box10672_11_gram19_checked

private def box10672_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_11_gram16_right.bind (run row10672Orientation.signs 1 0xa041))).map Grid.toRows)
private def box10672_11_gram24_run0 : Option (Grid 12) := box10672_11_gram24_run0Rows.map Grid.ofRows
private theorem box10672_11_gram24_run0_eq : (box10672_11_gram16_right.bind (run row10672Orientation.signs 1 0xa041)) = box10672_11_gram24_run0 := by decide +kernel

private theorem box10672_11_gram24_run : box10672_11_gram16_right.bind (run row10672Orientation.signs 1 0xa041) = box10672_11_gram24_run0 :=
  box10672_11_gram24_run0_eq

private def box10672_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_11_gram24_run0 0 0 1 8 (180357611035792) false).map Grid.toRows)
private def box10672_11_gram24_left : Option (Grid 12) := box10672_11_gram24_leftRows.map Grid.ofRows
private theorem box10672_11_gram24_left_eq : splitChild? row10672Orientation.signs box10672_11_gram24_run0 0 0 1 8 (180357611035792) false = box10672_11_gram24_left := by decide +kernel

private def box10672_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_11_gram24_run0 0 0 1 8 (180357611035792) true).map Grid.toRows)
private def box10672_11_gram24_right : Option (Grid 12) := box10672_11_gram24_rightRows.map Grid.ofRows
private theorem box10672_11_gram24_right_eq : splitChild? row10672Orientation.signs box10672_11_gram24_run0 0 0 1 8 (180357611035792) true = box10672_11_gram24_right := by decide +kernel

private def box10672_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_11_gram24_left.bind (run row10672Orientation.signs 23 0x705272919271213032a99384a9437591a391a341a980958043109084903140314310439140315198918443818031))).map Grid.toRows)
private def box10672_11_gram25_run0 : Option (Grid 12) := box10672_11_gram25_run0Rows.map Grid.ofRows
private theorem box10672_11_gram25_run0_eq : (box10672_11_gram24_left.bind (run row10672Orientation.signs 23 0x705272919271213032a99384a9437591a391a341a980958043109084903140314310439140315198918443818031)) = box10672_11_gram25_run0 := by decide +kernel

private theorem box10672_11_gram25_run : box10672_11_gram24_left.bind (run row10672Orientation.signs 23 0x705272919271213032a99384a9437591a391a341a980958043109084903140314310439140315198918443818031) = box10672_11_gram25_run0 :=
  box10672_11_gram25_run0_eq

def box10672_11_gram25 : Tree 12 := .close 23 0x705272919271213032a99384a9437591a391a341a980958043109084903140314310439140315198918443818031
private theorem box10672_11_gram25_checked : box10672_11_gram25.checkToFrom row10672Orientation.signs (fun _ => false) box10672_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box10672_11_gram25_run (by decide +kernel)

private def box10672_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_11_gram24_right.bind (run row10672Orientation.signs 8 0x50844391903140315198918443818031))).map Grid.toRows)
private def box10672_11_gram26_run0 : Option (Grid 12) := box10672_11_gram26_run0Rows.map Grid.ofRows
private theorem box10672_11_gram26_run0_eq : (box10672_11_gram24_right.bind (run row10672Orientation.signs 8 0x50844391903140315198918443818031)) = box10672_11_gram26_run0 := by decide +kernel

private theorem box10672_11_gram26_run : box10672_11_gram24_right.bind (run row10672Orientation.signs 8 0x50844391903140315198918443818031) = box10672_11_gram26_run0 :=
  box10672_11_gram26_run0_eq

private def box10672_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_11_gram26_run0 0 0 1 10 (185896485884338) false).map Grid.toRows)
private def box10672_11_gram26_left : Option (Grid 12) := box10672_11_gram26_leftRows.map Grid.ofRows
private theorem box10672_11_gram26_left_eq : splitChild? row10672Orientation.signs box10672_11_gram26_run0 0 0 1 10 (185896485884338) false = box10672_11_gram26_left := by decide +kernel

private def box10672_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_11_gram26_run0 0 0 1 10 (185896485884338) true).map Grid.toRows)
private def box10672_11_gram26_right : Option (Grid 12) := box10672_11_gram26_rightRows.map Grid.ofRows
private theorem box10672_11_gram26_right_eq : splitChild? row10672Orientation.signs box10672_11_gram26_run0 0 0 1 10 (185896485884338) true = box10672_11_gram26_right := by decide +kernel

private def box10672_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_11_gram26_left.bind (run row10672Orientation.signs 22 0x64988694649886946498869464988694649864a58694a541321064a551a450a2a54142a021a051a4a052a341))).map Grid.toRows)
private def box10672_11_gram27_run0 : Option (Grid 12) := box10672_11_gram27_run0Rows.map Grid.ofRows
private theorem box10672_11_gram27_run0_eq : (box10672_11_gram26_left.bind (run row10672Orientation.signs 22 0x64988694649886946498869464988694649864a58694a541321064a551a450a2a54142a021a051a4a052a341)) = box10672_11_gram27_run0 := by decide +kernel

private theorem box10672_11_gram27_run : box10672_11_gram26_left.bind (run row10672Orientation.signs 22 0x64988694649886946498869464988694649864a58694a541321064a551a450a2a54142a021a051a4a052a341) = box10672_11_gram27_run0 :=
  box10672_11_gram27_run0_eq

private def box10672_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_11_gram27_run0 0 0 1 8 (194289362528749) false).map Grid.toRows)
private def box10672_11_gram27_left : Option (Grid 12) := box10672_11_gram27_leftRows.map Grid.ofRows
private theorem box10672_11_gram27_left_eq : splitChild? row10672Orientation.signs box10672_11_gram27_run0 0 0 1 8 (194289362528749) false = box10672_11_gram27_left := by decide +kernel

private def box10672_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_11_gram27_run0 0 0 1 8 (194289362528749) true).map Grid.toRows)
private def box10672_11_gram27_right : Option (Grid 12) := box10672_11_gram27_rightRows.map Grid.ofRows
private theorem box10672_11_gram27_right_eq : splitChild? row10672Orientation.signs box10672_11_gram27_run0 0 0 1 8 (194289362528749) true = box10672_11_gram27_right := by decide +kernel

private def box10672_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_11_gram27_left.bind (run row10672Orientation.signs 12 0x7052759172919271213032a951989184a943a391a9814381))).map Grid.toRows)
private def box10672_11_gram28_run0 : Option (Grid 12) := box10672_11_gram28_run0Rows.map Grid.ofRows
private theorem box10672_11_gram28_run0_eq : (box10672_11_gram27_left.bind (run row10672Orientation.signs 12 0x7052759172919271213032a951989184a943a391a9814381)) = box10672_11_gram28_run0 := by decide +kernel

private theorem box10672_11_gram28_run : box10672_11_gram27_left.bind (run row10672Orientation.signs 12 0x7052759172919271213032a951989184a943a391a9814381) = box10672_11_gram28_run0 :=
  box10672_11_gram28_run0_eq

def box10672_11_gram28 : Tree 12 := .close 12 0x7052759172919271213032a951989184a943a391a9814381
private theorem box10672_11_gram28_checked : box10672_11_gram28.checkToFrom row10672Orientation.signs (fun _ => false) box10672_11_gram27_left = true :=
  Tree.checkToFrom_close_eq box10672_11_gram28_run (by decide +kernel)

private def box10672_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_11_gram27_right.bind (run row10672Orientation.signs 22 0x964242919251952195804230213064a932a964985198429686949384918492a3a943a391a9814381a8418031))).map Grid.toRows)
private def box10672_11_gram29_run0 : Option (Grid 12) := box10672_11_gram29_run0Rows.map Grid.ofRows
private theorem box10672_11_gram29_run0_eq : (box10672_11_gram27_right.bind (run row10672Orientation.signs 22 0x964242919251952195804230213064a932a964985198429686949384918492a3a943a391a9814381a8418031)) = box10672_11_gram29_run0 := by decide +kernel

private theorem box10672_11_gram29_run : box10672_11_gram27_right.bind (run row10672Orientation.signs 22 0x964242919251952195804230213064a932a964985198429686949384918492a3a943a391a9814381a8418031) = box10672_11_gram29_run0 :=
  box10672_11_gram29_run0_eq

def box10672_11_gram29 : Tree 12 := .close 22 0x964242919251952195804230213064a932a964985198429686949384918492a3a943a391a9814381a8418031
private theorem box10672_11_gram29_checked : box10672_11_gram29.checkToFrom row10672Orientation.signs (fun _ => false) box10672_11_gram27_right = true :=
  Tree.checkToFrom_close_eq box10672_11_gram29_run (by decide +kernel)

def box10672_11_gram27 : Tree 12 := .split 22 0x64988694649886946498869464988694649864a58694a541321064a551a450a2a54142a021a051a4a052a341 1 8 (194289362528749) box10672_11_gram28 box10672_11_gram29
private theorem box10672_11_gram27_checked : box10672_11_gram27.checkToFrom row10672Orientation.signs (fun _ => false) box10672_11_gram26_left = true :=
  Tree.checkToFrom_split_eq box10672_11_gram27_run box10672_11_gram27_left_eq box10672_11_gram27_right_eq box10672_11_gram28_checked box10672_11_gram29_checked

private def box10672_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_11_gram26_right.bind (run row10672Orientation.signs 7 0xa8968694a94164a9a943a391a981))).map Grid.toRows)
private def box10672_11_gram30_run0 : Option (Grid 12) := box10672_11_gram30_run0Rows.map Grid.ofRows
private theorem box10672_11_gram30_run0_eq : (box10672_11_gram26_right.bind (run row10672Orientation.signs 7 0xa8968694a94164a9a943a391a981)) = box10672_11_gram30_run0 := by decide +kernel

private theorem box10672_11_gram30_run : box10672_11_gram26_right.bind (run row10672Orientation.signs 7 0xa8968694a94164a9a943a391a981) = box10672_11_gram30_run0 :=
  box10672_11_gram30_run0_eq

def box10672_11_gram30 : Tree 12 := .close 7 0xa8968694a94164a9a943a391a981
private theorem box10672_11_gram30_checked : box10672_11_gram30.checkToFrom row10672Orientation.signs (fun _ => false) box10672_11_gram26_right = true :=
  Tree.checkToFrom_close_eq box10672_11_gram30_run (by decide +kernel)

def box10672_11_gram26 : Tree 12 := .split 8 0x50844391903140315198918443818031 1 10 (185896485884338) box10672_11_gram27 box10672_11_gram30
private theorem box10672_11_gram26_checked : box10672_11_gram26.checkToFrom row10672Orientation.signs (fun _ => false) box10672_11_gram24_right = true :=
  Tree.checkToFrom_split_eq box10672_11_gram26_run box10672_11_gram26_left_eq box10672_11_gram26_right_eq box10672_11_gram27_checked box10672_11_gram30_checked

def box10672_11_gram24 : Tree 12 := .split 1 0xa041 1 8 (180357611035792) box10672_11_gram25 box10672_11_gram26
private theorem box10672_11_gram24_checked : box10672_11_gram24.checkToFrom row10672Orientation.signs (fun _ => false) box10672_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box10672_11_gram24_run box10672_11_gram24_left_eq box10672_11_gram24_right_eq box10672_11_gram25_checked box10672_11_gram26_checked

def box10672_11_gram16 : Tree 12 := .split 3 0x403143919184 1 10 (163571857746970) box10672_11_gram17 box10672_11_gram24
private theorem box10672_11_gram16_checked : box10672_11_gram16.checkToFrom row10672Orientation.signs (fun _ => false) box10672_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box10672_11_gram16_run box10672_11_gram16_left_eq box10672_11_gram16_right_eq box10672_11_gram17_checked box10672_11_gram24_checked

def box10672_11_gram14 : Tree 12 := .split 6 0x8143431040314310403151a4 1 8 (152494108049877) box10672_11_gram15 box10672_11_gram16
private theorem box10672_11_gram14_checked : box10672_11_gram14.checkToFrom row10672Orientation.signs (fun _ => false) box10672_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box10672_11_gram14_run box10672_11_gram14_left_eq box10672_11_gram14_right_eq box10672_11_gram15_checked box10672_11_gram16_checked

def box10672_11_gram0 : Tree 12 := .split 8 0x2130321064a543919041403121303210 1 10 (118922601472234) box10672_11_gram1 box10672_11_gram14
private theorem box10672_11_gram0_checked : box10672_11_gram0.checkToFrom row10672Orientation.signs (fun _ => false) box10672_11_start = true :=
  Tree.checkToFrom_split_eq box10672_11_gram0_run box10672_11_gram0_left_eq box10672_11_gram0_right_eq box10672_11_gram1_checked box10672_11_gram14_checked

def box10672_11 : CoherenceTree 12 := .box box10672_11_gram0

theorem box10672_11_checked : box10672_11.withAngles row10672Pattern row10672Orientation.signs row10672Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10672Pattern) (s := row10672Orientation.signs) (cuts := row10672Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box10672_11_gram0)
    box10672_11_start_eq box10672_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
