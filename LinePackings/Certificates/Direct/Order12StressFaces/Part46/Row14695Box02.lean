module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part46.Row14695Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part46.Row14695Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14695 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14695_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14695Pattern row14695Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box14695_2_start : Option (Grid 12) := box14695_2_startRows.map Grid.ofRows
private theorem box14695_2_start_eq : (some (angleStart row14695Pattern row14695Cuts (204526754952379, 204896190859312))) = box14695_2_start := by decide +kernel

private def box14695_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_2_start.bind (run row14695Orientation.signs 8 0xa58484a5a6974253a781403132607230))).map Grid.toRows)
private def box14695_2_gram0_run0 : Option (Grid 12) := box14695_2_gram0_run0Rows.map Grid.ofRows
private theorem box14695_2_gram0_run0_eq : (box14695_2_start.bind (run row14695Orientation.signs 8 0xa58484a5a6974253a781403132607230)) = box14695_2_gram0_run0 := by decide +kernel

private theorem box14695_2_gram0_run : box14695_2_start.bind (run row14695Orientation.signs 8 0xa58484a5a6974253a781403132607230) = box14695_2_gram0_run0 :=
  box14695_2_gram0_run0_eq

private def box14695_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_2_gram0_run0 0 0 2 9 (-110324860391599) false).map Grid.toRows)
private def box14695_2_gram0_left : Option (Grid 12) := box14695_2_gram0_leftRows.map Grid.ofRows
private theorem box14695_2_gram0_left_eq : splitChild? row14695Orientation.signs box14695_2_gram0_run0 0 0 2 9 (-110324860391599) false = box14695_2_gram0_left := by decide +kernel

private def box14695_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_2_gram0_run0 0 0 2 9 (-110324860391599) true).map Grid.toRows)
private def box14695_2_gram0_right : Option (Grid 12) := box14695_2_gram0_rightRows.map Grid.ofRows
private theorem box14695_2_gram0_right_eq : splitChild? row14695Orientation.signs box14695_2_gram0_run0 0 0 2 9 (-110324860391599) true = box14695_2_gram0_right := by decide +kernel

private def box14695_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_2_gram0_left.bind (run row14695Orientation.signs 2 0xa2973290))).map Grid.toRows)
private def box14695_2_gram1_run0 : Option (Grid 12) := box14695_2_gram1_run0Rows.map Grid.ofRows
private theorem box14695_2_gram1_run0_eq : (box14695_2_gram0_left.bind (run row14695Orientation.signs 2 0xa2973290)) = box14695_2_gram1_run0 := by decide +kernel

private theorem box14695_2_gram1_run : box14695_2_gram0_left.bind (run row14695Orientation.signs 2 0xa2973290) = box14695_2_gram1_run0 :=
  box14695_2_gram1_run0_eq

private def box14695_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_2_gram1_run0 0 0 2 3 (76049272060934) false).map Grid.toRows)
private def box14695_2_gram1_left : Option (Grid 12) := box14695_2_gram1_leftRows.map Grid.ofRows
private theorem box14695_2_gram1_left_eq : splitChild? row14695Orientation.signs box14695_2_gram1_run0 0 0 2 3 (76049272060934) false = box14695_2_gram1_left := by decide +kernel

private def box14695_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_2_gram1_run0 0 0 2 3 (76049272060934) true).map Grid.toRows)
private def box14695_2_gram1_right : Option (Grid 12) := box14695_2_gram1_rightRows.map Grid.ofRows
private theorem box14695_2_gram1_right_eq : splitChild? row14695Orientation.signs box14695_2_gram1_run0 0 0 2 3 (76049272060934) true = box14695_2_gram1_right := by decide +kernel

private def box14695_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_2_gram1_left.bind (run row14695Orientation.signs 1 0x6532))).map Grid.toRows)
private def box14695_2_gram2_run0 : Option (Grid 12) := box14695_2_gram2_run0Rows.map Grid.ofRows
private theorem box14695_2_gram2_run0_eq : (box14695_2_gram1_left.bind (run row14695Orientation.signs 1 0x6532)) = box14695_2_gram2_run0 := by decide +kernel

private theorem box14695_2_gram2_run : box14695_2_gram1_left.bind (run row14695Orientation.signs 1 0x6532) = box14695_2_gram2_run0 :=
  box14695_2_gram2_run0_eq

private def box14695_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_2_gram2_run0 0 0 2 9 (-157610525625456) false).map Grid.toRows)
private def box14695_2_gram2_left : Option (Grid 12) := box14695_2_gram2_leftRows.map Grid.ofRows
private theorem box14695_2_gram2_left_eq : splitChild? row14695Orientation.signs box14695_2_gram2_run0 0 0 2 9 (-157610525625456) false = box14695_2_gram2_left := by decide +kernel

private def box14695_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_2_gram2_run0 0 0 2 9 (-157610525625456) true).map Grid.toRows)
private def box14695_2_gram2_right : Option (Grid 12) := box14695_2_gram2_rightRows.map Grid.ofRows
private theorem box14695_2_gram2_right_eq : splitChild? row14695Orientation.signs box14695_2_gram2_run0 0 0 2 9 (-157610525625456) true = box14695_2_gram2_right := by decide +kernel

private def box14695_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_2_gram2_left.bind (run row14695Orientation.signs 9 0xa296a697a054765375985098759372939532))).map Grid.toRows)
private def box14695_2_gram3_run0 : Option (Grid 12) := box14695_2_gram3_run0Rows.map Grid.ofRows
private theorem box14695_2_gram3_run0_eq : (box14695_2_gram2_left.bind (run row14695Orientation.signs 9 0xa296a697a054765375985098759372939532)) = box14695_2_gram3_run0 := by decide +kernel

private theorem box14695_2_gram3_run : box14695_2_gram2_left.bind (run row14695Orientation.signs 9 0xa296a697a054765375985098759372939532) = box14695_2_gram3_run0 :=
  box14695_2_gram3_run0_eq

private def box14695_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_2_gram3_run0 0 0 2 3 (45901400992410) false).map Grid.toRows)
private def box14695_2_gram3_left : Option (Grid 12) := box14695_2_gram3_leftRows.map Grid.ofRows
private theorem box14695_2_gram3_left_eq : splitChild? row14695Orientation.signs box14695_2_gram3_run0 0 0 2 3 (45901400992410) false = box14695_2_gram3_left := by decide +kernel

private def box14695_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_2_gram3_run0 0 0 2 3 (45901400992410) true).map Grid.toRows)
private def box14695_2_gram3_right : Option (Grid 12) := box14695_2_gram3_rightRows.map Grid.ofRows
private theorem box14695_2_gram3_right_eq : splitChild? row14695Orientation.signs box14695_2_gram3_run0 0 0 2 3 (45901400992410) true = box14695_2_gram3_right := by decide +kernel

private def box14695_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_2_gram3_left.bind (run row14695Orientation.signs 32 0xa154a582a1825182a890a29021303298a29682969286a0868692a632a08186a082a0a890a290a680a180a397a296a793a392a092a632a781a281a081a397a296a793a193a392a681a18061a9a296a092a68161a9a6978697a29676536132a781a18061307598a69782737653a0929532653260322130))).map Grid.toRows)
private def box14695_2_gram4_run0 : Option (Grid 12) := box14695_2_gram4_run0Rows.map Grid.ofRows
private theorem box14695_2_gram4_run0_eq : (box14695_2_gram3_left.bind (run row14695Orientation.signs 32 0xa154a582a1825182a890a29021303298a29682969286a0868692a632a08186a082a0a890a290a680a180a397a296a793a392a092a632a781a281a081a397a296a793a193a392a681a18061a9a296a092a68161a9a6978697a29676536132a781a18061307598a69782737653a0929532653260322130)) = box14695_2_gram4_run0 := by decide +kernel

private def box14695_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_2_gram4_run0.bind (run row14695Orientation.signs 27 0xa154a582a1825182a890a29021303298a29682969286a0868692a632a08186a082a0a890a290a680a180a397a296a793a392a092a632))).map Grid.toRows)
private def box14695_2_gram4_run32 : Option (Grid 12) := box14695_2_gram4_run32Rows.map Grid.ofRows
private theorem box14695_2_gram4_run32_eq : (box14695_2_gram4_run0.bind (run row14695Orientation.signs 27 0xa154a582a1825182a890a29021303298a29682969286a0868692a632a08186a082a0a890a290a680a180a397a296a793a392a092a632)) = box14695_2_gram4_run32 := by decide +kernel

private theorem box14695_2_gram4_run : box14695_2_gram3_left.bind (run row14695Orientation.signs 59 0xa154a582a1825182a890a29021303298a29682969286a0868692a632a08186a082a0a890a290a680a180a397a296a793a392a092a632a781a281a081a397a296a793a193a392a681a18061a9a296a092a68161a9a6978697a29676536132a781a18061307598a69782737653a0929532653260322130) = box14695_2_gram4_run32 :=
  run_from_eq row14695Orientation.signs 32 27 0xa154a582a1825182a890a29021303298a29682969286a0868692a632a08186a082a0a890a290a680a180a397a296a793a392a092a632a781a281a081a397a296a793a193a392a681a18061a9a296a092a68161a9a6978697a29676536132a781a18061307598a69782737653a0929532653260322130 box14695_2_gram4_run0_eq (box14695_2_gram4_run32_eq)

def box14695_2_gram4 : Tree 12 := .close 59 0xa154a582a1825182a890a29021303298a29682969286a0868692a632a08186a082a0a890a290a680a180a397a296a793a392a092a632a781a281a081a397a296a793a193a392a681a18061a9a296a092a68161a9a6978697a29676536132a781a18061307598a69782737653a0929532653260322130
private theorem box14695_2_gram4_checked : box14695_2_gram4.checkToFrom row14695Orientation.signs (fun _ => false) box14695_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box14695_2_gram4_run (by decide +kernel)

private def box14695_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_2_gram3_right.bind (run row14695Orientation.signs 1 0x9032))).map Grid.toRows)
private def box14695_2_gram5_run0 : Option (Grid 12) := box14695_2_gram5_run0Rows.map Grid.ofRows
private theorem box14695_2_gram5_run0_eq : (box14695_2_gram3_right.bind (run row14695Orientation.signs 1 0x9032)) = box14695_2_gram5_run0 := by decide +kernel

private theorem box14695_2_gram5_run : box14695_2_gram3_right.bind (run row14695Orientation.signs 1 0x9032) = box14695_2_gram5_run0 :=
  box14695_2_gram5_run0_eq

def box14695_2_gram5 : Tree 12 := .close 1 0x9032
private theorem box14695_2_gram5_checked : box14695_2_gram5.checkToFrom row14695Orientation.signs (fun _ => false) box14695_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box14695_2_gram5_run (by decide +kernel)

def box14695_2_gram3 : Tree 12 := .split 9 0xa296a697a054765375985098759372939532 2 3 (45901400992410) box14695_2_gram4 box14695_2_gram5
private theorem box14695_2_gram3_checked : box14695_2_gram3.checkToFrom row14695Orientation.signs (fun _ => false) box14695_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box14695_2_gram3_run box14695_2_gram3_left_eq box14695_2_gram3_right_eq box14695_2_gram4_checked box14695_2_gram5_checked

private def box14695_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_2_gram2_right.bind (run row14695Orientation.signs 1 0xa296))).map Grid.toRows)
private def box14695_2_gram6_run0 : Option (Grid 12) := box14695_2_gram6_run0Rows.map Grid.ofRows
private theorem box14695_2_gram6_run0_eq : (box14695_2_gram2_right.bind (run row14695Orientation.signs 1 0xa296)) = box14695_2_gram6_run0 := by decide +kernel

private theorem box14695_2_gram6_run : box14695_2_gram2_right.bind (run row14695Orientation.signs 1 0xa296) = box14695_2_gram6_run0 :=
  box14695_2_gram6_run0_eq

private def box14695_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_2_gram6_run0 0 0 2 3 (45901400992410) false).map Grid.toRows)
private def box14695_2_gram6_left : Option (Grid 12) := box14695_2_gram6_leftRows.map Grid.ofRows
private theorem box14695_2_gram6_left_eq : splitChild? row14695Orientation.signs box14695_2_gram6_run0 0 0 2 3 (45901400992410) false = box14695_2_gram6_left := by decide +kernel

private def box14695_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_2_gram6_run0 0 0 2 3 (45901400992410) true).map Grid.toRows)
private def box14695_2_gram6_right : Option (Grid 12) := box14695_2_gram6_rightRows.map Grid.ofRows
private theorem box14695_2_gram6_right_eq : splitChild? row14695Orientation.signs box14695_2_gram6_run0 0 0 2 3 (45901400992410) true = box14695_2_gram6_right := by decide +kernel

private def box14695_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_2_gram6_left.bind (run row14695Orientation.signs 5 0x61326130653260322130))).map Grid.toRows)
private def box14695_2_gram7_run0 : Option (Grid 12) := box14695_2_gram7_run0Rows.map Grid.ofRows
private theorem box14695_2_gram7_run0_eq : (box14695_2_gram6_left.bind (run row14695Orientation.signs 5 0x61326130653260322130)) = box14695_2_gram7_run0 := by decide +kernel

private theorem box14695_2_gram7_run : box14695_2_gram6_left.bind (run row14695Orientation.signs 5 0x61326130653260322130) = box14695_2_gram7_run0 :=
  box14695_2_gram7_run0_eq

private def box14695_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_2_gram7_run0 0 0 2 9 (-133967693008528) false).map Grid.toRows)
private def box14695_2_gram7_left : Option (Grid 12) := box14695_2_gram7_leftRows.map Grid.ofRows
private theorem box14695_2_gram7_left_eq : splitChild? row14695Orientation.signs box14695_2_gram7_run0 0 0 2 9 (-133967693008528) false = box14695_2_gram7_left := by decide +kernel

private def box14695_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_2_gram7_run0 0 0 2 9 (-133967693008528) true).map Grid.toRows)
private def box14695_2_gram7_right : Option (Grid 12) := box14695_2_gram7_rightRows.map Grid.ofRows
private theorem box14695_2_gram7_right_eq : splitChild? row14695Orientation.signs box14695_2_gram7_run0 0 0 2 9 (-133967693008528) true = box14695_2_gram7_right := by decide +kernel

private def box14695_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_2_gram7_left.bind (run row14695Orientation.signs 32 0xa3212130321021a8a397a296a154a793a193a692a392a5325132a2812130321021a8a397a296a7938273a392a632a132a781a281a397a297a2968296a79382937293a193a392))).map Grid.toRows)
private def box14695_2_gram8_run0 : Option (Grid 12) := box14695_2_gram8_run0Rows.map Grid.ofRows
private theorem box14695_2_gram8_run0_eq : (box14695_2_gram7_left.bind (run row14695Orientation.signs 32 0xa3212130321021a8a397a296a154a793a193a692a392a5325132a2812130321021a8a397a296a7938273a392a632a132a781a281a397a297a2968296a79382937293a193a392)) = box14695_2_gram8_run0 := by decide +kernel

private def box14695_2_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_2_gram8_run0.bind (run row14695Orientation.signs 3 0xa32121303210))).map Grid.toRows)
private def box14695_2_gram8_run32 : Option (Grid 12) := box14695_2_gram8_run32Rows.map Grid.ofRows
private theorem box14695_2_gram8_run32_eq : (box14695_2_gram8_run0.bind (run row14695Orientation.signs 3 0xa32121303210)) = box14695_2_gram8_run32 := by decide +kernel

private theorem box14695_2_gram8_run : box14695_2_gram7_left.bind (run row14695Orientation.signs 35 0xa3212130321021a8a397a296a154a793a193a692a392a5325132a2812130321021a8a397a296a7938273a392a632a132a781a281a397a297a2968296a79382937293a193a392) = box14695_2_gram8_run32 :=
  run_from_eq row14695Orientation.signs 32 3 0xa3212130321021a8a397a296a154a793a193a692a392a5325132a2812130321021a8a397a296a7938273a392a632a132a781a281a397a297a2968296a79382937293a193a392 box14695_2_gram8_run0_eq (box14695_2_gram8_run32_eq)

def box14695_2_gram8 : Tree 12 := .close 35 0xa3212130321021a8a397a296a154a793a193a692a392a5325132a2812130321021a8a397a296a7938273a392a632a132a781a281a397a297a2968296a79382937293a193a392
private theorem box14695_2_gram8_checked : box14695_2_gram8.checkToFrom row14695Orientation.signs (fun _ => false) box14695_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box14695_2_gram8_run (by decide +kernel)

private def box14695_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_2_gram7_right.bind (run row14695Orientation.signs 32 0x215442a343a1a32121a8a397a297a1935163a792a392a72161a921a8a297a2968273a792a781a68161a9a6977293a19386927692a392a7817298a296829381939132))).map Grid.toRows)
private def box14695_2_gram9_run0 : Option (Grid 12) := box14695_2_gram9_run0Rows.map Grid.ofRows
private theorem box14695_2_gram9_run0_eq : (box14695_2_gram7_right.bind (run row14695Orientation.signs 32 0x215442a343a1a32121a8a397a297a1935163a792a392a72161a921a8a297a2968273a792a781a68161a9a6977293a19386927692a392a7817298a296829381939132)) = box14695_2_gram9_run0 := by decide +kernel

private def box14695_2_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_2_gram9_run0.bind (run row14695Orientation.signs 1 0x2154))).map Grid.toRows)
private def box14695_2_gram9_run32 : Option (Grid 12) := box14695_2_gram9_run32Rows.map Grid.ofRows
private theorem box14695_2_gram9_run32_eq : (box14695_2_gram9_run0.bind (run row14695Orientation.signs 1 0x2154)) = box14695_2_gram9_run32 := by decide +kernel

private theorem box14695_2_gram9_run : box14695_2_gram7_right.bind (run row14695Orientation.signs 33 0x215442a343a1a32121a8a397a297a1935163a792a392a72161a921a8a297a2968273a792a781a68161a9a6977293a19386927692a392a7817298a296829381939132) = box14695_2_gram9_run32 :=
  run_from_eq row14695Orientation.signs 32 1 0x215442a343a1a32121a8a397a297a1935163a792a392a72161a921a8a297a2968273a792a781a68161a9a6977293a19386927692a392a7817298a296829381939132 box14695_2_gram9_run0_eq (box14695_2_gram9_run32_eq)

def box14695_2_gram9 : Tree 12 := .close 33 0x215442a343a1a32121a8a397a297a1935163a792a392a72161a921a8a297a2968273a792a781a68161a9a6977293a19386927692a392a7817298a296829381939132
private theorem box14695_2_gram9_checked : box14695_2_gram9.checkToFrom row14695Orientation.signs (fun _ => false) box14695_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box14695_2_gram9_run (by decide +kernel)

def box14695_2_gram7 : Tree 12 := .split 5 0x61326130653260322130 2 9 (-133967693008528) box14695_2_gram8 box14695_2_gram9
private theorem box14695_2_gram7_checked : box14695_2_gram7.checkToFrom row14695Orientation.signs (fun _ => false) box14695_2_gram6_left = true :=
  Tree.checkToFrom_split_eq box14695_2_gram7_run box14695_2_gram7_left_eq box14695_2_gram7_right_eq box14695_2_gram8_checked box14695_2_gram9_checked

private def box14695_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_2_gram6_right.bind (run row14695Orientation.signs 3 0xa28182312130))).map Grid.toRows)
private def box14695_2_gram10_run0 : Option (Grid 12) := box14695_2_gram10_run0Rows.map Grid.ofRows
private theorem box14695_2_gram10_run0_eq : (box14695_2_gram6_right.bind (run row14695Orientation.signs 3 0xa28182312130)) = box14695_2_gram10_run0 := by decide +kernel

private theorem box14695_2_gram10_run : box14695_2_gram6_right.bind (run row14695Orientation.signs 3 0xa28182312130) = box14695_2_gram10_run0 :=
  box14695_2_gram10_run0_eq

def box14695_2_gram10 : Tree 12 := .close 3 0xa28182312130
private theorem box14695_2_gram10_checked : box14695_2_gram10.checkToFrom row14695Orientation.signs (fun _ => false) box14695_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box14695_2_gram10_run (by decide +kernel)

def box14695_2_gram6 : Tree 12 := .split 1 0xa296 2 3 (45901400992410) box14695_2_gram7 box14695_2_gram10
private theorem box14695_2_gram6_checked : box14695_2_gram6.checkToFrom row14695Orientation.signs (fun _ => false) box14695_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box14695_2_gram6_run box14695_2_gram6_left_eq box14695_2_gram6_right_eq box14695_2_gram7_checked box14695_2_gram10_checked

def box14695_2_gram2 : Tree 12 := .split 1 0x6532 2 9 (-157610525625456) box14695_2_gram3 box14695_2_gram6
private theorem box14695_2_gram2_checked : box14695_2_gram2.checkToFrom row14695Orientation.signs (fun _ => false) box14695_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box14695_2_gram2_run box14695_2_gram2_left_eq box14695_2_gram2_right_eq box14695_2_gram3_checked box14695_2_gram6_checked

private def box14695_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_2_gram1_right.bind (run row14695Orientation.signs 13 0xa2858273a263a653a352a5326532a28132418231723021304320))).map Grid.toRows)
private def box14695_2_gram11_run0 : Option (Grid 12) := box14695_2_gram11_run0Rows.map Grid.ofRows
private theorem box14695_2_gram11_run0_eq : (box14695_2_gram1_right.bind (run row14695Orientation.signs 13 0xa2858273a263a653a352a5326532a28132418231723021304320)) = box14695_2_gram11_run0 := by decide +kernel

private theorem box14695_2_gram11_run : box14695_2_gram1_right.bind (run row14695Orientation.signs 13 0xa2858273a263a653a352a5326532a28132418231723021304320) = box14695_2_gram11_run0 :=
  box14695_2_gram11_run0_eq

def box14695_2_gram11 : Tree 12 := .close 13 0xa2858273a263a653a352a5326532a28132418231723021304320
private theorem box14695_2_gram11_checked : box14695_2_gram11.checkToFrom row14695Orientation.signs (fun _ => false) box14695_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box14695_2_gram11_run (by decide +kernel)

def box14695_2_gram1 : Tree 12 := .split 2 0xa2973290 2 3 (76049272060934) box14695_2_gram2 box14695_2_gram11
private theorem box14695_2_gram1_checked : box14695_2_gram1.checkToFrom row14695Orientation.signs (fun _ => false) box14695_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box14695_2_gram1_run box14695_2_gram1_left_eq box14695_2_gram1_right_eq box14695_2_gram2_checked box14695_2_gram11_checked

private theorem box14695_2_gram12_run : box14695_2_gram0_right.bind (run row14695Orientation.signs 0 0x0) = box14695_2_gram0_right :=
  run_from_zero row14695Orientation.signs 0 box14695_2_gram0_right

private def box14695_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_2_gram0_right 0 0 2 3 (77448641622966) false).map Grid.toRows)
private def box14695_2_gram12_left : Option (Grid 12) := box14695_2_gram12_leftRows.map Grid.ofRows
private theorem box14695_2_gram12_left_eq : splitChild? row14695Orientation.signs box14695_2_gram0_right 0 0 2 3 (77448641622966) false = box14695_2_gram12_left := by decide +kernel

private def box14695_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_2_gram0_right 0 0 2 3 (77448641622966) true).map Grid.toRows)
private def box14695_2_gram12_right : Option (Grid 12) := box14695_2_gram12_rightRows.map Grid.ofRows
private theorem box14695_2_gram12_right_eq : splitChild? row14695Orientation.signs box14695_2_gram0_right 0 0 2 3 (77448641622966) true = box14695_2_gram12_right := by decide +kernel

private def box14695_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_2_gram12_left.bind (run row14695Orientation.signs 1 0x2130))).map Grid.toRows)
private def box14695_2_gram13_run0 : Option (Grid 12) := box14695_2_gram13_run0Rows.map Grid.ofRows
private theorem box14695_2_gram13_run0_eq : (box14695_2_gram12_left.bind (run row14695Orientation.signs 1 0x2130)) = box14695_2_gram13_run0 := by decide +kernel

private theorem box14695_2_gram13_run : box14695_2_gram12_left.bind (run row14695Orientation.signs 1 0x2130) = box14695_2_gram13_run0 :=
  box14695_2_gram13_run0_eq

private def box14695_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_2_gram13_run0 0 0 2 9 (-63039195157743) false).map Grid.toRows)
private def box14695_2_gram13_left : Option (Grid 12) := box14695_2_gram13_leftRows.map Grid.ofRows
private theorem box14695_2_gram13_left_eq : splitChild? row14695Orientation.signs box14695_2_gram13_run0 0 0 2 9 (-63039195157743) false = box14695_2_gram13_left := by decide +kernel

private def box14695_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_2_gram13_run0 0 0 2 9 (-63039195157743) true).map Grid.toRows)
private def box14695_2_gram13_right : Option (Grid 12) := box14695_2_gram13_rightRows.map Grid.ofRows
private theorem box14695_2_gram13_right_eq : splitChild? row14695Orientation.signs box14695_2_gram13_run0 0 0 2 9 (-63039195157743) true = box14695_2_gram13_right := by decide +kernel

private def box14695_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_2_gram13_left.bind (run row14695Orientation.signs 32 0xa392a342a28142514321213051203210a198829721975187a296a28542858293729381937193a653759263925092a3729532653291329231a721213032102197a296a2858293729371939562653291322130321021977290729882908293))).map Grid.toRows)
private def box14695_2_gram14_run0 : Option (Grid 12) := box14695_2_gram14_run0Rows.map Grid.ofRows
private theorem box14695_2_gram14_run0_eq : (box14695_2_gram13_left.bind (run row14695Orientation.signs 32 0xa392a342a28142514321213051203210a198829721975187a296a28542858293729381937193a653759263925092a3729532653291329231a721213032102197a296a2858293729371939562653291322130321021977290729882908293)) = box14695_2_gram14_run0 := by decide +kernel

private def box14695_2_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_2_gram14_run0.bind (run row14695Orientation.signs 15 0xa392a342a28142514321213051203210a198829721975187a296a2854285))).map Grid.toRows)
private def box14695_2_gram14_run32 : Option (Grid 12) := box14695_2_gram14_run32Rows.map Grid.ofRows
private theorem box14695_2_gram14_run32_eq : (box14695_2_gram14_run0.bind (run row14695Orientation.signs 15 0xa392a342a28142514321213051203210a198829721975187a296a2854285)) = box14695_2_gram14_run32 := by decide +kernel

private theorem box14695_2_gram14_run : box14695_2_gram13_left.bind (run row14695Orientation.signs 47 0xa392a342a28142514321213051203210a198829721975187a296a28542858293729381937193a653759263925092a3729532653291329231a721213032102197a296a2858293729371939562653291322130321021977290729882908293) = box14695_2_gram14_run32 :=
  run_from_eq row14695Orientation.signs 32 15 0xa392a342a28142514321213051203210a198829721975187a296a28542858293729381937193a653759263925092a3729532653291329231a721213032102197a296a2858293729371939562653291322130321021977290729882908293 box14695_2_gram14_run0_eq (box14695_2_gram14_run32_eq)

def box14695_2_gram14 : Tree 12 := .close 47 0xa392a342a28142514321213051203210a198829721975187a296a28542858293729381937193a653759263925092a3729532653291329231a721213032102197a296a2858293729371939562653291322130321021977290729882908293
private theorem box14695_2_gram14_checked : box14695_2_gram14.checkToFrom row14695Orientation.signs (fun _ => false) box14695_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box14695_2_gram14_run (by decide +kernel)

private def box14695_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_2_gram13_right.bind (run row14695Orientation.signs 4 0x2087829372937291))).map Grid.toRows)
private def box14695_2_gram15_run0 : Option (Grid 12) := box14695_2_gram15_run0Rows.map Grid.ofRows
private theorem box14695_2_gram15_run0_eq : (box14695_2_gram13_right.bind (run row14695Orientation.signs 4 0x2087829372937291)) = box14695_2_gram15_run0 := by decide +kernel

private theorem box14695_2_gram15_run : box14695_2_gram13_right.bind (run row14695Orientation.signs 4 0x2087829372937291) = box14695_2_gram15_run0 :=
  box14695_2_gram15_run0_eq

def box14695_2_gram15 : Tree 12 := .close 4 0x2087829372937291
private theorem box14695_2_gram15_checked : box14695_2_gram15.checkToFrom row14695Orientation.signs (fun _ => false) box14695_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box14695_2_gram15_run (by decide +kernel)

def box14695_2_gram13 : Tree 12 := .split 1 0x2130 2 9 (-63039195157743) box14695_2_gram14 box14695_2_gram15
private theorem box14695_2_gram13_checked : box14695_2_gram13.checkToFrom row14695Orientation.signs (fun _ => false) box14695_2_gram12_left = true :=
  Tree.checkToFrom_split_eq box14695_2_gram13_run box14695_2_gram13_left_eq box14695_2_gram13_right_eq box14695_2_gram14_checked box14695_2_gram15_checked

private def box14695_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_2_gram12_right.bind (run row14695Orientation.signs 8 0x72939283728382733241723021304320))).map Grid.toRows)
private def box14695_2_gram16_run0 : Option (Grid 12) := box14695_2_gram16_run0Rows.map Grid.ofRows
private theorem box14695_2_gram16_run0_eq : (box14695_2_gram12_right.bind (run row14695Orientation.signs 8 0x72939283728382733241723021304320)) = box14695_2_gram16_run0 := by decide +kernel

private theorem box14695_2_gram16_run : box14695_2_gram12_right.bind (run row14695Orientation.signs 8 0x72939283728382733241723021304320) = box14695_2_gram16_run0 :=
  box14695_2_gram16_run0_eq

def box14695_2_gram16 : Tree 12 := .close 8 0x72939283728382733241723021304320
private theorem box14695_2_gram16_checked : box14695_2_gram16.checkToFrom row14695Orientation.signs (fun _ => false) box14695_2_gram12_right = true :=
  Tree.checkToFrom_close_eq box14695_2_gram16_run (by decide +kernel)

def box14695_2_gram12 : Tree 12 := .split 0 0x0 2 3 (77448641622966) box14695_2_gram13 box14695_2_gram16
private theorem box14695_2_gram12_checked : box14695_2_gram12.checkToFrom row14695Orientation.signs (fun _ => false) box14695_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box14695_2_gram12_run box14695_2_gram12_left_eq box14695_2_gram12_right_eq box14695_2_gram13_checked box14695_2_gram16_checked

def box14695_2_gram0 : Tree 12 := .split 8 0xa58484a5a6974253a781403132607230 2 9 (-110324860391599) box14695_2_gram1 box14695_2_gram12
private theorem box14695_2_gram0_checked : box14695_2_gram0.checkToFrom row14695Orientation.signs (fun _ => false) box14695_2_start = true :=
  Tree.checkToFrom_split_eq box14695_2_gram0_run box14695_2_gram0_left_eq box14695_2_gram0_right_eq box14695_2_gram1_checked box14695_2_gram12_checked

def box14695_2 : CoherenceTree 12 := .box box14695_2_gram0

theorem box14695_2_checked : box14695_2.withAngles row14695Pattern row14695Orientation.signs row14695Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14695Pattern) (s := row14695Orientation.signs) (cuts := row14695Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box14695_2_gram0)
    box14695_2_start_eq box14695_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
