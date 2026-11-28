module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12806Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12806Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12806 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12806_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12806Pattern row12806Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box12806_3_start : Option (Grid 12) := box12806_3_startRows.map Grid.ofRows
private theorem box12806_3_start_eq : (some (angleStart row12806Pattern row12806Cuts (204896190859312, 205265626766245))) = box12806_3_start := by decide +kernel

private def box12806_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_3_start.bind (run row12806Orientation.signs 7 0x32102130321021303210b1a42130))).map Grid.toRows)
private def box12806_3_gram0_run0 : Option (Grid 12) := box12806_3_gram0_run0Rows.map Grid.ofRows
private theorem box12806_3_gram0_run0_eq : (box12806_3_start.bind (run row12806Orientation.signs 7 0x32102130321021303210b1a42130)) = box12806_3_gram0_run0 := by decide +kernel

private theorem box12806_3_gram0_run : box12806_3_start.bind (run row12806Orientation.signs 7 0x32102130321021303210b1a42130) = box12806_3_gram0_run0 :=
  box12806_3_gram0_run0_eq

private def box12806_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_3_gram0_run0 0 0 3 4 (111046945961443) false).map Grid.toRows)
private def box12806_3_gram0_left : Option (Grid 12) := box12806_3_gram0_leftRows.map Grid.ofRows
private theorem box12806_3_gram0_left_eq : splitChild? row12806Orientation.signs box12806_3_gram0_run0 0 0 3 4 (111046945961443) false = box12806_3_gram0_left := by decide +kernel

private def box12806_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_3_gram0_run0 0 0 3 4 (111046945961443) true).map Grid.toRows)
private def box12806_3_gram0_right : Option (Grid 12) := box12806_3_gram0_rightRows.map Grid.ofRows
private theorem box12806_3_gram0_right_eq : splitChild? row12806Orientation.signs box12806_3_gram0_run0 0 0 3 4 (111046945961443) true = box12806_3_gram0_right := by decide +kernel

private theorem box12806_3_gram1_run : box12806_3_gram0_left.bind (run row12806Orientation.signs 0 0x0) = box12806_3_gram0_left :=
  run_from_zero row12806Orientation.signs 0 box12806_3_gram0_left

private def box12806_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_3_gram0_left 0 0 3 11 (-111046945961444) false).map Grid.toRows)
private def box12806_3_gram1_left : Option (Grid 12) := box12806_3_gram1_leftRows.map Grid.ofRows
private theorem box12806_3_gram1_left_eq : splitChild? row12806Orientation.signs box12806_3_gram0_left 0 0 3 11 (-111046945961444) false = box12806_3_gram1_left := by decide +kernel

private def box12806_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_3_gram0_left 0 0 3 11 (-111046945961444) true).map Grid.toRows)
private def box12806_3_gram1_right : Option (Grid 12) := box12806_3_gram1_rightRows.map Grid.ofRows
private theorem box12806_3_gram1_right_eq : splitChild? row12806Orientation.signs box12806_3_gram0_left 0 0 3 11 (-111046945961444) true = box12806_3_gram1_right := by decide +kernel

private theorem box12806_3_gram2_run : box12806_3_gram1_left.bind (run row12806Orientation.signs 0 0x0) = box12806_3_gram1_left :=
  run_from_zero row12806Orientation.signs 0 box12806_3_gram1_left

private def box12806_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_3_gram1_left 0 0 3 4 (63937605559042) false).map Grid.toRows)
private def box12806_3_gram2_left : Option (Grid 12) := box12806_3_gram2_leftRows.map Grid.ofRows
private theorem box12806_3_gram2_left_eq : splitChild? row12806Orientation.signs box12806_3_gram1_left 0 0 3 4 (63937605559042) false = box12806_3_gram2_left := by decide +kernel

private def box12806_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_3_gram1_left 0 0 3 4 (63937605559042) true).map Grid.toRows)
private def box12806_3_gram2_right : Option (Grid 12) := box12806_3_gram2_rightRows.map Grid.ofRows
private theorem box12806_3_gram2_right_eq : splitChild? row12806Orientation.signs box12806_3_gram1_left 0 0 3 4 (63937605559042) true = box12806_3_gram2_right := by decide +kernel

private def box12806_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_3_gram2_left.bind (run row12806Orientation.signs 2 0x81434031))).map Grid.toRows)
private def box12806_3_gram3_run0 : Option (Grid 12) := box12806_3_gram3_run0Rows.map Grid.ofRows
private theorem box12806_3_gram3_run0_eq : (box12806_3_gram2_left.bind (run row12806Orientation.signs 2 0x81434031)) = box12806_3_gram3_run0 := by decide +kernel

private theorem box12806_3_gram3_run : box12806_3_gram2_left.bind (run row12806Orientation.signs 2 0x81434031) = box12806_3_gram3_run0 :=
  box12806_3_gram3_run0_eq

private def box12806_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_3_gram3_run0 0 0 3 11 (-158156286363845) false).map Grid.toRows)
private def box12806_3_gram3_left : Option (Grid 12) := box12806_3_gram3_leftRows.map Grid.ofRows
private theorem box12806_3_gram3_left_eq : splitChild? row12806Orientation.signs box12806_3_gram3_run0 0 0 3 11 (-158156286363845) false = box12806_3_gram3_left := by decide +kernel

private def box12806_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_3_gram3_run0 0 0 3 11 (-158156286363845) true).map Grid.toRows)
private def box12806_3_gram3_right : Option (Grid 12) := box12806_3_gram3_rightRows.map Grid.ofRows
private theorem box12806_3_gram3_right_eq : splitChild? row12806Orientation.signs box12806_3_gram3_run0 0 0 3 11 (-158156286363845) true = box12806_3_gram3_right := by decide +kernel

private def box12806_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_3_gram3_left.bind (run row12806Orientation.signs 6 0xb073708393b887b384b3b783))).map Grid.toRows)
private def box12806_3_gram4_run0 : Option (Grid 12) := box12806_3_gram4_run0Rows.map Grid.ofRows
private theorem box12806_3_gram4_run0_eq : (box12806_3_gram3_left.bind (run row12806Orientation.signs 6 0xb073708393b887b384b3b783)) = box12806_3_gram4_run0 := by decide +kernel

private theorem box12806_3_gram4_run : box12806_3_gram3_left.bind (run row12806Orientation.signs 6 0xb073708393b887b384b3b783) = box12806_3_gram4_run0 :=
  box12806_3_gram4_run0_eq

private def box12806_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_3_gram4_run0 0 0 3 4 (40382935357842) false).map Grid.toRows)
private def box12806_3_gram4_left : Option (Grid 12) := box12806_3_gram4_leftRows.map Grid.ofRows
private theorem box12806_3_gram4_left_eq : splitChild? row12806Orientation.signs box12806_3_gram4_run0 0 0 3 4 (40382935357842) false = box12806_3_gram4_left := by decide +kernel

private def box12806_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_3_gram4_run0 0 0 3 4 (40382935357842) true).map Grid.toRows)
private def box12806_3_gram4_right : Option (Grid 12) := box12806_3_gram4_rightRows.map Grid.ofRows
private theorem box12806_3_gram4_right_eq : splitChild? row12806Orientation.signs box12806_3_gram4_run0 0 0 3 4 (40382935357842) true = box12806_3_gram4_right := by decide +kernel

private def box12806_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_3_gram4_left.bind (run row12806Orientation.signs 32 0xb980b940b0984093b9439043905293b85087927697538753b943954372a121a075ba93b885b7b985a0738753b9437043b7a185b7938553b470b4a1548753537175ba74ba85b785b4a3b451b4a35487b3b7a15371904151ba53b4b183b14391438143b0434031))).map Grid.toRows)
private def box12806_3_gram5_run0 : Option (Grid 12) := box12806_3_gram5_run0Rows.map Grid.ofRows
private theorem box12806_3_gram5_run0_eq : (box12806_3_gram4_left.bind (run row12806Orientation.signs 32 0xb980b940b0984093b9439043905293b85087927697538753b943954372a121a075ba93b885b7b985a0738753b9437043b7a185b7938553b470b4a1548753537175ba74ba85b785b4a3b451b4a35487b3b7a15371904151ba53b4b183b14391438143b0434031)) = box12806_3_gram5_run0 := by decide +kernel

private def box12806_3_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_3_gram5_run0.bind (run row12806Orientation.signs 19 0xb980b940b0984093b9439043905293b85087927697538753b943954372a121a075ba93b885b7))).map Grid.toRows)
private def box12806_3_gram5_run32 : Option (Grid 12) := box12806_3_gram5_run32Rows.map Grid.ofRows
private theorem box12806_3_gram5_run32_eq : (box12806_3_gram5_run0.bind (run row12806Orientation.signs 19 0xb980b940b0984093b9439043905293b85087927697538753b943954372a121a075ba93b885b7)) = box12806_3_gram5_run32 := by decide +kernel

private theorem box12806_3_gram5_run : box12806_3_gram4_left.bind (run row12806Orientation.signs 51 0xb980b940b0984093b9439043905293b85087927697538753b943954372a121a075ba93b885b7b985a0738753b9437043b7a185b7938553b470b4a1548753537175ba74ba85b785b4a3b451b4a35487b3b7a15371904151ba53b4b183b14391438143b0434031) = box12806_3_gram5_run32 :=
  run_from_eq row12806Orientation.signs 32 19 0xb980b940b0984093b9439043905293b85087927697538753b943954372a121a075ba93b885b7b985a0738753b9437043b7a185b7938553b470b4a1548753537175ba74ba85b785b4a3b451b4a35487b3b7a15371904151ba53b4b183b14391438143b0434031 box12806_3_gram5_run0_eq (box12806_3_gram5_run32_eq)

def box12806_3_gram5 : Tree 12 := .close 51 0xb980b940b0984093b9439043905293b85087927697538753b943954372a121a075ba93b885b7b985a0738753b9437043b7a185b7938553b470b4a1548753537175ba74ba85b785b4a3b451b4a35487b3b7a15371904151ba53b4b183b14391438143b0434031
private theorem box12806_3_gram5_checked : box12806_3_gram5.checkToFrom row12806Orientation.signs (fun _ => false) box12806_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box12806_3_gram5_run (by decide +kernel)

private def box12806_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_3_gram4_right.bind (run row12806Orientation.signs 4 0x4320403143204031))).map Grid.toRows)
private def box12806_3_gram6_run0 : Option (Grid 12) := box12806_3_gram6_run0Rows.map Grid.ofRows
private theorem box12806_3_gram6_run0_eq : (box12806_3_gram4_right.bind (run row12806Orientation.signs 4 0x4320403143204031)) = box12806_3_gram6_run0 := by decide +kernel

private theorem box12806_3_gram6_run : box12806_3_gram4_right.bind (run row12806Orientation.signs 4 0x4320403143204031) = box12806_3_gram6_run0 :=
  box12806_3_gram6_run0_eq

def box12806_3_gram6 : Tree 12 := .close 4 0x4320403143204031
private theorem box12806_3_gram6_checked : box12806_3_gram6.checkToFrom row12806Orientation.signs (fun _ => false) box12806_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box12806_3_gram6_run (by decide +kernel)

def box12806_3_gram4 : Tree 12 := .split 6 0xb073708393b887b384b3b783 3 4 (40382935357842) box12806_3_gram5 box12806_3_gram6
private theorem box12806_3_gram4_checked : box12806_3_gram4.checkToFrom row12806Orientation.signs (fun _ => false) box12806_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box12806_3_gram4_run box12806_3_gram4_left_eq box12806_3_gram4_right_eq box12806_3_gram5_checked box12806_3_gram6_checked

private def box12806_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_3_gram3_right.bind (run row12806Orientation.signs 32 0x9276978595b492b472a487b3b983b943b2439243b3429342743274b1b7a172a14321b78032402130321070b885b79276a2b542b59785938521b4a15487b3b183b24340a25362b342b142b04240b1b7a172a14321b78032402130321070b885b742b551b421b487b3b183a073b243b04340a2b342a342b142b04240b121303210a2b542b521b4a154a073b243a342b04270b140b1b7a12130321042b551b421b4b1834253b2436592b04232402130321081b742b521b44253b243b7a132402130321042b52154b183b073b2a142ba81b751b4b15487b3b1837083b7a1b2a151ba81b753b487b3b1838143b7a153ba85b4a3b484b3b183))).map Grid.toRows)
private def box12806_3_gram7_run0 : Option (Grid 12) := box12806_3_gram7_run0Rows.map Grid.ofRows
private theorem box12806_3_gram7_run0_eq : (box12806_3_gram3_right.bind (run row12806Orientation.signs 32 0x9276978595b492b472a487b3b983b943b2439243b3429342743274b1b7a172a14321b78032402130321070b885b79276a2b542b59785938521b4a15487b3b183b24340a25362b342b142b04240b1b7a172a14321b78032402130321070b885b742b551b421b487b3b183a073b243b04340a2b342a342b142b04240b121303210a2b542b521b4a154a073b243a342b04270b140b1b7a12130321042b551b421b4b1834253b2436592b04232402130321081b742b521b44253b243b7a132402130321042b52154b183b073b2a142ba81b751b4b15487b3b1837083b7a1b2a151ba81b753b487b3b1838143b7a153ba85b4a3b484b3b183)) = box12806_3_gram7_run0 := by decide +kernel

private def box12806_3_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_3_gram7_run0.bind (run row12806Orientation.signs 32 0x9276978595b492b472a487b3b983b943b2439243b3429342743274b1b7a172a14321b78032402130321070b885b79276a2b542b59785938521b4a15487b3b183b24340a25362b342b142b04240b1b7a172a14321b78032402130321070b885b742b551b421b487b3b183a073b243b04340a2b342a342b142b04240b121303210a2b542b521b4a154a073b243a342b04270b140b1b7a12130321042b551b421b4b1834253b2436592b04232402130321081b742b521b4))).map Grid.toRows)
private def box12806_3_gram7_run32 : Option (Grid 12) := box12806_3_gram7_run32Rows.map Grid.ofRows
private theorem box12806_3_gram7_run32_eq : (box12806_3_gram7_run0.bind (run row12806Orientation.signs 32 0x9276978595b492b472a487b3b983b943b2439243b3429342743274b1b7a172a14321b78032402130321070b885b79276a2b542b59785938521b4a15487b3b183b24340a25362b342b142b04240b1b7a172a14321b78032402130321070b885b742b551b421b487b3b183a073b243b04340a2b342a342b142b04240b121303210a2b542b521b4a154a073b243a342b04270b140b1b7a12130321042b551b421b4b1834253b2436592b04232402130321081b742b521b4)) = box12806_3_gram7_run32 := by decide +kernel

private def box12806_3_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_3_gram7_run32.bind (run row12806Orientation.signs 32 0x9276978595b492b472a487b3b983b943b2439243b3429342743274b1b7a172a14321b78032402130321070b885b79276a2b542b59785938521b4a15487b3b183b24340a25362b342b142b04240b1b7a172a14321b78032402130321070b885b742b551b421b487b3b183a073b243b04340a2b342a342))).map Grid.toRows)
private def box12806_3_gram7_run64 : Option (Grid 12) := box12806_3_gram7_run64Rows.map Grid.ofRows
private theorem box12806_3_gram7_run64_eq : (box12806_3_gram7_run32.bind (run row12806Orientation.signs 32 0x9276978595b492b472a487b3b983b943b2439243b3429342743274b1b7a172a14321b78032402130321070b885b79276a2b542b59785938521b4a15487b3b183b24340a25362b342b142b04240b1b7a172a14321b78032402130321070b885b742b551b421b487b3b183a073b243b04340a2b342a342)) = box12806_3_gram7_run64 := by decide +kernel

private def box12806_3_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_3_gram7_run64.bind (run row12806Orientation.signs 27 0x9276978595b492b472a487b3b983b943b2439243b3429342743274b1b7a172a14321b78032402130321070b885b79276a2b542b59785))).map Grid.toRows)
private def box12806_3_gram7_run96 : Option (Grid 12) := box12806_3_gram7_run96Rows.map Grid.ofRows
private theorem box12806_3_gram7_run96_eq : (box12806_3_gram7_run64.bind (run row12806Orientation.signs 27 0x9276978595b492b472a487b3b983b943b2439243b3429342743274b1b7a172a14321b78032402130321070b885b79276a2b542b59785)) = box12806_3_gram7_run96 := by decide +kernel

private theorem box12806_3_gram7_run : box12806_3_gram3_right.bind (run row12806Orientation.signs 123 0x9276978595b492b472a487b3b983b943b2439243b3429342743274b1b7a172a14321b78032402130321070b885b79276a2b542b59785938521b4a15487b3b183b24340a25362b342b142b04240b1b7a172a14321b78032402130321070b885b742b551b421b487b3b183a073b243b04340a2b342a342b142b04240b121303210a2b542b521b4a154a073b243a342b04270b140b1b7a12130321042b551b421b4b1834253b2436592b04232402130321081b742b521b44253b243b7a132402130321042b52154b183b073b2a142ba81b751b4b15487b3b1837083b7a1b2a151ba81b753b487b3b1838143b7a153ba85b4a3b484b3b183) = box12806_3_gram7_run96 :=
  run_from_eq row12806Orientation.signs 32 91 0x9276978595b492b472a487b3b983b943b2439243b3429342743274b1b7a172a14321b78032402130321070b885b79276a2b542b59785938521b4a15487b3b183b24340a25362b342b142b04240b1b7a172a14321b78032402130321070b885b742b551b421b487b3b183a073b243b04340a2b342a342b142b04240b121303210a2b542b521b4a154a073b243a342b04270b140b1b7a12130321042b551b421b4b1834253b2436592b04232402130321081b742b521b44253b243b7a132402130321042b52154b183b073b2a142ba81b751b4b15487b3b1837083b7a1b2a151ba81b753b487b3b1838143b7a153ba85b4a3b484b3b183 box12806_3_gram7_run0_eq (run_from_eq row12806Orientation.signs 32 59 0x9276978595b492b472a487b3b983b943b2439243b3429342743274b1b7a172a14321b78032402130321070b885b79276a2b542b59785938521b4a15487b3b183b24340a25362b342b142b04240b1b7a172a14321b78032402130321070b885b742b551b421b487b3b183a073b243b04340a2b342a342b142b04240b121303210a2b542b521b4a154a073b243a342b04270b140b1b7a12130321042b551b421b4b1834253b2436592b04232402130321081b742b521b4 box12806_3_gram7_run32_eq (run_from_eq row12806Orientation.signs 32 27 0x9276978595b492b472a487b3b983b943b2439243b3429342743274b1b7a172a14321b78032402130321070b885b79276a2b542b59785938521b4a15487b3b183b24340a25362b342b142b04240b1b7a172a14321b78032402130321070b885b742b551b421b487b3b183a073b243b04340a2b342a342 box12806_3_gram7_run64_eq (box12806_3_gram7_run96_eq)))

def box12806_3_gram7 : Tree 12 := .close 123 0x9276978595b492b472a487b3b983b943b2439243b3429342743274b1b7a172a14321b78032402130321070b885b79276a2b542b59785938521b4a15487b3b183b24340a25362b342b142b04240b1b7a172a14321b78032402130321070b885b742b551b421b487b3b183a073b243b04340a2b342a342b142b04240b121303210a2b542b521b4a154a073b243a342b04270b140b1b7a12130321042b551b421b4b1834253b2436592b04232402130321081b742b521b44253b243b7a132402130321042b52154b183b073b2a142ba81b751b4b15487b3b1837083b7a1b2a151ba81b753b487b3b1838143b7a153ba85b4a3b484b3b183
private theorem box12806_3_gram7_checked : box12806_3_gram7.checkToFrom row12806Orientation.signs (fun _ => false) box12806_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box12806_3_gram7_run (by decide +kernel)

def box12806_3_gram3 : Tree 12 := .split 2 0x81434031 3 11 (-158156286363845) box12806_3_gram4 box12806_3_gram7
private theorem box12806_3_gram3_checked : box12806_3_gram3.checkToFrom row12806Orientation.signs (fun _ => false) box12806_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box12806_3_gram3_run box12806_3_gram3_left_eq box12806_3_gram3_right_eq box12806_3_gram4_checked box12806_3_gram7_checked

private def box12806_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_3_gram2_right.bind (run row12806Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12806_3_gram8_run0 : Option (Grid 12) := box12806_3_gram8_run0Rows.map Grid.ofRows
private theorem box12806_3_gram8_run0_eq : (box12806_3_gram2_right.bind (run row12806Orientation.signs 2 0x43204031)) = box12806_3_gram8_run0 := by decide +kernel

private theorem box12806_3_gram8_run : box12806_3_gram2_right.bind (run row12806Orientation.signs 2 0x43204031) = box12806_3_gram8_run0 :=
  box12806_3_gram8_run0_eq

def box12806_3_gram8 : Tree 12 := .close 2 0x43204031
private theorem box12806_3_gram8_checked : box12806_3_gram8.checkToFrom row12806Orientation.signs (fun _ => false) box12806_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box12806_3_gram8_run (by decide +kernel)

def box12806_3_gram2 : Tree 12 := .split 0 0x0 3 4 (63937605559042) box12806_3_gram3 box12806_3_gram8
private theorem box12806_3_gram2_checked : box12806_3_gram2.checkToFrom row12806Orientation.signs (fun _ => false) box12806_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box12806_3_gram2_run box12806_3_gram2_left_eq box12806_3_gram2_right_eq box12806_3_gram3_checked box12806_3_gram8_checked

private def box12806_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_3_gram1_right.bind (run row12806Orientation.signs 1 0xb083))).map Grid.toRows)
private def box12806_3_gram9_run0 : Option (Grid 12) := box12806_3_gram9_run0Rows.map Grid.ofRows
private theorem box12806_3_gram9_run0_eq : (box12806_3_gram1_right.bind (run row12806Orientation.signs 1 0xb083)) = box12806_3_gram9_run0 := by decide +kernel

private theorem box12806_3_gram9_run : box12806_3_gram1_right.bind (run row12806Orientation.signs 1 0xb083) = box12806_3_gram9_run0 :=
  box12806_3_gram9_run0_eq

private def box12806_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_3_gram9_run0 0 0 3 11 (-63937605559043) false).map Grid.toRows)
private def box12806_3_gram9_left : Option (Grid 12) := box12806_3_gram9_leftRows.map Grid.ofRows
private theorem box12806_3_gram9_left_eq : splitChild? row12806Orientation.signs box12806_3_gram9_run0 0 0 3 11 (-63937605559043) false = box12806_3_gram9_left := by decide +kernel

private def box12806_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_3_gram9_run0 0 0 3 11 (-63937605559043) true).map Grid.toRows)
private def box12806_3_gram9_right : Option (Grid 12) := box12806_3_gram9_rightRows.map Grid.ofRows
private theorem box12806_3_gram9_right_eq : splitChild? row12806Orientation.signs box12806_3_gram9_run0 0 0 3 11 (-63937605559043) true = box12806_3_gram9_right := by decide +kernel

private theorem box12806_3_gram10_run : box12806_3_gram9_left.bind (run row12806Orientation.signs 0 0x0) = box12806_3_gram9_left :=
  run_from_zero row12806Orientation.signs 0 box12806_3_gram9_left

private def box12806_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_3_gram9_left 0 0 3 4 (63937605559042) false).map Grid.toRows)
private def box12806_3_gram10_left : Option (Grid 12) := box12806_3_gram10_leftRows.map Grid.ofRows
private theorem box12806_3_gram10_left_eq : splitChild? row12806Orientation.signs box12806_3_gram9_left 0 0 3 4 (63937605559042) false = box12806_3_gram10_left := by decide +kernel

private def box12806_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_3_gram9_left 0 0 3 4 (63937605559042) true).map Grid.toRows)
private def box12806_3_gram10_right : Option (Grid 12) := box12806_3_gram10_rightRows.map Grid.ofRows
private theorem box12806_3_gram10_right_eq : splitChild? row12806Orientation.signs box12806_3_gram9_left 0 0 3 4 (63937605559042) true = box12806_3_gram10_right := by decide +kernel

private def box12806_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_3_gram10_left.bind (run row12806Orientation.signs 12 0x42bab7a1b2a13210b183814321a0a0b484b3b043a0414031))).map Grid.toRows)
private def box12806_3_gram11_run0 : Option (Grid 12) := box12806_3_gram11_run0Rows.map Grid.ofRows
private theorem box12806_3_gram11_run0_eq : (box12806_3_gram10_left.bind (run row12806Orientation.signs 12 0x42bab7a1b2a13210b183814321a0a0b484b3b043a0414031)) = box12806_3_gram11_run0 := by decide +kernel

private theorem box12806_3_gram11_run : box12806_3_gram10_left.bind (run row12806Orientation.signs 12 0x42bab7a1b2a13210b183814321a0a0b484b3b043a0414031) = box12806_3_gram11_run0 :=
  box12806_3_gram11_run0_eq

private def box12806_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_3_gram11_run0 0 0 3 11 (-87492275760244) false).map Grid.toRows)
private def box12806_3_gram11_left : Option (Grid 12) := box12806_3_gram11_leftRows.map Grid.ofRows
private theorem box12806_3_gram11_left_eq : splitChild? row12806Orientation.signs box12806_3_gram11_run0 0 0 3 11 (-87492275760244) false = box12806_3_gram11_left := by decide +kernel

private def box12806_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_3_gram11_run0 0 0 3 11 (-87492275760244) true).map Grid.toRows)
private def box12806_3_gram11_right : Option (Grid 12) := box12806_3_gram11_rightRows.map Grid.ofRows
private theorem box12806_3_gram11_right_eq : splitChild? row12806Orientation.signs box12806_3_gram11_run0 0 0 3 11 (-87492275760244) true = box12806_3_gram11_right := by decide +kernel

private def box12806_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_3_gram11_left.bind (run row12806Orientation.signs 13 0x321032b421b442b3b183b243324042b540b1b2a181b787b3b183))).map Grid.toRows)
private def box12806_3_gram12_run0 : Option (Grid 12) := box12806_3_gram12_run0Rows.map Grid.ofRows
private theorem box12806_3_gram12_run0_eq : (box12806_3_gram11_left.bind (run row12806Orientation.signs 13 0x321032b421b442b3b183b243324042b540b1b2a181b787b3b183)) = box12806_3_gram12_run0 := by decide +kernel

private theorem box12806_3_gram12_run : box12806_3_gram11_left.bind (run row12806Orientation.signs 13 0x321032b421b442b3b183b243324042b540b1b2a181b787b3b183) = box12806_3_gram12_run0 :=
  box12806_3_gram12_run0_eq

def box12806_3_gram12 : Tree 12 := .close 13 0x321032b421b442b3b183b243324042b540b1b2a181b787b3b183
private theorem box12806_3_gram12_checked : box12806_3_gram12.checkToFrom row12806Orientation.signs (fun _ => false) box12806_3_gram11_left = true :=
  Tree.checkToFrom_close_eq box12806_3_gram12_run (by decide +kernel)

private def box12806_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_3_gram11_right.bind (run row12806Orientation.signs 8 0xb43243b1b240324042b5b183b243b043))).map Grid.toRows)
private def box12806_3_gram13_run0 : Option (Grid 12) := box12806_3_gram13_run0Rows.map Grid.ofRows
private theorem box12806_3_gram13_run0_eq : (box12806_3_gram11_right.bind (run row12806Orientation.signs 8 0xb43243b1b240324042b5b183b243b043)) = box12806_3_gram13_run0 := by decide +kernel

private theorem box12806_3_gram13_run : box12806_3_gram11_right.bind (run row12806Orientation.signs 8 0xb43243b1b240324042b5b183b243b043) = box12806_3_gram13_run0 :=
  box12806_3_gram13_run0_eq

def box12806_3_gram13 : Tree 12 := .close 8 0xb43243b1b240324042b5b183b243b043
private theorem box12806_3_gram13_checked : box12806_3_gram13.checkToFrom row12806Orientation.signs (fun _ => false) box12806_3_gram11_right = true :=
  Tree.checkToFrom_close_eq box12806_3_gram13_run (by decide +kernel)

def box12806_3_gram11 : Tree 12 := .split 12 0x42bab7a1b2a13210b183814321a0a0b484b3b043a0414031 3 11 (-87492275760244) box12806_3_gram12 box12806_3_gram13
private theorem box12806_3_gram11_checked : box12806_3_gram11.checkToFrom row12806Orientation.signs (fun _ => false) box12806_3_gram10_left = true :=
  Tree.checkToFrom_split_eq box12806_3_gram11_run box12806_3_gram11_left_eq box12806_3_gram11_right_eq box12806_3_gram12_checked box12806_3_gram13_checked

private def box12806_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_3_gram10_right.bind (run row12806Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12806_3_gram14_run0 : Option (Grid 12) := box12806_3_gram14_run0Rows.map Grid.ofRows
private theorem box12806_3_gram14_run0_eq : (box12806_3_gram10_right.bind (run row12806Orientation.signs 2 0x43204031)) = box12806_3_gram14_run0 := by decide +kernel

private theorem box12806_3_gram14_run : box12806_3_gram10_right.bind (run row12806Orientation.signs 2 0x43204031) = box12806_3_gram14_run0 :=
  box12806_3_gram14_run0_eq

def box12806_3_gram14 : Tree 12 := .close 2 0x43204031
private theorem box12806_3_gram14_checked : box12806_3_gram14.checkToFrom row12806Orientation.signs (fun _ => false) box12806_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box12806_3_gram14_run (by decide +kernel)

def box12806_3_gram10 : Tree 12 := .split 0 0x0 3 4 (63937605559042) box12806_3_gram11 box12806_3_gram14
private theorem box12806_3_gram10_checked : box12806_3_gram10.checkToFrom row12806Orientation.signs (fun _ => false) box12806_3_gram9_left = true :=
  Tree.checkToFrom_split_eq box12806_3_gram10_run box12806_3_gram10_left_eq box12806_3_gram10_right_eq box12806_3_gram11_checked box12806_3_gram14_checked

private def box12806_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_3_gram9_right.bind (run row12806Orientation.signs 18 0x42bab24342bab24342bab24342bab24342bab24342bab24342bab24342bab24342bab243))).map Grid.toRows)
private def box12806_3_gram15_run0 : Option (Grid 12) := box12806_3_gram15_run0Rows.map Grid.ofRows
private theorem box12806_3_gram15_run0_eq : (box12806_3_gram9_right.bind (run row12806Orientation.signs 18 0x42bab24342bab24342bab24342bab24342bab24342bab24342bab24342bab24342bab243)) = box12806_3_gram15_run0 := by decide +kernel

private theorem box12806_3_gram15_run : box12806_3_gram9_right.bind (run row12806Orientation.signs 18 0x42bab24342bab24342bab24342bab24342bab24342bab24342bab24342bab24342bab243) = box12806_3_gram15_run0 :=
  box12806_3_gram15_run0_eq

private def box12806_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_3_gram15_run0 0 0 3 4 (63937605559042) false).map Grid.toRows)
private def box12806_3_gram15_left : Option (Grid 12) := box12806_3_gram15_leftRows.map Grid.ofRows
private theorem box12806_3_gram15_left_eq : splitChild? row12806Orientation.signs box12806_3_gram15_run0 0 0 3 4 (63937605559042) false = box12806_3_gram15_left := by decide +kernel

private def box12806_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_3_gram15_run0 0 0 3 4 (63937605559042) true).map Grid.toRows)
private def box12806_3_gram15_right : Option (Grid 12) := box12806_3_gram15_rightRows.map Grid.ofRows
private theorem box12806_3_gram15_right_eq : splitChild? row12806Orientation.signs box12806_3_gram15_run0 0 0 3 4 (63937605559042) true = box12806_3_gram15_right := by decide +kernel

private def box12806_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_3_gram15_left.bind (run row12806Orientation.signs 5 0xb432324042b5b2434031))).map Grid.toRows)
private def box12806_3_gram16_run0 : Option (Grid 12) := box12806_3_gram16_run0Rows.map Grid.ofRows
private theorem box12806_3_gram16_run0_eq : (box12806_3_gram15_left.bind (run row12806Orientation.signs 5 0xb432324042b5b2434031)) = box12806_3_gram16_run0 := by decide +kernel

private theorem box12806_3_gram16_run : box12806_3_gram15_left.bind (run row12806Orientation.signs 5 0xb432324042b5b2434031) = box12806_3_gram16_run0 :=
  box12806_3_gram16_run0_eq

def box12806_3_gram16 : Tree 12 := .close 5 0xb432324042b5b2434031
private theorem box12806_3_gram16_checked : box12806_3_gram16.checkToFrom row12806Orientation.signs (fun _ => false) box12806_3_gram15_left = true :=
  Tree.checkToFrom_close_eq box12806_3_gram16_run (by decide +kernel)

private def box12806_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_3_gram15_right.bind (run row12806Orientation.signs 5 0x10b440b3b043b0414031))).map Grid.toRows)
private def box12806_3_gram17_run0 : Option (Grid 12) := box12806_3_gram17_run0Rows.map Grid.ofRows
private theorem box12806_3_gram17_run0_eq : (box12806_3_gram15_right.bind (run row12806Orientation.signs 5 0x10b440b3b043b0414031)) = box12806_3_gram17_run0 := by decide +kernel

private theorem box12806_3_gram17_run : box12806_3_gram15_right.bind (run row12806Orientation.signs 5 0x10b440b3b043b0414031) = box12806_3_gram17_run0 :=
  box12806_3_gram17_run0_eq

def box12806_3_gram17 : Tree 12 := .close 5 0x10b440b3b043b0414031
private theorem box12806_3_gram17_checked : box12806_3_gram17.checkToFrom row12806Orientation.signs (fun _ => false) box12806_3_gram15_right = true :=
  Tree.checkToFrom_close_eq box12806_3_gram17_run (by decide +kernel)

def box12806_3_gram15 : Tree 12 := .split 18 0x42bab24342bab24342bab24342bab24342bab24342bab24342bab24342bab24342bab243 3 4 (63937605559042) box12806_3_gram16 box12806_3_gram17
private theorem box12806_3_gram15_checked : box12806_3_gram15.checkToFrom row12806Orientation.signs (fun _ => false) box12806_3_gram9_right = true :=
  Tree.checkToFrom_split_eq box12806_3_gram15_run box12806_3_gram15_left_eq box12806_3_gram15_right_eq box12806_3_gram16_checked box12806_3_gram17_checked

def box12806_3_gram9 : Tree 12 := .split 1 0xb083 3 11 (-63937605559043) box12806_3_gram10 box12806_3_gram15
private theorem box12806_3_gram9_checked : box12806_3_gram9.checkToFrom row12806Orientation.signs (fun _ => false) box12806_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box12806_3_gram9_run box12806_3_gram9_left_eq box12806_3_gram9_right_eq box12806_3_gram10_checked box12806_3_gram15_checked

def box12806_3_gram1 : Tree 12 := .split 0 0x0 3 11 (-111046945961444) box12806_3_gram2 box12806_3_gram9
private theorem box12806_3_gram1_checked : box12806_3_gram1.checkToFrom row12806Orientation.signs (fun _ => false) box12806_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box12806_3_gram1_run box12806_3_gram1_left_eq box12806_3_gram1_right_eq box12806_3_gram2_checked box12806_3_gram9_checked

private def box12806_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_3_gram0_right.bind (run row12806Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12806_3_gram18_run0 : Option (Grid 12) := box12806_3_gram18_run0Rows.map Grid.ofRows
private theorem box12806_3_gram18_run0_eq : (box12806_3_gram0_right.bind (run row12806Orientation.signs 1 0x3041)) = box12806_3_gram18_run0 := by decide +kernel

private theorem box12806_3_gram18_run : box12806_3_gram0_right.bind (run row12806Orientation.signs 1 0x3041) = box12806_3_gram18_run0 :=
  box12806_3_gram18_run0_eq

def box12806_3_gram18 : Tree 12 := .close 1 0x3041
private theorem box12806_3_gram18_checked : box12806_3_gram18.checkToFrom row12806Orientation.signs (fun _ => false) box12806_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box12806_3_gram18_run (by decide +kernel)

def box12806_3_gram0 : Tree 12 := .split 7 0x32102130321021303210b1a42130 3 4 (111046945961443) box12806_3_gram1 box12806_3_gram18
private theorem box12806_3_gram0_checked : box12806_3_gram0.checkToFrom row12806Orientation.signs (fun _ => false) box12806_3_start = true :=
  Tree.checkToFrom_split_eq box12806_3_gram0_run box12806_3_gram0_left_eq box12806_3_gram0_right_eq box12806_3_gram1_checked box12806_3_gram18_checked

def box12806_3 : CoherenceTree 12 := .box box12806_3_gram0

theorem box12806_3_checked : box12806_3.withAngles row12806Pattern row12806Orientation.signs row12806Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12806Pattern) (s := row12806Orientation.signs) (cuts := row12806Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box12806_3_gram0)
    box12806_3_start_eq box12806_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
