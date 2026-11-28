module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box11.Bounds

/-! # Gram checks for row 22008 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box22008_11_gram2_run : box22008_11_gram1_left.bind (run row22008Orientation.signs 0 0x0) = box22008_11_gram1_left :=
  run_from_zero row22008Orientation.signs 0 box22008_11_gram1_left

private def box22008_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram1_left 0 0 1 11 (70060364041880) false).map Grid.toRows)
private def box22008_11_gram2_left : Option (Grid 12) := box22008_11_gram2_leftRows.map Grid.ofRows
private theorem box22008_11_gram2_left_eq : splitChild? row22008Orientation.signs box22008_11_gram1_left 0 0 1 11 (70060364041880) false = box22008_11_gram2_left := by decide +kernel

private def box22008_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram1_left 0 0 1 11 (70060364041880) true).map Grid.toRows)
private def box22008_11_gram2_right : Option (Grid 12) := box22008_11_gram2_rightRows.map Grid.ofRows
private theorem box22008_11_gram2_right_eq : splitChild? row22008Orientation.signs box22008_11_gram1_left 0 0 1 11 (70060364041880) true = box22008_11_gram2_right := by decide +kernel

private theorem box22008_11_gram3_run : box22008_11_gram2_left.bind (run row22008Orientation.signs 0 0x0) = box22008_11_gram2_left :=
  run_from_zero row22008Orientation.signs 0 box22008_11_gram2_left

private def box22008_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram2_left 0 0 3 11 (-170760264365660) false).map Grid.toRows)
private def box22008_11_gram3_left : Option (Grid 12) := box22008_11_gram3_leftRows.map Grid.ofRows
private theorem box22008_11_gram3_left_eq : splitChild? row22008Orientation.signs box22008_11_gram2_left 0 0 3 11 (-170760264365660) false = box22008_11_gram3_left := by decide +kernel

private def box22008_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram2_left 0 0 3 11 (-170760264365660) true).map Grid.toRows)
private def box22008_11_gram3_right : Option (Grid 12) := box22008_11_gram3_rightRows.map Grid.ofRows
private theorem box22008_11_gram3_right_eq : splitChild? row22008Orientation.signs box22008_11_gram2_left 0 0 3 11 (-170760264365660) true = box22008_11_gram3_right := by decide +kernel

private def box22008_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram3_left.bind (run row22008Orientation.signs 1 0xb031))).map Grid.toRows)
private def box22008_11_gram4_run0 : Option (Grid 12) := box22008_11_gram4_run0Rows.map Grid.ofRows
private theorem box22008_11_gram4_run0_eq : (box22008_11_gram3_left.bind (run row22008Orientation.signs 1 0xb031)) = box22008_11_gram4_run0 := by decide +kernel

private theorem box22008_11_gram4_run : box22008_11_gram3_left.bind (run row22008Orientation.signs 1 0xb031) = box22008_11_gram4_run0 :=
  box22008_11_gram4_run0_eq

def box22008_11_gram4 : Tree 12 := .close 1 0xb031
private theorem box22008_11_gram4_checked : box22008_11_gram4.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box22008_11_gram4_run (by decide +kernel)

private def box22008_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram3_right.bind (run row22008Orientation.signs 1 0xa5b3))).map Grid.toRows)
private def box22008_11_gram5_run0 : Option (Grid 12) := box22008_11_gram5_run0Rows.map Grid.ofRows
private theorem box22008_11_gram5_run0_eq : (box22008_11_gram3_right.bind (run row22008Orientation.signs 1 0xa5b3)) = box22008_11_gram5_run0 := by decide +kernel

private theorem box22008_11_gram5_run : box22008_11_gram3_right.bind (run row22008Orientation.signs 1 0xa5b3) = box22008_11_gram5_run0 :=
  box22008_11_gram5_run0_eq

private def box22008_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram5_run0 0 0 1 11 (48871328072104) false).map Grid.toRows)
private def box22008_11_gram5_left : Option (Grid 12) := box22008_11_gram5_leftRows.map Grid.ofRows
private theorem box22008_11_gram5_left_eq : splitChild? row22008Orientation.signs box22008_11_gram5_run0 0 0 1 11 (48871328072104) false = box22008_11_gram5_left := by decide +kernel

private def box22008_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram5_run0 0 0 1 11 (48871328072104) true).map Grid.toRows)
private def box22008_11_gram5_right : Option (Grid 12) := box22008_11_gram5_rightRows.map Grid.ofRows
private theorem box22008_11_gram5_right_eq : splitChild? row22008Orientation.signs box22008_11_gram5_run0 0 0 1 11 (48871328072104) true = box22008_11_gram5_right := by decide +kernel

private def box22008_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram5_left.bind (run row22008Orientation.signs 3 0xa1b8a1b571b5))).map Grid.toRows)
private def box22008_11_gram6_run0 : Option (Grid 12) := box22008_11_gram6_run0Rows.map Grid.ofRows
private theorem box22008_11_gram6_run0_eq : (box22008_11_gram5_left.bind (run row22008Orientation.signs 3 0xa1b8a1b571b5)) = box22008_11_gram6_run0 := by decide +kernel

private theorem box22008_11_gram6_run : box22008_11_gram5_left.bind (run row22008Orientation.signs 3 0xa1b8a1b571b5) = box22008_11_gram6_run0 :=
  box22008_11_gram6_run0_eq

private def box22008_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram6_run0 0 0 3 11 (-151660403630704) false).map Grid.toRows)
private def box22008_11_gram6_left : Option (Grid 12) := box22008_11_gram6_leftRows.map Grid.ofRows
private theorem box22008_11_gram6_left_eq : splitChild? row22008Orientation.signs box22008_11_gram6_run0 0 0 3 11 (-151660403630704) false = box22008_11_gram6_left := by decide +kernel

private def box22008_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram6_run0 0 0 3 11 (-151660403630704) true).map Grid.toRows)
private def box22008_11_gram6_right : Option (Grid 12) := box22008_11_gram6_rightRows.map Grid.ofRows
private theorem box22008_11_gram6_right_eq : splitChild? row22008Orientation.signs box22008_11_gram6_run0 0 0 3 11 (-151660403630704) true = box22008_11_gram6_right := by decide +kernel

private def box22008_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram6_left.bind (run row22008Orientation.signs 17 0x213021533210a9b8a09898a391832153a0515031502121303210a3b898b3215353b1))).map Grid.toRows)
private def box22008_11_gram7_run0 : Option (Grid 12) := box22008_11_gram7_run0Rows.map Grid.ofRows
private theorem box22008_11_gram7_run0_eq : (box22008_11_gram6_left.bind (run row22008Orientation.signs 17 0x213021533210a9b8a09898a391832153a0515031502121303210a3b898b3215353b1)) = box22008_11_gram7_run0 := by decide +kernel

private theorem box22008_11_gram7_run : box22008_11_gram6_left.bind (run row22008Orientation.signs 17 0x213021533210a9b8a09898a391832153a0515031502121303210a3b898b3215353b1) = box22008_11_gram7_run0 :=
  box22008_11_gram7_run0_eq

private def box22008_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram7_run0 0 0 1 11 (38276810087216) false).map Grid.toRows)
private def box22008_11_gram7_left : Option (Grid 12) := box22008_11_gram7_leftRows.map Grid.ofRows
private theorem box22008_11_gram7_left_eq : splitChild? row22008Orientation.signs box22008_11_gram7_run0 0 0 1 11 (38276810087216) false = box22008_11_gram7_left := by decide +kernel

private def box22008_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram7_run0 0 0 1 11 (38276810087216) true).map Grid.toRows)
private def box22008_11_gram7_right : Option (Grid 12) := box22008_11_gram7_rightRows.map Grid.ofRows
private theorem box22008_11_gram7_right_eq : splitChild? row22008Orientation.signs box22008_11_gram7_run0 0 0 1 11 (38276810087216) true = box22008_11_gram7_right := by decide +kernel

private def box22008_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram7_left.bind (run row22008Orientation.signs 32 0xb064b06240b1b251b4a0b690b490946021303210a0b390a3b083b05240b1b4a1b251b051a05180315031502121303210a1b8a1b581b52153a5b153b1b03121303210))).map Grid.toRows)
private def box22008_11_gram8_run0 : Option (Grid 12) := box22008_11_gram8_run0Rows.map Grid.ofRows
private theorem box22008_11_gram8_run0_eq : (box22008_11_gram7_left.bind (run row22008Orientation.signs 32 0xb064b06240b1b251b4a0b690b490946021303210a0b390a3b083b05240b1b4a1b251b051a05180315031502121303210a1b8a1b581b52153a5b153b1b03121303210)) = box22008_11_gram8_run0 := by decide +kernel

private def box22008_11_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram8_run0.bind (run row22008Orientation.signs 1 0xb064))).map Grid.toRows)
private def box22008_11_gram8_run32 : Option (Grid 12) := box22008_11_gram8_run32Rows.map Grid.ofRows
private theorem box22008_11_gram8_run32_eq : (box22008_11_gram8_run0.bind (run row22008Orientation.signs 1 0xb064)) = box22008_11_gram8_run32 := by decide +kernel

private theorem box22008_11_gram8_run : box22008_11_gram7_left.bind (run row22008Orientation.signs 33 0xb064b06240b1b251b4a0b690b490946021303210a0b390a3b083b05240b1b4a1b251b051a05180315031502121303210a1b8a1b581b52153a5b153b1b03121303210) = box22008_11_gram8_run32 :=
  run_from_eq row22008Orientation.signs 32 1 0xb064b06240b1b251b4a0b690b490946021303210a0b390a3b083b05240b1b4a1b251b051a05180315031502121303210a1b8a1b581b52153a5b153b1b03121303210 box22008_11_gram8_run0_eq (box22008_11_gram8_run32_eq)

def box22008_11_gram8 : Tree 12 := .close 33 0xb064b06240b1b251b4a0b690b490946021303210a0b390a3b083b05240b1b4a1b251b051a05180315031502121303210a1b8a1b581b52153a5b153b1b03121303210
private theorem box22008_11_gram8_checked : box22008_11_gram8.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box22008_11_gram8_run (by decide +kernel)

private def box22008_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram7_right.bind (run row22008Orientation.signs 32 0xb064b06240b1b481b251b051b0315021b690b49094602130321084bab1a490a32153b052a0b140b1b251b051a0515021b4a0b490946021303210a1b890a3a19381932153b052a5b1a0b1b251b051a051405150315421502121303210a1b891b32153a5b154b153b1b03121303210))).map Grid.toRows)
private def box22008_11_gram9_run0 : Option (Grid 12) := box22008_11_gram9_run0Rows.map Grid.ofRows
private theorem box22008_11_gram9_run0_eq : (box22008_11_gram7_right.bind (run row22008Orientation.signs 32 0xb064b06240b1b481b251b051b0315021b690b49094602130321084bab1a490a32153b052a0b140b1b251b051a0515021b4a0b490946021303210a1b890a3a19381932153b052a5b1a0b1b251b051a051405150315421502121303210a1b891b32153a5b154b153b1b03121303210)) = box22008_11_gram9_run0 := by decide +kernel

private def box22008_11_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram9_run0.bind (run row22008Orientation.signs 23 0xb064b06240b1b481b251b051b0315021b690b49094602130321084bab1a490a32153b052a0b140b1b251b051a051))).map Grid.toRows)
private def box22008_11_gram9_run32 : Option (Grid 12) := box22008_11_gram9_run32Rows.map Grid.ofRows
private theorem box22008_11_gram9_run32_eq : (box22008_11_gram9_run0.bind (run row22008Orientation.signs 23 0xb064b06240b1b481b251b051b0315021b690b49094602130321084bab1a490a32153b052a0b140b1b251b051a051)) = box22008_11_gram9_run32 := by decide +kernel

private theorem box22008_11_gram9_run : box22008_11_gram7_right.bind (run row22008Orientation.signs 55 0xb064b06240b1b481b251b051b0315021b690b49094602130321084bab1a490a32153b052a0b140b1b251b051a0515021b4a0b490946021303210a1b890a3a19381932153b052a5b1a0b1b251b051a051405150315421502121303210a1b891b32153a5b154b153b1b03121303210) = box22008_11_gram9_run32 :=
  run_from_eq row22008Orientation.signs 32 23 0xb064b06240b1b481b251b051b0315021b690b49094602130321084bab1a490a32153b052a0b140b1b251b051a0515021b4a0b490946021303210a1b890a3a19381932153b052a5b1a0b1b251b051a051405150315421502121303210a1b891b32153a5b154b153b1b03121303210 box22008_11_gram9_run0_eq (box22008_11_gram9_run32_eq)

def box22008_11_gram9 : Tree 12 := .close 55 0xb064b06240b1b481b251b051b0315021b690b49094602130321084bab1a490a32153b052a0b140b1b251b051a0515021b4a0b490946021303210a1b890a3a19381932153b052a5b1a0b1b251b051a051405150315421502121303210a1b891b32153a5b154b153b1b03121303210
private theorem box22008_11_gram9_checked : box22008_11_gram9.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box22008_11_gram9_run (by decide +kernel)

def box22008_11_gram7 : Tree 12 := .split 17 0x213021533210a9b8a09898a391832153a0515031502121303210a3b898b3215353b1 1 11 (38276810087216) box22008_11_gram8 box22008_11_gram9
private theorem box22008_11_gram7_checked : box22008_11_gram7.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box22008_11_gram7_run box22008_11_gram7_left_eq box22008_11_gram7_right_eq box22008_11_gram8_checked box22008_11_gram9_checked

private def box22008_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram6_right.bind (run row22008Orientation.signs 4 0xa9b8a3b898b3b083))).map Grid.toRows)
private def box22008_11_gram10_run0 : Option (Grid 12) := box22008_11_gram10_run0Rows.map Grid.ofRows
private theorem box22008_11_gram10_run0_eq : (box22008_11_gram6_right.bind (run row22008Orientation.signs 4 0xa9b8a3b898b3b083)) = box22008_11_gram10_run0 := by decide +kernel

private theorem box22008_11_gram10_run : box22008_11_gram6_right.bind (run row22008Orientation.signs 4 0xa9b8a3b898b3b083) = box22008_11_gram10_run0 :=
  box22008_11_gram10_run0_eq

private def box22008_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram10_run0 0 0 1 11 (38276810087216) false).map Grid.toRows)
private def box22008_11_gram10_left : Option (Grid 12) := box22008_11_gram10_leftRows.map Grid.ofRows
private theorem box22008_11_gram10_left_eq : splitChild? row22008Orientation.signs box22008_11_gram10_run0 0 0 1 11 (38276810087216) false = box22008_11_gram10_left := by decide +kernel

private def box22008_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram10_run0 0 0 1 11 (38276810087216) true).map Grid.toRows)
private def box22008_11_gram10_right : Option (Grid 12) := box22008_11_gram10_rightRows.map Grid.ofRows
private theorem box22008_11_gram10_right_eq : splitChild? row22008Orientation.signs box22008_11_gram10_run0 0 0 1 11 (38276810087216) true = box22008_11_gram10_right := by decide +kernel

private def box22008_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram10_left.bind (run row22008Orientation.signs 32 0xa493a94343a243b1439194b091b0b4a0b4909460321021b5b28590a3b083a083a253a5b185b1a0b140b1b4a1b081803121303210a1b8a2b5a1b581b521b5b28581b385b1b031))).map Grid.toRows)
private def box22008_11_gram11_run0 : Option (Grid 12) := box22008_11_gram11_run0Rows.map Grid.ofRows
private theorem box22008_11_gram11_run0_eq : (box22008_11_gram10_left.bind (run row22008Orientation.signs 32 0xa493a94343a243b1439194b091b0b4a0b4909460321021b5b28590a3b083a083a253a5b185b1a0b140b1b4a1b081803121303210a1b8a2b5a1b581b521b5b28581b385b1b031)) = box22008_11_gram11_run0 := by decide +kernel

private def box22008_11_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram11_run0.bind (run row22008Orientation.signs 3 0xa493a94343a2))).map Grid.toRows)
private def box22008_11_gram11_run32 : Option (Grid 12) := box22008_11_gram11_run32Rows.map Grid.ofRows
private theorem box22008_11_gram11_run32_eq : (box22008_11_gram11_run0.bind (run row22008Orientation.signs 3 0xa493a94343a2)) = box22008_11_gram11_run32 := by decide +kernel

private theorem box22008_11_gram11_run : box22008_11_gram10_left.bind (run row22008Orientation.signs 35 0xa493a94343a243b1439194b091b0b4a0b4909460321021b5b28590a3b083a083a253a5b185b1a0b140b1b4a1b081803121303210a1b8a2b5a1b581b521b5b28581b385b1b031) = box22008_11_gram11_run32 :=
  run_from_eq row22008Orientation.signs 32 3 0xa493a94343a243b1439194b091b0b4a0b4909460321021b5b28590a3b083a083a253a5b185b1a0b140b1b4a1b081803121303210a1b8a2b5a1b581b521b5b28581b385b1b031 box22008_11_gram11_run0_eq (box22008_11_gram11_run32_eq)

def box22008_11_gram11 : Tree 12 := .close 35 0xa493a94343a243b1439194b091b0b4a0b4909460321021b5b28590a3b083a083a253a5b185b1a0b140b1b4a1b081803121303210a1b8a2b5a1b581b521b5b28581b385b1b031
private theorem box22008_11_gram11_checked : box22008_11_gram11.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box22008_11_gram11_run (by decide +kernel)

private def box22008_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram10_right.bind (run row22008Orientation.signs 4 0xb4a1a051a5b154b1))).map Grid.toRows)
private def box22008_11_gram12_run0 : Option (Grid 12) := box22008_11_gram12_run0Rows.map Grid.ofRows
private theorem box22008_11_gram12_run0_eq : (box22008_11_gram10_right.bind (run row22008Orientation.signs 4 0xb4a1a051a5b154b1)) = box22008_11_gram12_run0 := by decide +kernel

private theorem box22008_11_gram12_run : box22008_11_gram10_right.bind (run row22008Orientation.signs 4 0xb4a1a051a5b154b1) = box22008_11_gram12_run0 :=
  box22008_11_gram12_run0_eq

private def box22008_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram12_run0 0 0 3 11 (-142110473263226) false).map Grid.toRows)
private def box22008_11_gram12_left : Option (Grid 12) := box22008_11_gram12_leftRows.map Grid.ofRows
private theorem box22008_11_gram12_left_eq : splitChild? row22008Orientation.signs box22008_11_gram12_run0 0 0 3 11 (-142110473263226) false = box22008_11_gram12_left := by decide +kernel

private def box22008_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram12_run0 0 0 3 11 (-142110473263226) true).map Grid.toRows)
private def box22008_11_gram12_right : Option (Grid 12) := box22008_11_gram12_rightRows.map Grid.ofRows
private theorem box22008_11_gram12_right_eq : splitChild? row22008Orientation.signs box22008_11_gram12_run0 0 0 3 11 (-142110473263226) true = box22008_11_gram12_right := by decide +kernel

private def box22008_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram12_left.bind (run row22008Orientation.signs 29 0x405154767420a051405150215476a193a5b165b161b0b6907420a1b8a9b39183908370b150317120a3b8a09898b391b380b3b08353b180b1b031))).map Grid.toRows)
private def box22008_11_gram13_run0 : Option (Grid 12) := box22008_11_gram13_run0Rows.map Grid.ofRows
private theorem box22008_11_gram13_run0_eq : (box22008_11_gram12_left.bind (run row22008Orientation.signs 29 0x405154767420a051405150215476a193a5b165b161b0b6907420a1b8a9b39183908370b150317120a3b8a09898b391b380b3b08353b180b1b031)) = box22008_11_gram13_run0 := by decide +kernel

private theorem box22008_11_gram13_run : box22008_11_gram12_left.bind (run row22008Orientation.signs 29 0x405154767420a051405150215476a193a5b165b161b0b6907420a1b8a9b39183908370b150317120a3b8a09898b391b380b3b08353b180b1b031) = box22008_11_gram13_run0 :=
  box22008_11_gram13_run0_eq

private def box22008_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram13_run0 0 0 1 11 (43574069079660) false).map Grid.toRows)
private def box22008_11_gram13_left : Option (Grid 12) := box22008_11_gram13_leftRows.map Grid.ofRows
private theorem box22008_11_gram13_left_eq : splitChild? row22008Orientation.signs box22008_11_gram13_run0 0 0 1 11 (43574069079660) false = box22008_11_gram13_left := by decide +kernel

private def box22008_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram13_run0 0 0 1 11 (43574069079660) true).map Grid.toRows)
private def box22008_11_gram13_right : Option (Grid 12) := box22008_11_gram13_rightRows.map Grid.ofRows
private theorem box22008_11_gram13_right_eq : splitChild? row22008Orientation.signs box22008_11_gram13_run0 0 0 1 11 (43574069079660) true = box22008_11_gram13_right := by decide +kernel

private def box22008_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram13_left.bind (run row22008Orientation.signs 11 0xa09440b1b4a094a09460a0b390a3a0b140b1b4a1b031))).map Grid.toRows)
private def box22008_11_gram14_run0 : Option (Grid 12) := box22008_11_gram14_run0Rows.map Grid.ofRows
private theorem box22008_11_gram14_run0_eq : (box22008_11_gram13_left.bind (run row22008Orientation.signs 11 0xa09440b1b4a094a09460a0b390a3a0b140b1b4a1b031)) = box22008_11_gram14_run0 := by decide +kernel

private theorem box22008_11_gram14_run : box22008_11_gram13_left.bind (run row22008Orientation.signs 11 0xa09440b1b4a094a09460a0b390a3a0b140b1b4a1b031) = box22008_11_gram14_run0 :=
  box22008_11_gram14_run0_eq

def box22008_11_gram14 : Tree 12 := .close 11 0xa09440b1b4a094a09460a0b390a3a0b140b1b4a1b031
private theorem box22008_11_gram14_checked : box22008_11_gram14.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram13_left = true :=
  Tree.checkToFrom_close_eq box22008_11_gram14_run (by decide +kernel)

private def box22008_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram13_right.bind (run row22008Orientation.signs 11 0x91a4a16461b094a0b690a6909460a1b890a3a0b1b031))).map Grid.toRows)
private def box22008_11_gram15_run0 : Option (Grid 12) := box22008_11_gram15_run0Rows.map Grid.ofRows
private theorem box22008_11_gram15_run0_eq : (box22008_11_gram13_right.bind (run row22008Orientation.signs 11 0x91a4a16461b094a0b690a6909460a1b890a3a0b1b031)) = box22008_11_gram15_run0 := by decide +kernel

private theorem box22008_11_gram15_run : box22008_11_gram13_right.bind (run row22008Orientation.signs 11 0x91a4a16461b094a0b690a6909460a1b890a3a0b1b031) = box22008_11_gram15_run0 :=
  box22008_11_gram15_run0_eq

def box22008_11_gram15 : Tree 12 := .close 11 0x91a4a16461b094a0b690a6909460a1b890a3a0b1b031
private theorem box22008_11_gram15_checked : box22008_11_gram15.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram13_right = true :=
  Tree.checkToFrom_close_eq box22008_11_gram15_run (by decide +kernel)

def box22008_11_gram13 : Tree 12 := .split 29 0x405154767420a051405150215476a193a5b165b161b0b6907420a1b8a9b39183908370b150317120a3b8a09898b391b380b3b08353b180b1b031 1 11 (43574069079660) box22008_11_gram14 box22008_11_gram15
private theorem box22008_11_gram13_checked : box22008_11_gram13.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram12_left = true :=
  Tree.checkToFrom_split_eq box22008_11_gram13_run box22008_11_gram13_left_eq box22008_11_gram13_right_eq box22008_11_gram14_checked box22008_11_gram15_checked

private def box22008_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram12_right.bind (run row22008Orientation.signs 22 0xa094a06440b1b4a094a0a6909460908380b140b1a64161b0b4a0b690a9b398b3a1b381b3a0b390a3a0b1b031))).map Grid.toRows)
private def box22008_11_gram16_run0 : Option (Grid 12) := box22008_11_gram16_run0Rows.map Grid.ofRows
private theorem box22008_11_gram16_run0_eq : (box22008_11_gram12_right.bind (run row22008Orientation.signs 22 0xa094a06440b1b4a094a0a6909460908380b140b1a64161b0b4a0b690a9b398b3a1b381b3a0b390a3a0b1b031)) = box22008_11_gram16_run0 := by decide +kernel

private theorem box22008_11_gram16_run : box22008_11_gram12_right.bind (run row22008Orientation.signs 22 0xa094a06440b1b4a094a0a6909460908380b140b1a64161b0b4a0b690a9b398b3a1b381b3a0b390a3a0b1b031) = box22008_11_gram16_run0 :=
  box22008_11_gram16_run0_eq

def box22008_11_gram16 : Tree 12 := .close 22 0xa094a06440b1b4a094a0a6909460908380b140b1a64161b0b4a0b690a9b398b3a1b381b3a0b390a3a0b1b031
private theorem box22008_11_gram16_checked : box22008_11_gram16.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box22008_11_gram16_run (by decide +kernel)

def box22008_11_gram12 : Tree 12 := .split 4 0xb4a1a051a5b154b1 3 11 (-142110473263226) box22008_11_gram13 box22008_11_gram16
private theorem box22008_11_gram12_checked : box22008_11_gram12.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box22008_11_gram12_run box22008_11_gram12_left_eq box22008_11_gram12_right_eq box22008_11_gram13_checked box22008_11_gram16_checked

def box22008_11_gram10 : Tree 12 := .split 4 0xa9b8a3b898b3b083 1 11 (38276810087216) box22008_11_gram11 box22008_11_gram12
private theorem box22008_11_gram10_checked : box22008_11_gram10.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box22008_11_gram10_run box22008_11_gram10_left_eq box22008_11_gram10_right_eq box22008_11_gram11_checked box22008_11_gram12_checked

def box22008_11_gram6 : Tree 12 := .split 3 0xa1b8a1b571b5 3 11 (-151660403630704) box22008_11_gram7 box22008_11_gram10
private theorem box22008_11_gram6_checked : box22008_11_gram6.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box22008_11_gram6_run box22008_11_gram6_left_eq box22008_11_gram6_right_eq box22008_11_gram7_checked box22008_11_gram10_checked

private def box22008_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram5_right.bind (run row22008Orientation.signs 2 0xa2b5b251))).map Grid.toRows)
private def box22008_11_gram17_run0 : Option (Grid 12) := box22008_11_gram17_run0Rows.map Grid.ofRows
private theorem box22008_11_gram17_run0_eq : (box22008_11_gram5_right.bind (run row22008Orientation.signs 2 0xa2b5b251)) = box22008_11_gram17_run0 := by decide +kernel

private theorem box22008_11_gram17_run : box22008_11_gram5_right.bind (run row22008Orientation.signs 2 0xa2b5b251) = box22008_11_gram17_run0 :=
  box22008_11_gram17_run0_eq

private def box22008_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram17_run0 0 0 3 11 (-151660403630704) false).map Grid.toRows)
private def box22008_11_gram17_left : Option (Grid 12) := box22008_11_gram17_leftRows.map Grid.ofRows
private theorem box22008_11_gram17_left_eq : splitChild? row22008Orientation.signs box22008_11_gram17_run0 0 0 3 11 (-151660403630704) false = box22008_11_gram17_left := by decide +kernel

private def box22008_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram17_run0 0 0 3 11 (-151660403630704) true).map Grid.toRows)
private def box22008_11_gram17_right : Option (Grid 12) := box22008_11_gram17_rightRows.map Grid.ofRows
private theorem box22008_11_gram17_right_eq : splitChild? row22008Orientation.signs box22008_11_gram17_run0 0 0 3 11 (-151660403630704) true = box22008_11_gram17_right := by decide +kernel

private def box22008_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram17_left.bind (run row22008Orientation.signs 1 0xb031))).map Grid.toRows)
private def box22008_11_gram18_run0 : Option (Grid 12) := box22008_11_gram18_run0Rows.map Grid.ofRows
private theorem box22008_11_gram18_run0_eq : (box22008_11_gram17_left.bind (run row22008Orientation.signs 1 0xb031)) = box22008_11_gram18_run0 := by decide +kernel

private theorem box22008_11_gram18_run : box22008_11_gram17_left.bind (run row22008Orientation.signs 1 0xb031) = box22008_11_gram18_run0 :=
  box22008_11_gram18_run0_eq

def box22008_11_gram18 : Tree 12 := .close 1 0xb031
private theorem box22008_11_gram18_checked : box22008_11_gram18.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram17_left = true :=
  Tree.checkToFrom_close_eq box22008_11_gram18_run (by decide +kernel)

private def box22008_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram17_right.bind (run row22008Orientation.signs 4 0x809198b391b3b083))).map Grid.toRows)
private def box22008_11_gram19_run0 : Option (Grid 12) := box22008_11_gram19_run0Rows.map Grid.ofRows
private theorem box22008_11_gram19_run0_eq : (box22008_11_gram17_right.bind (run row22008Orientation.signs 4 0x809198b391b3b083)) = box22008_11_gram19_run0 := by decide +kernel

private theorem box22008_11_gram19_run : box22008_11_gram17_right.bind (run row22008Orientation.signs 4 0x809198b391b3b083) = box22008_11_gram19_run0 :=
  box22008_11_gram19_run0_eq

private def box22008_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram19_run0 0 0 1 11 (59465846056992) false).map Grid.toRows)
private def box22008_11_gram19_left : Option (Grid 12) := box22008_11_gram19_leftRows.map Grid.ofRows
private theorem box22008_11_gram19_left_eq : splitChild? row22008Orientation.signs box22008_11_gram19_run0 0 0 1 11 (59465846056992) false = box22008_11_gram19_left := by decide +kernel

private def box22008_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram19_run0 0 0 1 11 (59465846056992) true).map Grid.toRows)
private def box22008_11_gram19_right : Option (Grid 12) := box22008_11_gram19_rightRows.map Grid.ofRows
private theorem box22008_11_gram19_right_eq : splitChild? row22008Orientation.signs box22008_11_gram19_run0 0 0 1 11 (59465846056992) true = box22008_11_gram19_right := by decide +kernel

private def box22008_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram19_left.bind (run row22008Orientation.signs 5 0x80b19460b08380b1b031))).map Grid.toRows)
private def box22008_11_gram20_run0 : Option (Grid 12) := box22008_11_gram20_run0Rows.map Grid.ofRows
private theorem box22008_11_gram20_run0_eq : (box22008_11_gram19_left.bind (run row22008Orientation.signs 5 0x80b19460b08380b1b031)) = box22008_11_gram20_run0 := by decide +kernel

private theorem box22008_11_gram20_run : box22008_11_gram19_left.bind (run row22008Orientation.signs 5 0x80b19460b08380b1b031) = box22008_11_gram20_run0 :=
  box22008_11_gram20_run0_eq

private def box22008_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram20_run0 0 0 3 11 (-142110473263226) false).map Grid.toRows)
private def box22008_11_gram20_left : Option (Grid 12) := box22008_11_gram20_leftRows.map Grid.ofRows
private theorem box22008_11_gram20_left_eq : splitChild? row22008Orientation.signs box22008_11_gram20_run0 0 0 3 11 (-142110473263226) false = box22008_11_gram20_left := by decide +kernel

private def box22008_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram20_run0 0 0 3 11 (-142110473263226) true).map Grid.toRows)
private def box22008_11_gram20_right : Option (Grid 12) := box22008_11_gram20_rightRows.map Grid.ofRows
private theorem box22008_11_gram20_right_eq : splitChild? row22008Orientation.signs box22008_11_gram20_run0 0 0 3 11 (-142110473263226) true = box22008_11_gram20_right := by decide +kernel

private def box22008_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram20_left.bind (run row22008Orientation.signs 32 0x3120219691a461a4a194a16492a3a253a690619094603210a1b8a9b3a5b3a2b3a0b390a381939183a08340b1b251b4a021303210b4a9a9b8a3b8a09898b391b3a0b380b3b0839083215353b180b1b031))).map Grid.toRows)
private def box22008_11_gram21_run0 : Option (Grid 12) := box22008_11_gram21_run0Rows.map Grid.ofRows
private theorem box22008_11_gram21_run0_eq : (box22008_11_gram20_left.bind (run row22008Orientation.signs 32 0x3120219691a461a4a194a16492a3a253a690619094603210a1b8a9b3a5b3a2b3a0b390a381939183a08340b1b251b4a021303210b4a9a9b8a3b8a09898b391b3a0b380b3b0839083215353b180b1b031)) = box22008_11_gram21_run0 := by decide +kernel

private def box22008_11_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram21_run0.bind (run row22008Orientation.signs 8 0x3120219691a461a4a194a16492a3a253))).map Grid.toRows)
private def box22008_11_gram21_run32 : Option (Grid 12) := box22008_11_gram21_run32Rows.map Grid.ofRows
private theorem box22008_11_gram21_run32_eq : (box22008_11_gram21_run0.bind (run row22008Orientation.signs 8 0x3120219691a461a4a194a16492a3a253)) = box22008_11_gram21_run32 := by decide +kernel

private theorem box22008_11_gram21_run : box22008_11_gram20_left.bind (run row22008Orientation.signs 40 0x3120219691a461a4a194a16492a3a253a690619094603210a1b8a9b3a5b3a2b3a0b390a381939183a08340b1b251b4a021303210b4a9a9b8a3b8a09898b391b3a0b380b3b0839083215353b180b1b031) = box22008_11_gram21_run32 :=
  run_from_eq row22008Orientation.signs 32 8 0x3120219691a461a4a194a16492a3a253a690619094603210a1b8a9b3a5b3a2b3a0b390a381939183a08340b1b251b4a021303210b4a9a9b8a3b8a09898b391b3a0b380b3b0839083215353b180b1b031 box22008_11_gram21_run0_eq (box22008_11_gram21_run32_eq)

def box22008_11_gram21 : Tree 12 := .close 40 0x3120219691a461a4a194a16492a3a253a690619094603210a1b8a9b3a5b3a2b3a0b390a381939183a08340b1b251b4a021303210b4a9a9b8a3b8a09898b391b3a0b380b3b0839083215353b180b1b031
private theorem box22008_11_gram21_checked : box22008_11_gram21.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram20_left = true :=
  Tree.checkToFrom_close_eq box22008_11_gram21_run (by decide +kernel)

private def box22008_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram20_right.bind (run row22008Orientation.signs 10 0xa1b8a19381939183a083a9b8a3b898b380b3b083))).map Grid.toRows)
private def box22008_11_gram22_run0 : Option (Grid 12) := box22008_11_gram22_run0Rows.map Grid.ofRows
private theorem box22008_11_gram22_run0_eq : (box22008_11_gram20_right.bind (run row22008Orientation.signs 10 0xa1b8a19381939183a083a9b8a3b898b380b3b083)) = box22008_11_gram22_run0 := by decide +kernel

private theorem box22008_11_gram22_run : box22008_11_gram20_right.bind (run row22008Orientation.signs 10 0xa1b8a19381939183a083a9b8a3b898b380b3b083) = box22008_11_gram22_run0 :=
  box22008_11_gram22_run0_eq

private def box22008_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram22_run0 0 0 1 11 (54168587064548) false).map Grid.toRows)
private def box22008_11_gram22_left : Option (Grid 12) := box22008_11_gram22_leftRows.map Grid.ofRows
private theorem box22008_11_gram22_left_eq : splitChild? row22008Orientation.signs box22008_11_gram22_run0 0 0 1 11 (54168587064548) false = box22008_11_gram22_left := by decide +kernel

private def box22008_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram22_run0 0 0 1 11 (54168587064548) true).map Grid.toRows)
private def box22008_11_gram22_right : Option (Grid 12) := box22008_11_gram22_rightRows.map Grid.ofRows
private theorem box22008_11_gram22_right_eq : splitChild? row22008Orientation.signs box22008_11_gram22_run0 0 0 1 11 (54168587064548) true = box22008_11_gram22_right := by decide +kernel

private def box22008_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram22_left.bind (run row22008Orientation.signs 17 0x91a4a164a1b391b391b061b094a0b690a6909460a1b8a0b390a3a0b140b1b4a1b031))).map Grid.toRows)
private def box22008_11_gram23_run0 : Option (Grid 12) := box22008_11_gram23_run0Rows.map Grid.ofRows
private theorem box22008_11_gram23_run0_eq : (box22008_11_gram22_left.bind (run row22008Orientation.signs 17 0x91a4a164a1b391b391b061b094a0b690a6909460a1b8a0b390a3a0b140b1b4a1b031)) = box22008_11_gram23_run0 := by decide +kernel

private theorem box22008_11_gram23_run : box22008_11_gram22_left.bind (run row22008Orientation.signs 17 0x91a4a164a1b391b391b061b094a0b690a6909460a1b8a0b390a3a0b140b1b4a1b031) = box22008_11_gram23_run0 :=
  box22008_11_gram23_run0_eq

def box22008_11_gram23 : Tree 12 := .close 17 0x91a4a164a1b391b391b061b094a0b690a6909460a1b8a0b390a3a0b140b1b4a1b031
private theorem box22008_11_gram23_checked : box22008_11_gram23.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram22_left = true :=
  Tree.checkToFrom_close_eq box22008_11_gram23_run (by decide +kernel)

private def box22008_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram22_right.bind (run row22008Orientation.signs 32 0x3120219691a461a4a16492a3a253a5b1a690946091603210219661a4a094a16492a390a3a25340b1b4a161b0b690a6909460a1b8a2b3a0b381939083a5b1a0b1a091b251a1b391b380b3b031))).map Grid.toRows)
private def box22008_11_gram24_run0 : Option (Grid 12) := box22008_11_gram24_run0Rows.map Grid.ofRows
private theorem box22008_11_gram24_run0_eq : (box22008_11_gram22_right.bind (run row22008Orientation.signs 32 0x3120219691a461a4a16492a3a253a5b1a690946091603210219661a4a094a16492a390a3a25340b1b4a161b0b690a6909460a1b8a2b3a0b381939083a5b1a0b1a091b251a1b391b380b3b031)) = box22008_11_gram24_run0 := by decide +kernel

private def box22008_11_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram24_run0.bind (run row22008Orientation.signs 6 0x3120219691a461a4a16492a3))).map Grid.toRows)
private def box22008_11_gram24_run32 : Option (Grid 12) := box22008_11_gram24_run32Rows.map Grid.ofRows
private theorem box22008_11_gram24_run32_eq : (box22008_11_gram24_run0.bind (run row22008Orientation.signs 6 0x3120219691a461a4a16492a3)) = box22008_11_gram24_run32 := by decide +kernel

private theorem box22008_11_gram24_run : box22008_11_gram22_right.bind (run row22008Orientation.signs 38 0x3120219691a461a4a16492a3a253a5b1a690946091603210219661a4a094a16492a390a3a25340b1b4a161b0b690a6909460a1b8a2b3a0b381939083a5b1a0b1a091b251a1b391b380b3b031) = box22008_11_gram24_run32 :=
  run_from_eq row22008Orientation.signs 32 6 0x3120219691a461a4a16492a3a253a5b1a690946091603210219661a4a094a16492a390a3a25340b1b4a161b0b690a6909460a1b8a2b3a0b381939083a5b1a0b1a091b251a1b391b380b3b031 box22008_11_gram24_run0_eq (box22008_11_gram24_run32_eq)

def box22008_11_gram24 : Tree 12 := .close 38 0x3120219691a461a4a16492a3a253a5b1a690946091603210219661a4a094a16492a390a3a25340b1b4a161b0b690a6909460a1b8a2b3a0b381939083a5b1a0b1a091b251a1b391b380b3b031
private theorem box22008_11_gram24_checked : box22008_11_gram24.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram22_right = true :=
  Tree.checkToFrom_close_eq box22008_11_gram24_run (by decide +kernel)

def box22008_11_gram22 : Tree 12 := .split 10 0xa1b8a19381939183a083a9b8a3b898b380b3b083 1 11 (54168587064548) box22008_11_gram23 box22008_11_gram24
private theorem box22008_11_gram22_checked : box22008_11_gram22.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram20_right = true :=
  Tree.checkToFrom_split_eq box22008_11_gram22_run box22008_11_gram22_left_eq box22008_11_gram22_right_eq box22008_11_gram23_checked box22008_11_gram24_checked

def box22008_11_gram20 : Tree 12 := .split 5 0x80b19460b08380b1b031 3 11 (-142110473263226) box22008_11_gram21 box22008_11_gram22
private theorem box22008_11_gram20_checked : box22008_11_gram20.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram19_left = true :=
  Tree.checkToFrom_split_eq box22008_11_gram20_run box22008_11_gram20_left_eq box22008_11_gram20_right_eq box22008_11_gram21_checked box22008_11_gram22_checked

private def box22008_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram19_right.bind (run row22008Orientation.signs 3 0x53b180b1b031))).map Grid.toRows)
private def box22008_11_gram25_run0 : Option (Grid 12) := box22008_11_gram25_run0Rows.map Grid.ofRows
private theorem box22008_11_gram25_run0_eq : (box22008_11_gram19_right.bind (run row22008Orientation.signs 3 0x53b180b1b031)) = box22008_11_gram25_run0 := by decide +kernel

private theorem box22008_11_gram25_run : box22008_11_gram19_right.bind (run row22008Orientation.signs 3 0x53b180b1b031) = box22008_11_gram25_run0 :=
  box22008_11_gram25_run0_eq

private def box22008_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram25_run0 0 0 3 11 (-142110473263226) false).map Grid.toRows)
private def box22008_11_gram25_left : Option (Grid 12) := box22008_11_gram25_leftRows.map Grid.ofRows
private theorem box22008_11_gram25_left_eq : splitChild? row22008Orientation.signs box22008_11_gram25_run0 0 0 3 11 (-142110473263226) false = box22008_11_gram25_left := by decide +kernel

private def box22008_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram25_run0 0 0 3 11 (-142110473263226) true).map Grid.toRows)
private def box22008_11_gram25_right : Option (Grid 12) := box22008_11_gram25_rightRows.map Grid.ofRows
private theorem box22008_11_gram25_right_eq : splitChild? row22008Orientation.signs box22008_11_gram25_run0 0 0 3 11 (-142110473263226) true = box22008_11_gram25_right := by decide +kernel

private def box22008_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram25_left.bind (run row22008Orientation.signs 1 0xb031))).map Grid.toRows)
private def box22008_11_gram26_run0 : Option (Grid 12) := box22008_11_gram26_run0Rows.map Grid.ofRows
private theorem box22008_11_gram26_run0_eq : (box22008_11_gram25_left.bind (run row22008Orientation.signs 1 0xb031)) = box22008_11_gram26_run0 := by decide +kernel

private theorem box22008_11_gram26_run : box22008_11_gram25_left.bind (run row22008Orientation.signs 1 0xb031) = box22008_11_gram26_run0 :=
  box22008_11_gram26_run0_eq

def box22008_11_gram26 : Tree 12 := .close 1 0xb031
private theorem box22008_11_gram26_checked : box22008_11_gram26.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram25_left = true :=
  Tree.checkToFrom_close_eq box22008_11_gram26_run (by decide +kernel)

private def box22008_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram25_right.bind (run row22008Orientation.signs 32 0x76216190916021307120321071b6219691a461a4a19492a3a253a5b1b690a690946021307120321070a9a094a16490a32153409161b094a0b690a69094603210a1b8a0b381939183a0839083a9b8a3b898b391b380b3b0832153))).map Grid.toRows)
private def box22008_11_gram27_run0 : Option (Grid 12) := box22008_11_gram27_run0Rows.map Grid.ofRows
private theorem box22008_11_gram27_run0_eq : (box22008_11_gram25_right.bind (run row22008Orientation.signs 32 0x76216190916021307120321071b6219691a461a4a19492a3a253a5b1b690a690946021307120321070a9a094a16490a32153409161b094a0b690a69094603210a1b8a0b381939183a0839083a9b8a3b898b391b380b3b0832153)) = box22008_11_gram27_run0 := by decide +kernel

private def box22008_11_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram27_run0.bind (run row22008Orientation.signs 13 0x76216190916021307120321071b6219691a461a4a19492a3a253))).map Grid.toRows)
private def box22008_11_gram27_run32 : Option (Grid 12) := box22008_11_gram27_run32Rows.map Grid.ofRows
private theorem box22008_11_gram27_run32_eq : (box22008_11_gram27_run0.bind (run row22008Orientation.signs 13 0x76216190916021307120321071b6219691a461a4a19492a3a253)) = box22008_11_gram27_run32 := by decide +kernel

private theorem box22008_11_gram27_run : box22008_11_gram25_right.bind (run row22008Orientation.signs 45 0x76216190916021307120321071b6219691a461a4a19492a3a253a5b1b690a690946021307120321070a9a094a16490a32153409161b094a0b690a69094603210a1b8a0b381939183a0839083a9b8a3b898b391b380b3b0832153) = box22008_11_gram27_run32 :=
  run_from_eq row22008Orientation.signs 32 13 0x76216190916021307120321071b6219691a461a4a19492a3a253a5b1b690a690946021307120321070a9a094a16490a32153409161b094a0b690a69094603210a1b8a0b381939183a0839083a9b8a3b898b391b380b3b0832153 box22008_11_gram27_run0_eq (box22008_11_gram27_run32_eq)

def box22008_11_gram27 : Tree 12 := .close 45 0x76216190916021307120321071b6219691a461a4a19492a3a253a5b1b690a690946021307120321070a9a094a16490a32153409161b094a0b690a69094603210a1b8a0b381939183a0839083a9b8a3b898b391b380b3b0832153
private theorem box22008_11_gram27_checked : box22008_11_gram27.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram25_right = true :=
  Tree.checkToFrom_close_eq box22008_11_gram27_run (by decide +kernel)

def box22008_11_gram25 : Tree 12 := .split 3 0x53b180b1b031 3 11 (-142110473263226) box22008_11_gram26 box22008_11_gram27
private theorem box22008_11_gram25_checked : box22008_11_gram25.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram19_right = true :=
  Tree.checkToFrom_split_eq box22008_11_gram25_run box22008_11_gram25_left_eq box22008_11_gram25_right_eq box22008_11_gram26_checked box22008_11_gram27_checked

def box22008_11_gram19 : Tree 12 := .split 4 0x809198b391b3b083 1 11 (59465846056992) box22008_11_gram20 box22008_11_gram25
private theorem box22008_11_gram19_checked : box22008_11_gram19.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram17_right = true :=
  Tree.checkToFrom_split_eq box22008_11_gram19_run box22008_11_gram19_left_eq box22008_11_gram19_right_eq box22008_11_gram20_checked box22008_11_gram25_checked

def box22008_11_gram17 : Tree 12 := .split 2 0xa2b5b251 3 11 (-151660403630704) box22008_11_gram18 box22008_11_gram19
private theorem box22008_11_gram17_checked : box22008_11_gram17.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box22008_11_gram17_run box22008_11_gram17_left_eq box22008_11_gram17_right_eq box22008_11_gram18_checked box22008_11_gram19_checked

def box22008_11_gram5 : Tree 12 := .split 1 0xa5b3 1 11 (48871328072104) box22008_11_gram6 box22008_11_gram17
private theorem box22008_11_gram5_checked : box22008_11_gram5.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box22008_11_gram5_run box22008_11_gram5_left_eq box22008_11_gram5_right_eq box22008_11_gram6_checked box22008_11_gram17_checked

def box22008_11_gram3 : Tree 12 := .split 0 0x0 3 11 (-170760264365660) box22008_11_gram4 box22008_11_gram5
private theorem box22008_11_gram3_checked : box22008_11_gram3.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box22008_11_gram3_run box22008_11_gram3_left_eq box22008_11_gram3_right_eq box22008_11_gram4_checked box22008_11_gram5_checked

private def box22008_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram2_right.bind (run row22008Orientation.signs 1 0xb031))).map Grid.toRows)
private def box22008_11_gram28_run0 : Option (Grid 12) := box22008_11_gram28_run0Rows.map Grid.ofRows
private theorem box22008_11_gram28_run0_eq : (box22008_11_gram2_right.bind (run row22008Orientation.signs 1 0xb031)) = box22008_11_gram28_run0 := by decide +kernel

private theorem box22008_11_gram28_run : box22008_11_gram2_right.bind (run row22008Orientation.signs 1 0xb031) = box22008_11_gram28_run0 :=
  box22008_11_gram28_run0_eq

def box22008_11_gram28 : Tree 12 := .close 1 0xb031
private theorem box22008_11_gram28_checked : box22008_11_gram28.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram2_right = true :=
  Tree.checkToFrom_close_eq box22008_11_gram28_run (by decide +kernel)

def box22008_11_gram2 : Tree 12 := .split 0 0x0 1 11 (70060364041880) box22008_11_gram3 box22008_11_gram28
theorem box22008_11_gram2_checked : box22008_11_gram2.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box22008_11_gram2_run box22008_11_gram2_left_eq box22008_11_gram2_right_eq box22008_11_gram3_checked box22008_11_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
