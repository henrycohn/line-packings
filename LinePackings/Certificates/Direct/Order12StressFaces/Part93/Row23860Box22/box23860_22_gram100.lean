module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box22.Bounds

/-! # Gram checks for row 23860 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_22_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram99_left.bind (run row23860Orientation.signs 3 0x61b5654054b1))).map Grid.toRows)
private def box23860_22_gram100_run0 : Option (Grid 12) := box23860_22_gram100_run0Rows.map Grid.ofRows
private theorem box23860_22_gram100_run0_eq : (box23860_22_gram99_left.bind (run row23860Orientation.signs 3 0x61b5654054b1)) = box23860_22_gram100_run0 := by decide +kernel

private theorem box23860_22_gram100_run : box23860_22_gram99_left.bind (run row23860Orientation.signs 3 0x61b5654054b1) = box23860_22_gram100_run0 :=
  box23860_22_gram100_run0_eq

private def box23860_22_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram100_run0 0 0 0 5 (187560549554205) false).map Grid.toRows)
private def box23860_22_gram100_left : Option (Grid 12) := box23860_22_gram100_leftRows.map Grid.ofRows
private theorem box23860_22_gram100_left_eq : splitChild? row23860Orientation.signs box23860_22_gram100_run0 0 0 0 5 (187560549554205) false = box23860_22_gram100_left := by decide +kernel

private def box23860_22_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram100_run0 0 0 0 5 (187560549554205) true).map Grid.toRows)
private def box23860_22_gram100_right : Option (Grid 12) := box23860_22_gram100_rightRows.map Grid.ofRows
private theorem box23860_22_gram100_right_eq : splitChild? row23860Orientation.signs box23860_22_gram100_run0 0 0 0 5 (187560549554205) true = box23860_22_gram100_right := by decide +kernel

private def box23860_22_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram100_left.bind (run row23860Orientation.signs 1 0x2150))).map Grid.toRows)
private def box23860_22_gram101_run0 : Option (Grid 12) := box23860_22_gram101_run0Rows.map Grid.ofRows
private theorem box23860_22_gram101_run0_eq : (box23860_22_gram100_left.bind (run row23860Orientation.signs 1 0x2150)) = box23860_22_gram101_run0 := by decide +kernel

private theorem box23860_22_gram101_run : box23860_22_gram100_left.bind (run row23860Orientation.signs 1 0x2150) = box23860_22_gram101_run0 :=
  box23860_22_gram101_run0_eq

private def box23860_22_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram101_run0 0 0 1 11 (125797142424515) false).map Grid.toRows)
private def box23860_22_gram101_left : Option (Grid 12) := box23860_22_gram101_leftRows.map Grid.ofRows
private theorem box23860_22_gram101_left_eq : splitChild? row23860Orientation.signs box23860_22_gram101_run0 0 0 1 11 (125797142424515) false = box23860_22_gram101_left := by decide +kernel

private def box23860_22_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram101_run0 0 0 1 11 (125797142424515) true).map Grid.toRows)
private def box23860_22_gram101_right : Option (Grid 12) := box23860_22_gram101_rightRows.map Grid.ofRows
private theorem box23860_22_gram101_right_eq : splitChild? row23860Orientation.signs box23860_22_gram101_run0 0 0 1 11 (125797142424515) true = box23860_22_gram101_right := by decide +kernel

private def box23860_22_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram101_left.bind (run row23860Orientation.signs 10 0x2130605242514051321061b554b1b05121303210))).map Grid.toRows)
private def box23860_22_gram102_run0 : Option (Grid 12) := box23860_22_gram102_run0Rows.map Grid.ofRows
private theorem box23860_22_gram102_run0_eq : (box23860_22_gram101_left.bind (run row23860Orientation.signs 10 0x2130605242514051321061b554b1b05121303210)) = box23860_22_gram102_run0 := by decide +kernel

private theorem box23860_22_gram102_run : box23860_22_gram101_left.bind (run row23860Orientation.signs 10 0x2130605242514051321061b554b1b05121303210) = box23860_22_gram102_run0 :=
  box23860_22_gram102_run0_eq

private def box23860_22_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram102_run0 0 0 0 5 (177322626297187) false).map Grid.toRows)
private def box23860_22_gram102_left : Option (Grid 12) := box23860_22_gram102_leftRows.map Grid.ofRows
private theorem box23860_22_gram102_left_eq : splitChild? row23860Orientation.signs box23860_22_gram102_run0 0 0 0 5 (177322626297187) false = box23860_22_gram102_left := by decide +kernel

private def box23860_22_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram102_run0 0 0 0 5 (177322626297187) true).map Grid.toRows)
private def box23860_22_gram102_right : Option (Grid 12) := box23860_22_gram102_rightRows.map Grid.ofRows
private theorem box23860_22_gram102_right_eq : splitChild? row23860Orientation.signs box23860_22_gram102_run0 0 0 0 5 (177322626297187) true = box23860_22_gram102_right := by decide +kernel

private def box23860_22_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram102_left.bind (run row23860Orientation.signs 32 0x74a994a7978597a498b395b385b39562b3527532b2619231b321532194b091b061b0b96092609160614074206120b2104210321021b5738590b3b35260527032b261b351b251b0514051b9604260325021506540213053103210))).map Grid.toRows)
private def box23860_22_gram103_run0 : Option (Grid 12) := box23860_22_gram103_run0Rows.map Grid.ofRows
private theorem box23860_22_gram103_run0_eq : (box23860_22_gram102_left.bind (run row23860Orientation.signs 32 0x74a994a7978597a498b395b385b39562b3527532b2619231b321532194b091b061b0b96092609160614074206120b2104210321021b5738590b3b35260527032b261b351b251b0514051b9604260325021506540213053103210)) = box23860_22_gram103_run0 := by decide +kernel

private def box23860_22_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram103_run0.bind (run row23860Orientation.signs 13 0x74a994a7978597a498b395b385b39562b3527532b2619231b321))).map Grid.toRows)
private def box23860_22_gram103_run32 : Option (Grid 12) := box23860_22_gram103_run32Rows.map Grid.ofRows
private theorem box23860_22_gram103_run32_eq : (box23860_22_gram103_run0.bind (run row23860Orientation.signs 13 0x74a994a7978597a498b395b385b39562b3527532b2619231b321)) = box23860_22_gram103_run32 := by decide +kernel

private theorem box23860_22_gram103_run : box23860_22_gram102_left.bind (run row23860Orientation.signs 45 0x74a994a7978597a498b395b385b39562b3527532b2619231b321532194b091b061b0b96092609160614074206120b2104210321021b5738590b3b35260527032b261b351b251b0514051b9604260325021506540213053103210) = box23860_22_gram103_run32 :=
  run_from_eq row23860Orientation.signs 32 13 0x74a994a7978597a498b395b385b39562b3527532b2619231b321532194b091b061b0b96092609160614074206120b2104210321021b5738590b3b35260527032b261b351b251b0514051b9604260325021506540213053103210 box23860_22_gram103_run0_eq (box23860_22_gram103_run32_eq)

def box23860_22_gram103 : Tree 12 := .close 45 0x74a994a7978597a498b395b385b39562b3527532b2619231b321532194b091b061b0b96092609160614074206120b2104210321021b5738590b3b35260527032b261b351b251b0514051b9604260325021506540213053103210
private theorem box23860_22_gram103_checked : box23860_22_gram103.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram102_left = true :=
  Tree.checkToFrom_close_eq box23860_22_gram103_run (by decide +kernel)

private def box23860_22_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram102_right.bind (run row23860Orientation.signs 32 0x63a9a640a340a043a0726352605265403210a3b921b5a2436052b9604260ba406540a3b94253a072605264b0b960ba406540a243a0726052b2616540321021b5a3944253a243a37260527032b261654194b064b061b0b9604260321021b57385a243a3726052b261b3514351b05164b0426042502150654053103210))).map Grid.toRows)
private def box23860_22_gram104_run0 : Option (Grid 12) := box23860_22_gram104_run0Rows.map Grid.ofRows
private theorem box23860_22_gram104_run0_eq : (box23860_22_gram102_right.bind (run row23860Orientation.signs 32 0x63a9a640a340a043a0726352605265403210a3b921b5a2436052b9604260ba406540a3b94253a072605264b0b960ba406540a243a0726052b2616540321021b5a3944253a243a37260527032b261654194b064b061b0b9604260321021b57385a243a3726052b261b3514351b05164b0426042502150654053103210)) = box23860_22_gram104_run0 := by decide +kernel

private def box23860_22_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram104_run0.bind (run row23860Orientation.signs 30 0x63a9a640a340a043a0726352605265403210a3b921b5a2436052b9604260ba406540a3b94253a072605264b0b960ba406540a243a0726052b2616540))).map Grid.toRows)
private def box23860_22_gram104_run32 : Option (Grid 12) := box23860_22_gram104_run32Rows.map Grid.ofRows
private theorem box23860_22_gram104_run32_eq : (box23860_22_gram104_run0.bind (run row23860Orientation.signs 30 0x63a9a640a340a043a0726352605265403210a3b921b5a2436052b9604260ba406540a3b94253a072605264b0b960ba406540a243a0726052b2616540)) = box23860_22_gram104_run32 := by decide +kernel

private theorem box23860_22_gram104_run : box23860_22_gram102_right.bind (run row23860Orientation.signs 62 0x63a9a640a340a043a0726352605265403210a3b921b5a2436052b9604260ba406540a3b94253a072605264b0b960ba406540a243a0726052b2616540321021b5a3944253a243a37260527032b261654194b064b061b0b9604260321021b57385a243a3726052b261b3514351b05164b0426042502150654053103210) = box23860_22_gram104_run32 :=
  run_from_eq row23860Orientation.signs 32 30 0x63a9a640a340a043a0726352605265403210a3b921b5a2436052b9604260ba406540a3b94253a072605264b0b960ba406540a243a0726052b2616540321021b5a3944253a243a37260527032b261654194b064b061b0b9604260321021b57385a243a3726052b261b3514351b05164b0426042502150654053103210 box23860_22_gram104_run0_eq (box23860_22_gram104_run32_eq)

def box23860_22_gram104 : Tree 12 := .close 62 0x63a9a640a340a043a0726352605265403210a3b921b5a2436052b9604260ba406540a3b94253a072605264b0b960ba406540a243a0726052b2616540321021b5a3944253a243a37260527032b261654194b064b061b0b9604260321021b57385a243a3726052b261b3514351b05164b0426042502150654053103210
private theorem box23860_22_gram104_checked : box23860_22_gram104.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram102_right = true :=
  Tree.checkToFrom_close_eq box23860_22_gram104_run (by decide +kernel)

def box23860_22_gram102 : Tree 12 := .split 10 0x2130605242514051321061b554b1b05121303210 0 5 (177322626297187) box23860_22_gram103 box23860_22_gram104
private theorem box23860_22_gram102_checked : box23860_22_gram102.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram101_left = true :=
  Tree.checkToFrom_split_eq box23860_22_gram102_run box23860_22_gram102_left_eq box23860_22_gram102_right_eq box23860_22_gram103_checked box23860_22_gram104_checked

private def box23860_22_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram101_right.bind (run row23860Orientation.signs 14 0x521021b5b261502121b021b5b261b06161b021b061b521b5b261b051))).map Grid.toRows)
private def box23860_22_gram105_run0 : Option (Grid 12) := box23860_22_gram105_run0Rows.map Grid.ofRows
private theorem box23860_22_gram105_run0_eq : (box23860_22_gram101_right.bind (run row23860Orientation.signs 14 0x521021b5b261502121b021b5b261b06161b021b061b521b5b261b051)) = box23860_22_gram105_run0 := by decide +kernel

private theorem box23860_22_gram105_run : box23860_22_gram101_right.bind (run row23860Orientation.signs 14 0x521021b5b261502121b021b5b261b06161b021b061b521b5b261b051) = box23860_22_gram105_run0 :=
  box23860_22_gram105_run0_eq

def box23860_22_gram105 : Tree 12 := .close 14 0x521021b5b261502121b021b5b261b06161b021b061b521b5b261b051
private theorem box23860_22_gram105_checked : box23860_22_gram105.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram101_right = true :=
  Tree.checkToFrom_close_eq box23860_22_gram105_run (by decide +kernel)

def box23860_22_gram101 : Tree 12 := .split 1 0x2150 1 11 (125797142424515) box23860_22_gram102 box23860_22_gram105
private theorem box23860_22_gram101_checked : box23860_22_gram101.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram100_left = true :=
  Tree.checkToFrom_split_eq box23860_22_gram101_run box23860_22_gram101_left_eq box23860_22_gram101_right_eq box23860_22_gram102_checked box23860_22_gram105_checked

private def box23860_22_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram100_right.bind (run row23860Orientation.signs 2 0x73855310))).map Grid.toRows)
private def box23860_22_gram106_run0 : Option (Grid 12) := box23860_22_gram106_run0Rows.map Grid.ofRows
private theorem box23860_22_gram106_run0_eq : (box23860_22_gram100_right.bind (run row23860Orientation.signs 2 0x73855310)) = box23860_22_gram106_run0 := by decide +kernel

private theorem box23860_22_gram106_run : box23860_22_gram100_right.bind (run row23860Orientation.signs 2 0x73855310) = box23860_22_gram106_run0 :=
  box23860_22_gram106_run0_eq

private def box23860_22_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram106_run0 0 0 1 11 (125797142424515) false).map Grid.toRows)
private def box23860_22_gram106_left : Option (Grid 12) := box23860_22_gram106_leftRows.map Grid.ofRows
private theorem box23860_22_gram106_left_eq : splitChild? row23860Orientation.signs box23860_22_gram106_run0 0 0 1 11 (125797142424515) false = box23860_22_gram106_left := by decide +kernel

private def box23860_22_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram106_run0 0 0 1 11 (125797142424515) true).map Grid.toRows)
private def box23860_22_gram106_right : Option (Grid 12) := box23860_22_gram106_rightRows.map Grid.ofRows
private theorem box23860_22_gram106_right_eq : splitChild? row23860Orientation.signs box23860_22_gram106_run0 0 0 1 11 (125797142424515) true = box23860_22_gram106_right := by decide +kernel

private def box23860_22_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram106_left.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23860_22_gram107_run0 : Option (Grid 12) := box23860_22_gram107_run0Rows.map Grid.ofRows
private theorem box23860_22_gram107_run0_eq : (box23860_22_gram106_left.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_22_gram107_run0 := by decide +kernel

private theorem box23860_22_gram107_run : box23860_22_gram106_left.bind (run row23860Orientation.signs 1 0x54b1) = box23860_22_gram107_run0 :=
  box23860_22_gram107_run0_eq

private def box23860_22_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram107_run0 0 0 0 5 (197798472811222) false).map Grid.toRows)
private def box23860_22_gram107_left : Option (Grid 12) := box23860_22_gram107_leftRows.map Grid.ofRows
private theorem box23860_22_gram107_left_eq : splitChild? row23860Orientation.signs box23860_22_gram107_run0 0 0 0 5 (197798472811222) false = box23860_22_gram107_left := by decide +kernel

private def box23860_22_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram107_run0 0 0 0 5 (197798472811222) true).map Grid.toRows)
private def box23860_22_gram107_right : Option (Grid 12) := box23860_22_gram107_rightRows.map Grid.ofRows
private theorem box23860_22_gram107_right_eq : splitChild? row23860Orientation.signs box23860_22_gram107_run0 0 0 0 5 (197798472811222) true = box23860_22_gram107_right := by decide +kernel

private def box23860_22_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram107_left.bind (run row23860Orientation.signs 32 0x9043a07294a0a253a5439043a53294a0a340a3b9a072ba40a243a043a072a240a3b9a0b9a396ba40a640a540a072a6b0a2b0ba406340a0b9a0b1ba40a1b4a072ba40a243a372a0724260a243a3726052426065404253703294b064b0b96032107385b253a243a3726052b3514351b2514251b0514051325021505310))).map Grid.toRows)
private def box23860_22_gram108_run0 : Option (Grid 12) := box23860_22_gram108_run0Rows.map Grid.ofRows
private theorem box23860_22_gram108_run0_eq : (box23860_22_gram107_left.bind (run row23860Orientation.signs 32 0x9043a07294a0a253a5439043a53294a0a340a3b9a072ba40a243a043a072a240a3b9a0b9a396ba40a640a540a072a6b0a2b0ba406340a0b9a0b1ba40a1b4a072ba40a243a372a0724260a243a3726052426065404253703294b064b0b96032107385b253a243a3726052b3514351b2514251b0514051325021505310)) = box23860_22_gram108_run0 := by decide +kernel

private def box23860_22_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram108_run0.bind (run row23860Orientation.signs 30 0x9043a07294a0a253a5439043a53294a0a340a3b9a072ba40a243a043a072a240a3b9a0b9a396ba40a640a540a072a6b0a2b0ba406340a0b9a0b1ba40))).map Grid.toRows)
private def box23860_22_gram108_run32 : Option (Grid 12) := box23860_22_gram108_run32Rows.map Grid.ofRows
private theorem box23860_22_gram108_run32_eq : (box23860_22_gram108_run0.bind (run row23860Orientation.signs 30 0x9043a07294a0a253a5439043a53294a0a340a3b9a072ba40a243a043a072a240a3b9a0b9a396ba40a640a540a072a6b0a2b0ba406340a0b9a0b1ba40)) = box23860_22_gram108_run32 := by decide +kernel

private theorem box23860_22_gram108_run : box23860_22_gram107_left.bind (run row23860Orientation.signs 62 0x9043a07294a0a253a5439043a53294a0a340a3b9a072ba40a243a043a072a240a3b9a0b9a396ba40a640a540a072a6b0a2b0ba406340a0b9a0b1ba40a1b4a072ba40a243a372a0724260a243a3726052426065404253703294b064b0b96032107385b253a243a3726052b3514351b2514251b0514051325021505310) = box23860_22_gram108_run32 :=
  run_from_eq row23860Orientation.signs 32 30 0x9043a07294a0a253a5439043a53294a0a340a3b9a072ba40a243a043a072a240a3b9a0b9a396ba40a640a540a072a6b0a2b0ba406340a0b9a0b1ba40a1b4a072ba40a243a372a0724260a243a3726052426065404253703294b064b0b96032107385b253a243a3726052b3514351b2514251b0514051325021505310 box23860_22_gram108_run0_eq (box23860_22_gram108_run32_eq)

private def box23860_22_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram108_run32 0 0 1 11 (120224855090103) false).map Grid.toRows)
private def box23860_22_gram108_left : Option (Grid 12) := box23860_22_gram108_leftRows.map Grid.ofRows
private theorem box23860_22_gram108_left_eq : splitChild? row23860Orientation.signs box23860_22_gram108_run32 0 0 1 11 (120224855090103) false = box23860_22_gram108_left := by decide +kernel

private def box23860_22_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram108_run32 0 0 1 11 (120224855090103) true).map Grid.toRows)
private def box23860_22_gram108_right : Option (Grid 12) := box23860_22_gram108_rightRows.map Grid.ofRows
private theorem box23860_22_gram108_right_eq : splitChild? row23860Orientation.signs box23860_22_gram108_run32 0 0 1 11 (120224855090103) true = box23860_22_gram108_right := by decide +kernel

private def box23860_22_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram108_left.bind (run row23860Orientation.signs 6 0xa96494b094a0a690b960a640))).map Grid.toRows)
private def box23860_22_gram109_run0 : Option (Grid 12) := box23860_22_gram109_run0Rows.map Grid.ofRows
private theorem box23860_22_gram109_run0_eq : (box23860_22_gram108_left.bind (run row23860Orientation.signs 6 0xa96494b094a0a690b960a640)) = box23860_22_gram109_run0 := by decide +kernel

private theorem box23860_22_gram109_run : box23860_22_gram108_left.bind (run row23860Orientation.signs 6 0xa96494b094a0a690b960a640) = box23860_22_gram109_run0 :=
  box23860_22_gram109_run0_eq

def box23860_22_gram109 : Tree 12 := .close 6 0xa96494b094a0a690b960a640
private theorem box23860_22_gram109_checked : box23860_22_gram109.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram108_left = true :=
  Tree.checkToFrom_close_eq box23860_22_gram109_run (by decide +kernel)

private def box23860_22_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram108_right.bind (run row23860Orientation.signs 6 0xa96494b094a0a690b960a640))).map Grid.toRows)
private def box23860_22_gram110_run0 : Option (Grid 12) := box23860_22_gram110_run0Rows.map Grid.ofRows
private theorem box23860_22_gram110_run0_eq : (box23860_22_gram108_right.bind (run row23860Orientation.signs 6 0xa96494b094a0a690b960a640)) = box23860_22_gram110_run0 := by decide +kernel

private theorem box23860_22_gram110_run : box23860_22_gram108_right.bind (run row23860Orientation.signs 6 0xa96494b094a0a690b960a640) = box23860_22_gram110_run0 :=
  box23860_22_gram110_run0_eq

def box23860_22_gram110 : Tree 12 := .close 6 0xa96494b094a0a690b960a640
private theorem box23860_22_gram110_checked : box23860_22_gram110.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram108_right = true :=
  Tree.checkToFrom_close_eq box23860_22_gram110_run (by decide +kernel)

def box23860_22_gram108 : Tree 12 := .split 62 0x9043a07294a0a253a5439043a53294a0a340a3b9a072ba40a243a043a072a240a3b9a0b9a396ba40a640a540a072a6b0a2b0ba406340a0b9a0b1ba40a1b4a072ba40a243a372a0724260a243a3726052426065404253703294b064b0b96032107385b253a243a3726052b3514351b2514251b0514051325021505310 1 11 (120224855090103) box23860_22_gram109 box23860_22_gram110
private theorem box23860_22_gram108_checked : box23860_22_gram108.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram107_left = true :=
  Tree.checkToFrom_split_eq box23860_22_gram108_run box23860_22_gram108_left_eq box23860_22_gram108_right_eq box23860_22_gram109_checked box23860_22_gram110_checked

private def box23860_22_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram107_right.bind (run row23860Orientation.signs 26 0xa1b4ba40a072a243a3724253a243a37270323210ba6442532153a243a372b960321042532153321073854351b051405121505310))).map Grid.toRows)
private def box23860_22_gram111_run0 : Option (Grid 12) := box23860_22_gram111_run0Rows.map Grid.ofRows
private theorem box23860_22_gram111_run0_eq : (box23860_22_gram107_right.bind (run row23860Orientation.signs 26 0xa1b4ba40a072a243a3724253a243a37270323210ba6442532153a243a372b960321042532153321073854351b051405121505310)) = box23860_22_gram111_run0 := by decide +kernel

private theorem box23860_22_gram111_run : box23860_22_gram107_right.bind (run row23860Orientation.signs 26 0xa1b4ba40a072a243a3724253a243a37270323210ba6442532153a243a372b960321042532153321073854351b051405121505310) = box23860_22_gram111_run0 :=
  box23860_22_gram111_run0_eq

private def box23860_22_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram111_run0 0 0 1 11 (120224855090103) false).map Grid.toRows)
private def box23860_22_gram111_left : Option (Grid 12) := box23860_22_gram111_leftRows.map Grid.ofRows
private theorem box23860_22_gram111_left_eq : splitChild? row23860Orientation.signs box23860_22_gram111_run0 0 0 1 11 (120224855090103) false = box23860_22_gram111_left := by decide +kernel

private def box23860_22_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram111_run0 0 0 1 11 (120224855090103) true).map Grid.toRows)
private def box23860_22_gram111_right : Option (Grid 12) := box23860_22_gram111_rightRows.map Grid.ofRows
private theorem box23860_22_gram111_right_eq : splitChild? row23860Orientation.signs box23860_22_gram111_run0 0 0 1 11 (120224855090103) true = box23860_22_gram111_right := by decide +kernel

private def box23860_22_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram111_left.bind (run row23860Orientation.signs 32 0x94b094a0b96090ba60a99043a07294a0b960ba40a640a243a0439043a072604264b094a0a3b9a243a043a072ba40a2403240a3b9a0b9a3964253a072b960ba40a6406340a2403240a0b94253604243514051a6b064b0b960ba40a0b9425354b1a0b1b351b051))).map Grid.toRows)
private def box23860_22_gram112_run0 : Option (Grid 12) := box23860_22_gram112_run0Rows.map Grid.ofRows
private theorem box23860_22_gram112_run0_eq : (box23860_22_gram111_left.bind (run row23860Orientation.signs 32 0x94b094a0b96090ba60a99043a07294a0b960ba40a640a243a0439043a072604264b094a0a3b9a243a043a072ba40a2403240a3b9a0b9a3964253a072b960ba40a6406340a2403240a0b94253604243514051a6b064b0b960ba40a0b9425354b1a0b1b351b051)) = box23860_22_gram112_run0 := by decide +kernel

private def box23860_22_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram112_run0.bind (run row23860Orientation.signs 19 0x94b094a0b96090ba60a99043a07294a0b960ba40a640a243a0439043a072604264b094a0a3b9))).map Grid.toRows)
private def box23860_22_gram112_run32 : Option (Grid 12) := box23860_22_gram112_run32Rows.map Grid.ofRows
private theorem box23860_22_gram112_run32_eq : (box23860_22_gram112_run0.bind (run row23860Orientation.signs 19 0x94b094a0b96090ba60a99043a07294a0b960ba40a640a243a0439043a072604264b094a0a3b9)) = box23860_22_gram112_run32 := by decide +kernel

private theorem box23860_22_gram112_run : box23860_22_gram111_left.bind (run row23860Orientation.signs 51 0x94b094a0b96090ba60a99043a07294a0b960ba40a640a243a0439043a072604264b094a0a3b9a243a043a072ba40a2403240a3b9a0b9a3964253a072b960ba40a6406340a2403240a0b94253604243514051a6b064b0b960ba40a0b9425354b1a0b1b351b051) = box23860_22_gram112_run32 :=
  run_from_eq row23860Orientation.signs 32 19 0x94b094a0b96090ba60a99043a07294a0b960ba40a640a243a0439043a072604264b094a0a3b9a243a043a072ba40a2403240a3b9a0b9a3964253a072b960ba40a6406340a2403240a0b94253604243514051a6b064b0b960ba40a0b9425354b1a0b1b351b051 box23860_22_gram112_run0_eq (box23860_22_gram112_run32_eq)

def box23860_22_gram112 : Tree 12 := .close 51 0x94b094a0b96090ba60a99043a07294a0b960ba40a640a243a0439043a072604264b094a0a3b9a243a043a072ba40a2403240a3b9a0b9a3964253a072b960ba40a6406340a2403240a0b94253604243514051a6b064b0b960ba40a0b9425354b1a0b1b351b051
private theorem box23860_22_gram112_checked : box23860_22_gram112.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram111_left = true :=
  Tree.checkToFrom_close_eq box23860_22_gram112_run (by decide +kernel)

private def box23860_22_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram111_right.bind (run row23860Orientation.signs 32 0x4096904364b094a09043a072604294a0a2439043a07294a0a240a3b9a0b94253a072ba40a2403240a0b94253a2434351405194b0b960ba40a0b954b1a0b1b351b051))).map Grid.toRows)
private def box23860_22_gram113_run0 : Option (Grid 12) := box23860_22_gram113_run0Rows.map Grid.ofRows
private theorem box23860_22_gram113_run0_eq : (box23860_22_gram111_right.bind (run row23860Orientation.signs 32 0x4096904364b094a09043a072604294a0a2439043a07294a0a240a3b9a0b94253a072ba40a2403240a0b94253a2434351405194b0b960ba40a0b954b1a0b1b351b051)) = box23860_22_gram113_run0 := by decide +kernel

private def box23860_22_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram113_run0.bind (run row23860Orientation.signs 1 0x4096))).map Grid.toRows)
private def box23860_22_gram113_run32 : Option (Grid 12) := box23860_22_gram113_run32Rows.map Grid.ofRows
private theorem box23860_22_gram113_run32_eq : (box23860_22_gram113_run0.bind (run row23860Orientation.signs 1 0x4096)) = box23860_22_gram113_run32 := by decide +kernel

private theorem box23860_22_gram113_run : box23860_22_gram111_right.bind (run row23860Orientation.signs 33 0x4096904364b094a09043a072604294a0a2439043a07294a0a240a3b9a0b94253a072ba40a2403240a0b94253a2434351405194b0b960ba40a0b954b1a0b1b351b051) = box23860_22_gram113_run32 :=
  run_from_eq row23860Orientation.signs 32 1 0x4096904364b094a09043a072604294a0a2439043a07294a0a240a3b9a0b94253a072ba40a2403240a0b94253a2434351405194b0b960ba40a0b954b1a0b1b351b051 box23860_22_gram113_run0_eq (box23860_22_gram113_run32_eq)

def box23860_22_gram113 : Tree 12 := .close 33 0x4096904364b094a09043a072604294a0a2439043a07294a0a240a3b9a0b94253a072ba40a2403240a0b94253a2434351405194b0b960ba40a0b954b1a0b1b351b051
private theorem box23860_22_gram113_checked : box23860_22_gram113.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram111_right = true :=
  Tree.checkToFrom_close_eq box23860_22_gram113_run (by decide +kernel)

def box23860_22_gram111 : Tree 12 := .split 26 0xa1b4ba40a072a243a3724253a243a37270323210ba6442532153a243a372b960321042532153321073854351b051405121505310 1 11 (120224855090103) box23860_22_gram112 box23860_22_gram113
private theorem box23860_22_gram111_checked : box23860_22_gram111.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram107_right = true :=
  Tree.checkToFrom_split_eq box23860_22_gram111_run box23860_22_gram111_left_eq box23860_22_gram111_right_eq box23860_22_gram112_checked box23860_22_gram113_checked

def box23860_22_gram107 : Tree 12 := .split 1 0x54b1 0 5 (197798472811222) box23860_22_gram108 box23860_22_gram111
private theorem box23860_22_gram107_checked : box23860_22_gram107.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram106_left = true :=
  Tree.checkToFrom_split_eq box23860_22_gram107_run box23860_22_gram107_left_eq box23860_22_gram107_right_eq box23860_22_gram108_checked box23860_22_gram111_checked

private def box23860_22_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram106_right.bind (run row23860Orientation.signs 21 0xa243a3724253a243a372321021b542532153b261426161b0321021b52153b2614351405161b554b1b051))).map Grid.toRows)
private def box23860_22_gram114_run0 : Option (Grid 12) := box23860_22_gram114_run0Rows.map Grid.ofRows
private theorem box23860_22_gram114_run0_eq : (box23860_22_gram106_right.bind (run row23860Orientation.signs 21 0xa243a3724253a243a372321021b542532153b261426161b0321021b52153b2614351405161b554b1b051)) = box23860_22_gram114_run0 := by decide +kernel

private theorem box23860_22_gram114_run : box23860_22_gram106_right.bind (run row23860Orientation.signs 21 0xa243a3724253a243a372321021b542532153b261426161b0321021b52153b2614351405161b554b1b051) = box23860_22_gram114_run0 :=
  box23860_22_gram114_run0_eq

private def box23860_22_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram114_run0 0 0 0 5 (197798472811222) false).map Grid.toRows)
private def box23860_22_gram114_left : Option (Grid 12) := box23860_22_gram114_leftRows.map Grid.ofRows
private theorem box23860_22_gram114_left_eq : splitChild? row23860Orientation.signs box23860_22_gram114_run0 0 0 0 5 (197798472811222) false = box23860_22_gram114_left := by decide +kernel

private def box23860_22_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram114_run0 0 0 0 5 (197798472811222) true).map Grid.toRows)
private def box23860_22_gram114_right : Option (Grid 12) := box23860_22_gram114_rightRows.map Grid.ofRows
private theorem box23860_22_gram114_right_eq : splitChild? row23860Orientation.signs box23860_22_gram114_run0 0 0 0 5 (197798472811222) true = box23860_22_gram114_right := by decide +kernel

private def box23860_22_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram114_left.bind (run row23860Orientation.signs 32 0x906464939043635260526532436194b061b094a0b960321063a921b590a49043a07263526052b26194b094a0b960a6406540a340a253a543a0439043a0726052a532a2b094a0ba40a5406540a3403210a3b9a0b9a072a2b0ba40a0b921b5a0726052ba406540a243a372a07260527032b26194b064b0b960426042506540321021b57385b253a243a3726052b2614261b3514351b051405142503250215065405310))).map Grid.toRows)
private def box23860_22_gram115_run0 : Option (Grid 12) := box23860_22_gram115_run0Rows.map Grid.ofRows
private theorem box23860_22_gram115_run0_eq : (box23860_22_gram114_left.bind (run row23860Orientation.signs 32 0x906464939043635260526532436194b061b094a0b960321063a921b590a49043a07263526052b26194b094a0b960a6406540a340a253a543a0439043a0726052a532a2b094a0ba40a5406540a3403210a3b9a0b9a072a2b0ba40a0b921b5a0726052ba406540a243a372a07260527032b26194b064b0b960426042506540321021b57385b253a243a3726052b2614261b3514351b051405142503250215065405310)) = box23860_22_gram115_run0 := by decide +kernel

private def box23860_22_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram115_run0.bind (run row23860Orientation.signs 32 0x906464939043635260526532436194b061b094a0b960321063a921b590a49043a07263526052b26194b094a0b960a6406540a340a253a543a0439043a0726052a532a2b094a0ba40a5406540a3403210a3b9a0b9a072a2b0ba40a0b921b5a0726052))).map Grid.toRows)
private def box23860_22_gram115_run32 : Option (Grid 12) := box23860_22_gram115_run32Rows.map Grid.ofRows
private theorem box23860_22_gram115_run32_eq : (box23860_22_gram115_run0.bind (run row23860Orientation.signs 32 0x906464939043635260526532436194b061b094a0b960321063a921b590a49043a07263526052b26194b094a0b960a6406540a340a253a543a0439043a0726052a532a2b094a0ba40a5406540a3403210a3b9a0b9a072a2b0ba40a0b921b5a0726052)) = box23860_22_gram115_run32 := by decide +kernel

private def box23860_22_gram115_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram115_run32.bind (run row23860Orientation.signs 17 0x906464939043635260526532436194b061b094a0b960321063a921b590a49043a072))).map Grid.toRows)
private def box23860_22_gram115_run64 : Option (Grid 12) := box23860_22_gram115_run64Rows.map Grid.ofRows
private theorem box23860_22_gram115_run64_eq : (box23860_22_gram115_run32.bind (run row23860Orientation.signs 17 0x906464939043635260526532436194b061b094a0b960321063a921b590a49043a072)) = box23860_22_gram115_run64 := by decide +kernel

private theorem box23860_22_gram115_run : box23860_22_gram114_left.bind (run row23860Orientation.signs 81 0x906464939043635260526532436194b061b094a0b960321063a921b590a49043a07263526052b26194b094a0b960a6406540a340a253a543a0439043a0726052a532a2b094a0ba40a5406540a3403210a3b9a0b9a072a2b0ba40a0b921b5a0726052ba406540a243a372a07260527032b26194b064b0b960426042506540321021b57385b253a243a3726052b2614261b3514351b051405142503250215065405310) = box23860_22_gram115_run64 :=
  run_from_eq row23860Orientation.signs 32 49 0x906464939043635260526532436194b061b094a0b960321063a921b590a49043a07263526052b26194b094a0b960a6406540a340a253a543a0439043a0726052a532a2b094a0ba40a5406540a3403210a3b9a0b9a072a2b0ba40a0b921b5a0726052ba406540a243a372a07260527032b26194b064b0b960426042506540321021b57385b253a243a3726052b2614261b3514351b051405142503250215065405310 box23860_22_gram115_run0_eq (run_from_eq row23860Orientation.signs 32 17 0x906464939043635260526532436194b061b094a0b960321063a921b590a49043a07263526052b26194b094a0b960a6406540a340a253a543a0439043a0726052a532a2b094a0ba40a5406540a3403210a3b9a0b9a072a2b0ba40a0b921b5a0726052 box23860_22_gram115_run32_eq (box23860_22_gram115_run64_eq))

def box23860_22_gram115 : Tree 12 := .close 81 0x906464939043635260526532436194b061b094a0b960321063a921b590a49043a07263526052b26194b094a0b960a6406540a340a253a543a0439043a0726052a532a2b094a0ba40a5406540a3403210a3b9a0b9a072a2b0ba40a0b921b5a0726052ba406540a243a372a07260527032b26194b064b0b960426042506540321021b57385b253a243a3726052b2614261b3514351b051405142503250215065405310
private theorem box23860_22_gram115_checked : box23860_22_gram115.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram114_left = true :=
  Tree.checkToFrom_close_eq box23860_22_gram115_run (by decide +kernel)

private def box23860_22_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram114_right.bind (run row23860Orientation.signs 32 0x20a7a096709697a576a5a694609490646493a54395439043a56275326532436194b064b061b094a0a690b960a640a340a3b9a0b963a960a9957697a576a573a5a253a54395439043a0726352a532753294b0b9a094a0a690b960ba40a640a340a3b9957697a573a5a243a043904376a2a072a53294b064b094a0a690b960ba40a640a3b94253a543a243a043a0726052426164b0a2b0ba403210a3b9a0b995b342532153a0729562a2b092b0ba403210a0b92153a072a0b1b960ba40a1b4a24365b2a372a072b2614261ba40a243a372a07260527032321042532153a24365b2a37232107385b25342532153a243a372b2614261b3514351b0514051325021505310))).map Grid.toRows)
private def box23860_22_gram116_run0 : Option (Grid 12) := box23860_22_gram116_run0Rows.map Grid.ofRows
private theorem box23860_22_gram116_run0_eq : (box23860_22_gram114_right.bind (run row23860Orientation.signs 32 0x20a7a096709697a576a5a694609490646493a54395439043a56275326532436194b064b061b094a0a690b960a640a340a3b9a0b963a960a9957697a576a573a5a253a54395439043a0726352a532753294b0b9a094a0a690b960ba40a640a340a3b9957697a573a5a243a043904376a2a072a53294b064b094a0a690b960ba40a640a3b94253a543a243a043a0726052426164b0a2b0ba403210a3b9a0b995b342532153a0729562a2b092b0ba403210a0b92153a072a0b1b960ba40a1b4a24365b2a372a072b2614261ba40a243a372a07260527032321042532153a24365b2a37232107385b25342532153a243a372b2614261b3514351b0514051325021505310)) = box23860_22_gram116_run0 := by decide +kernel

private def box23860_22_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram116_run0.bind (run row23860Orientation.signs 32 0x20a7a096709697a576a5a694609490646493a54395439043a56275326532436194b064b061b094a0a690b960a640a340a3b9a0b963a960a9957697a576a573a5a253a54395439043a0726352a532753294b0b9a094a0a690b960ba40a640a340a3b9957697a573a5a243a043904376a2a072a53294b064b094a0a690b960ba40a640a3b94253a543a243a043a0726052426164b0a2b0ba403210a3b9a0b995b342532153a0729562a2b092b0ba403210a0b92153a072a0b1b960ba40a1b4a24365b2))).map Grid.toRows)
private def box23860_22_gram116_run32 : Option (Grid 12) := box23860_22_gram116_run32Rows.map Grid.ofRows
private theorem box23860_22_gram116_run32_eq : (box23860_22_gram116_run0.bind (run row23860Orientation.signs 32 0x20a7a096709697a576a5a694609490646493a54395439043a56275326532436194b064b061b094a0a690b960a640a340a3b9a0b963a960a9957697a576a573a5a253a54395439043a0726352a532753294b0b9a094a0a690b960ba40a640a340a3b9957697a573a5a243a043904376a2a072a53294b064b094a0a690b960ba40a640a3b94253a543a243a043a0726052426164b0a2b0ba403210a3b9a0b995b342532153a0729562a2b092b0ba403210a0b92153a072a0b1b960ba40a1b4a24365b2)) = box23860_22_gram116_run32 := by decide +kernel

private def box23860_22_gram116_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram116_run32.bind (run row23860Orientation.signs 32 0x20a7a096709697a576a5a694609490646493a54395439043a56275326532436194b064b061b094a0a690b960a640a340a3b9a0b963a960a9957697a576a573a5a253a54395439043a0726352a532753294b0b9a094a0a690b960ba40a640a340a3b9957697a573a5a243a043904376a2a072a53294b064b094a0a690b960ba40a640))).map Grid.toRows)
private def box23860_22_gram116_run64 : Option (Grid 12) := box23860_22_gram116_run64Rows.map Grid.ofRows
private theorem box23860_22_gram116_run64_eq : (box23860_22_gram116_run32.bind (run row23860Orientation.signs 32 0x20a7a096709697a576a5a694609490646493a54395439043a56275326532436194b064b061b094a0a690b960a640a340a3b9a0b963a960a9957697a576a573a5a253a54395439043a0726352a532753294b0b9a094a0a690b960ba40a640a340a3b9957697a573a5a243a043904376a2a072a53294b064b094a0a690b960ba40a640)) = box23860_22_gram116_run64 := by decide +kernel

private def box23860_22_gram116_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram116_run64.bind (run row23860Orientation.signs 32 0x20a7a096709697a576a5a694609490646493a54395439043a56275326532436194b064b061b094a0a690b960a640a340a3b9a0b963a960a9957697a576a573a5a253))).map Grid.toRows)
private def box23860_22_gram116_run96 : Option (Grid 12) := box23860_22_gram116_run96Rows.map Grid.ofRows
private theorem box23860_22_gram116_run96_eq : (box23860_22_gram116_run64.bind (run row23860Orientation.signs 32 0x20a7a096709697a576a5a694609490646493a54395439043a56275326532436194b064b061b094a0a690b960a640a340a3b9a0b963a960a9957697a576a573a5a253)) = box23860_22_gram116_run96 := by decide +kernel

private def box23860_22_gram116_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram116_run96.bind (run row23860Orientation.signs 1 0x20a7))).map Grid.toRows)
private def box23860_22_gram116_run128 : Option (Grid 12) := box23860_22_gram116_run128Rows.map Grid.ofRows
private theorem box23860_22_gram116_run128_eq : (box23860_22_gram116_run96.bind (run row23860Orientation.signs 1 0x20a7)) = box23860_22_gram116_run128 := by decide +kernel

private theorem box23860_22_gram116_run : box23860_22_gram114_right.bind (run row23860Orientation.signs 129 0x20a7a096709697a576a5a694609490646493a54395439043a56275326532436194b064b061b094a0a690b960a640a340a3b9a0b963a960a9957697a576a573a5a253a54395439043a0726352a532753294b0b9a094a0a690b960ba40a640a340a3b9957697a573a5a243a043904376a2a072a53294b064b094a0a690b960ba40a640a3b94253a543a243a043a0726052426164b0a2b0ba403210a3b9a0b995b342532153a0729562a2b092b0ba403210a0b92153a072a0b1b960ba40a1b4a24365b2a372a072b2614261ba40a243a372a07260527032321042532153a24365b2a37232107385b25342532153a243a372b2614261b3514351b0514051325021505310) = box23860_22_gram116_run128 :=
  run_from_eq row23860Orientation.signs 32 97 0x20a7a096709697a576a5a694609490646493a54395439043a56275326532436194b064b061b094a0a690b960a640a340a3b9a0b963a960a9957697a576a573a5a253a54395439043a0726352a532753294b0b9a094a0a690b960ba40a640a340a3b9957697a573a5a243a043904376a2a072a53294b064b094a0a690b960ba40a640a3b94253a543a243a043a0726052426164b0a2b0ba403210a3b9a0b995b342532153a0729562a2b092b0ba403210a0b92153a072a0b1b960ba40a1b4a24365b2a372a072b2614261ba40a243a372a07260527032321042532153a24365b2a37232107385b25342532153a243a372b2614261b3514351b0514051325021505310 box23860_22_gram116_run0_eq (run_from_eq row23860Orientation.signs 32 65 0x20a7a096709697a576a5a694609490646493a54395439043a56275326532436194b064b061b094a0a690b960a640a340a3b9a0b963a960a9957697a576a573a5a253a54395439043a0726352a532753294b0b9a094a0a690b960ba40a640a340a3b9957697a573a5a243a043904376a2a072a53294b064b094a0a690b960ba40a640a3b94253a543a243a043a0726052426164b0a2b0ba403210a3b9a0b995b342532153a0729562a2b092b0ba403210a0b92153a072a0b1b960ba40a1b4a24365b2 box23860_22_gram116_run32_eq (run_from_eq row23860Orientation.signs 32 33 0x20a7a096709697a576a5a694609490646493a54395439043a56275326532436194b064b061b094a0a690b960a640a340a3b9a0b963a960a9957697a576a573a5a253a54395439043a0726352a532753294b0b9a094a0a690b960ba40a640a340a3b9957697a573a5a243a043904376a2a072a53294b064b094a0a690b960ba40a640 box23860_22_gram116_run64_eq (run_from_eq row23860Orientation.signs 32 1 0x20a7a096709697a576a5a694609490646493a54395439043a56275326532436194b064b061b094a0a690b960a640a340a3b9a0b963a960a9957697a576a573a5a253 box23860_22_gram116_run96_eq (box23860_22_gram116_run128_eq))))

def box23860_22_gram116 : Tree 12 := .close 129 0x20a7a096709697a576a5a694609490646493a54395439043a56275326532436194b064b061b094a0a690b960a640a340a3b9a0b963a960a9957697a576a573a5a253a54395439043a0726352a532753294b0b9a094a0a690b960ba40a640a340a3b9957697a573a5a243a043904376a2a072a53294b064b094a0a690b960ba40a640a3b94253a543a243a043a0726052426164b0a2b0ba403210a3b9a0b995b342532153a0729562a2b092b0ba403210a0b92153a072a0b1b960ba40a1b4a24365b2a372a072b2614261ba40a243a372a07260527032321042532153a24365b2a37232107385b25342532153a243a372b2614261b3514351b0514051325021505310
private theorem box23860_22_gram116_checked : box23860_22_gram116.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram114_right = true :=
  Tree.checkToFrom_close_eq box23860_22_gram116_run (by decide +kernel)

def box23860_22_gram114 : Tree 12 := .split 21 0xa243a3724253a243a372321021b542532153b261426161b0321021b52153b2614351405161b554b1b051 0 5 (197798472811222) box23860_22_gram115 box23860_22_gram116
private theorem box23860_22_gram114_checked : box23860_22_gram114.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram106_right = true :=
  Tree.checkToFrom_split_eq box23860_22_gram114_run box23860_22_gram114_left_eq box23860_22_gram114_right_eq box23860_22_gram115_checked box23860_22_gram116_checked

def box23860_22_gram106 : Tree 12 := .split 2 0x73855310 1 11 (125797142424515) box23860_22_gram107 box23860_22_gram114
private theorem box23860_22_gram106_checked : box23860_22_gram106.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram100_right = true :=
  Tree.checkToFrom_split_eq box23860_22_gram106_run box23860_22_gram106_left_eq box23860_22_gram106_right_eq box23860_22_gram107_checked box23860_22_gram114_checked

def box23860_22_gram100 : Tree 12 := .split 3 0x61b5654054b1 0 5 (187560549554205) box23860_22_gram101 box23860_22_gram106
theorem box23860_22_gram100_checked : box23860_22_gram100.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram99_left = true :=
  Tree.checkToFrom_split_eq box23860_22_gram100_run box23860_22_gram100_left_eq box23860_22_gram100_right_eq box23860_22_gram101_checked box23860_22_gram106_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
